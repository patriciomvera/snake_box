import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s39992 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424597) (lf 7453250294686092181516) (lf 155653)) (node (lf 6644097059) (lf 819740900799725596) (lf 6644097059) (lf 6644097059)) (node (lf 35738356260913) (lf 7822284278442500816950) (lf 35738356260913) (lf 35738356260913)) (node (lf 13134604255219358924836) (lf 1130514567077117972) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 106507) (lf 864776894657298439) (lf 8191075027137100775446) (lf 106507)) (node (lf 57727649128457) (lf 7084369471799921393704) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033081294923) (lf 136347495645242) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355992209000575549482) (lf 1130514568285077542) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1450129) (lf 98965107064884) (lf 8781695102167609573408) (lf 1450129)) (node (lf 7449468967) (lf 810742498040643628) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 9150548947436481200212) (lf 14295916739) (lf 14295916739)) (node (lf 958517) (lf 8190984947447971807240) (lf 958517) (lf 958517))) (node (node (lf 85231410240267290920763402) (lf 1138778) (lf 8560199085085080240196) (lf 85231410240267290920763402)) (node (lf 3691307031) (lf 8486322028001467220020) (lf 3691307031) (lf 3691307031)) (node (lf 136903762043093) (lf 136354877866086) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293467) (lf 7453277314084833198088) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3490145) (lf 8559964871516177481748) (lf 1204359)) (node (lf 99517145063587) (lf 105563585773596) (lf 99517145063587) (lf 99517145063587)) (node (lf 13356277955) (lf 9150539923744552026166) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 1130514567211335702) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 819747500218302504) (lf 7969849206241004863510) (lf 81000834017446539126980612)) (node (lf 1044931881915941000) (lf 864783494143279144) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1679437) (lf 9150503900445091135552) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 1130507971886301232) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 100064887128118) (lf 7453340380972290916390) (lf 46732801187861)) (node (lf 62125695672337) (lf 94564040261676) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834406036) (lf 117654858448982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577650871) (lf 5682272789415183171592) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478020867438799912972) (lf 15436144742) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 532535) (lf 7896071253637961613364) (lf 532535) (lf 532535)) (node (lf 12765696388194831515674) (lf 1130484879457419272) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326247) (lf 8560181037701221892104) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 7453223277486374420500) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1035913683316555804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 116561924366530) (lf 1116992771199893558) (lf 116561924366530) (lf 116561924366530)) (node (lf 9076870067985174806694) (lf 1130522264061280282) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253963) (lf 11274616839) (lf 6272613645666841002010) (lf 253963)) (node (lf 26941055131685) (lf 9150548923247225389096) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1080969471202197568) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074417) (lf 1130512371275055172) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84023517546408279781031942) (lf 1138746) (lf 8781505956480817807402) (lf 84023517546408279781031942)) (node (lf 106114751766673) (lf 9150449846254446313516) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804250415303) (lf 819290) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007277) (lf 7010483398720960593928) (lf 2007277) (lf 2007277))) (node (node (lf 6375612447) (lf 756690505345335324) (lf 6375612447) (lf 6375612447)) (node (lf 33539064422427) (lf 9150539922645040398388) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160269340878) (lf 1130525561388253192) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473717) (lf 6124985642184786214924) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3473785) (lf 8560199058696801173524) (lf 581639)) (node (lf 26940786663461) (lf 774711501998358568) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486466157489704943750) (lf 1035933474257109050) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032745) (lf 1130534359092019232) (lf 8121032745) (lf 8121032745))) (node (node (lf 1187857) (lf 94567328989228) (lf 7969903251635556663322) (lf 1187857)) (node (lf 130304007577741) (lf 126455112319016) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101190349) (lf 9150539935839179931724) (lf 15101190349) (lf 15101190349)) (node (lf 679987) (lf 1103509466550960216) (lf 679987) (lf 679987))) (node (node (lf 2214764553) (lf 14228217940) (lf 8560262124484747264048) (lf 2214764553)) (node (lf 3959840803) (lf 11543461932) (lf 3959840803) (lf 3959840803)) (node (lf 6510288983) (lf 136354475212896) (lf 6510288983) (lf 6510288983)) (node (lf 3178765) (lf 7010510420318724866056) (lf 3178765) (lf 3178765))) (node (node (lf 6510092321) (lf 6715425576528734748700) (lf 6510092321) (lf 6510092321)) (node (lf 4094074909) (lf 8855473082258443518004) (lf 4094074909) (lf 4094074909)) (node (lf 15101304993) (lf 1130507969470382092) (lf 15101304993) (lf 15101304993)) (node (lf 3260743) (lf 7969669056758351577100) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3408215) (lf 8781532961585907662860) (lf 286731)) (node (lf 11476983971) (lf 100066027552796) (lf 11476983971) (lf 11476983971)) (node (lf 4362575921) (lf 8486367065097252634678) (lf 4362575921) (lf 4362575921)) (node (lf 57731273252903) (lf 1130525562193559572) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155211) (lf 85770967482396) (lf 7305658333195195957270) (lf 1155211)) (node (lf 128104447402149) (lf 8486322021404397453352) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829979639883) (lf 1117015860944044090) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906480301) (lf 1130534359494672422) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422773267) (lf 12080701492) (lf 7453250307880231714852) (lf 3422773267)) (node (lf 12819243183) (lf 7527091331768779194412) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 6051198663690790535176) (lf 2023543) (lf 2023543))) (node (node (lf 10470252682) (lf 126453166162020) (lf 8781560015069509140550) (lf 10470252682)) (node (lf 105015642742935) (lf 954862082686664756) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687700) (lf 136355548954736) (lf 123159866687700) (lf 123159866687700)) (node (lf 3522845) (lf 7305766411889671651336) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3424613) (lf 6272586620770541846548) (lf 1335435)) (node (lf 99517145063557) (lf 8486457122796149047324) (lf 99517145063557) (lf 99517145063557)) (node (lf 13624729795) (lf 963870382929657910) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 1130534358420930582) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552868493) (lf 954855489039663144) (lf 7969876227838769135638) (lf 112711552868493)) (node (lf 58827831894059) (lf 9150449844055423057960) (lf 58827831894059) (lf 58827831894059)) (node (lf 182524098150412) (lf 8855392024062220468288) (lf 182524098150412) (lf 182524098150412)) (node (lf 131957436039342) (lf 1130514568956166192) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 99516339626117) (lf 1116992772475125814) (lf 7453376409769309945894) (lf 99516339626117)) (node (lf 91882494649641645491191848) (lf 94565114003500) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 136905708437736) (lf 7010438362724686807048) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88521223348365) (lf 136348502524010) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362510377) (lf 8486367063997741006900) (lf 4362510377) (lf 4362510377)) (node (lf 14832804045) (lf 1130488177992351752) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 8560199052099731406856) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 7453250299084138692628) (lf 10000343173)) (node (lf 127004935774371) (lf 1116978477548781596) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 126456051843126) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 1130493677161185312) (lf 7047274597) (lf 7047274597))) (node (node (lf 647215) (lf 810742500255236140) (lf 6272640667264605274138) (lf 647215)) (node (lf 24741897609229) (lf 92366091010088) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8855473088855513284672) (lf 7449731143) (lf 7449731143)) (node (lf 16175177905) (lf 1130531062973005892) (lf 16175177905) (lf 16175177905))) (node (node (lf 963870385950048390) (lf 1080969471201902599) (lf 8560181056392919564330) (lf 963870385950048390)) (node (lf 132504104607913) (lf 954857685714108460) (lf 132504104607913) (lf 132504104607913)) (node (lf 118211661586583) (lf 15435874394) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 7969714090555602108424) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 9150341751067296202780) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124558541550665770) (lf 8486466143189543338036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967029966) (lf 1103463281961631756) (lf 14967029966) (lf 14967029966)) (node (lf 3227961) (lf 7231790286609372577804) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1630343) (lf 3375485) (lf 8560289130689348747284) (lf 1630343)) (node (lf 26940786663433) (lf 810740295796162600) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159879) (lf 112156226453562) (lf 7047159879) (lf 7047159879)) (node (lf 136904835915945) (lf 1130507971080994852) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214731785) (lf 11543830572) (lf 7453232291282698944544) (lf 2214731785)) (node (lf 1062946280693907596) (lf 9150666016837537234984) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101173905) (lf 13690945612) (lf 15101173905) (lf 15101173905)) (node (lf 2007267) (lf 1130534363252768862) (lf 2007267) (lf 2007267))) (node (node (lf 729109) (lf 1117010364392734806) (lf 8781532989073698357310) (lf 729109)) (node (lf 4094074917) (lf 1116987273641754668) (lf 4094074917) (lf 4094074917)) (node (lf 8120901719) (lf 15435874404) (lf 8120901719) (lf 8120901719)) (node (lf 3162383) (lf 7969741112153366380552) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454621) (lf 7822230220953321111580) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356211743) (lf 12080463924) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913040483) (lf 1130531059214909452) (lf 6913040483) (lf 6913040483)) (node (lf 3424585) (lf 6272586616372495335436) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 548899) (lf 3391835) (lf 7969903243938975268876) (lf 548899)) (node (lf 1351717) (lf 85767947239452) (lf 1351717) (lf 1351717)) (node (lf 12953567408) (lf 7896125297933001785398) (lf 12953567408) (lf 12953567408)) (node (lf 65428391780391) (lf 1130491477466808342) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1155085) (lf 85771235967004) (lf 8560036930209727168534) (lf 1155085)) (node (lf 97318121808009) (lf 864783491727310888) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233317385855918090) (lf 126450951569466) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929871) (lf 1130511270018580522) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403111059) (lf 954863185621057590) (lf 7305676356389798494246) (lf 10403111059)) (node (lf 16040452267) (lf 819749696892747820) (lf 16040452267) (lf 16040452267)) (node (lf 102762974708232082422267924) (lf 1117009263874310228) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798679) (lf 7010429355525432049672) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236565) (lf 136348770959460) (lf 8781695125257353756746) (lf 18143888236565)) (node (lf 135252682399910) (lf 98962757861428) (lf 135252682399910) (lf 135252682399910)) (node (lf 136354476007636) (lf 137999045009434) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178789) (lf 7305793433487435923464) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3359079) (lf 6125039689778361270292) (lf 1597603)) (node (lf 774711505958748292) (lf 116558702215196) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8338874188302428700867) (lf 1035927976699183158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 765696606900404250) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7526974222789667537028) (lf 1008898684568207400) (lf 8191246163922941165590) (lf 7526974222789667537028)) (node (lf 90068884532267570048622602) (lf 9150503887250951602216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 117660629778496) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 1130534360165761072) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 810733704834072708) (lf 9328869434) (lf 8781559997477323096102) (lf 810733704834072708)) (node (lf 97318524526761) (lf 7527136367765052981292) (lf 97318524526761) (lf 97318524526761)) (node (lf 65427317907527) (lf 1035945569153761366) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056315) (lf 7969669054559328321544) (lf 2056315) (lf 2056315))) (node (node (lf 720662262378037388) (lf 1117024658312331376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8120606761) (lf 918833286741590068) (lf 8120606761) (lf 8120606761)) (node (lf 53332690034775) (lf 1130496974085505032) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 8781623031379431981064) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 7969786154746709934100) (lf 11074117765)) (node (lf 127005875298467) (lf 774711498777133096) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 9150666024534118629430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274537) (lf 1130507970812559392) (lf 7047274537) (lf 7047274537))) (node (node (lf 1433745) (lf 864785690750451719) (lf 7010528444612839030810) (lf 1433745)) (node (lf 11068316684945203691532) (lf 123156577386536) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1827023) (lf 1116998268758081600) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 1130525565549002822) (lf 1007735) (lf 1007735))) (node (node (lf 188437) (lf 1117004866834595916) (lf 8560199070791429079082) (lf 188437)) (node (lf 8855301943827497320616) (lf 116559775957036) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9076798002144061571222) (lf 16107044954) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 6272631650169745866760) (lf 3260675) (lf 3260675))) (node (node (lf 53328528793629) (lf 7084324429206577840156) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362575931) (lf 12080332852) (lf 4362575931) (lf 4362575931)) (node (lf 193520556818464) (lf 1130488178260787212) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244351) (lf 8191020978444014092300) (lf 3244351) (lf 3244351)))) (node (node (node (lf 335881) (lf 3473789) (lf 7453178242589612261398) (lf 335881)) (node (lf 57727112241161) (lf 810740297943646248) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973254153) (lf 116554944118842) (lf 5973254153) (lf 5973254153)) (node (lf 136355080093864) (lf 1130525563267301412) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 10805715085) (lf 98965375107124) (lf 7969849211738563002400) (lf 10805715085)) (node (lf 3288719403) (lf 7084360466799689891884) (lf 3288719403) (lf 3288719403)) (node (lf 131955221430416) (lf 1117004865827799116) (lf 131955221430416) (lf 131955221430416)) (node (lf 2023635) (lf 5534653800828964536328) (lf 2023635) (lf 2023635))) (node (node (lf 729097) (lf 123154631229530) (lf 8191264200311683235902) (lf 729097)) (node (lf 16376045732) (lf 126455380754476) (lf 16376045732) (lf 16376045732)) (node (lf 8120901717) (lf 1117024657037197412) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 6494019600652427411464) (lf 3293455) (lf 3293455))) (node (node (lf 123158188531868) (lf 810733701544968220) (lf 123158188531868) (lf 123158188531868)) (node (lf 11732412989545260630046) (lf 864791188308705334) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 1130491477332590612) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 6051252709085342334988) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 5903633724897170210836) (lf 1204357)) (node (lf 55528894341157) (lf 10469457948) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 112162400469046) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 1130500273559961622) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 24740957888517) (lf 10470121500) (lf 8191120063133374562326) (lf 24740957888517)) (node (lf 792726454291169416) (lf 7822284270745919422504) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 927853687049044106) (lf 868410) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503521126143666798638) (lf 1130522265135022122) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1946329107) (lf 1008906381418037302) (lf 7969786164642314584102) (lf 1946329107)) (node (lf 8781505959783715651750) (lf 100067101294636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 1117009263874359380) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130775) (lf 7969660047360073564168) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025421) (lf 126453166194790) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362526773) (lf 1116991671687921716) (lf 4362526773) (lf 4362526773)) (node (lf 50033349713947) (lf 138002266234954) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 8781532959386884407304) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 7453205263087864905748) (lf 1409359877)) (node (lf 1368103) (lf 10469720092) (lf 1368103) (lf 1368103)) (node (lf 6778691653) (lf 123157516910646) (lf 6778691653) (lf 6778691653)) (node (lf 9076870068535266394278) (lf 1130511268944838682) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 139275) (lf 1035920280117379083) (lf 8781650060673777647638) (lf 139275)) (node (lf 95669055742090) (lf 116559507521576) (lf 95669055742090) (lf 95669055742090)) (node (lf 15906480269) (lf 9150593972437638709312) (lf 15906480269) (lf 15906480269)) (node (lf 202317723664432) (lf 1130522266477199422) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 954862087519248516) (lf 9329000506) (lf 7231979454286396899370) (lf 954862087519248516)) (node (lf 132504104607919) (lf 864785693166534700) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110882003) (lf 131955757547606) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007677) (lf 7305604282303086018568) (lf 1007677) (lf 1007677))) (node (node (lf 990879889489035404) (lf 6346436651858344083484) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 991273) (lf 954862083760619572) (lf 991273) (lf 991273)) (node (lf 12913153249393756454942) (lf 1130512367248523272) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260721) (lf 5534689831825006821388) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 7969876226739257507860) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 7895981175048344272936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 963883583311200390) (lf 954868679756480570) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032805) (lf 1130514567882424352) (lf 8121032805) (lf 8121032805))) (node (node (lf 1433735) (lf 94567328858156) (lf 7453340374375221149722) (lf 1433735)) (node (lf 130304007577771) (lf 1116985074618499112) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 136352327729216) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 1130525565817438282) (lf 1007715) (lf 1007715))) (node (node (lf 5972959255) (lf 116557561413716) (lf 8781541988576371720240) (lf 5972959255)) (node (lf 8855301943827363070096) (lf 1035922479141044268) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1777753) (lf 9150621011627589025888) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 8191093033839028895752) (lf 3416479) (lf 3416479))) (node (node (lf 6509830173) (lf 774704904928591900) (lf 6509830173) (lf 6509830173)) (node (lf 4362575925) (lf 1035926877187637300) (lf 4362575925) (lf 4362575925)) (node (lf 123710025179297) (lf 1130493675819008012) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 6051207673089068548108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92368171745412) (lf 100064886702087) (lf 7231844335302459260950) (lf 92368171745412)) (node (lf 2751766537) (lf 8855247895680004816936) (lf 2751766537) (lf 2751766537)) (node (lf 12101532535097922191368) (lf 117653784674362) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 61030076801067) (lf 1130507971215212582) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 11879456905) (lf 963869285632622644) (lf 7969903254934091546656) (lf 11879456905)) (node (lf 3154468903) (lf 810742496966901804) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1117004865827848268) (lf 5839167571) (lf 5839167571)) (node (lf 1126035163149254866) (lf 6272523563778688778248) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 50029725442067) (lf 9329000538) (lf 8781650082664010203198) (lf 50029725442067)) (node (lf 1499191) (lf 9150666019036560490540) (lf 1499191) (lf 1499191)) (node (lf 794713) (lf 1117019159479009382) (lf 794713) (lf 794713)) (node (lf 3293463) (lf 7969759126551875895304) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 9150395794262824747036) (lf 2617548835) (lf 2617548835)) (node (lf 12886466734) (lf 1035927976698921014) (lf 12886466734) (lf 12886466734)) (node (lf 13134604255219359170628) (lf 1130500273425743892) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3457357) (lf 7453205258689818394636) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 7453277316283856453644) (lf 286725)) (node (lf 11208532131) (lf 8486322014807327686684) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 7896071254737473241142) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 1103500665894404116) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 954848892238331932) (lf 8560009908611962896406) (lf 221195)) (node (lf 7046766601) (lf 7822239234749645635624) (lf 7046766601) (lf 7046766601)) (node (lf 58829174317131) (lf 737338) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355992207350703931434) (lf 1130522264866586662) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1204243) (lf 1080962875944468532) (lf 6494001601647080685604) (lf 1204243)) (node (lf 7449600047) (lf 8855247897879028072492) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 117661971955796) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 5534689829625983565832) (lf 2040053) (lf 2040053))) (node (node (lf 85232590831888008332066826) (lf 15033491552) (lf 8560262135479863541828) (lf 85232590831888008332066826)) (node (lf 34638307680295) (lf 819754095341912116) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930391) (lf 1117024657037197418) (lf 136904298930391) (lf 136904298930391)) (node (lf 3391773) (lf 7969786148149640167432) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3514795) (lf 8781325800401094754324) (lf 1335431)) (node (lf 99517413499043) (lf 9150503880653881835548) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 116560447045686) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 1130522263792844822) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017453136398098442) (lf 92368036905000) (lf 8191210135125922136086) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 8486367057400671240232) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8265096213702441074752) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436235982) (lf 1130511270421233712) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 99516339626131) (lf 1080963975187660854) (lf 8191210143922015158310) (lf 99516339626131)) (node (lf 62126769446953) (lf 1008900880973905964) (lf 62126769446953) (lf 62126769446953)) (node (lf 9002984002601856041108) (lf 1117010363385856086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 5903633718300100444168) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 15435874315) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120705079) (lf 864790090541957172) (lf 8120705079) (lf 8120705079)) (node (lf 15101305045) (lf 675614718748180488) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 8781541966586139164680) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 7453232284685629177876) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 8855473069064303984668) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112163408068740) (lf 12214632502) (lf 112163408068740) (lf 112163408068740)) (node (lf 1908841) (lf 1130525562596212762) (lf 1908841) (lf 1908841))) (node (node (lf 253959) (lf 11274616843) (lf 7010483408616565243930) (lf 253959)) (node (lf 33538393350187) (lf 117659019165736) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989323) (lf 1116998268758032448) (lf 6375989323) (lf 6375989323)) (node (lf 16175194289) (lf 1130514570298343492) (lf 16175194289) (lf 16175194289))) (node (node (lf 118209782145171) (lf 105562445135936) (lf 7453367404769078444074) (lf 118209782145171)) (node (lf 132504104607917) (lf 105564659515436) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441649815) (lf 126450951569498) (lf 119311441649815) (lf 119311441649815)) (node (lf 1941725) (lf 7231844327605877866504) (lf 1941725) (lf 1941725))) (node (node (lf 2080595991) (lf 8264898035527627112476) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115739) (lf 116560312827956) (lf 34638576115739) (lf 34638576115739)) (node (lf 15034212566) (lf 1130531058946473992) (lf 15034212566) (lf 15034212566)) (node (lf 3522869) (lf 6272559594774731063308) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122439) (lf 3506553) (lf 8781559987581718446100) (lf 1122439)) (node (lf 2751782949) (lf 8855211866882985787432) (lf 2751782949) (lf 2751782949)) (node (lf 5973270597) (lf 105560230330426) (lf 5973270597) (lf 5973270597)) (node (lf 108807751488355205487820840) (lf 1130494776941264932) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1140957193) (lf 1116987274648551468) (lf 8191264180520473935898) (lf 1140957193)) (node (lf 130303739076749) (lf 1080956277062713384) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174932173) (lf 9150548943038434689100) (lf 16174932173) (lf 16174932173)) (node (lf 111830139851395718072385586) (lf 1130531064315183192) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 270357) (lf 117657073041494) (lf 7453367415764194721854) (lf 270357)) (node (lf 3959840787) (lf 1008900881242652716) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 126450951569508) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 7231871349203642138632) (lf 3195149) (lf 3195149))) (node (node (lf 87046201075363972919820304) (lf 810733698726395932) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4094009373) (lf 9150620987438333214772) (lf 4094009373) (lf 4094009373)) (node (lf 15101272225) (lf 1130512367516958732) (lf 15101272225) (lf 15101272225)) (node (lf 3293511) (lf 8559964867118130970636) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 7453376395475658784780) (lf 548875)) (node (lf 15235080355) (lf 864776894657544220) (lf 15235080355) (lf 15235080355)) (node (lf 4362477601) (lf 8855301946572114755638) (lf 4362477601) (lf 4362477601)) (node (lf 61029808365639) (lf 1103509461987557396) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1269899) (lf 85771235917852) (lf 7453232285785140805654) (lf 1269899)) (node (lf 97318121824393) (lf 8855256902879259574312) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829979607107) (lf 15033172026) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957301805228) (lf 1130500274902138922) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 10134659219) (lf 12080734260) (lf 7231916400593078714404) (lf 10134659219)) (node (lf 16040468655) (lf 7822239236948668891180) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 123159530176596) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 6124985639985762959368) (lf 8121147495) (lf 8121147495))) (node (node (lf 85772310036618) (lf 9060565092) (lf 8191327255104513048646) (lf 85772310036618)) (node (lf 135802505322647) (lf 963869282075623476) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454570708) (lf 137997837049864) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178785) (lf 7453340364479616499720) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3457381) (lf 7010456383720266088468) (lf 1597579)) (node (lf 99517413499013) (lf 954848890023739420) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161600707) (lf 8855401025763917086774) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 1130491477735243802) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479093893) (lf 963862688294420520) (lf 8191237156723686408214) (lf 112710479093893)) (node (lf 58827831861283) (lf 105564391079976) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758980293) (lf 116561118134336) (lf 13758980293) (lf 13758980293)) (node (lf 1080995317645164718) (lf 1130522265537675312) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117108525670533) (lf 12214919222) (lf 8191246172719034187814) (lf 117108525670533)) (node (lf 91882494582086001678942224) (lf 1080958476085575724) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721031) (lf 123159664394326) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905708437720) (lf 7231799291609604079624) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 121506840682645) (lf 136348770959466) (lf 121506840682645) (lf 121506840682645)) (node (lf 532533) (lf 8855301945472603127860) (lf 532533) (lf 532533)) (node (lf 14832803997) (lf 1130491476527284232) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 8781559980984648679432) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 7969759133148945661972) (lf 11074084997)) (node (lf 100617059377319) (lf 10469851164) (lf 100617059377319) (lf 100617059377319)) (node (lf 6912794691) (lf 1080963973644107830) (lf 6912794691) (lf 6912794691)) (node (lf 66528037642343) (lf 1130494776672829472) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81605370723245044590002182) (lf 819749699509993516) (lf 7010510430214329516058) (lf 81605370723245044590002182)) (node (lf 33538393350181) (lf 11275026472) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 9150620994035402981440) (lf 7449862223) (lf 7449862223)) (node (lf 16175145137) (lf 1130534361507938372) (lf 16175145137) (lf 16175145137))) (node (node (lf 117659959222406) (lf 1116998270033264704) (lf 8781541985277836836906) (lf 117659959222406)) (node (lf 132503030800529) (lf 8486457131592242069548) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976533143) (lf 131948912394330) (lf 122609976533143) (lf 122609976533143)) (node (lf 3219847) (lf 8191075019440519381000) (lf 3219847) (lf 3219847))) (node (node (lf 6375596055) (lf 92369446043676) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550665754) (lf 117659824472116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 666609718919331852) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 7305577262904345001996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3391869) (lf 5903651740395191353366) (lf 1122313)) (node (lf 57727649128487) (lf 7084360464600666636328) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973270537) (lf 112157300195386) (lf 5973270537) (lf 5973270537)) (node (lf 136905372803241) (lf 1103489671851704356) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288473609) (lf 11543863340) (lf 7453250305681208459296) (lf 3288473609)) (node (lf 1062944631225090188) (lf 131952670539816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174915729) (lf 9150593979034708475980) (lf 16174915729) (lf 16174915729)) (node (lf 2007251) (lf 1071984262515638376) (lf 2007251) (lf 2007251))) (node (node (lf 270345) (lf 1117010364661170262) (lf 7453376422963449479230) (lf 270345)) (node (lf 4094074901) (lf 11543543852) (lf 4094074901) (lf 4094074901)) (node (lf 6510288981) (lf 131948912394340) (lf 6510288981) (lf 6510288981)) (node (lf 3211535) (lf 8191102041038283653128) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454609) (lf 7896017197248293535772) (lf 123708011454609) (lf 123708011454609)) (node (lf 96111964126363120197550110) (lf 9150666023434607001652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 1130534357749841932) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 7010456379322219577356) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 8191264172823892541452) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 1008892084880883740) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953567392) (lf 918834386253217846) (lf 12953567392) (lf 12953567392)) (node (lf 61029808136231) (lf 1130493676490096662) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 24740152582149) (lf 1080949681536499740) (lf 6494019608349008805910) (lf 24740152582149)) (node (lf 128104984289445) (lf 1035920280117526568) (lf 128104984289445) (lf 128104984289445)) (node (lf 99740291233317385788735498) (lf 1080990361923141690) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897103) (lf 1130512369530224682) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161207443) (lf 954863185889493046) (lf 7453250308979743342630) (lf 14161207443)) (node (lf 12819226791) (lf 8486322023603420708908) (lf 12819226791) (lf 12819226791)) (node (lf 12544308434414017740820) (lf 14227898452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 7231790284410349322248) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236557) (lf 819207) (lf 18143888236557) (lf 18143888236557)) (node (lf 135252682399894) (lf 1035926877187293236) (lf 135252682399894) (lf 135252682399894)) (node (lf 52232909905995) (lf 137999850315814) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195173) (lf 7453367386077380771848) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 6272613642368306118676) (lf 7158066364012550996100)) (node (lf 810740302977712260) (lf 117658213859356) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1613893) (lf 100062672404534) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1130496975293464602) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 92368037249064) (lf 8781541974282720559126) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 8265096200508301541416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 105560230543424) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723713640) (lf 1130511271360757822) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 954848892909928580) (lf 9328951354) (lf 8560262118987189125158) (lf 954848892909928580)) (node (lf 106114751783085) (lf 7822284272944942678060) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 9150621006130030886998) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007723) (lf 8191029983444245594120) (lf 1007723) (lf 1007723))) (node (node (lf 990879889489084564) (lf 16107233392) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 991285) (lf 9150503893848021368884) (lf 991285) (lf 991285)) (node (lf 53332690034767) (lf 1130500272620437512) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178801) (lf 8560289124092278980616) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3506545) (lf 8560081965106489327636) (lf 13221601413)) (node (lf 127005875364007) (lf 7084324435803647606824) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393151171) (lf 131953610063926) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642341) (lf 1130511269347491872) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695889) (lf 963864887586111532) (lf 7453250302382673575962) (lf 1695889)) (node (lf 11068316686594672459788) (lf 1035920280117870632) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1958095) (lf 12885770304) (lf 1958095) (lf 1958095)) (node (lf 974947) (lf 1130531063107223622) (lf 974947) (lf 974947))) (node (node (lf 5972877333) (lf 1117004867103031372) (lf 7453340386469849055280) (lf 5972877333)) (node (lf 8855234388183685070992) (lf 963864884297777196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076770979996205891734) (lf 16643981402) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3285391) (lf 6493992579054663139336) (lf 3285391) (lf 3285391))) (node (node (lf 6509830175) (lf 7822194192156302082076) (lf 6509830175) (lf 6509830175)) (node (lf 4094124085) (lf 1008905279289163828) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401457315872) (lf 720652914045222924) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277119) (lf 8559955859918876213260) (lf 3277119) (lf 3277119)))) (node (node (node (lf 756683911430455428) (lf 3506557) (lf 8191048005539336503318) (lf 756683911430455428)) (node (lf 3288670245) (lf 8264952085320225423400) (lf 3288670245) (lf 3288670245)) (node (lf 7046995977) (lf 116555346772026) (lf 7046995977) (lf 7046995977)) (node (lf 1117024664621465768) (lf 1130534359360454692) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11879456909) (lf 864790093830291508) (lf 7305793446681575456800) (lf 11879456909)) (node (lf 3288719399) (lf 7527082324569524437036) (lf 3288719399) (lf 3288719399)) (node (lf 131956429406352) (lf 13691027532) (lf 131956429406352) (lf 131956429406352)) (node (lf 2056419) (lf 5682227753418909384712) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 9328951386) (lf 8191327250706466537534) (lf 1269787)) (node (lf 16376045716) (lf 1080958476085968940) (lf 16376045716) (lf 16376045716)) (node (lf 729173) (lf 16107044964) (lf 729173) (lf 729173)) (node (lf 3326223) (lf 7231889363602151653384) (lf 3326223) (lf 3326223))) (node (node (lf 1008911880453062800) (lf 8486313007608072929308) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691372719) (lf 954863182198292534) (lf 106115691372719) (lf 106115691372719)) (node (lf 126459072495778) (lf 1130493676355878932) (lf 126459072495778) (lf 126459072495778)) (node (lf 3342667) (lf 6125039685380314759180) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 6051207677487115059220) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 864776896402423836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 954863183272247350) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 1130507970141470742) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 42334217805837) (lf 774711504212951080) (lf 7453277321781414592534) (lf 42334217805837)) (node (lf 1044931881915957412) (lf 7896071247040891846696) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 113263389532298) (lf 1117024657037197370) (lf 113263389532298) (lf 113263389532298)) (node (lf 13503521126143398363182) (lf 1130525563669954602) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3557007381) (lf 100064618643510) (lf 8191147093527231856678) (lf 3557007381)) (node (lf 1450033) (lf 864785690750566444) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 14227947604) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130743) (lf 8191020976244990836744) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 1080990363466727526) (lf 18143888187405) (lf 18143888187405)) (node (lf 3691421737) (lf 12080070708) (lf 3691421737) (lf 3691421737)) (node (lf 12765696389844703002698) (lf 138003608412254) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227943) (lf 7453376393276635529224) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 7969714097152671875092) (lf 2483101701)) (node (lf 56628540153895) (lf 9150593952646429409308) (lf 56628540153895) (lf 56628540153895)) (node (lf 55531042086981) (lf 1035927976699265078) (lf 55531042086981) (lf 55531042086981)) (node (lf 8781695141208057757862) (lf 1130512368456482842) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 253969) (lf 1035920282600914984) (lf 8781695096670051434518) (lf 253969)) (node (lf 94569476931722) (lf 963862685274521640) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886822541) (lf 123158187999296) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107241) (lf 1130525565012131902) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691241495) (lf 136348502523962) (lf 7305766430581369323562) (lf 3691241495)) (node (lf 106114751766697) (lf 8486367059599694495788) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311441748119) (lf 136353804124246) (lf 119311441748119) (lf 119311441748119)) (node (lf 208915397509180) (lf 7453178234893030866952) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 2214846491) (lf 6641584557038233780252) (lf 2214846491) (lf 2214846491)) (node (lf 11511308769138041061416) (lf 8486457135990288580660) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 12913153249393488019486) (lf 1103492968507588616) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309873) (lf 5682263784414951669772) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3408249) (lf 7969885233938512265236) (lf 73735)) (node (lf 8486322024707362447494) (lf 8264916056523206393896) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035941177349128326) (lf 105559156588602) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258153) (lf 1130522264463933472) (lf 7047258153) (lf 7047258153))) (node (node (lf 1695879) (lf 94567060504620) (lf 8191237158922709663770) (lf 1695879)) (node (lf 95119232770189) (lf 11275108392) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 8486457149184428113996) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 1130531063375659082) (lf 1007699) (lf 1007699))) (node (node (lf 188425) (lf 1035944471588290644) (lf 7969903263730184568880) (lf 188425)) (node (lf 3691421747) (lf 94565114265644) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 126458870415456) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 8560027915313891016712) (lf 3482023) (lf 3482023))) (node (node (lf 53328528777233) (lf 8855211860285916020764) (lf 53328528777233) (lf 53328528777233)) (node (lf 4362575917) (lf 1080962874132430900) (lf 4362575917) (lf 4362575917)) (node (lf 15101321377) (lf 1130494775330652172) (lf 15101321377) (lf 15101321377)) (node (lf 3162439) (lf 6272568601973985820684) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92368641532038) (lf 774704907143184412) (lf 7305631311597431685142) (lf 92368641532038)) (node (lf 7046766629) (lf 9150395800859894513704) (lf 7046766629) (lf 7046766629)) (node (lf 1477237858288320520) (lf 14362001466) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 61030076604459) (lf 1130511269750145062) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187977) (lf 98965107015732) (lf 8191264183819008819232) (lf 1187977)) (node (lf 4228243499) (lf 8264952087519248678956) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 136353133035596) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 6493884492663606050824) (lf 991349) (lf 991349))) (node (node (lf 50031738724379) (lf 136348502523994) (lf 8781695118660283990078) (lf 50031738724379)) (node (lf 3691405351) (lf 136350985551916) (lf 3691405351) (lf 3691405351)) (node (lf 8120967257) (lf 15435907174) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 8560054936911655288840) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 98966515908636) (lf 2885984291) (lf 2885984291)) (node (lf 105565935550638) (lf 100062672142390) (lf 105565935550638) (lf 105565935550638)) (node (lf 13134604255219359170596) (lf 1130507970007253012) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3490125) (lf 7453223273088327909388) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286727) (lf 3490133) (lf 7453340366678639755276) (lf 286727)) (node (lf 11476967587) (lf 819740901202378780) (lf 11476967587) (lf 11476967587)) (node (lf 4362592289) (lf 864791190053584950) (lf 4362592289) (lf 4362592289)) (node (lf 61029942616135) (lf 972858891627593748) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 352267) (lf 963856091493089308) (lf 6272631657866327261206) (lf 352267)) (node (lf 97318121824421) (lf 7896026211044618059816) (lf 97318121824421) (lf 97318121824421)) (node (lf 50032947060803) (lf 1035951066443415610) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177933) (lf 1130525563401519142) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 1116991672695062580) (lf 7453232293481722200100) (lf 1812111379)) (node (lf 11879702699) (lf 9150395803058917769260) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1008922871475208276) (lf 14430134467) (lf 14430134467)) (node (lf 2007253) (lf 5682263782215928414216) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897477251082) (lf 15033524320) (lf 8781695121958818873412) (lf 85232590957989897477251082)) (node (lf 34638307581975) (lf 9150404814656219037748) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 16107044970) (lf 136904298930389) (lf 136904298930389)) (node (lf 3440925) (lf 8191147077034557440008) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3375461) (lf 6051225691885624573972) (lf 1597575)) (node (lf 99517413531813) (lf 112160655638556) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161584323) (lf 963870381855916086) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 1130525562327777302) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293082253) (lf 92368305340456) (lf 8560145016600784257046) (lf 95118293082253)) (node (lf 58827831877675) (lf 864783494545932328) (lf 58827831877675) (lf 58827831877675)) (node (lf 182524098199620) (lf 954868680830386240) (lf 182524098199620) (lf 182524098199620)) (node (lf 131957436235950) (lf 1130512369932877872) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117108525670547) (lf 1080963975456096310) (lf 8560145025396877279270) (lf 117108525670547)) (node (lf 62126769446929) (lf 94564711350316) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002017000365523092) (lf 14362034262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543863466164312) (lf 6051207670890045292552) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521223397517) (lf 15436177510) (lf 88521223397517) (lf 88521223397517)) (node (lf 450601) (lf 8265006135112823734324) (lf 450601) (lf 450601)) (node (lf 15101305037) (lf 675614719150833672) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 7969903241739952013320) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 7969741118750436147220) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 9150620974244193681436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 116561454579844) (lf 1035927976967716918) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454243941) (lf 1130531060154433562) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385055) (lf 11275427880) (lf 7453205266386399789082) (lf 385055)) (node (lf 26941055131661) (lf 92365688356904) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 12885721152) (lf 7449731147) (lf 7449731147)) (node (lf 16175177961) (lf 1130522266879852612) (lf 16175177961) (lf 16175177961))) (node (node (lf 100065692762246) (lf 1035933476740448320) (lf 8560172049193664806954) (lf 100065692762246)) (node (lf 132503030833297) (lf 918828889097732140) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415255) (lf 1080990361923141722) (lf 135804250415255) (lf 135804250415255)) (node (lf 137455329968348) (lf 7305631303900850290696) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 4228112411) (lf 756690506016423964) (lf 4228112411) (lf 4228112411)) (node (lf 34638576050203) (lf 963869282344288308) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034212558) (lf 1130534357481406472) (lf 15034212558) (lf 15034212558)) (node (lf 3178809) (lf 6493920523659648335884) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1237127) (lf 3187075) (lf 8191327227616722354196) (lf 1237127)) (node (lf 22542605918217) (lf 94569274638376) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047012421) (lf 1080969471201902650) (lf 7047012421) (lf 7047012421)) (node (lf 136905372803303) (lf 1130496975964553252) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 7453223284083444187168) (lf 2214731789)) (node (lf 792728653582860428) (lf 1116985074618548264) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16175079631) (lf 117661435084876) (lf 16175079631) (lf 16175079631)) (node (lf 2023669) (lf 1130534362850115672) (lf 2023669) (lf 2023669))) (node (node (lf 172041) (lf 1008923973604081750) (lf 7969876249829001691198) (lf 172041)) (node (lf 1482805) (lf 9150593961442522431532) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1080990361923141732) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 7305658325498614562824) (lf 3244301) (lf 3244301))) (node (node (lf 106113677893777) (lf 7084360458003596869660) (lf 106113677893777) (lf 106113677893777)) (node (lf 1564735) (lf 126455917625396) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 1130514566540247052) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342663) (lf 6051225687487578062860) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3490135) (lf 8191246158425383026700) (lf 286739)) (node (lf 15235113123) (lf 918820090991296540) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 9150449851752004452406) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365607) (lf 1130534358286712852) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1400971) (lf 1035913685262712860) (lf 7969741119849947774998) (lf 1400971)) (node (lf 128104984289447) (lf 9150404808059149271080) (lf 128104984289447) (lf 128104984289447)) (node (lf 99739700883462732043010058) (lf 136347495727162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 855777395541000234) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 100059450884103) (lf 7453277329477995986980) (lf 10403094675)) (node (lf 11745452199) (lf 7896026213243641315372) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486623812) (lf 116555346903124) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147479) (lf 6272559592575707807752) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403070090) (lf 131950455947364) (lf 8560262136579375169606) (lf 10403070090)) (node (lf 135801968320663) (lf 98962086772788) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354006221012) (lf 137998105485324) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211553) (lf 7969849198544423469064) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3506533) (lf 7453178241490100633620) (lf 1335443)) (node (lf 6641602578041397330052) (lf 8855392004271011168284) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15235342531) (lf 117659958689846) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 1130493676758532122) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552966797) (lf 92368037167144) (lf 8560172038198548529174) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 7822338313941447966760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906480331) (lf 8486466149786613104704) (lf 15906480331) (lf 15906480331)) (node (lf 131407076245678) (lf 1130525564072607792) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117110136348821) (lf 12214951990) (lf 7969903258232626429990) (lf 117110136348821)) (node (lf 91882494649641645491191824) (lf 1116987273641410604) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106488855) (lf 1117010363385938006) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521933528) (lf 7305586267904576503816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 121506840682637) (lf 1106026) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120705077) (lf 105565196386356) (lf 8120705077) (lf 8120705077)) (node (lf 14832738461) (lf 1130493675550572552) (lf 14832738461) (lf 14832738461)) (node (lf 3326251) (lf 8191327221019652587528) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3441009) (lf 8560054943508725055508) (lf 13221568645)) (node (lf 127005338443943) (lf 136349911810076) (lf 127005338443943) (lf 127005338443943)) (node (lf 6912925767) (lf 1116992771199942710) (lf 6912925767) (lf 6912925767)) (node (lf 7584161895) (lf 1130496975696117792) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187979) (lf 94561892663303) (lf 7453232287984164061210) (lf 1187979)) (node (lf 26941055082509) (lf 1008898682219397160) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 126456722931776) (lf 1695947) (lf 1695947)) (node (lf 1085498367919587504) (lf 1130514570432561222) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214780949) (lf 12886007872) (lf 7969903260431649685546) (lf 2214780949)) (node (lf 132504104607889) (lf 954857686116761644) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571270) (lf 136347495776346) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 8560009900915381501960) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 6641602571436743295004) (lf 6375858207) (lf 6375858207)) (node (lf 94905178124558541550600218) (lf 98963160776756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193520556818520) (lf 1130484879725854732) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522875) (lf 7453151215494289850380) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73733) (lf 3416479) (lf 6051225692985136201750) (lf 73733)) (node (lf 2751782921) (lf 7822230227550390878248) (lf 2751782921) (lf 2751782921)) (node (lf 7047012361) (lf 1117004865827602490) (lf 7047012361) (lf 7047012361)) (node (lf 136355549880550) (lf 1130512369127571492) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 3288604689) (lf 819754097288069172) (lf 7453277327278972731424) (lf 3288604689)) (node (lf 1062946280693858444) (lf 136350717116456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131956429406412) (lf 123158993305676) (lf 131956429406412) (lf 131956429406412)) (node (lf 2056439) (lf 1130534363923857512) (lf 2056439) (lf 2056439))) (node (node (lf 5972959241) (lf 14362402902) (lf 8191246185913173721150) (lf 5972959241)) (node (lf 3557072917) (lf 8855473077860397006892) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769429) (lf 136347495776356) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 8560036922513145774088) (lf 3244303) (lf 3244303))) (node (node (lf 105563922071696) (lf 810733700873879580) (lf 105563922071696) (lf 105563922071696)) (node (lf 11732417495893935505438) (lf 131953475846196) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 1130485979774369812) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 7305604284502109274124) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 8560262104693537964044) (lf 1106053)) (node (lf 55528357437477) (lf 85769020981276) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115624206496) (lf 8486421108292781178934) (lf 106115624206496) (lf 106115624206496)) (node (lf 108203214782563847118798918) (lf 1130494776001740822) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 24740957921293) (lf 1116978478555529244) (lf 7305676347593705472022) (lf 24740957921293)) (node (lf 128104447385737) (lf 92366090747944) (lf 128104447385737) (lf 128104447385737)) (node (lf 113813212455107) (lf 1117019159478976570) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076833871) (lf 1103492970789290026) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 945840594210685075) (lf 963870384875814966) (lf 8781415882289246978086) (lf 945840594210685075)) (node (lf 16040452263) (lf 819749697295401004) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486509076) (lf 1035944469642133588) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986667575) (lf 7305577260705321746440) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477275) (lf 1138788) (lf 33537319477275) (lf 33537319477275)) (node (lf 135252212498582) (lf 98963160514612) (lf 135252212498582) (lf 135252212498582)) (node (lf 52232909905947) (lf 138000118751274) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227941) (lf 7969876220142187741192) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3342697) (lf 7010483405318030360596) (lf 1089541)) (node (lf 810742502000967812) (lf 1035913683048022044) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5704884293) (lf 12214550582) (lf 5704884293) (lf 5704884293)) (node (lf 135805189808295) (lf 1130500273828397082) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980976582794) (lf 92368305684520) (lf 8191327228716233981974) (lf 7527046286980976582794)) (node (lf 783720904639398026) (lf 954855486690852904) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906480325) (lf 12885639232) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662138928) (lf 1130512370872401982) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954862087519248530) (lf 126453166161978) (lf 7305703380186586021930) (lf 954862087519248530)) (node (lf 106114751783081) (lf 864785692495446060) (lf 106114751783081) (lf 106114751783081)) (node (lf 103367511432038939215151174) (lf 126458199326806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007707) (lf 8559964864919107715080) (lf 1007707) (lf 1007707))) (node (node (lf 990879889489084556) (lf 16644104312) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 532521) (lf 112162266251316) (lf 532521) (lf 532521)) (node (lf 53332690034719) (lf 1130507969201946632) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211569) (lf 8781650052977196253192) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 7453340371076686266388) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 7527046293573482151976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023044291) (lf 136351656640566) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584161893) (lf 1130512368859136032) (lf 7584161893) (lf 7584161893))) (node (node (lf 1433739) (lf 94564040146951) (lf 7453277323980437848090) (lf 1433739)) (node (lf 97318390292645) (lf 92366091092008) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 9150666030031676768320) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 1130534361642156102) (lf 974931) (lf 974931))) (node (node (lf 2214780937) (lf 13691347020) (lf 7453367408067613327408) (lf 2214780937)) (node (lf 8855301943827497320592) (lf 963864885371519020) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798002144061472918) (lf 1117015860944076896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 7231862342004387381256) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 774704903854850076) (lf 2214830097) (lf 2214830097)) (node (lf 4094124077) (lf 9150593965840568942644) (lf 4094124077) (lf 4094124077)) (node (lf 193520556769312) (lf 720652914447876108) (lf 193520556769312) (lf 193520556769312)) (node (lf 3309887) (lf 8781316788803793485836) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79174032212100) (lf 3539325) (lf 6125039690877872898070) (lf 79174032212100)) (node (lf 26940786647049) (lf 810740298614734888) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047159817) (lf 1117009263874179130) (lf 7047159817) (lf 7047159817)) (node (lf 136355549880488) (lf 1130496976098770982) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1187981) (lf 954862086377865268) (lf 8781532972581023940640) (lf 1187981)) (node (lf 4228259887) (lf 7822230229749414133804) (lf 4228259887) (lf 4228259887)) (node (lf 131956429389968) (lf 1035940071595622476) (lf 131956429389968) (lf 131956429389968)) (node (lf 2056403) (lf 5903588682303826657288) (lf 2056403) (lf 2056403))) (node (node (lf 32437673631771) (lf 126453166162010) (lf 8560262132181328658494) (lf 32437673631771)) (node (lf 134152566636692) (lf 1116987273641803820) (lf 134152566636692) (lf 134152566636692)) (node (lf 8120901717) (lf 16643981412) (lf 8120901717) (lf 8120901717)) (node (lf 3227927) (lf 7305676339897124077576) (lf 3227927) (lf 3227927))) (node (node (lf 123158188531856) (lf 810733701947621404) (lf 123158188531856) (lf 123158188531856)) (node (lf 105565935550638) (lf 100061598400566) (lf 105565935550638) (lf 105565935550638)) (node (lf 55531981545509) (lf 1130494775867523092) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375437) (lf 6272613637970259607564) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 7969669061156398088212) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 864776897476165660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5033730115) (lf 954863183674900534) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643239) (lf 1130511268676403222) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 80999653353768227677749252) (lf 810740300963545128) (lf 7305766419586253045782) (lf 80999653353768227677749252)) (node (lf 1044928033423917192) (lf 864783493472190504) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112163810721930) (lf 16107044922) (lf 112163810721930) (lf 112163810721930)) (node (lf 13503516619794991923246) (lf 1130531061228175402) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5704491029) (lf 1035927979182309430) (lf 8560081975002093977638) (lf 5704491029)) (node (lf 62125695672361) (lf 918828887084318764) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307415701) (lf 131955623329876) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 8559955857719852957704) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477261) (lf 1080990363735162982) (lf 33537319477261) (lf 33537319477261)) (node (lf 450613) (lf 7527136372163099492404) (lf 450613) (lf 450613)) (node (lf 12765696389844703002650) (lf 1130480481410842632) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260711) (lf 7969885227341442498568) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 8191075026037589147668) (lf 4630585349)) (node (lf 56628540137507) (lf 123155772080156) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111747289283) (lf 100062672486454) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076843046387410583718) (lf 1103492969715548186) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385041) (lf 92368305733672) (lf 6051252716781923729434) (lf 385041)) (node (lf 95668988559498) (lf 8265105207707556298792) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854107422429315212) (lf 1035933474257403968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194349) (lf 1130531062570352702) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838725143) (lf 136348770959418) (lf 7453340383171314171946) (lf 5838725143)) (node (lf 97318390276241) (lf 864785693569187884) (lf 97318390276241) (lf 97318390276241)) (node (lf 122610110881991) (lf 15033172058) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056429) (lf 7969687068957837836296) (lf 2056429) (lf 2056429))) (node (node (lf 2214846487) (lf 6715371533333206204444) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399019) (lf 954862084163272756) (lf 34638710399019) (lf 34638710399019)) (node (lf 12913148743045081579550) (lf 1130514566271811592) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375413) (lf 5903624713299868942348) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3424633) (lf 8560181044298291658772) (lf 188423)) (node (lf 8486322024707295297670) (lf 774711501595705384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 1008911876090232890) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121098345) (lf 1130525562998865952) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695919) (lf 94567328940076) (lf 7453376403172240179226) (lf 1695919)) (node (lf 97318390243469) (lf 8855473075661373751336) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 954875278302806092) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 1130534361910591562) (lf 811091) (lf 811091))) (node (node (lf 5972877321) (lf 1117009264881107028) (lf 8191264192615101841456) (lf 5972877321)) (node (lf 3959857203) (lf 1080958476085837868) (lf 3959857203) (lf 3959857203)) (node (lf 5973401685) (lf 15033253984) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 6272640657369000624136) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 9150359765465805717532) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575901) (lf 1116991671688265780) (lf 4362575901) (lf 4362575901)) (node (lf 15101305049) (lf 1130496974353940492) (lf 15101305049) (lf 15101305049)) (node (lf 3211591) (lf 6493929530858903093260) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92368641532036) (lf 810733704162213916) (lf 7453205264187376533526) (lf 92368641532036)) (node (lf 3288670217) (lf 98967321215016) (lf 3288670217) (lf 3288670217)) (node (lf 1477237858288304136) (lf 126450683035706) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 58830516477995) (lf 1130512369261789222) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879587985) (lf 98965375451188) (lf 8191327234213792120864) (lf 11879587985)) (node (lf 7449468971) (lf 810742497637990444) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 8265105231896812109908) (lf 6107619411) (lf 6107619411)) (node (lf 958565) (lf 7453115184498247565320) (lf 958565) (lf 958565))) (node (node (lf 50031738740763) (lf 136348770959450) (lf 7969885260326791331908) (lf 50031738740763)) (node (lf 4228309031) (lf 7822239241346715402292) (lf 4228309031) (lf 4228309031)) (node (lf 991321) (lf 9150666050922397696102) (lf 991321) (lf 991321)) (node (lf 3244315) (lf 8781415865796572561416) (lf 3244315) (lf 3244315))) (node (node (lf 2886000675) (lf 7822239228152575868956) (lf 2886000675) (lf 2886000675)) (node (lf 12819284142) (lf 12214288438) (lf 12819284142) (lf 12819284142)) (node (lf 107598678058756990325784612) (lf 1130512368053829652) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375445) (lf 7453232280287582666764) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155659) (lf 3359063) (lf 7453367388276404027404) (lf 155659)) (node (lf 15235063971) (lf 9150404801462079504412) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 864791190724673590) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 1130522263658627092) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 614411) (lf 85771235835932) (lf 6493992586751244533782) (lf 614411)) (node (lf 92919941079177) (lf 819747497869492264) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979623499) (lf 1080987063388209210) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 1130531060959739942) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 1116991672963498036) (lf 8560036937906308562980) (lf 1812127763)) (node (lf 11879702695) (lf 98967589650476) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 1008922871877861460) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 5903624711100845686792) (lf 2007221) (lf 2007221))) (node (node (lf 85232590957989897410068490) (lf 126452897726564) (lf 8560199086184591867974) (lf 85232590957989897410068490)) (node (lf 65425170161703) (lf 100067638165556) (lf 65425170161703) (lf 65425170161703)) (node (lf 1117015867454570708) (lf 16643981418) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3490077) (lf 8560081958509419560968) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3391845) (lf 6125012668180596998164) (lf 1204363)) (node (lf 95119098552453) (lf 954848889621086236) (lf 95119098552453) (lf 95119098552453)) (node (lf 15235326147) (lf 963870382527004726) (lf 15235326147) (lf 15235326147)) (node (lf 128108608413863) (lf 1130531059885998102) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479126669) (lf 864783496492089384) (lf 8781505945485701529622) (lf 112710479126669)) (node (lf 32438747488291) (lf 8855301938875533361192) (lf 32438747488291) (lf 32438747488291)) (node (lf 182524098199564) (lf 954868681233039424) (lf 182524098199564) (lf 182524098199564)) (node (lf 1080995317645164718) (lf 1103492971191943216) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117110136283283) (lf 1116992772206690358) (lf 7453367402570055188518) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 1035922479140782124) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834291348) (lf 1008923971389489238) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775456473) (lf 6124994647185017716744) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86322065875085) (lf 131948912394247) (lf 86322065875085) (lf 86322065875085)) (node (lf 991287) (lf 864790091213045812) (lf 991287) (lf 991287)) (node (lf 15101304989) (lf 1130485978969063432) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 8191264170624869285896) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 8560036929110215540756) (lf 9463472261)) (node (lf 100616656707747) (lf 126454307012636) (lf 100616656707747) (lf 100616656707747)) (node (lf 116561924366468) (lf 8855473083357955145782) (lf 116561924366468) (lf 116561924366468)) (node (lf 66527500755045) (lf 1130534358689366042) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647199) (lf 810742499986800684) (lf 7453223280784909303834) (lf 647199)) (node (lf 33538124898341) (lf 1035920280117788712) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 1035933474525855808) (lf 6375989319) (lf 6375989319)) (node (lf 132507057856689) (lf 1130525565414785092) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117657878806662) (lf 105560230330375) (lf 7453376411968333201450) (lf 117657878806662)) (node (lf 106114751733905) (lf 9150503889449974857772) (lf 106114751733905) (lf 106114751733905)) (node (lf 122609976631495) (lf 1117019159478976602) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 7453205256490795139080) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 756690506419077148) (lf 6375596059) (lf 6375596059)) (node (lf 32439015923739) (lf 8265105214304626065460) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269340878) (lf 666609718516678668) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211577) (lf 7010429357724455305228) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1368199) (lf 3219847) (lf 8560262109091584475156) (lf 1368199)) (node (lf 3288670247) (lf 6715425583125804515368) (lf 3288670247) (lf 3288670247)) (node (lf 4765294601) (lf 12885426234) (lf 4765294601) (lf 4765294601)) (node (lf 132506789404841) (lf 1130500274499485732) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473613) (lf 11543085063) (lf 7231871362397781671968) (lf 3288473613)) (node (lf 1062946280693907620) (lf 11275157544) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079629) (lf 1117004865827717196) (lf 16175079629) (lf 16175079629)) (node (lf 2056437) (lf 1130531064717836382) (lf 2056437) (lf 2056437))) (node (node (lf 5972860937) (lf 1035945568885194763) (lf 8560172060188781084734) (lf 5972860937)) (node (lf 3557187621) (lf 123156845821996) (lf 3557187621) (lf 3557187621)) (node (lf 729175) (lf 1117019159478976612) (lf 729175) (lf 729175)) (node (lf 3293453) (lf 7453232278088559411208) (lf 3293453) (lf 3293453))) (node (node (lf 123705863938193) (lf 7527082315773431414812) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356244535) (lf 1116991671688314932) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 1130525561656688652) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 6125012663782550487052) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548883) (lf 3359067) (lf 8781541968785162420236) (lf 548883)) (node (lf 1017906985415508131) (lf 954848888547131420) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 106115624206496) (lf 105565330604086) (lf 106115624206496) (lf 106115624206496)) (node (lf 65428391780423) (lf 1130488178931875862) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1663115) (lf 1035913685531148316) (lf 8191102048734865047574) (lf 1663115)) (node (lf 128104447402121) (lf 100066832859176) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291179273090748661770) (lf 819258) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 1130507971483648042) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 100064886734902) (lf 7453340379872779288612) (lf 14161191059)) (node (lf 12819226795) (lf 819749696221659180) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623764) (lf 1080980466318475348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147447) (lf 6493920521460625080328) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 136348502524004) (lf 8781695123058330501190) (lf 1286173)) (node (lf 104465886920854) (lf 1008905279020417076) (lf 104465886920854) (lf 104465886920854)) (node (lf 136354476007638) (lf 137998776573974) (lf 136354476007638) (lf 136354476007638)) (node (lf 3277089) (lf 8781505937789120135176) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3539301) (lf 6051252713483388846100) (lf 1597587)) (node (lf 810742502202319010) (lf 9150539909450900865052) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15235375299) (lf 100062269751350) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 1130494776270176282) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 6346382602072256233604) (lf 92368305602600) (lf 7969885235038023893014) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 918826689671823400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980237) (lf 963875880487796800) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 1130531061630828592) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 105557411708935) (lf 8560199068592405823526) (lf 117110136283269)) (node (lf 91882494649641645491159056) (lf 11543199788) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641470535) (lf 14362116182) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905574121688) (lf 7453160220494521352200) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 121506572181645) (lf 1138794) (lf 121506572181645) (lf 121506572181645)) (node (lf 434217) (lf 7822338320538517733428) (lf 434217) (lf 434217)) (node (lf 1826911) (lf 1130494775062216712) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 8560262102494514708488) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 7453277320681902964756) (lf 10000375941)) (node (lf 127005875314855) (lf 6641602578033813061672) (lf 127005875314855) (lf 127005875314855)) (node (lf 47834057990211) (lf 12214681654) (lf 47834057990211) (lf 47834057990211)) (node (lf 8121032807) (lf 1130500274231050272) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187975) (lf 94567328596012) (lf 8191102050933888303130) (lf 1187975)) (node (lf 11068316686594672508964) (lf 8486511172588747358248) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1695943) (lf 1080969471202246720) (lf 1695943) (lf 1695943)) (node (lf 974965) (lf 1130522267014070342) (lf 974965) (lf 974965))) (node (node (lf 1543675913) (lf 12886040640) (lf 8191264189316566958122) (lf 1543675913)) (node (lf 7084346957107568115856) (lf 9150539918246993887276) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8191327264458147414166) (lf 868442) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 6125057697579801018376) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 774704901707366428) (lf 1318945) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 1116991671688183860) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401457315872) (lf 1130485979237498892) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211583) (lf 7969660049559096819724) (lf 3211583) (lf 3211583)))) (node (node (node (lf 139273) (lf 3441021) (lf 6272586621870053474326) (lf 139273)) (node (lf 7046766631) (lf 7896017203845363302440) (lf 7046766631) (lf 7046766631)) (node (lf 7047159877) (lf 13690830906) (lf 7047159877) (lf 7047159877)) (node (lf 131957033582760) (lf 1130514568150859812) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9731940489) (lf 819754097556504628) (lf 7453340377673756033056) (lf 9731940489)) (node (lf 1433647) (lf 810742494819418156) (lf 1433647) (lf 1433647)) (node (lf 123159128408208) (lf 1035940071327170636) (lf 123159128408208) (lf 123159128408208)) (node (lf 2023651) (lf 5460866824533992112136) (lf 2023651) (lf 2023651))) (node (node (lf 729121) (lf 14362435670) (lf 7969903271426765963326) (lf 729121)) (node (lf 93091568025196665124454420) (lf 9150620983040286703660) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288981) (lf 868452) (lf 6510288981) (lf 6510288981)) (node (lf 3260687) (lf 8781397851398063046664) (lf 3260687) (lf 3260687))) (node (node (lf 123156108116112) (lf 8264952078723155656732) (lf 123156108116112) (lf 123156108116112)) (node (lf 11732417495893667069982) (lf 136351522422836) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007363) (lf 1130488178797658132) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 7453178237092054122508) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 5682272796012252938260) (lf 1138821)) (node (lf 55528894308389) (lf 1116978477548388380) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953452704) (lf 9150503894947532996662) (lf 12953452704) (lf 12953452704)) (node (lf 108203214755541699262988326) (lf 1130496975025029142) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 42333143965709) (lf 1116978478823964700) (lf 7453250300183650320406) (lf 42333143965709)) (node (lf 128104984289417) (lf 11274764328) (lf 128104984289417) (lf 128104984289417)) (node (lf 927853687049044106) (lf 15435874362) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110620845065368920025317422) (lf 1130514568553513002) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 100064886997046) (lf 7453277330577507614758) (lf 1220629)) (node (lf 16040583343) (lf 9150404810258172526636) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 126458065109076) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 7453151213295266594824) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 126450951569415) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974220062870) (lf 1080962874132086836) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909840411) (lf 138001997799494) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 8560172030501967134728) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3359083) (lf 7231844334202947633172) (lf 872488965)) (node (lf 810742502202318980) (lf 85769021243420) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6778626117) (lf 1008906378800791606) (lf 6778626117) (lf 6778626117)) (node (lf 9076870068535266394310) (lf 1130507970409906202) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046286980775231620) (lf 1035920282332479528) (lf 8560262110191096102934) (lf 7527046286980775231620)) (node (lf 783720904639398026) (lf 8855392010868080934952) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758931085) (lf 1008911876761583680) (lf 13758931085) (lf 13758931085)) (node (lf 202317723713584) (lf 1130514569895690302) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 954862087049461892) (lf 9060565050) (lf 7453277332776530870314) (lf 954862087049461892)) (node (lf 132503030849705) (lf 8265006130714777223212) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511405016791359471638) (lf 14362165334) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007675) (lf 5903651732698609958920) (lf 1007675) (lf 1007675))) (node (node (lf 990878240020267148) (lf 16644137080) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 991297) (lf 954862083089530932) (lf 991297) (lf 991297)) (node (lf 105784551419033653416149022) (lf 1130511267736879112) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 8781695088973470040072) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3506547) (lf 7305793440084505690132) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 7822194198753371848744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 918839882200645690) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 909815093511405600) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1695883) (lf 94567060422700) (lf 7305766421785276301338) (lf 1695883)) (node (lf 97318390292621) (lf 1080956277062664232) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 131954281152576) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 1130522267282505802) (lf 974899) (lf 974899))) (node (node (lf 270359) (lf 963886877818667092) (lf 7453376415266868084784) (lf 270359)) (node (lf 8855301943827497287824) (lf 117659287601196) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9076798001593970114710) (lf 15033204832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 7453223270889304653832) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 774704904525938716) (lf 4362346525) (lf 4362346525)) (node (lf 4094124061) (lf 123157382692916) (lf 4094124061) (lf 4094124061)) (node (lf 15101321433) (lf 1130491476795719692) (lf 15101321433) (lf 15101321433)) (node (lf 3350935) (lf 5682272791614206427148) (lf 3350935) (lf 3350935)))) (node (node (node (lf 756683911430455428) (lf 3383707) (lf 7010483406417541988374) (lf 756683911430455428)) (node (lf 57727649128485) (lf 8486313014205142695976) (lf 57727649128485) (lf 57727649128485)) (node (lf 1477237858288320580) (lf 14227767354) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 61030076801099) (lf 1130500274633703462) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10805715081) (lf 963869285364187188) (lf 7453376406470775062560) (lf 10805715081)) (node (lf 7449485359) (lf 7896017206044386557996) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 9150621000632472748108) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 6051162634893771505672) (lf 1859795) (lf 1859795))) (node (node (lf 50029859676187) (lf 7114276871) (lf 8781623061066245931070) (lf 50029859676187)) (node (lf 134152566636692) (lf 11543593004) (lf 134152566636692) (lf 134152566636692)) (node (lf 8120967257) (lf 1080990361923174502) (lf 8120967257) (lf 8120967257)) (node (lf 3277079) (lf 7453250292487068925960) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 8855247889082935050268) (lf 1335331) (lf 1335331)) (node (lf 12886466742) (lf 100062269489206) (lf 12886466742) (lf 12886466742)) (node (lf 57731139018789) (lf 1130496974890811412) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440973) (lf 7010483400919983849484) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 8191029990041315360788) (lf 1138823)) (node (lf 95119098552483) (lf 9150449837458353291292) (lf 95119098552483) (lf 95119098552483)) (node (lf 5033746499) (lf 8855392018564662329398) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 1130512368188047382) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000833945388945089052676) (lf 810740301231980584) (lf 7453340372176197894166) (lf 81000833945388945089052676)) (node (lf 1044931881915957384) (lf 8265006128515753967656) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 113263322349706) (lf 16643981370) (lf 113263322349706) (lf 113263322349706)) (node (lf 132507192058063) (lf 1130534359763107882) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5704687637) (lf 100064618692662) (lf 7305766428382346068006) (lf 5704687637)) (node (lf 62126769446957) (lf 954857684640153644) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406084) (lf 136353669906516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 8781316786604770230280) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478020867438799962132) (lf 1117019160754192486) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8120623157) (lf 7822284277342989189172) (lf 8120623157) (lf 8120623157)) (node (lf 12765696389844702937114) (lf 666607519493423112) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3309863) (lf 8191246156226359771144) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3211631) (lf 6493992585651732906004) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 10469802012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 1080963973644058678) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 1130514567479771162) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647185) (lf 1116985075625295912) (lf 6125039693076896153626) (lf 647185)) (node (lf 1417261) (lf 963862685945610280) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 105560230625344) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 1130534361105285182) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838921751) (lf 1105978) (lf 7969849217236121141290) (lf 5838921751)) (node (lf 132503030833321) (lf 8855301941074556616748) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881943) (lf 131948912345178) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056413) (lf 8191047997842755108872) (lf 2056413) (lf 2056413))) (node (node (lf 4228128799) (lf 7084306414808068325404) (lf 4228128799) (lf 4228128799)) (node (lf 34638710399003) (lf 8855392017465150701620) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025162959) (lf 1130522262853320712) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424565) (lf 6051198665889813790732) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3449251) (lf 7969903248337021779988) (lf 319495)) (node (lf 1384489) (lf 8486276985408123666472) (lf 1384489) (lf 1384489)) (node (lf 1035945575865442438) (lf 105559827677242) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7584161833) (lf 1130531060557086752) (lf 7584161833) (lf 7584161833))) (node (node (lf 927837190414745734) (lf 1035922481624170540) (lf 8191246166121964421146) (lf 927837190414745734)) (node (lf 130304007577765) (lf 9150620980841263448104) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 8855392030659290234956) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 1130525566756962392) (lf 811059) (lf 811059))) (node (node (lf 729111) (lf 1117009265149542484) (lf 8560199074089963962416) (lf 729111)) (node (lf 3959873587) (lf 1116987273641672748) (lf 3959873587) (lf 3959873587)) (node (lf 5973401685) (lf 131956428636256) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 6494001586253917896712) (lf 3383707) (lf 3383707))) (node (node (lf 6509830161) (lf 94568469331996) (lf 6509830161) (lf 6509830161)) (node (lf 4094074925) (lf 12080414772) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961569) (lf 1130500272888872972) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227975) (lf 7453160222693544607756) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 819740903416971292) (lf 7969714098252183502870) (lf 1138699)) (node (lf 7046832169) (lf 819747495050919976) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 7114276922) (lf 1663051) (lf 1663051)) (node (lf 13355992209000575549514) (lf 1103492970520854566) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1319057) (lf 1035926879670681652) (lf 8560262115688654241824) (lf 1319057)) (node (lf 4228243495) (lf 8486313016404165951532) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 963886875604074580) (lf 14430150867) (lf 14430150867)) (node (lf 958549) (lf 7969624018563054534664) (lf 958549) (lf 958549))) (node (node (lf 50031738707987) (lf 1106010) (lf 8560181070686570725444) (lf 50031738707987)) (node (lf 4228309015) (lf 7896026217641687826484) (lf 4228309015) (lf 4228309015)) (node (lf 123709622509781) (lf 131956831289446) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277083) (lf 7231916385199915925512) (lf 3277083) (lf 3277083))) (node (node (lf 3422871587) (lf 7896026204447548293148) (lf 3422871587) (lf 3422871587)) (node (lf 1581121) (lf 7527136373262611120182) (lf 1581121) (lf 1581121)) (node (lf 13134604253569890156580) (lf 1103492969312894996) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391829) (lf 7231889365801174908940) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p39992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49fc1bc83891dd23a2492d823f0f321e6c3a5874f0ef61fb43b680cb01c249ec06f840d1cc20394074925f1bd637140c18047099a003c0598edd161f128424648e991ce29945b586ed1c5223a41fe8395049e2d64587841706920a345ae86451dd92c3e71488e911ce235c46c86f50dda46e407f8ee901be133c76a85570a662d4a474c8e706260fcc7448381161d239e06080c31d3e021447388eb165e2ddc15488e907fe474406880dd06260c241f98e891d622c643a98e6123723ba493783811c5123a637686e707f22d0c06880dd06123ac4941840b1cc223a45ab81f5076e48d45bd48e991d649a472388e90a52172477485971dba127c0178146a5070fe4189923707ed49f643b8854a3a3030c74f88eb11d229945b586ed25060d1c1fe80df23a20e549348e4724fe133493e8ee8a3a31b9c127828d16e23bb432391d0a50b03b4933528387fe030c74f8b2f16ee0aa4473808501823ac447588e90dea1bb420b91b901fe3ba406f925b099e499c76a927b1c52155c2998b5681870234061527f87fe019453283fd06f20e24744805f03fa0be411f87970e8e1ecc93f8eb124f60c9a93fc347081a49fc940c4d101bd49fe730873f0112022c6f581b51c8e064c43d527d8b2e3b7293dc0e100ca3ac493cc0e701d649de6f58dc524eb011c03a526fa4b6035406e82ef06260c249348e891d62391c02f92670b2e039c9378edca4e712bc24d526f893612bc6f54aef847e20e63ab879e8e570c4c1ca423790da20e20a9c79f01961d5c3b840c3861e0ae2060c0c3018a49c473080c11c8e070c714823702a649cc1fe83f90f660de41c4840d0e8e3a247588797047e49bc39581f71d3e226c27a4237a4e239840608e47038638a40328b6b04be49d411b814507123a24131826d1ce6371402a923c846f097c3738aef06e608be117801b046d2bbe3738aeea4eb097c0e18e290dce0064016810b04622bbe7398375042e2be40be8aee818349c473080c10176022c0c4818d0346063c0d28019022238346f58e29007e02743b1874b0f6a49cc12f814f23763712939d2711cc2031405d815307f20ffc20683271d6149c60dd81bd1c8e38a4935c08b24d11cae12f815307f20c6c20b872b01ae49ac2688ee8a4df0314061926d83fa08fa395c72b1c8e071c8dc8ee88e57022c936926b0b8a3ba20a9c0c50186030405d80d501ba0c4c184830f24d63a247588e9f1dd207f42e485c524de0fdc1bc823f0f2e1e643a3874b0f661e9419382ad0e56391c0c68111021a38a470681bd1cc2054c2ec8ee48e571bb437381c302fa38a429f872b076e2d7a937c0c5018202ec1ff926d064e391c3d981bb0e8e39843d181e9055a05f40ba89d4a4db06240c681e9022239840de8e28a4d7072c0e38e291c8e49a6088818ca4cf0c9c932c0cb24c71ecc43287688ea703b419387b30f721d1c3a987690f1e032c92d8ee90b8a172c0f1818f24be062472352618526105a92fc18f0322064c7068deb24bb013c057525b898e130c92cced524063b7292bc0d907f9495606883fca4a7019c928c313249f080c12a524d8dda1b9c394524b8a3a04da924c0670626080c12b484f8d6a1d6e3ad884ea48f034407c9245882e0fe2921c6f30dda093c31c5241809a46ea91fc0ef00ed48f607b8072a477022c0c652398dea1bb422d845d09b6154291bc6ed072948d62c1872aa4670c5c1fc52318e7a0fcc1a486cd245f134c356522d8e0a1604395420b84161be2053c5ad014d1d763ae8862a4571c143a252298e16193c392522782f6067a912c7250df61d6442d52238e0e0dca3afc75f242f21a439d486ba43a173229ac711089a14d22e8c73b0ba2485c43552218e36485290fc5cf243b206c3acc75910d61cea90dd1eb006548660288230a42f21b440d52158e061caa3c2c7851003217c40052138e06199438b8728901f21dc407521181fa0d3a907c7fd100f21dc40347bf90be1efa906c41524170d3419c80dea41300b401785f2814f079405381b489eb0c3c15a42b7861a0ada276c4ed01a613d2903c6ff0aba13e428645478a96151c08a407980c60a5403c52058b4a07ba901c08f09aa10a424f52018e0e0dc28ffc10b026147f6098802d046547ee19591f98f2e47de43287b2a3eb034c0f751f388b6189630d86250df147c606b80db006547be37e860123db1cec414885f10dd47ae10386f8a3d301a426a8458a3cf03fc03a51e581ee07b28f1c4df01bd478637786f70aa1477e38b872ca3bb03dc0f751db81ee47660318074a3af46e48e151d5821604ca8e9c6890e891cbe381872ea3a31bb43948b7aa39f176c8e6c4d109e5472e33a866f0e2e1caa8e4c06301f20a4403b51c780c60a5403b455586161aaa2a7c5550de2153a8e2c5e10e89470e6de85971b8147062a8854f0e3a46fa24bc08f0846125a8dfc4cf00d2108422d51bd899e13ca8ddc06301f601da8dcc5db236f13442e251b580c6133c22d51b380c646c607d8074892f12ac2668496a35f133c22c51ad8b5a1d128d5c87710d146a618882b8a34f216c413c86d104d469634491a38b4a1d128d0c735090e16828cfc5010a0600ca8cec31f0d7145e639b835f07ce0f441e4516da2f245b43099122a3370824186825ca3331cd42d884fd0b35465e2b09192a32b0c7c16747258df61c928c9c44d08ed) (ReplayFast.packedGroup 6 0x3dc03e52cf811e4b3626680dea54b105c72783f707124a92965c8590ee94b26076840b24cd4b160338076a56f1dd4954c8590ed91d4e13e827f1b8504561899283022a080c028808924e2019c06083f907fa037c1ff8417071206943a982bf2552097c12b92c3258a4adc70c52c58de61bb496292c7899e18da962c25f00ce189c03b92bf04fa348637a86ed1b7236c426684d123ae36f42ab8dc10cf614cc690432d8ee20cb43abc7570f754b0e12f8e3504fa01dc6d452c184fa36a295fc27d1b4d4aa695492bda3724aee95c8e430396383a95cc1c3038e3892954d2a91c324ae414392b4a573019c95bc077256b056c6d952a9a53612fc10180670de61bb494f80eb255236c414391c7099e18dc12b52a9899e03ac39e92a9050e0a241278da91b721b346e184cd23ae1ac43028d44a55303ac03380771b5213348eb8dbd0cf62b2294fc2f7064e499c3d9800500ba01843a38e171c3e1e8c90182af0cf6388294dc083010a38ca3a9c20300a21b9c92e837304690456189808924e2019c060873d0dce0b9c3a983f907fa0ffc1c483712506105c06f81a5253e497494d92a9160e0db437a81151bf237b46f782f70386020c25f805d24ce03ac0a880890dea1bcc6d08047099a133c05991f1096e10c2959ce3503863862958ce330386385a94dc73d05ce105c92e92af25364aa2957ce19255b05446fc525d811206a492e529b81120b0470b929b015e013c94b52a98e7a0b9c0448e13255202bc0d492a0a5571fb424752a9809e4a860a88df2a53f4a84023929ea54f09cc71a52a582ae38623a9c01b25421d4a951c8430efd4a8612f831300ce4a0c039929fa53a399c13e8daca53b09cc13c8db28ea70c4c3a9824707f91d4e00d873d0626022493882e70ea60e245328ae711ae385c94180af07f2105c94dc1a9252f05446fb528381e2491246bc2a5152d1d4e18983fc81831cf4060928301121d4c46a831311ae0b9c938c2090579235e46a831307fa23548e888d691ab1d4c7398e8904c61d4c7398e8903f2017c06082bf0e7a235405d80c524e239848e88eb105ce0c3c1fe83f925230de41ff928e91ab1d4c7398e8903f2017c941808911aa03049488eb106120b5c74f808505f24a5c1fe8379047e1e6c42c88e70eda037c25f80caa52f030494192911d62474473080e91b8a011c94b5299867601da94bc30907f20cec8dd52918ea639cc74481f92506022406082bf0e7a0c6c173830f057a006c016923b1c8e020c948928b01da03ac73091db1b894a4e2a68146a5230c3c9418089057a008c46a84bf01bd4a2e179805f0196499c3b683ff0e9e0fdc3cd8379047d1d4e94983792506030416e8eb12516371402d87531cc20b6c74f82f111aa0afc94b83f906263a24134926d0f2e1d1c9485297a5061d4c73081a51c8e4a4c1bc80c105ba3ac49458dc501d6016c16d8e9f05e2021404488d5057e0ffc1f988e704fa4a4406f8747097e1e5c933926d03863a241c48e28834b06945a9529184fa03ac3d9832707fe07b40d49290a5274a0c06082dd1d624a2c6e280eb00b60b6c74f82f1057e0fdc92b83fd07fe0c4c744827d03fa0c9c3d987470f2e08fc1c08e29028a042c948c1651c194a2e941805100c6235403a4753a51603641898e890ea64a4c6e24753a5160c4c74480d90ea64a0c06082dd1d6209a416d8e9f03fa017c07682f1057e4a4294ac40b064d4a4e94180c105b63a7c0fe805f05ba3ac407681cf05e2014446a82bf00e6097c474929188160de4947c32723f208fa946c8650f2d4a2e0e7928301820b74922528980c601ca941c0c10e7a4a0c0469288a507030439e928325130bac060927f23a239840b1816b1c1a371402a91c8a50f219c3bd5283818249fc18482d5057a006c01682091d120fe491d8e73018249fc8e886e706760dc41318deb1cc21cfc72381b5032626ec1b681311c1949fe39e927b85d20bb4046830f24ed2356060873d019a03441fc834111aa0ba493cc2ed24ef081415e48d5818203441fc834101e2105a060c0c31d3e030446a91d11d620b146f580f101863a7c46a91d11d6203041628deb01120b04739805111ce02bc0d48e0d00a2059403a8dc4a4df21943ed525f81961dec91ac8670ed54746184840d07f123560618e9f11d223541c48e8905f207f402f83791cc249c4473808502c605bc0b58e0d1dca3714024810b028e14fc774925b248e474403980cb04be2bbe5778770a3a3398447380e501d249da46ac8d51cc12d76023807696a7022c0c448e987ee0ff4184841691cf1bb40328067072a495a3a9c16102aa383471482ab82160512154c77710861e72060c2ab0182097c3a9822f1ce6098c1398e891d620aa420683fd11af39841c488d582ae38a23a9c0c104be1b9c1b8837300aa08c41018e8904ce09b46e291c91d610aae1fc82a981820c4c1848e8904ce3ac2060c0c101863a7c04286ed0dce239c46a8b5b16420aac154875307ee0fe459a837901a2037418983091d123ac411f879b0e9e1db42058e6111ae2d4c0fa83b7246a2d7a46bc8d711aa14a42e48ee924b649e4065475387fe030c74f88e716422d6c15488d711b22354060808511d2034406e83091d621d4c73091b91dd2496c93c926691d3239c46c88e924d2391c0618e9f16422d6c15482ab11ae2354060808507fa)) (q (ReplayFast.packedGroup 6 0x7bc1f982ab036d4c0e0dd81930196027c980c76910ca1d82977d2ef02ea04546a28db11d2602242338e9101ea12dc02980b2a5df02e40ba81151a8a36c407580c11d26132473a8b5524d60bdc12f873f0e7a49fc173808900a211ac2338e991d2203d425b92f7088e02c406e851d09de178c0d94d45811a0c3c15c92ef24fd05d60328175011a0c3c15c82bd24fe006c649c0ef00e905d608a8b550dda1bcc320926b018202e417b825f0e7a4a6c73a8e331d26132407d92ff02ea290c366829505ce39940fc82410f2e1d1c3d98a471bba039c166832a948f022402380ae82eb0bdc12f873d0d623a7414a82e71cca07e4120879b0e9e1db464b8a4702ea05ec065832116b1290e6a28c9302f6290a97fc06525fb01d497dc73f008e01240db5273899a49ca97cc4c509923b3297bd26b1c664a6c03283fd01be0de426882431d364bd63cd81c725e71d3c978c76d01954bbe044830f05720b6c14c52ed90b21f7a95ac79f102e1f8a5aac05f00c239f25a2c1fd048102e608a80c1168a2d5407092b500ca49d405c5245808e4912975cea525cb184c20f8450a48b019403a40b99cee4bb474581fd24d638d403280e101720224180805f04be36cc0748e4f23720a647568051248a1d2c3cc92e504820de4301861307fa3a9406e91bf08be3a8c2a184711d55491604492d70f4a1fb492292731d5219ec2cb82af09220afc25080b2a4e7022493952b59c324ad45a28b5501c24ba60319274a5c70a9464952698dda0e5420b83f6a4af107c299845096ab2d1404481151cee030497592ed1d164bbc06c80dd16aa495c9744b5583fa4b5c180805f04be49ac71a8b550482180c3098ea524064b8c75480cb0cf61dac3a587ed254a3ab42cb84930832116a5aad26b1c6a4b5c180805f0f361d3c3b680cb24d2071c5aa52ef822a39dc0608b4525da3a2c0fe808925d64b5c180805f04be1bcc37683fd06f2239c9418395047e037c935879b1c6a1d3c3b680cb038e3ab426d84d70c823a9475486130cf632440be8d42a5db022418782b905b60af400d8023250601d414c52eb8106021471a8e8b24760c3c01682bca5d3386496b830100be097c065876d0e9e1e6c1c092e580be08fc93681f71d164ace18782bca4af022493492b3246f06947274b4581824b5c08a8e770602017c93f8ddf01860204745923707ee2d1492b80cb07fa035406e92691c9e4b9470c92b303962d4c75692e783d21712972d26b1c6a071c8dc8eaca4d306ec0de8e3524d23862971d26b1c6a071c75692a58a96172292bd25703fa0204180805f04be1dac3b6874b0e9e1e943cd926d0482181c3098eaf1d4a480c754867b055e0b2473382951b660e0470c81710296150c7554b45a46e495c92a927f01863a2c6ef81151cee030407280e31c9e36cc1fe80dd254a2d1496fc04b23b52d166ef86e706e2399c1648b451d4a184c589839d15fd2d166ef873f0e7a480c8df8ea91d4612f433d84a316894a9639f873d0de61bb431c86410cce480c27884bd009a01d291bc115018239dc93f80c31d1607f4180825f00be0de411f879b0e9e1db43cc874b0fda377c04092d70dda48dc06580e51c9e4a941ca52d7898a1324953cea924063a92952d26b1c6a019493f80c31d16377c04091b901fe3ab426580cb01c636cc92292a507e6037c00b91daa54b49ac39f91e5258606da922c4cb099a133c7548ea50cf6107c2cb8492a46f48dc9358e35038e06ec5aacead113746e4727411581820c4c08a927f11364a945aa83f907fa0e2420b92451c324b5c9595245882e0ffc05d82fd010a097c0339245058a23ac19387b30f6a1d1c3a587a30ec646e407f92bb01be2d4c0d184cd031e0274001803f055e19ec7005245882e4a9c6e74b5581824a9444d825f022a49fc061831300ce49141fc83fd07124b7c9718dcf16aa0b046ec828702b636725aacdcf0dea1bb447591b901fe379c06f84cd099e37946f185570cf614cc5aa52e387fe0b1494f84bf11d64b8607f80dea5bf38640ad8db3255e4b0e02491daa48b0c4c922529f810a0b14073929ea563480c76852a59136045493f80c301823a2c6ee92b1254a039c040825f06264b7c1fc83fd07fe0e2470b929f02b60b346d882871cc94ac608a927f01860c4c1fe8389254a385c9588b5303464a5a44dc11524fe030c189806711364a941fe83891c2e056c6d880f725854b7e26591b91d354b0e0a88073009237da952c4171c9a0fdc1c481571c2d226e189889b2489348671d92031c7d226e95280c1022a49fc061831300ce0fe41fe83891a42373c44d82c12586376296ec0f725394b0e0ad8d9d257f012c8dd489b81fe226c13e92bf1b39226e44d8a6101be19ec2668de4a57f09fc1398de91bb2471e02591c6865b0cb406552a7838637445a981a302a23732690c2c51a422994950c067257e09cc07b8e13253b012c03b4d21858a0bf40428067253a299413e827301fe0b1469080df002e023c470867b00e636f2690c1512542133c69052a180e601240258df2a53b019c94e8a6504fa4a9c6d48e2d01ee012c961529d87fe1b9c91d8b5303460064016818f03ca0dcc039822d2542039c020929d25b7027419392d98ec64b4e43387b4a54b0c4c95283fd07124b4c70c52d796a6068c95652d5809201ca969c15102b637e46d992d18092) (q (ReplayFast.packedGroup 6 0x19ec1ca899702b636bc14a86cd0c723a1c39486b11aee360c3238d6a9a8b070c0e58e2f1d0a4b9c5a949979cea1cf437382e71cc60dc41608b01073a2c52307c30f07831bb41ca83fc82eb04546a2817486433a043098ecc82eb05d493580c101720bdc12f811525360c841e0860f1d02023c97b89970d1e49cc26684971bb6126c73d82c50086128419592d9a5b20282982c8670ec54996932832a932f04544cb80b8a5ef039c6494d93a4e649fa649d2731bb5265e939927f1bb61d3e1628b768c1f030408a926b02ea0f041e38321253602e417b825f00be181c30792031ac6265c76d8ed9057e0b0416284cb038e39bc6f282951b7a03ac065876d0e9e1e6c936837924aa23a492e81651c01183e060861303fa017c05c82f704be3b346498d93055e1e8c3d287470e961ecc3cc926d06f20fdc1ff832701ce183a6c9c0c10c2602e412f869524e649fc6f18b61165e039c0be928a9927030430980b9058a183e9398de28c170de493643c79c5e38fc30992031c750f06190926b253605d430180b9022a030433d83c11c5e181c3098e451c760f1c1608e2d052a36a403284cf237e117c71c854308e239021e3d26b03fa017c17b825f055e1e8c3d287470e961ecc3cc926d06f20fdc1ff832701d62ddc6498da8878303041908175022a4c1433d92f71d0a358c73e860f0c16364c33d8d4f0b320f1c1e08c98a60b0304190867b02ea02e4308860d0c264c1493e82c31a9e166498483c78e6246ac1e38c98a613365c6b18d9aa3571b8c39d91ab10a94c1e6f18d631bcd475e8eb8daaa4fb181c30686110cf61cf43988b771a9e326417382250b320f1c1088be91ade1c042fd86e324fa2092982c0c1064219ec97bc5971a9d4aa68f685fa90df21bc39d4321a4d64a6c0ba80c101720bdc12f81151cea38cc02f86131d26480c6b192a91d2e3a6c26281c70b2e032c3b4876b0eda1d1c3a5874f0f661dec3f6879b06424bdc11f837907ee0ffc197868f1a9d4bde15f86131d26480c74b84c5001a00440fc8183091a39940c7809b13023774977c0f525570144057432180be131417b80cb0ed61d2c3f687690e8e1ecc945832b00221a3c2494175a4d6030405c82f704be04540ba92031ac60c846a28e751d3638cc74b84cb2527021c954805f1ac63a6c0e392930196499c3b683ff0e9e0fdc3cd837904854aa603280e101d6039c6d892751bb94a4e6b18e9b0b2e071c043805f24d60afc94980cb01c203ac0738db11bba4a9697f8a46a5270afc043805f0ed61db43a5874f0ef61fb43cd824304820de4006801124aa0ff40c1848d01aa063c250809b016a37726a2c08d061e0ae46a28c93a4fe0c96032804719250c860ba8d6324d6030405c82f704be045419089970cf6352c71783251d09352e042805f03fa2d14157879916b7219c3d243258182045412f80b902ea0c844cb867b098a0a8c04282f70e7a1bcc37681c70b2e25dc6a18b5b0c7219a433382e7044a35346a58bcd064a0eb4933432592f2019407083251966133c1cf80df07e630ca4cbc0851ac6480c93580651c7e3a0476c81c703fa132c94580e10d3b03ac0738dbd24ea3792190c0851ac6480c93582f704be0afc16082c5132e1abc18f83210d3a38fc7408ed9038e017c5a284cb02a5290e954879a8d3b097c262867b14861a7402f929312ed1a7612f84c50cf6290c97780890d3a1d3c3cd8b451c5e398c07a84cf0b2e01442798cb3015e21060f484168d3b210434e4a43810a379c7388e850112014402f80f501662d1425084b70f323b1c3a5841d2555265e6b1926b05ee097c52184c50cf61a5c420874f0f36265c74289a780be2d124cbc25f0e7a269c3668667132e4a946a149a7934e352c952cb452527165c7174a43858a0b0415f80851ac6480c17b8de51d0239bc76c805f168a014426587990f361d2c3a7877b0eda210434b82a51485358e26d92a494870224901926b1c7e0bdc07a84cf015e4a940c78ed90996071c065818101da041472c925d1c0105d608a86f30dda19040ba8a4316e3325c1528d7a96ab46e420b4a43a52605d4042811516aa49ac06080b905ee097c5218e2f03fa2d143cc874b0f4a0abc33d92731c7d290e39e817505462dc417382112526021408a8b550dda1bcc320926b018202e417b825f01ea49cc97c92f71ac63a040fe8b450f321d2c3d282ad260a290c97f92f4a60b097c3588edb1a920a540be8dbd01d64a2a6b1c7310cf632446a18d771ac60f040bd86b123de290421b80ad19e94bde39e82a305ce0bdc12f86af0d9a0a5497a867b1af54bd67408dbd168a03ac8fd4b71822a1bb4379864116e14a4e0ba811516aa1bb4379864124d6030405c82f704be49fc94992f725ea02146ed8dd11bae2d1407681bb02a54bde26492f51bc54a4e05c80c125264bdc26584c923723b42949d26b00ca1bd437680e101d6039c6ce91b925fe01d48ee80190bc64a4a97bd27f02ea045437686f30c8202e412f80c116aa49ac17b91b925de4bd61628b70a5df02146ed8dd11bce4bd45a24175822a2d5437686f30c8249ac06080b905ee097c0ba8d451cea38cc7498db1099203ac9778ddd006e11ac2338e991d22125c74b930701fe46e498292f71d36165c4ba53079bba38cc94d873f036a39340c993031482121c51a5305a4d6019439f85e303ea) (ReplayFast.packedGroup 6 0x2ddc19d83f897cf32643768be71c6e2ddc19f833b189636141c8828d049e39146bd86451add312e62783e719a52f9e9358be706762dda5f3cbe7067e2dda5f3ccd30dda0e4c64c8be707ce313a5f3c6ed07261b9c70d8be7265a0a4c3948ebd187a31343298c4aa65b1b9c1b883ab17052f9e37386ed07020e641d18e79050a0a341b88be6a46318e431e84dd0d511f2e3e58c9890d3100c63147cb857e1b9c37693370f9621dc3d7934301864cd4434926b269e4c5c999839506e60fe4127932d01724cbc74586a5059248c41448e66a65b022c0c482bf01864ccc98b83d50e7e47440dc809117d235bc10c82d290d34cdc3e5887710d20f546c8932ca6874d0c71b923b268638dc9358e1b021a05446fd53519d6e131475f534d81164d325f3c72917cd4d3e99a83fca69b0aec9a4c02d24754cde9a19336a68f49ac04586e70dda0e4c5c18373021a06329a1d34326924d1a9a5c64719a14d1e627934707ca1bb41c882851c6a10442018cd2a6934d0c1f38cd3268e0f94208828506fa38ba9a3ce2d24022fa410c8d6ea6870f949a183e719a64d1c900839d17d14d1e04586e70dda10441498729031a361c0868373268b0ecc5f45343a4d60f943768393189d4cde1ea86e70e620f2c1e6835d17d20dcc1b893171c6e4cd49a18da9266e0fe29a1d335057e0a4471a82c507f237449a0d25d082d4cfe1608e2ca67b011c07791d8a6770634086814f1bf5069e045810d034e062a99bd337081a4ce60b58e2aa66f0afc71a82c51ba2105c92e81651bdd4cd618b830901714cbe9978ddea66749ac376831b01720c5c1fe83f9072a093c20b86a5034a48c41448746a4bb03c492e533182aa053c6f881a51b994cbe0d284168ebf1d7c3e5532d8e621cea995c31709a61afc354522fa64a48bc53252a19c6619ec71f522f863648bc08a932511ce099c139827d1cc636bc0258077248f03dc923522fa64a48bc950826704e609f473192bf1b5d4ca61338e2ea64f470c6d452a1a64a2992917c31707f20ff49928389245e0c6c20b86ed0dea18cc31191b90aae2994950932716ae14cc13f8ed2a64f09fc7735325a6360c6c05c831711ce0fe420b932509ba1ab4310829f053603dc0258074a64b134c991c6f30dda1ab435486670c794c8626980dea63f0bc41798e74a63b137c2e2531b863602e418b923307fa093c35286bf24614c6602491ba8c1f131c261860ea62f043491d5315a62a4c5c6e681911ba14c5e0cd81931bdd4c566f88e2b032e375a989cdf3029a384a196c6a50d5a1abc25f832ca62339640de8e20a4eb49d470781bb1c214c3e72681bb037a38cc9358e16a61b032c91a87a4a61321943d147478e8e4c246ee4079809601e2985c1551c3d4bde74b92031d254a2e0fe928b11ae2b9a973c08d061e0ae415e82bf03ee4a2a95bc49b257a128401b809ea53f07f430982449c3b017c93682430c263a4a6a2c8590f35265e07580e71b391d3e13082691b591d1e16682c51cc91a7626284c90c1f3a049018e7c82eb017406592b7028102e608a80c104be02e40ba874f0c1e3a049018e7d09923854376839524d20fdc1e083ff01ba0c3c6a28e75253e324a307c60f02ea030405c81150de61bb4473839507ee49541e080d501ba0c3c34e9203093e190400e84230e8e387c70e846700ea369a3a3c3ff04be0e043a3815b00ea36c23a3c05f05ee49b43cb87470f664b9c07392bd0c26312234ec11502ea1bb41ca83f707fe4954473805f0c1e1d3c06080b905ee097c7108997070207f411f87970e8e1ecc34e92e785ee0c9c1528bfca52f21dc3e54d318c0e184c7694bcd81fe1d2e2f181f48c1f05d408a874b179a183c70b4bcd8e961d3c0ba811501821bcc3768997240619045e6860f1ce92f3690186ed072a0ff418792971d252dc62998d30932f183c74b474b8e9e05d406080b905ee097c08a86ed010a0e549349255132e3884740805d03fa0e0493687990e961e9415782bf058a379492e81511c01265e08a81750dda0e54151874f018202e437992030c822f345b88e15132e0a540ad8dae96e31bb437992030c822dc294bc613188b0e046224b7185ee097c94b8e1f0c262dc46a552978dda0e541c08c4e979b1bb41ca873d0d9a313c94b838117994af60479203093612bc6f152979d023a1c90186b11cfa18146bb527d81da03ac6d55275837a070c71551d78f4a389e969832a979b1cf437986ed0d9a18e471386b10c0e35da3a7d2e7018213140ba80b904be0454376839524d20fdc92a83c107fe035406e830f23ae385c33d874f253e373c0d28e0f24ea0afc1608e1300a202bc0f485c51c4a165c5e68c32a4eb19ec17b825f24fa352a5e6c6e703520dcc1ce8bcc8e9f03040ba811524d20f0418791d71c2e19ec05c9275034a49fc3a78dcea4eb05d408a92bd24d1475e08a817524d20f0406e86ed072a0fdc8eb81cb257a48ec5a9810d03d217140a88e08a3af04540ba926907820c3c376839507ee0ffc0e792e70182131423f80b904be0e040ad92f724ea36c433d929f186636740d291d71b5149d693483c1061e1bb41ca83f707fe495447384c504be1cf414a82e724ea4b0c94b867b253e2c54984c2c11bb14bde39e86f30dda1b3431c8c4f0cf63a743588607188d4b9e06081750172045439e86f30dda1b9c70a860f1cea)))) (q (q (ReplayFast.packedGroup 6 0x4fe635493830d863a929fbcec708e63b9a9facee90a6638a29f9d2731bd54eee75d8de10b2e4eea9f8ce9b1bba165c9398e96a7df1b0c74553ed9caa4be40c992bca7d71dbc42188150ed6219c3f692f71d36123425085b90b9613ba9f4c3c519054ec672693b11d351dce3b980caa7cf0f149e353e59c4a165c71053e39dd2165c92c53dd9c5213147105381a7024f72985d30b1ca94f8675a8ebb2406165c75b53dfa5ee165c74d53dd9d1e0bf475f53bfa77e39329edc46708463aca9ecc5331a494f5e250849aa7ab0a340b58e5ea7a7119c76553d1a68e4f3e9508e46a79b19ec249538185f64e029e5c4671d214f2624f8e96a78f19ec64c53c585f60f140078011030e122c15953c39d7a11b475a53c1a4063b629dfc1551c2d4be697c8ed509823b729dec76901954eee9398eb6a773101c1e28b1aa76f4e1417a8e8ea76b032c932876910ca1ecc9be8e8f058239a2931d26301954ece94d8e3303fa054a690c4c3098e34829d8c1d90b71498e931832ea75f3abc3108ea4a75b130c2638eb724063ad29d5d3ab06020c0c73c53ab9d120bfc75f52b1a5623b629d4c49f1da2108c2338ec6a74f101c65a53a588464e8e2338e38a743117c27986cb0c714e7e74b85971a914e76748846725ed4e6e0418e7b1bb600f40c9809ea7330e1c1c191aa82a7054c12053978cf6353a9bbc4c509924dda9c9d39304854e5633d8e8ea72747e419752af813a4abc3cf53918d960d5a9c7cc35271b0f9c641538b878a0faa9c4c6030d594e1e74f932d1ce54e1617d82f11d414e0e31986aca7030c0c74f537fa6ba1cf435786cd0c663a4c7528e551d6a0bec075937d880e0cba9bdc37f1d6d4de60aa8e60a4b7132c92d4a439486090a9bbce59240639529bac8430fa54dce726932d1c914dc616e936f8d960d4a9b6cea1070a38629b5c30907f948d600980cb246a1d2293bc771055a205c3d54e679cce3a2c0469276a65b081499653698a8619029b3c0650a7e051a9b1c1c501064d8a9b2c3051ce91f963eb87e485af022416b82b8a6c70fac0c087d5102e1e02980d30101954d863b580caa6bf3a2c1e28ea0a6bb023460e532d811a0b5415d5329a65a4ca2918c6f30dda48c29adc3c50559167627e85b10b39493e033924ea6b30c241fc5357810a0ab2997d32f01954b1e34f86f30dda4b1a9aad23b021a06e29a9c16702ba37b2998c73d05da0bac960c30505792c0642187a88313022c0c4873f247604340dc809124d64cc46f681611c21240658093531c6a4b044808def1602097c98c5353920237bc580825f26a6018c02480f900ed4d4e9a38da8a69f474499c534b8dda0e429a3c07116014d0e157809d264b1eac957c8170ecd47de313845e9be7022407982dd255530f68e88e34983b082418682bc977b28ac5de811d13e928ae08d811f1455240608b8c1d16020ebc580825f120205940b18da91c5603dc03d4c1d8dce0dca5c1c8170ea90dd6183825480e701cc9928b010dce0dcc1cd8be880e747dc039932506ea37bc935815b1bd90dd60b2807380e64c946d48da124d605446d34073a64a2c0407b89ad04be1cfc37386f500e6012c02683750a4a30f45c18c1d042e047c6f951f7a55e47da99bc019008e06e40c55325a3ee4c94045810d0316068c957532f90861dba996d32d1c2205b46d3532d82ba05646d553299c46396c0aa8dbea55f4c6c95783e508254c968fb931b255e0f94580825f24e2383c0ad8da900c6012403980f901ee1052938c0650555494636186a88ebb1d74402524f860e493a8fbd27123ee247c580825f0dce4c945c1837106e6015498b9251265238bc71a826d239236a2992c3af160149c68fb8b011c6e0ebc9a3422da3a21b9c98b923b034a0dcc016801924fe08b28fbc3a516012046436881090bb217c42e4e278ee2032a6bdce3724d6386a669d1d124fd2c063e58ae690d3383c98b8dec8fff21b43ff47cb8f962f9c669886924d647dc70d8b011ca206f402e8ea11af61cfc0c68189005a0084017810d03724c947478e2724e23afc99684bf098a127c75b532d85e20214964527189a603d406f4e279d423a3c178808501da35ec06e849f1d6e49c418a8e791a9607f430182af0d461e943578e26a4e33a8474782f1010a49c475f5325a4d6386c0de805d269a0af405680dd05de0c4424d8ebf1d6e021c938c4c525912c066bd91f724e249ac70d805d1d4206340c481a5005a00bc086818f1bc237ec04080e7007e02743b188670ed62c0415e80dd05de0c4424f8ebf1d6e131406591b903963aea580c6e70dda1cf41748b3d07260dcc58a8399160149c675083ff082a06340c481a5005a04340c78de11bf60204073803f013a1d8c43387b5064e0bbc17882bd1d1d47de935927123ee1bb41c952718dda0e4c98d486999a638dc434927126370ffc6258c98a4e3334c71b886917ce47de20892ae8f471e8c8fb832690d321a466986ed04960e42434ccd317ce1f2c93888691c5d49c66bd92712636093c5bb8e351c6e1b9c376873d05ce0a2420887291c8a100c65f934b198d4c6e71a8e370822100c957cc4b18c521a65f38cd3047210444344d7b8e7a023404482e911c121a65f38e3519a638dc4348cd31c6e1bb41c88c4a99a72f9c66993251c69334e376926b269e4c5c1ca931b255d2f9e3e58be7266a) (q (ReplayFast.packedGroup 6 0x71c041805b078a19e41838ea901d63b0e065876f10861f4c20183ec9b33172c2dd46798b2e05fc74b83c51d020df41f286ed07222ff211ec5971d0207f41e28c990cf236642ca81c701061cc43b5876f10ce210c3d287d3055a0fc41f683db273105fe3dd82ef01aa007c2cb925b038e020c02d830f183a0c1475b8e811d5203ac065876f10861f4c0bf837d07e105fe00f925b0106071c3dd82ef00b6165c1828ea901d6032c3b588670e92035460e8e8104d23b741878eb701ba03646cc85950e6205fc1e183bf0402180c19091bf1d8600f422f845b0a52106423880131dae08f42a1817527c90806065876d10b21e6c0a9824304020e1c8d547bb803e165c76e859524b6071c041805b0f763a5c17e92c7127e3adc1fe930301961dac3b6876f10ce216442187a50f361f4ca0993f6a60703a407594071cb124fe74b83c5128224fc06f810128094b1e00f85971dba1eec74b82fd24b6071c041805b0de61bb406984cf2606032c07480eb01c639647548de523a23adc1e28c990c224b1c64e868f192e18dc1468353152e0b7413c8e6ea58f133c76686cb258e3b6c3028c96a607007c2cb8edd0f763a5c17e876d10b21e6c9d48eb707fa0de498194131d014ea63b88817108a1dbc42187d31dba0bf492d81c7078a0fb41ff93a908063aa29d4c4cf0c223b340698edd27521abc365869b0c0a3b6a9d4cc990de61bb41ab8c9d051a1a3c31b8c968c233b7437986ed0c211eee00f85971dba496c0e38083283a1eec9d4541d81d6038c75482d71bc9506e7408ea9251709a494546118c820c8464b460d8c2218348d55413822a0e248e8940f27c94fde17e8e8127ee3adc1fe837926054fde74081fd05fa36640e380830e620f1415682b307da0fc41ed867927314ea602d808d183a0af47408023006207dc10283011cde09940a9860308b60c82981c05b04da49b295cc37d1d011eee06d80d7003e165c76e925b038e020c02d8c1d057a3a0401681f7040a0c0473780cb04ca1db442c879b047e0de40a283fd27ca0e1475b401f8f76007c047920309b24ea28fcc08f09b2127c01288a5a6061aa200fc7bb003e020c02d8ed9114a0bbc1858315062e0c447568e851d763a6c07581fd04d207148fc8ed12572122464c52b989a6016c0a986030d4646fc35f93f6a3f3134c26081530c06182435186bf1dcd229626987bb1db2007c041806b0d521b0c35f8ead054e3b9c1408e9b23f2071495c81bb1d76019472e83fd01fe0e2406f829f114947e6178828101d61ab4301805b08da3b449c18e8503fa2d140a9879b091221643d382b29d9309a419791f924d91eee04181c70b2e1eec06a80dd05de0c2c18a831706223b2474793e11d6e3a8424d84ab01d611b4a0c8ebd2823180c35f86a29d931eec188831506160bbc06e80d50b2e071c00f80832826480c24d927309564e74a0b94110d7e3b2476084731da53b2623684671d91504602d86a30c06506473e8ea504d25042a0cc05b098e4bcca0a541781d6038c6ef541580b61e6c2338e7b1d4607f41348240a73b165c9ce541386220c5418582ef01ba016c74b8ea91d0209a4a0886a10d7e3b6c2368ecd237e11cc761541183fa1a8c30182410f36216464e87a70fa20ab418f83eca64709a40a947bb8b2e071c041805b2646134c35486ad0d5e1b0c35f8603054e4f2475b8e971d523b6c1fc80eb05e20a041ff832f0f6e1eec42c88170f361dc45a280cb1d02131c9c18ecca81f055472c540d91ce482aa03d1d11d514c8e2cb801f09a61aa436186bf054e50349e488a389a61aa436182a70d7e3aa4a028edb0502501c06f806700d24c8c45154079d521cf4a03540d8b2e4bdca05c46d1d390a9e04682bd00460a9aa03c0891bca0ba416288cea80b3aa474b83e50e7a03fc07a8e59082a500e6f282e928030b149dc5303811e501424d42a78e7a023415c82bd01be0814a00401f854e007c0ad8e24803f05ec0be808300b6007c98182ef06160c5c18893bb1d1e4eb475080e3006e0b14980809ca607134c35493032793023c24d849f09d64e4e01280dea607134c35486bf003e165c1538eb71db60f049c1846d1d99007e2cb83c52606008c00f802501b2036c15e93c8854f016c03282a728063aec18b83fd07f20de41c483ff1d0a09b426986a90d5a1abc361860327263ab2a01c73d078a3a6c046831105720af410284d328050a9e032805b0b2e4c0c15393e1062e0ff41fc837907120ffc269940926561aa435692031db61abc36186031d0209c4754939381d60bcc9c942a780ca4c0c2cb817f02f605f4041805b0892131ca0384d328124eec75b80e3006e023c24d849f0942106404f87650ec62164433874d0ed6004c15380caa813134c37986ed062e4cac1fe86ad071218f2577c1fd04da2bbc065540780ca134c9ff8e971d1e023c24d83170d52501627580dea607165c39e83c526064f7c046831105720af410293ef1d9a133ca01c6a901be1b0ca00c0f505d94fbe0468311057a00c426c849ea6070f142cb817b02fa020c02d8449098e4c0c07f84d327fe3a5c9f8808f0936038c01b80df0942027c1779300a607131c22485970106016c26993ff1d2e39349f8808f093603a401b84a126060bbc17a93ef0d514ffe26986f30dda023460e831127fb1aa435686bf0c794fee75984731d79) (ReplayFast.packedGroup 6 0x1d84041805b1cde376420f803702ff05fc04e53cb8606020c0e2805b01961db442c87df1d2e39d49e58e931ac6136c9e48e16a797016c20f93bb8c26114429484d10b914de600f8ed127764be46b18e2923724de29ddce9f011a307474483e52756071404193bb1daa358c26d8e292793172408383850a5205d29ddc46b1dca13442eb85c4a70f1db442c879b1d3e023460e8e8907ca4eac02d9387060a09940fc82bd047e008c0168379070a05147144ed189be3b449ae8315273b4e0c3568e930c46502a768c4df0b92366c9c48ed12726358c29e93991d32057470b53939c3a4ffc7494e1d8892130470e538985ea0bfc73b4ed19b36137c0e2808300b6032c3b688590fbe1e6c768939b1d264e4c1889388a737137c2e48529038a020c6b193991cea0fb470b539986220a9a9c9c05b1cfa3a4c752808d06220af413481f704813b4626f85c90a52171402d8e73083e1144301846b0d5a0c44763c5d71d3139ce2248e1da7fe3a5a6cdc4df0b2b0c2c92843ed820e0e140ba40a39dd2366c17e84c90106016c0fe85950c260fb40a9401f81460e1c00f43ed84d23ab21c3d2031da2119c24b8ec6803f007c0518ee91db20e1c07480eb01c639747568de723a23aec16b83ec95df3a1477486f30dda3b4432084b18c26324216bc30505ad0e1e00f80a31dd23b6426283871d7612c474d867b15de366e742811523a205ac72e4aef803e028c77484b11d360bf42ca8ead017209a457345958106016c18491d107fa39741bc81bb15dd12c6041805b011a307418780c31d0a0af41fe83f9057e0c040fb820506f20ffc7388265047e1e7c3cb881710ca1dc43d980cb064e06ec75691d11cb90e1e00f80a31dd20e1c9ae83eda7ce3a6a1c3c01f01463ba42628083038a016c18180cb0ed6219c3d28e85070e3a6c33d83c503fa0aca1c3c0a31d0a007c77484c50106071402d830301961dbc42187d30b32366c39884b11d5a09a42ca83f107da32641c38383080219de33b91aa8b2b020c0e2830307860efc3068200896302343b588670e921da443287610146020c02d830505ae0ae415e8de7057e07dc01b84859ce60274242817f82f2004a051c01f02fe028c25885951c3a038c9dd83131b1a045270ec0a3003e05fc25885950f760bf4047925b038e020c02d80cb0ed221943b09393022a3a8470e93ba99270b14649539382fe12c464ec3071b1916560e38083078a4e641838595011e4e6406e849f084600c418382fb0546480c92d805b0e7a032c9c9876f0ee2210c40b87d3108a0fc41f6927305d22cbc64e869b27360c7c7524c9d8e7a0de464c80670c061a3c12c8c9d0d9a19ac1d18c9ea7371a6c18f84671d454e66033808f27320384966539985f60a8c901925b00b61cf4065876f10861f4c6c683ed24e6125c75f82e9193a2cbc18f8ea308ce3a929c9d25b05f6016c065876910ca1d84758808f27e6387616284cd19274f5c73944b1814605fc00f84b11926387407193bb0612165270ec01f02fe028c2588c930f76023c06e849f08460bbc901925b038e020c70e830927265064981c61308ce39ea70ece1d27c1324e04780dd093e108c17786ed24061bcc32082a324b6071c041805b07ca0f1418c93030196038c95e93f3192e184c649530385de1bb43798641038e1dbc42187d327520fc464b8c990d1e327419b8a97047639f430286cb1d0d12c60bf84b11b1a1652258c0a3003e12c43dd82fd02fe480c047925b038e020c02d80cb0ed21db443288590ec24c0c9c99273092e133424d849f0942009406f941501fe184c9cd8e4aa7273ad473e8ea501724a2a981cd8d02fd4bce0b58e4a8963007c376817f24061bcc32080a3038e020c1e284b1192e32643478c9d1d7f13349e444b18962038c9f944b19d1207f417d9203011e496c02d80cb0ed6219c3d282ad1b1a3ac49d482c5084637ac258849c9b1b023c26681010cf34e4c24f40a3803e028c33c935d1d1e0c4c1fe8115071247449df4679814605fc04786791b1a0374187849f27b64f8270ec4671d65363633c817f011e4c0a3ddc0c11d7d19e6051817f2406007c92d81c70106016c74f8e751d1e0c043dd939925e619e23ddc17f011e037424f8423273919e63cd830107fa0de41368e1c814705fc047867901ba127c21180a326ba4f2c9ef40a382fe023c33c80dd093e00c417780d90f760c1415d80a30b2b49cca0b40a3857e007c376817f24061bcc320808f093e108c017849b0b2a496c0e3808300b61bd4065876f10861f4c9d49273014632641f88c9706f21a3c64e84e7191616c463d81450aad028e041805b01961da44328761011e126c250873102f60f0c1df80a3256e376c6c68ddf0c2609a410053a9a7a63b523ddc01f1d3e1eec07193f08cf305fc9cc867926ba4f7c24b93caa733023c07080e327e20af401192cc8cf3007c1f293ab02fe023c92d81c70106016c065876910ca1d8433c87bb26070af401892c7899a127a739c03701411eee00f925b0106071c1f293ab00b6032c3b488650ec21bb40bf92030de6190404793df1cea184c64b817b27e2133401b93d7013d19e604780831d3e0ae415e82bf0062081424e8e73094212bc01d80a11bd505fe2cb801f24b6071c04187bb02fe3a5c33c8eb706260c2499a9303283519e62cb817f1d2e1eec177801f24b6))) (q (ReplayFast.packedGroup 6 0xf43dd84c901064adc02d801f1da61f7c42c876d019605dc0be81bb0fb621943b081730e7e11fc3068481012200dc04f8487142a46e40da4ed38b8a3b4c20c841f1b2e4af6047849ea56f0bbc17e8301275639d404681012497239c06f4ed38992172429485c500b6114423586132495166617b83011ced00ee00f86ed07ca00ec07080e901d6038c44d8481078a3b140448ed309a23b1c95e91b91cb2395472580691ac616641cb8e111cc248e61c2867b17f53b4e00f803b01d2038c762808901d6226c24083c501c2363c76392730c193b1e033830701bd3b168dc8dd68c1b112437986ed007a19048dc8e591cc2392c33d84b0890346e472682d71bad00f637986ed0c1900ee00f873d00760a8c1e284812406135c01e8ec51d8e327475292bd01220b141748b2e9d8f023c00f84d7093e480c01282a302e61cfc39e8ec70b323a9495e8091058a46e41748e55036a064c4e74ec789ae480c0b9873f257a02448dc93ed036a2862762c01f090205e604784d7093e108c24285c4807b007c24084d70b8a023c24f842309361284901803b05f60714041805b01961da44328761090a3b0401e817903fe327475292bd058a02820bcc481011e007c26b849f0846480c2e2841900760bec04181c500b6032c3b48865090a3b0401e876b10ce1d243b081fd002605e495b448588d6119c2eb8ec48903007c24284bf0b9231bc2408ecd1ac614f47638e2098d70c549c14481803e00ec2428c6f097e17141e284c509021224635923925b20c547695239927224dc25f83e50dda4c0c2cc92f924723a246b18385072e2fea981c3e50dda4c0c6b183972636318c9bcd1b908294c0e1f28ea52372395420a8ed7880e318a769c4e70d51166637986ed06161aa43568dd90b3131be25f85c5098246e42eb8e5902da3b5a242c03b003e121463793e71d9a358c26d8e210b9214f4763c15d1dad31be242803b05f6020c0e2805b01961da443287b307ca007c74185c90a524b6476381ff18de0fb47668d631c413b1e18a93830d521ab47638ea50c4646e4769828126fd4b6674185c91daa48e429e815d1dc93b1e183831b27f131be00f8e830b8a1724294803b05f6020c0e2805b01961dac43387a5078a07fc0fe82b3090e0fb491c8ec724b21a8c2738c6ea4b3016c301815304d209c49d74ec786163b1a91cced51ac638a21f6c1c501060fb2763ce8307ca1bb49288ed500d2358c6ec83971c520e144874e8389b6137c76a44858076007c24293e71b1e17146cbc46b0bae3b5a6c7c4d1003d121601d83c5090a363c76e83151145363e00f8d8f01ba0c5420085c4890b121401d82fb0106071402d80cb0eda21643cd8d971d023aa4134837d24d9365e01d82fb0106071402d80cb0eda21643ef876b10ce1e943bd82a307ca007c9e284d106b617242e283190a521144236846b0c061a8c2eb86bf1dc5121601d83c5090a0c1c6c788a31db9363e01d82fb0106071402d80cb0eda21643ef876b10ce1e943bd801f278a0d6a242c449003e1bcc37684851dba137c306c30b0d521ab42ccc6c10c79121601d82fb0106071402d80cb0eda21643ef876b10ce1e943bd801f278a13441ad85c5061610062eb846b1dc90d6e02d84d10b921714294845108d6180c35685d71dc900ee0e2801f010600ec23f808f2406135c24d849f094200c4211840102fe30749f782bd05760c1415f848524b239f47528ec104d200f495e92d906b5121690184c92751100626b85c90a52023c24f842308320094018920307ca016c0bf8c1d27de0af49d5830501961db442c87df275210043068e7c8803016c981845082ff135c23f817f25ed00ee00f8ed126f200ec97c84c51ac64f748dc940e8077007c01d935d04023a4c6b184db1c2e172429e815d1d3108069ae84d102ff17142358ec680774de41818083038a007c9e5817f090a07fc01d8ecd1ac6136c9e48e208077007c0e2808303fe166401d41ff9cfa358c26d8e150b9214f40ae8e8280770234181805b01961db442c879b0ed221943d983e50dda1cc401d80d901ba17243068d630a7a0e5c3c882691b2e0aec15f83270656100498d868f02a6090c0ff83851b1e08026cbc76d10b21e6c02d803103ee090430192388f233aac0ae8e188c1b02343b688590f361da443287b30606016c752826906b60afc15d802d03ee08fc1bc8385028a387a1adc303064e101c8dc8e548077023415c82bd057e07dc102803b09b60a9a01dc76d10b21e6c3b488650f661e44181805b0e62365c7528e6d04d200ec10d8241064e08fc1ad83d90c19121604683030106071402d80cb0eda21643cd87df0892121474083211d5209a4120824303ee00441bc8385057a114471080d90a52052a242c08300b6032c20f84851cee39ec06e85c508d6492e2eb8e829cf702343b588670e921da443287910106016c15c82bd057e006c01681f7040a398c01d82750026086c082836508d6119c6fa8e83249639ea242c41f00b6032c3b688590fbe4eea0bfc08d0106016c065801f060a4cb416b82b9057a0afc01181f702fe37642428ecc9bb3136c08080de890b1dac43387490ed221943b0808300b639b46f1803b090905fe041805b01961dac43387490ed221943b08dd900764f4c7408ddb083e05fa9e9c05b0c2609940a94dd98ed6219c3a4876910ca) (q (ReplayFast.packedGroup 6 0x71c5214791889250240ad8e188a63028c041805b1d4207146ca8eb10606032c3b787711086205c40a8845193a3a9426780691d423ac418181c5003e1e4475685310b7a3a2c29485b9054e172c0688d8fa37a1abc34d860308bd32760518d95003e363c9ae8c9c9b2b028c269801f1b293b3e294854307da38a26cbc08300b6032c3b688590f36007c1349267271a08fa3c8c5c90a9614f43c84d95a73232726c7c4490dda1bcc3208e77278a3ac264ed35f190519de75685331c3114c69f48ea082db037406b82bd057207dc15f928e8147007c0b68067060e028c25f8530814705b418380a3038a4c6c8e891b90801028e0b6830726ba019c18d801f02e61cfc051867723a20ff41c48c9d27f203049df81011b1a037c0448979036a19ec4438e590326379264ec4cf261519de051816d060e4d74033801f078614c60808d8e878708049f483bf899e3ad21adc4d3099e3b52100c4cf1d25028e0b6830726ba007c041844904020f941fe837907120f0c2ca80c106b6041c1df80a30b92494429482fd02e90f0e100816d060e0ff41c4935d003e134c060835b077e134405143bf88921bb437a85af0aae4f621adc20102da0c1c1fe838926ba007c041805b1c2e363417e8e21019625d4934876a840305b4183935d003e020c02d83c30b2a4e04065876b0eda219c42c87ed0fbe14c41df83870b8a32741008d97083e25d41ad43bf8106016c0b6935d078616549c083be878705b49ae808300b60f0c269938101961dac43387ed09a605b49ae84d1070d0f0e0b6830726ba007c041805b09a64e04065876b10ce1fb41e185319d1e1eec6c689751d6d0f0e041805b077f032c00f93e90ede210c40a816d060e4d7400f8731270e36542de8d8d1906353c298852f1d2e0f0c1df8676870f007c0418ee91d360e1c4ba8ed89b1f260406f4975883e4f32051c0a31d3510060e281c71d7505b6376816d06120ff41ca897508020c24060925b098a363497c8d631db125d60b6830911ce007c96c8975020236342ca80df1d02030404689790cf639d24bad2d902da0c2447386ed07fa0e548e8801f0de64bcc0608ecf0376363c2e4854b0202395432080df0c2625d2767c16d003e4b649798ecf01814bce18483f90d5250341a4826d115d4b660b691d125b213446c752d982da134c06091d125e63b3e041805b0602032c3b688590f3605ac18483fd06f2474402d826d047e49b40fc93729487290c0654d8f838e06ec72e489b85f249b20b6c16d0202007c6c785950f763b3c75a806924063adc95b80df060a226a95bc08d272a25e2767c7bb1cf2366e37986ed08924ada6c7c16d1cf2007c37986ed099e134c75a86410b334f143dd416d803e1bb40b685991b36363c76092031ac60e5c9ee92d90d3a0e1461a4ec1897e171497c84970bae3b042388ece9b1f12fc2e2844925f2121624b84848b3312fc200925b1dd2132426293c11b1d100625f859482db166426881c50106016c6cd93ab01961db442c87df08023b4c2e2806b2372175c0b68d63265110062e2840125b14ade32093c48b33007c2cc92b70202320c4bf898101be0f149b252b7838a020c02d85990b2a4eac065876f1086205400f92b727d201a49cb8e9b27430404925539780d207142ca801f0de61bb42de85b90a52172c08093a0a56f007c37986ed0c82363c9e292b68b33134c9d59397099e16629cbc1c50106016c065876f1086205400f86f30dda1124320939727973a142de93c9889a35229cbc01f272e4f163098d48a72f0714041805b01964ade00f93e9270d49a643387eca497023418280de8937023c24d4ec581fa037a736c37d0489363e37986ed1daa19046a48c831a9e25fc34783c51aa23a4c1828345811a0ae41a280de952703f40f7489ba72e3a3a2ccc0dd01ae007c37986ed1cfa3b543208c831a9e35241e2868f1d26354499682b9067e39b41328aca82ef378416b8e8e8077071400f8083001e107c0c383c51ce5007e00f803b02ee038407480eb01c6183444d8ec506120224268924a82ef007c0bb8d8f0b320c4c5494d8f82ee007c6c785c500d60c1c8dc859907fa0e242eb932882ef05dc00f8d8f0b8a166495b91b90bae05b46b19268a56f16640bb801f1b1e17142e486ed23720c242eb83fd072a152c0b6ce5502da3b3a5aac7bb062e2a4e5aa83f88b3305dc00f8d8f0b9200ec75a8d630a7a386c0ae8eb882ef007c6c785c5007605dc2cc8a93022a1f6c0b6860c9527112400f85c50b9200ec37686f5062a1ab431185d70aa650242368ebc8b3305dc2248d8f0076007c041805b0de61bb495b87bb0c82132476985990fbe21643b680cb037605f444d860d017246e4725861304d22a4a9ddc613192d4dfe37986ed05de4ff295bc449003e363c2e2803b0de61bb423587db062e4ff23edc5d71d7118368dc8e5082ef112400f8d8f0b8a172401d808300b61bb437a8177193a0c1c8dc860d0f764be492882fd2636032c95b87db1d6d4c6e0b981bb24ea3944981c38907f94ade20f830700ce14a402d876d10b21f7c228846d0c064f5412b802902023b1a928d35d0b8a172437686f51d1e1f6e2eb83fd0712154a306c30724a105de2248d8f0076007c041805b007a1eec26492b71da61f7c42c876d019606ec0bb91b91cb23944240c3091b1905de01d84491b1e) (ReplayFast.packedGroup 6 0x28c00f806b0d1a0c5c1fc83fd0d5a1aa41ff83790d5e05fc99591f90192019c127841701fe46e406f87970ea622ba064c3e501922d543cb88a30c1e3a12451c05b1d911e5e75484c31d5905fe18b868d07ca07fc8fc8e9709862d5474d4179803e05fc9f481788907101c62d4179807605e492d93510f763aec90184c91d8105e60bf803b097e05e40338c6b062a47e42418eb509823ada241c4bf0d5247e400f83c5114631fc498848301be13ac6344179807612fc03581790f2e4eb475d8eb50b9246e42a5853d26512b260c781ec8f2f007c0518485a69610442db41799b2a05fc01d84bf0982131c0bc8ebb1d6e12142e241798076131c26080a3003e0f143cb817918dd1e5e151873d1db249cc1748de7058a2c822dbd38f196905fe01d80a3003e05fc92d85310b32132426292b123723b0420a937724064e9c75b45998f763ba48dc8415274e3982298d2d71d6105fe01d80a303fe3a3c0bf92f708fe130c7688e9a82ff131c70e817f1d3507fe25f93988077028c00f8531007607fc05c827d15950efe1348aca82db016c134816c83ff00ec29880a3003e01ac18b83f907fa134c99586ad03fe019c12784170ea622bc97041ff80760c5c051853103fe0bc41df84d30d521abc99583f907fe1a341f2808300b62d547438e850502071c93143bf8a6207fc178803b054f0c5c1fe837907f20ffc02d826924da1e5c43287b3065e1abc26986a883ff00ec18b80a309a64cac5ac8e9d03fe4e0c2368e9283ff14c4051803b062e134c5ac932b1d3a0a04356860323f23a5c1fe83790d1a0f94041817300b61bcc3768e7516aa18f498f8a4325264aea01dc5310146007c041805b159200ec9ae93b701961dac433877b0f4a1fb40ff82a7077e4fa43dd8eb524063adc95b867b279a124400780110942060c157818f057e0b146f080f501690efe15381ff1592020c02d8531014600ec9ae93b701961dac43387ed0ed221943b0801f077e1eec4ba8eb7011e49cc2668c931bc10efe64e82a78a62028c01d935d003e0a9a1c3c06723ed0a9e7478411080632d20ffcac90106016c29880a300764d749db80cb0ed6219c3d2877b062a07fc15384d30d5a31ac31193c2854f0c54033801f01060f144988187001a0ab416284d30d5a037c31180f51bd231ac2368de283ff0c549ae84d3273900ee5648531003e020c02d803b2756032c3b5876d10ce21643f6879b070e07fc64e8eb51cf21eec90182691d6e2d149e68603083a46fc75941ff870e2b24041805b00764eac065876f108620543b588670fda14c4051801f03fe3ad41df8e791d1e01a490182a704d23adc0688599237e3acc20e848d08e2128422f8eb909de14a429e85cb0b6e3aea2ccc08d01961dac43387ed0c06054c0fb80110576123415f84a124ca1abc27841ff870e2b24041805b00764eac0658771102e21143b78843102a028c00f85991d1239f473a81ff00d2133c74282a70b7a16e406885290b96363a2ccc3871592020c02d803b2756032c298801f04d2365c2cc8b0f01b203743018e6304d21da443287b30dda353c3478c7c9cc73b548df8ecb08e2117c7678ee49b2f0e1c01d85310146007c18c8e93078601a44c080df01fe10549d38e4c961f0234065876910ca1ecc521815306f207dc9c782bb0f230afc1934599811a1e4429843879592020c02d803b2756032c3b688590f3614c41c38599078a39e43dd82690c262d122ccc01f19050e1e376803b0de61124320801f070e166473c4ac785760afc9324387803e00ec37686f308921904564808300b64eac065876f108620543b688590fbe14c41c38e891cea2b1c76993ca958f03742668e7b083e3a021c3c01f014600ec37686f308921904564808300b64eac065876d10b21e6c3b488650f6614c41348387161e023415380d1158e1abc932832f057e4e3c15d837903ee08fa563c6ed0de61124320801f278a007c224808300b6032c3b588670fda4ea424b8edd083e2b1a587d3c51d3d0e1e01d86ed0de611243208ac90106016c9d580cb0ed6219c3f6853101ae037426884cd070e1e4615e879105710e1e74f83870c264e7a01dcac90146020c01d84d3161e4e1464e8eb51cf207f492c86a3237e1afc9fd4c9d803e4fa2587c4d301462c3c9cc8e8e961f2b2401d84d30a62028c00f808300b61bb417a80cb0ed221943d9939925ee39d41348b0f0d5e31f61978391271d2c3e041805b01961dac43387ed09a6028c00f86a90d46034492c84f100222c3a564c1c503761834200403b8076028c9c28531003e020c02d80cb0ed6219c3bd87a5159239e41e28931030e0614006818f055a0afc16282c11bb64bbc7314ac98eda21643cd876910ca1ecc269805b04d249b45a283790c06182435186af0d7e0cbc9c78ebc8077112400f808300b6134c9ff937f1d1e0714065876b08da119c4338e9d1d221dec3f686bf092e00ec3548e7301a22b1e24684a109e11e460fb82bf1b2d14c6051801f0a621e447588115017239dc5638ea5254e133c5ac8e8b0cf609b45644b59861e0a9a563c1151cee02e475886f30dda1cf422486130c82350c63e8ac704ca3274151867b054a3aa45ac927305d13276745830f1ccd1e4629883e50146020c02d868d09a64cac18b8eaf054e0ff43568e8b06f2180c3c893f91cee2d5413882f91d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x22c0c6810d1cc649ac6cb814f1c12021c02d80cb0eda21643cd876910ca1ecc3b082bf003e4d1c134832b24ce1a3c9c781530486121c00181f9070a028470982db1b9d259e045818d021a49ac6e88d968e27007c7238c691c6a38fc71d8e2f010e131438981c902f2358c707471384d203ac046801f268e016c06587690eda1dbc432885910861ecc3cd88150e26383c1c28a43047e1a3c0fb8ac68e2709a4075808d003e1c4c016810b05760af46f782bf01a20c9c0b0816707fe38ac3a58e408e27007c6b18e4300d2051c29485430b7615e4720434587060d149ae8dfd18d10efe33b83bf0cf6365233bcde31c51164e7548e8b0cf63ac21a2c44907060cf400f93ab0b2649ac1a2817909a239ca1a2c33d07064eac2c9808b031a043401686ed24d6112437a8713068a172470e85c4868b0e0c9d5833d0b26022c935818d021a38241c1833d2756164c93589670116063408186ed072e398c22492f9068a19dc9a682bf18dd259e37a86ed0892155c3798641010e3b747108ed9064214cc4b34c6f84d2112437686f30c82016c6c792670c26325c1f38a428cef3aa49b68e190cee021c0ba43458b2649ac731844925f2016c6f68c93068a3aa404281fd06424c8a389c0dd1c19164e22492f9003e391c71f8e2f0b2606fc0bc91b91c55164e3098087003e38d413480eb00b60df45214383803e134c6c6838300ce0c546358e3b01162d4c0c680df021a164a1c1cd8d09a60cf400f8383011649ac0c6810d0e2607240bc8e730f2f172429e93531c451c4e19e84d31b1a0e0c045926b031a043470484d3067a36341c1808b24d60634010810d005e1c4c22d87968e27134c38985c90a520cf46c68383011649ac5a98e63031a0084086867d0622040c9c4805b0c06320c1348c6f168a02140fe879f24b2205c3bc8d211c420e140a04d218dda0e5c19e801f268e12249bc85b699070cf40a7ce19029e37e2389c33d09a636341c1808b24d606340868e09067a134c6c68383011649ac5a98e63031a0084086867d062200bc9c48c6f0f2e116c3a981fd010a49642618d428cfb037c2c9c73f1cf50e0e9c4801f1c7e38ec71783830b92152c29e8e0f02ba39021c1c01f273238cc0fe93470cfa021c71a826901d6364402d873102f2390c6908153019649643b686a310b21abc3cd926524da0b0c15287130706320c2c991aa9b1b134c39f8e0101162d4c0c68021021a363418a80df1cf703fc07a81b89b1b134c2248e0124d639cc19e8e63011606340868d8d062237b43a94e73803e1bb437a81c9037e05e470885c90b8a399e2ec85529cc703a40759237282d37b620f84c1010e4e24045818d021a49ac02d80cb0ed61db443388590e921e6c2ca8ded1c1338540a78df49bdb022c0c6810d020649ac02d81fd002600e46fc8ded04d20e149364e0189a6007c71f8e01062a1ab4311846d1c89380619e801f1c6a38042e2846b0bae3902700c01f1c5e09a46c683111c6607f4260808705ea03ac02d817908da054ca088e449b1b112437986ed27f90d6e9c293b71d150cf600f8b0f02fe0d6c19e935d060e183c704433d86b6007c6c6833d011e480c24f8e3b005e063219ecd8d02fe4eac1ad833d0c1e0c146fec08b031a043493583450ea63746045818d021a49ac00f93470cf631ba1a2c08b031a04349358d96867b007c9a3805b1c76391c7178e3f18d201a404384c5011a4cb416b830505720d146ec8e2d1ba2037c0bc81f904ca038c19e81530d1e2baa6c6c35b003e37f41ad8d8d0b9214a42e2844902fe4eac37686f51c0249ac70ec5530bb20622700c44925f2007c02d8e471c5e38fc6348613083e4cb42288e2d0fc607e413288170f3e09026c6c35b003e36346fec08f093e00bc211923b27453636376817f0de6112432093ab06b6007c9a386f525f23634935860f072e155c1828c93010a363c33d83211db238747104d8f81160634081926b003e05e471493f51d120e140ba80e901c6363a6c6c6ed0de61124320801f1c8e38bc63481010c26023418289a101bd183e39f860e98d3007c9e8435b803e4d1c06e8e0126ba31a41ad82010cf636342678ecc98d3037406d817f26ba382493580d7031a00b463486f30dda11246fe4e09803e4d1c7238d8d2541380600f84d101ba035c0bf8e091cc649ac0c6802d021a0af46c68e009cc7133c71d4e0981ba36347044e1d8a6634d2704c01f02f205fc9d580dd01ae3824935818d005a0434706c2bd1c01324e37686f30892190464e8c929c1312fc06e80d7003e4d1c7238e2f1c7e4a84043932d05ae0af47168dd103ee038c9e947978f2e387a700c01f268e31bc6cb867b0ea537f631b828d1bd30e4c1ba4de38cf6385a6cbce291b2b053c70647538ea638826c7ce61034a37aa6a1ce25029e382264ece9f0c2639d2649ce751c2e31f61c28c4898df0efc70b4c698dda0e4c12e4b5985fe39d2587cd7b1c6e022c99d460f81162d4c0c68021021a183c06f4955890e2552457ce3b24d6063470f810d0f2f053c6fe4753829e3802307c0f301fa06e22cad26b1c2e022c0c6810d077f053c6fb417f89a616520bcc1c9039a38949358e42819339e43dd86f30dda190475a80a38c26350a00fc06f003d00ee19a83910b6d007e00f80a3007605e406480c1022a02e429883bf0d3903260bc803b097e) (q (ReplayFast.packedGroup 6 0x210c42c87510f521df400982ad030200d404982bf031e02bc6f5403b840205fc376800f072e1bcc320803b1d6e39e475a87bb1c36184c33d8c4480771bb40bf86f30c820804240800f072e0f1401d8e811c423b74190838517f100ee100817f09020f14376800f072e00ec11684d101f2018c37686f50b8a17242a985d900ea012402392fb262a286211ec37f1c2908b600f8daf1b4e48e46e2403b878a1bb41cb86f50aae00ec2cb83bf1dd108060bf84810dda003c1cb814f003e36c47478e971cea385c74f806301f2017c0838385098a0804224822d09b6172429483ed02821ddc421879d237239340728ddd008e01dc8e4825f1cca07e411f422da7be30d2100c6f30dda3a4c3208c9d189100ee5fa8c79027e0df470a400f801e05fc24082a7070603e4116800f02fe12041c1803b1ac6112415380f900ca053c11e8eb71ca24f843dd92b70cf6037c97f8201146e0f1e0c98de0847b358c224848125360f1c9f38e811cb24ac402f925b27d208f449f80cb040203946f243c7878a358c22480f900ca39849f1893101be4bfc1008a11032637aa116c22d01f201943768391028a009c00c80df066a48f201dc6ed0de6190415380f900760f1c75b403b8dda1bcc32083c500763a0476693bb1db900ee1e286ed0de6190401d85c90a7e0cf424f867b192234c473e86051d0d127e76a8ee508d23bb201dc3c5278e00ec7744481a79e24021c1c00f02fe13441c143c79cf23ad43dd86130cf60324648817b25fe29021e1c39102890e0e26783831d6e0f14308438387063aec77483c5077f19ec57743838b2e4fa4064867b0f750cf614b832b8d9619ba153c01f0de61bb46d78db51b7a37141e2867b18fe4c9c6b18641096236e2116d2ff23c9062602391da8077165c9f4400f9c6605fc00781892372007c6d880f91c663a5c74780651d36165c4c080df00f61bb401d4189a3723a5c74d8597031211241e141898de61bb47498641193a4e7a007ce9702fe3a7c2628e7500be007c6d880f91c6601940a7929b1c9a062400780cb01ca377404480df0403011c07c806525fe01dc1988a46801f3a7c2628e7500be1db442c87df001e358c2e48e930a52107c64e8450801f1dbc42188150ed6219c3bd8e9f098a007c6d880f91cea3a6c2cb93b10306366c00793ea83131bcc376820109a2133c64e8e9b0c824e7a03ec04d052e01f20b6c0df002e01d20a7c14f05f60be473c414f96b23a3a062d2310d49007e0a78189003e0c4c1fe8389018a05b48e892750656135c307416d818a007c19e814e818b053c00f831307f24d74062816d082e069493f82a7245e4ccc1168746854f007c0a7816d022a0314045831300ce2d4c1fc83fd082e079406f84df0712062470c81cb1d5905b6062814f003e0c4c1fe838926ba474430784810656137c06040c5829e1a4400fc14f054e023c00f926b031a00bc24f80dd0781007e153808f0706062405d80c5029e007c7178e35077e38cc18783f907fa0af41ff8379006205b424f43bf8706007c71a8e2f04d20a9c901847f029e4d1c37986ed077e030405c8641078e235c6c98a5e877f062405d80c5029e0c5c26c83f907fa1aa41ff83790d5e228a153c14f054e022c0c6802d25660a9c9358383029e007c9a383bf0182164c24081a524fe48bc2ca867b058a3792240c189003e4d1c987867b26210efe0a7926b062e0f02195d26b03120cac0aa81cb1cb90cae70881c11c490a9e1c18189017603140a7801f00b638bc71a8269054e0234061830f057a0afc1fc83fd03ee4a42153c01f031202ec062814f18d20a9c719403d89be00f20c4c14f077e12041958189067b0cf408a418983120efc0a784810d220caa240c14f0c161204731432b877e023c195818d005e127c06e859886570efc1c19203029e007c02d86f30dda38bc71d8e3504d20bcc19580c1017219042648613276622e497343bf877e056c0a7831307fa0e2400f816510d106260a791d103111a4618983fd0712007c0ad8e0e877f053c37683bf0c1649ac731867d872a4daa305c0eb01d2053c00f8c3d1c550efe0a786ed077e0bbc1fe860b24d60e52305c14f003e38bc179934f1c690efe0a783bf0116063401692b30c160e0c0a7801f268e016c035867d018202e42c984c9098a1a7434a869125ee09a454b82a525e919f630584bf077e022c0c6802116a6053c98b83170cf9182e1df814f0b320c3c3058085010e3a5a305c01f268e0e0c0a783bf0b320c3c18b859301824cd42ca867b25163a022ccd26b0782053a1dfc383029e0f9400f8e351c7e38bc1df84c3098a2d5472143bf84d2007c71f8087029e016c06592e70eda31a47198859062e1e6c30583fc8707053c00f86ed061247441fe839524d64ce20a7c01f029e2c3a1a2c4bf098231ac75a433d80ce136418a88a4829f053c901808f003e22bc0a7808f067a063401792c6867b007c26693a525790cae901801f09b24af40178423247638e42338e3a829f0e0c0a7935d18d2022c0c6810d24d61d4c1c1814f26ba31a4045818d021a49ac00f934726ba0efa0a7c34507060cf400f93ab0e26022c935818d021a053c0e481791c3e136c3cb414f867a0e0c1a293ab0e26022c0c6810d24d61d4c1c193ab067a0d14389926b0dda0e5c00f934712ce053c29884c3098a12242cc414fa69a) (ReplayFast.packedGroup 6 0x1a3c6a443198806303a156cc5b18c6165c153c67b1dd107fe0078415003e07fc6de8ea91cb2101c99e8e590e7e37940da8598845b0a9c02380ef090907fe007841503fe08b418c849f055a0fb42018e4b0dda120c6b183971c220e1460744839cc2392c37986ed0c8239543098ccc87db4e2400f83ed267a36ba1f6c483267a071404180ed00be1314065876d10b21f7c00f84d10b9214a41f68da71ac64b946dc4483803e4cf46e242ad8b5e4e240e280830e7e06d415680dd0b8a17242e585290906392c73093771bae017c07380cb07da1db470888591ac61f7c9728e5489070714041840701da14c46ed81931102120a298c1c50106017c24181931bd613141f680cb1b9e1db49838859083e184c3ef8450893f003c20a849f267a007c6d59327274d127e20a873f036a127c1008e5c893f101c10085991bcd0c669c4801f1b6639dc72785311d620804756933d06310c8602f8e6c8633017c0e280831bbe0394065876d10b21f7c15680dd0b9214a41f68e191ac64baa156c08d0e7a49e415c422d801e10540ff8319045a0c842ca8063055a02240779280855b003c0ff8415045a1cfc39e82e9036a182c24f8321001e10549c484d10b8a172c156460b9c9a37742038599832628822cac01f1b8a36c46d5867b078a3b5a190c00f064108b62c9935f193107fe39e800f045a023418882b9057a081417681ff01e2008c99041ff801e08b439e808d06220ae415e820505da008c15f81ff2712071404185990b2a007c6d78dab24fa1d3c02f840724cd166600f8db30b2b03bc990449f9c9650046ed433d8e7a0ba400f8db10c1636ca190c321067908b600786ed045a3aa474b83c50722104495c840317e1121600f91d91b790a9e74b8ea90e7a500a116c00f093e46e41538595045a06248dc800f003e4c9c242422d878a003c9c481c501061cf4174822d058a039c59088cd1652165c2448e85019607f493b4595a37212c2153d1b9054d127e269800f27120714041801f082a127c6d78e751cee392c03180fb078a101c076892f18c6316c244859701963a143b485c510ca172c3c581e30322064c6fa8ddb009e01d224fc00f082a134c9c481c50106017c19085c50b92172c2eb8529055a03d424f83c503fa16542cc8047090a183c72d840309a6318c2438c57096e139c72986a308de118c72f86211ca9183e031805f09a6101c0768c63090e122462b84e70d4601dc301825f02a516662eb801f1b5636fc93e840718c6316c243848918ae0fb425b8da71b6e358c2318db88b2b003c02f83212712105426985c50b960ab424f83c50bae393c7558485080a134c631848718ae12dc2738ea30d4611bc23193ae893f134c2e285d70b9610549c48e8b1c9a3a6420380ed090a127c63184870912315c9cd84b71d26118c748449f838a020c376817b03c61e3c421876f019612249c98c4b1ac60e5a156c05f038a020c39f873d05d206d42ca83c503fa166424f860f1bae0b140738b29055a1224986460f8c164ee43a3860d809646ca305c01f1b5650046ce4599878a393c6ef8193080a282a2cac1c501063a2c6ee8e4d0326039c203848383c6287450d878f09124cba1e1c76f01950c8602f800f082a4e240e280830786120c1e284b1090a165c72e840701da318c24480cb0ede210c3e9832089630804756448381224fc424243c38e7e1cf417481b507860f14241849f0b2e3974a008de6893f316c5908407058a375a241ce4f1bbe3ab40c9859714210f0e7458ddd1c9a3a6c0c984070b2e286a1dfc01f1b6236cc6d59327078a120a19ec2011d090c861be938a854f080474d422d9bce08062cb8484814303bc9524093803601da007c00f011a0c1415e802302f202840bf8e471c5e38dc37986ed0c8238ec3098093072e31f470740a1801e023418282bd004605e400782a3014205dc9968e69008239e402f817f26a21eec75b80832756023418282bd03ee3ad420f86130126386c08381c300261d24433876b0fba032c92b80e50c1a3aea050c00f011a0c1415e8023014205e608080c9899e037a050c00f011a0c1415e8023029e1bb4049839702fe1bcc32080a11d02388476e832118f90286007808d060a0af401182b902fe032407c86ed0de6190419e8093072e006c0bc82a7014105e637686f30c8205e47448e7d1d0a3a1c2cb8605186105e637a86ed0aae05e46188c251a624fd476a41798b2e3ba46988c48819303240a7c1012501024e007808d060a024c15e40c98dda1bcc320801f1b5e37146dc93272789028694c85b6812700b401186ed078500ee98080a0801f1bcc376800f007612040e281c308023adc73c8e8f0f76386c6b1867b0c823ad4064861302fa324201dc0931c6e07240bc803b1c1d024e0e281c30802386c01dcd630079003e0a7929b003e1bb4007839702fe1204100803b012636d475b8e790f76386c07c867b070208b21c1c01f1b6a112403493e100ee012402392fb262a28da116c10700be007c6da844900d22fec619817b27c2281426d85c925f614a40a0877710861e74936825f00ed024e3768397078a024c7408e21070a2ff2049c6ed072e053c22483c5045a03e4049823d86fa08f2153c59727ca0e147424093878a24344878bf517f612242cb86770cf6122c0838e891dd23a0c0fe85c90a520fb40a087770eea))) (q (ReplayFast.packedGroup 6 0x69c0a68da0834f007c6d88db30e7a069c6ce82e9054f0b145a1403b801e05cc01d837117ce0a2c15343718076019c007926b01161bb40c6802d1bd10a9e01d935d003e36f40bbcdb102fe19ec6e24075854e3a6a01dc00f007649ac045818d16a6068c0bb8019004203f403a432d865a16da0bbc01f1b4e05446d0403b801e49ac03b81730dda0e5c039801f007635ec6da8eb71cf239440de808706e2097c14882971cd23af40fc83bf05464d341828177067e039406293ab0f764d443038152877f3a3c33d817f0f750dc600f83711b6909de13b85b68077003c93586ed072e00ec07c833d23b10dc619e80f925110cf6024808b0e7e4cda13bc48704ee0dfc60c432d890e3062156c04b239109de70a8e11080a0df45ff407780ba017c70a403b82e601cc935801f1b5e36f46d58da700be0bfc04381bf070a05fc6e284c50cf636c49a6932d05ae0afc6d68d9d01ca010401d84871869003e00f873d001e4d7403b8e371c7e36a4719848103fe38ec26082ad1c6a09dc1968287082238b4173840305822d0a196c01f067a36a213bce3503fe38ec0308e3726ba38cc17d801f1b524a6c71581bf01da101c13b825f050e4cfc9334277a6ba38dc71581bf1c660bec71a80ed080e105400f8da9257e38d40ff8e3b00c20c549ae8e3325361cf471682e70582294c19682770c463912156c077001e4d74116c17f090101de007935d003e1b9c376873d00ee08b46da8eb71d1e0ab475083bf051e0a1c39484111cd20b9c1b882c10802165c8dc8eba88032be45af83ad16690efe116800f00ee0ab400f8db5067b019c208849e855b007c1c18db4845b01dc007935d0dce1bb439e822d067a0f1420083bf051e0a1c394841105ce128c8dc82ac89473aa42588e6e855b1b9c1b883c509460ab473884b188060b0458d44a39d5a0ab62cb82ac880301dc0078067077e100424fd1e525f648f2200c22d08210efe03b800f26ba46e424f433d801e4d74116835b038a01dc94d801f0e7a36c47458e97067a097c143841105ce100c0c48ddd0e8e039c5bb8b3511a21224933433d845a003c9ae80770822007c6d8833d25f6479219ec01f26ba36c407b92c4845b003c03b817f045a0cf41c1c28b01fa019c03d433d803e36f49f38dc4845b01dc07e800f26ba019c00f8db105162d74007935d1bba007c6d88e9700ee1cfc373873d067a39941b8822d00924bec0268df71d2212f40cb836d0946279a19ec28b00ce4b72156cc5b19020eb45c6422d851603f49624077801e4d7494d8067003e1cf4156822d1b6a3adc7508e8f067a1eec33d80fb070601dc024804b008e4bec1738747262a27621c1c7bb26ba3a3c750801f1b6a1cf414782870d9a3af473482e70d620b045b9433d9d42394407681bb003e36d49ae835b062a07fc1a28eb500c2134c35486af0d7e3af42328eb3009a46ec12f8287276908b61568415001e4d7400f833d1b7a08b472c433d801e0ab420a833d070610041e283bf01f6019c03a4485840608c2200c0fb038a10549ae835b2536019c39e8e8b1d3e393426280ed080e1004023807704be0a3c14386cd1d3a1ac44a493b48803393439f81b50b3237721c1c00f055a105419e81c526ba0d6c94d8067062a07fc26980fb0d521abc35f8383078a46c41dfc73f0e7a012402392fb009a4c5425e8a11142a121c50643839d1639349c98e931d3a03b403080cb0ed221943d9937d04be09dc94e8e64867b4d7400f8db11b6636ac1df833d078a1654203831509be07fc6318c5b0d5236e424386bf18ae370c25b84651b6d0ab60078067003e1bcc3768307055a05fc1c184011b690e0e0bf82ad001e0c1c033801f0de61bb41c18dbd08030a2c25884010d9618dc12b801b23750e0e00782ad02fe0e0c145830700ce12c407c828b060e12143658400896303e403b80171bb1121603386f30dda18dc0498256880303e4145830708260d5a1c1d35d003e37149f38db0855b003c9ae929b00ce007c20082ad1b6a3adc7478e511d760a2c07c84c30b2e05fc3dd93810cf625dc1c18eb512ea1fb4433876b019603945ae8de0855b003c9ae82ad1cb23a5c1e28413080a319a156c00f26ba05fc20984851cba3a6c1e28405055912162cb93e91c9a101465a41ff89ba31aa007c1ff1c5e003c71b8e350dda1044298432389124e9a100c08d235107fe00781ff0646104400f82011b690f1e02691b2864707fc0078eb71ca20c8c1e391b702de1f6a1e3ce510376020c75080ed1cf2017c179935101961da443287b30f76105475b801f1b6a3aec2cb80fb090a471c1e38e6903f2102c0a9832f0d1e32ca242c7bb1d421cf43668ebd0d623542191cea11ca203b40dd84151cf20bcc02f80830816099c2588ebb0646032c2608eb509be1212191c4df01da0bcc3b488650f660cbc35783230d520c4474744b18106130c2cb92671286316c65982bf054a46a474744858b8a1f6c6b181591c350f1e00f8db500c6097c1308077009639a2191c76d10b21e6c3b488650f16137c07681bb003e36d419185c50b964cf41e381e286470bcc02f86af06461a8c3018b44840303dc03192fd03d907fe0ff91b9001e1bb424282011d520e4495c83188403121400786ed0962080474285318722100c1be8c0e893f007c6d8932727d11216007841089070b34073926687db) (q (ReplayFast.packedGroup 6 0xd6e7fc819720710d1617a8344847b07f4042805f05ea0f1415987a710b21e6c1be823c868b03b42038326867b0abc3d287ab10ce205c3da8767064e02741ff8ac8865b0b141608ffa82ff02140e283c502fe0602191c41123c90c6617a9113219a02140e283c504ee43a407683251ffa0b140c982b10f56205c3b3878106310b5e96987a484ef01940a2801900ca479a01ec03d04ee44848a990d9227a427c16b815721dd0b5e0fe808305e6017c16b9005058a0abc3d388590f360e0411e42d783fa0bcc02f838104ce49b43cd88590f4e05441579055057e497213bc27721aa445c89b909b010607141e282ff03fa0e1415982a78f4a219c3e783f084ef0bd499e82d704ee434c84b9001010607140838385054e442496f815721d50a9e073805f00c607e41308041047e1e7c40b87710eaa1de40658013028210642278529235e451a13bc2f5010a07f4153827720e10c6604e800103010a9e0fe808500be0bd41c28319070a07f4042805f05ea0f1415382b286333fbc16282af054f0a9c3d342d785ea444c866908b1ffa02140e283c5020e0b1415887ab102e1e040c08193032e43a49619042854f21643cd823c84ef0f1415987a710b21e6c02f82f500e608f6133926c845b0084017845a83ff021404482b3056207ec15f92ab2209069e2f184f2834b01a4230417f856605de580877e807b00f40bb807302fe3d9c0ad908a831b205c3ea417f812605fc7c0815b213505fe20180a1212e056c7bb40a185fe017c0e2938b014249b2049c267012505de7c5815b213d0316201913681470bfc0e283c524da0fc4050c79b10b21f42049c26d1f0101de201840521d901ce1be837f211500f679d815b20e100ee00786ed007649ac33e403b801e0c241fe800f0612239c1fc803b01f200f404680c325820cec049403d8076003c8e8873f00e606d401e89011a9e32640bd8a4a80e7003c376839511ce0284007830901f2011c94c83f8807b003c376839511ce4744184873f0de606d40398d63007a190406084810cf639d47268ddd1d26064c309888f029d01ce116800f23a201cc726867b02fe235203ac7d70fe501ce007803b06121bb41fc86f300e601d41a48297018a18e406083ed1aa101d600788e7007603e439f91d1036a1cf403a92d5262a284415289d5055a0baa03ace751bba064c4e0826f04c63a748e38e6480e7165c0bf80748077003c18483f923a2007c39f8da91b5636bc01d932d05ae030c6d681b51b3a0cec1318193139500ee007830911ce00ec039808902fe053c00780c1003e36bc18486f30dda4c9c0bc8db90c82028a039c00f23a2007c6d58da906121cfc0da8d9d00e6064c9938891029d01ce00f8dab12021cfc0da8d9d032628da01dc01f02ed003e039803b1d521044376800f24d60e4c710937b06323ada039c00f02e61bb4935839300e600ec045801f010e01dc0d28b53031a063c0d1802d0042069c6bd8db51d4237846fd805d01ee039c01f823d26ba3a3c33d82c50f76027418a81ff068a1d9406f825d1d6a216426f86030fbe495c75d423d801e01dc0d281a71bc22d4c0d18dfb007e05cc6bd805d00763a8400f8db501160634016818f010e1bb493583930e7a39e41c08267047a09dc747934d057a4cc418882950f761b3475e86b118a509de17980e724da0b14957423d834e003c00f82a71b69069e03b800f034a1bb493583930076104439e83bf034e4d74174823d04ee0c8c143874706fe2c62191c00f007601dc1df82a78116063400c91ba84ef003c935803b00ee05cc376839300e6069c9ae83bf01ee022c0c680210b260c54990423d8e7a4d741748e191b9e385c20182a6834f003c0b986ed24d60e4c039803b082201dc1df81a50e7e1cf411e833d065901de043800f02e61bb4935839300e600ec20881a70646097c03b8d7b1ca23a8402e81bd04ee39e49ae828706b63a3c734867b05821eec1a292c884ef102c0b98d7b037a0174043807307020bcc6028bf109124b2415f82a5269a3a3a03bc32304be003c01d81a7010e05cc376926b072601cc20885b7091201dc9ae828706b609dc91d835b02e61bb4935839300e6104408692ad093e072402e837f082909de043926b1c223864200840706e101de00786ed24d60e4c01d84110646069c13b8076893f05446f8441581da101c9338bf1054a05346fb433d878e12f213bd26b02e601cc13b833d01161cfc3738b53031a00b408681b906e602b411a4323801e00ec0d3800f067a018c045873f16a60634086923f0371069e376926b07261044045801f1b6a36cc6d3832308060dfc0d38a81183a099c6d74077882a49ac3768397010e097c0b987cb0b6e1224245926b00ee4e24200808b031a040c086849f1c9639246f8838503f2011411f801317061e7a24fc08b031a04340e4938924d601dc24f80ed080e499c15f934d029a4c4c1608df6893f05346fc4401a4d6384470c8e13037e03b42039267057e0b049a68e168647021c12f81730f9649ac00f8db51b66369c1df82f500ba072420a927d1b56069c203934d057e0c8c93343bf810e2d4c0d1818f034a49ac00f8db31b4e265c6ce8da105ea01740e4803f077e02743b188670ed6032c26191b91b810efe00f82bf058a4d346d84371a6ba01844a38e1f03fe19da0d3d26b003e36cc6d38dab080e) (ReplayFast.packedGroup 6 0xe617880388f9b020496d44838102120a0a9c05f02a51f2e02f8a428f9301a48f947c3809247620bfc2fb02fd028e02f80a28f7702149ad47b585ea4df23d8c08712e916f626585bc8f57018494f47a58986495a3d1c5ad24091e7e02a91fc82f301a40bc479b85f2352a3cbc01f264d1e5606892828f27007c8e146838e661a0a340c7330d0119fe399867e8b3f1cd42cf459b8e6a166a2fec6fd0bf917fe37e85fe847f017c11f42af810a0aba0c1c0830305061e0418186813b020404e448f810e123a228c06108a106160418184848b017c122424180be0902121c05f0485050602e8140891b021c2464491810e124204fc081013d0dbe380836e8a231bfc28845158dfe1452289c6ff0a25143e37f850e856702141594493810e124a1e4c7370791168639a85a0879f1cdc1e743cd8e6e0f321e5c7370795143637f850c85630214158479187b64652300c6fd0c0117e637e85f88bf71bf42fd478f90be20ca3c4c85f10151e1e42f87e88f07217c414478190da1e0a3bfc8590f911df642c87948ef721949de47778fb21f323bac7d90f851dc63ec87b08edf1f643c4476d904620823b5c82310191da641188048ecf208c3fd476590461faa3b1c8230f0d1d56428883c8ea721443fc475190a220aa349c8770d251d3e43b88368e9b21dc41847498fae211a3a3c7d710691cee40b88448e5b210c40a472990ce1e4a389c8750e751b9e439873a8dc721c439d469d90ae1b8a349c8550dc51a461e281c505f60faa33ec05f11350e1e267838686eb019c1ba459d8e6a167233bc71924590ade04682b689eb023427a46118e06477a307c069235d182e07d91bc8b6f03fc8e740b7811202da059c0890165095603382548933023c24c449d811e127212ec06704b90966033825884af019c12b425b80ce096a15ec08d05790ad604682b48573023415c42bb811a0aea290c7050a41116e034845a829701940a5407b80c601ea058c089016102be04480ae816b022405a414980ca05220a3c065028d149e38285268a471c14291451f8e0a147a292c7050a490dde38383768b331c0c39445958e061cb20c5c08b03151176034845c88bf01a422f445980d2116201dc47f0075164e21491e88a6301348ed44b780ce466a258c01f1b89128e00f8dc0893f007c6df4481803e36f2230c01f1b71113e00f8db68897007c6d94401803e36c21f6c01f1b5d0fa600f8dac86e7007c6d54325803e369a11ec01f1b41060600f8d9c82ef007c6d44167803e36d20a2c01f1b85046600f8d8a818b06a418c407789721d1201ec3172641004e01e80772242454c86c913d05e6020c0fe801321de03b40629005058a099c2058038818b004c877832502d63e2a01cc7a3055d004e89e81fd21b2020c8a982f324e24154009900501ce0b1401f81972685004e938905521b203147c59153227a01940a58013038e45c429f816722dd004e01c826901d604140fe808305e6017c0b3916f0a8614fc8b5801322e10316078924480ef00f403b80c5047a04647bb9271019705948244013898e032c0a9876b10ce1d242258012823349c417a8065010a05dc81690cd1e763fbc01c805f03fa03ac13482c5055e1e9c3d287ab10b2219c40b879b0f6a1d9c9368327013a04641f48145005e10020bbc08524e20bd40e283c502ee07f415987a710b2113a0bbc0851ffa410c1628105032e0ac40bb8180818b01dc062823da1aa445c0b0d13701060f1417f81fd0479031603b803d02c2434c7bb80c5064705ac87540c5a226031403281450216412400c814b01e209a402f81c501060bd4191816722990c8e07580890a8614fc8a3914f098e499c15f80b308ce12dc8a1416180ee00f41918160847b0acc3d3885907d905860b0823d1e760aae0b590c4847b01941b982ab04790dce17a808503fa0f1415987a510ce1dac3d388590f361d340e2805f020a05fc0c88f4701d609a401c80cb168a004c25f86030832112c22d90f6847b0bd404281fd078a0acc3d288670f6a1dac3d388590f36071402f80651e2e40e40758269080e032c5a2937d097e180c357869320c61aac068823d028905860328f6721d205841559042864701dc01e83730645113e17a83ed8f36017c1be809324d90dce0fe808505ea01940a2814b005a0064017810302160fb471e8f3b205a03ac1348039082a10041578373057e0b0411a90c6882b0734871854b0a7e437423590e0880307f402f80850f4e1e9442c88670e9a1e6c3b58013168a032c2258603097e116c86e43ed81e202241e2817f031e02c405781ef0d1216943a287070e0a37fc5158b94864701dc01e8f67219a03c403281450216410c1df827d06450efe1ff81f502ce0dc62f1912c8647040c00c83c5038a03ac02d8e7f01e2021417a8319031e06043bd88670ed61ed4065832f02ce12fc35781a722590c660788089016202bc8d281ee847b040c00c83c5010a0bd404482b302fe1e940c78867015e1ed43c84077807a08f486a8077222d09de032814480ef44dc17f808303fa0f1415987a510ce1f3c0e2827706fa01dc9c5427780ca0c8c0a2818f020605fa11ec03d063208f413b90eb00ca058c0a2810b20910d1601a804b2212098416692da847b0bd404281fd04ee0c9411e8fef218a0b1415787a510ce1ed4133834486b70d6c0c981911f99)))) (q (q (ReplayFast.packedGroup 6 0x17c17c8083003e3e04049816b02e2056c0b290ed22b6426c82780c524e2042c801837926ce051c071867d22ba150c41c81c70ec2455a00fd117102e445c00f80e1008643b40b187c3209d010e070913705f24cf4021401fa22e44dc0fe808305f24cf4801801f21da06ec0b1816f02ae064c827915b213601040859367221a051c8ae80790a86457c8ab8609098e054a00fd11705f2007c8ed482180ca00f240bc25f04c64afc88647a78c06116a1c5c147005e1162021d003078e455402192c323b2413c025910d01970b24065401f8092012c827910d0027065c02040038026000c02f82f3003e3a5474b90d30106099c3d38f7701d605c40ad8165229a425c824927102160de41c5814726ce150c8a79147038e131c7138839047e07e423391092286015428e87d3868a11123d3c26721a6020c179805f0f4e43ac07681bb02c605bc0ab9049229a425c085814704ee4d9c2a18379229e451c2638e270f9620e4304823f22a207e403c91088f4f062480080f704ce1e9c84b87d301ee0de440ac277003247623d3c151258641221e4c75f07910b8e1c586f880730bcc30386b10d2d00de18b91e2803f000c179808503fa007c16280e7055e1e9c6a2826700720e8433e401f800600dc7f7826705c6007c0b5933d1e750b8e71e8e3f01e20314816816525d23cea01bc08500060bcc02f803701da06ec40a826702de055c0b190111fbe3f340858277028e4d9c1bc8543202619f4171900a902b00dc001933d02d606ec076808505e6017c133816f02ae058c7d28f2f1e2e042c13b814726ce0de42a18fa70cfa0b8c7cd404185920102406c35d0791202e2d48520800743340019112900b152c22c47f9899e13ba3efc6c50e891f5e210853d08b11f360188442803f007c862476ba3d608c219ec7030e89011617986070d6247ec12040378006099c00fc00305e20114075832d01fe007c0228003067a03ac0fe805f05e2021401b817102b640447ef927102160de40a393670cfa150c80988390ed6402a19ec00303fa011401b801f0f9900de07582f1010a0b1401b833c8f9b05947e6474b83ea1f7c0f6401f808a03ac00182f1003e0cb604281652072017c0b8815b21f241f40858277028e4d9c1bc854321f619f487b8319838e0b8e41c8760803f0114075800303fa021407887cd02ca007a03bd1eb0469007e07880eb02e2202c82f90410e96007c6ff8051063206b407880eb03fa02141ff80770071011600181fd05e2021417180451ff20b1407387f8808b0cb407080e71dfa1f547fd804525863f32196c1fd05e2021419687d71df90cb607b87d506591f5e16287f8865b07f417887d7065a2012171c2e3267a3d1a405c1fd05e20b0410d8805855e0e843fdc17f0f4d0b8e0788189090236ec0628f17008a3d5c0288319035a0b8c3a24077857e01dc05947f9855e00e43d38d45074208fa171c2e30fe712e405947ed81c247623f5c3170fd3137406f47df8b4e06da3ebc085043600e41628ffa8f9b49740d482bf00720ffc0f647a985e2475c157476b838e1d862638e2683ff00b491182348007000c0ff87a886e31dac34e41ff84fe09cc89780792209000e0ff90e9000605ac7b3400383fe43a4076933d1ffa064c20582c505e202143e680030071010602081fb013a4c94157421b810a0b040fd803883ff0bc40ff8ffd058a039c10d87a904be03dc9689043032e00fc04e876126120abc0fd9105054f012c944421b9ffa086c882837120864b7c15343719ffa4b0c7b3821b220a01543eb83ff01fe07d40b883708faf00dc07382c505e21f340c7817102b644b4845810b23aa051c2bf877d81fe07ba10dc0e7058a0bc4042804103f60abc01c87a70efa0eac10d47a984fa3d9a1a2c427084a1be2153c1651ecd07fe99e8f671d0239fc0b280c52085011617882c1008a032e0fd836d055e086c3be87a68027003c009837903fe032c8a990d5226e0bec1e281c503fa0a9c1594161832e0412065c0cb03fe1ea40b0913d21d60d140b58f76868b4004875840721a6064c073808305e60d148d947a983fe099c007801303fe0584065900106f21f5c3d447db8bc61f6607f84ee8f530e3c7bb81652092042c3d447d781ee1f4e3e991090fab012c8ec47d381ce0bcc02081f9059a08fc3cc928d260a1ecc04e8327031e0ffc8f2416183fe0bcc065800f00260de40fe81611fde0b143e982ae82c307f417981610fa71e9c6a28267047d05fe6a2867c82c30acc15783c5058a4012065c1ff267a032c8a9816121a9032e99e817f1eee0c8c74a800f0196031602780c482ff07fc99e800f002605fc3e98f8b02d643ba3e9c1fd05e60de43e982691e8e3cec20383c50d221f3e1598b5b0f9d1f4e0fe82f306f219f43cc879d16b64dd415983c5218a101c0df83ee8f53051c390839082ff07f4179837902fe3e2c134867d0f322d6c15782bf24ba0ac60b2905482ff0de404981fd05e619f43cc8b5b05660abc1e282bf1e7649740b2902c820b04140bf41ff801e004c1bc90cd2242444c88b83c505f607fc7fe82c505621ea49ba84030d2107fe8909113001e004c1bc933d1ece07fc1dfc16b21d107fe86681c5078a07fc1df81a920850efe86683c5038a0efc0ffc0f105f607b40ff83ff07d71ea49ba83ea877f433408280f105f60f140c783bf26c5) (q (ReplayFast.packedGroup 6 0x209c3ac86d90bf52d66815819b1fd52d560c881931f8d2d16186820904ad2cd61428484961f0c1c101828504ad2ab655a843715590f2615283c8841b083437c4b019022206c2e74af98bb2171a577c4c5083e184c2284ac985fe07349784ac789ba117a523c02f140a467c0994a4194823e1c136911c948703dc1534a4184fe099c13e8f6c9457019451545bb8b4e15fc27f85ba946f17ac2ff415d9f9e05747dc4a2b80d2153a246c5970919286e319825c8d3319ec34c4a11811a0c3c06f4a0d80b200ca502c5ef13ab1c7c37c49c186821a2405482e8932f0bc419382d726ad25de17881fb05820aba4bac0dd01a6259e12b801b2511235e26a88d686b303cc059435186b203441a849498b5a02b40dc49478ec2105a4a1c3d9173524fe5cd83df165d24be2f485fa8ab713e42ad850e921f1d34412490d904e17ea480c5a30e89239e2d1851e827304340c541358272006409a47818f02206a46bc42908b5235628f86f1242920ee3c1883a888f084490044418882007422348cd8dc622e63ad86b8915f03d405948a58ed21b9a451c7192429226e3ff88270bf21b7428648918e42155a447c721072522061a486cc90ef13fc29148738dc61d54341486d89fe1482434c7070e89219e0f4841290cb206c2e6485f9002143a42cc349082d215618783f8908f1dbc3894831844a4802411c1e10ba91fb609585248f9f1b943a241e783ce037a3d4c5690e4918be1a184168c5304b41bb41df86761042039c1df00e60e0489045bb825a148220ac05f0fc64bb441c92f1001209021f8c087098a1dea1f5c08901e2037a1dfc5ad014e037c04481b486b7014c058432d878a0fc20f9c0ff03e50c8e07f92808557169c0dc4047808e02c20efc073213d0626088827682c31a2425e410585264dba021c30900860d4a03ec0f900f9010608681a30315007e911822e80270b040fd87a88007000c009801f1eee0c8c00f8f7702e2056c0b2914d212e412408581470a86451c07e8e971d2a11b4233915122861b2c2f184ed03de00fe2d68874803f03e400f90eb02c6215200fd2c301f241240b48151229a425c2f191db003e477400c807b03ea09dc0a3829706921c842cc81b709da16a42c84013802601bc00980e1007e010479d90c501ca4ba47f74041807e004c05f80bb01c205840018041020a3d1c1f580e503be0c240ab8efd10d23cbc044806502161d8413b81471f4e0de4294867d0f3a1cb42dd41058fda004a020c2f9077e0ab4070807b23b2097c0238867020a0394436403f807e01049618f3a8083010401fc16105f2000c1558f3b205a0ab48638263007e0622155c01301c2058400191d105f20fac15691db008e01ec12f88648083058400191d125860faa009c01300820aac020801302c20be4136816b06590c66314862f0df101060098161000603f40208165205a0c640fa85e302e2438218cc2f900be021420690d904da05c40ad837d21c241c433e810b10724d9c0a390e3082a150c71384c721b90106001801302c2010418c9359000605840098041063203f40fa85e306b605c48b7431985f207f402f8085081a1f3c136817102b645bc84f810b24e2051c9b383790a8645c433e831922d51b0e2f986f886b709b41ad42b18b5248aa020d1d105f221cc158401382c20be40fe805f010a000c00980411e763d1c0dd83bf02020fac0b7815706123e94797810b26ce09dc0a38fa706f2150c7cd84c726c2389c5ad8839055e19f43d582bf04be3eac36183528ff716ac3a243bf9e8e058c78b4041800603e40b087c300810d6e17c87fa8083010486281632059010615680f905f24ba41ad8105008241040b190e4820b3f340b18ff88027058417c81fd000603f400992c309023cec6dd883103da07d40c781a91dfa471402086c91eae0b7c1f5830906a9004e07e81fd00263cec78b83bf031e041420681f50bc605a47d243bf81fa208c1f5401385f20ab4009902d218e0efc0c78041031306247f743bf82d243842f191dc80270ab407e83bf002610340fa85e125d206da009c18900250fae17c81fd1f1621641e281c506fa0ed41f54831881a3e2c3e7c3c50f9e20c21dfc2ad01fa0efc411801385f2219442f8847200a004c887484783fa098c42343bf81fa4ba20b0c1611ece21dc1df442b885a10ac37c4877800603f40b08f671d0239fc0b2904302e2056c896908b0216051c2a1912908ce11b4893912f0bc61b2c0f784ed035621d625a874482c3000c07c87c302c11d2e07c87c282c3410c0b0816321d1058600182ad220a410c86681fb01f2007c7fe8161224210343a5487384da1fea438c4cf08b51fb602487ec8fe70b843f9486d9ff200fc872486984be098c1378f5726e23ea2433d03901ca3f32432c7fb20aa401401f910e8ff707f43fd41059f16041478b485f84c6410242cc1fd1f161fee1e2837d0ff60aca42bc4dd08b521563e1904890a304049c848479ff6058482041ad835a1d12422c01723b1210e18586c106a520f612f9288906f0df433e483580ca037a1f5c3eb056520ce364874483e7176c0f9483187fe1a441bc927100e520ae36584f2905316a43a24823881a07b240bc68705d51d86184814e81c7480409c40cb81f2476201fc03f0195024e294814680871a143a2401f81f24ba2001c003222e435489b8ea91d4e) (ReplayFast.packedGroup 6 0x1a42a780db019e1c5c38d872f105622ac33584f2915722ac45088b7089a23ea415c0db019e019c136827d1056446a659c0db1146171a63fc15f1e450d8e63f836299270aa46498163193b055c7814c9380ca0aa40318c839e46054478342a982d605940ad901882830914154814098ff036c2e2436386c6018c251870301b6033c277882918df036c06784f3114f1a14277436380c6128c38185890e3216641b180cf01b613cc27787a30fbd0d8e2c487190b320194034855700ce1bdc63780db019e0d8c27986cb0c8219ac20b88a704da01940318f3302ae3d2a637c06700ca018c7b5815b211d23ee034806700ca42c41c0912a91b71c6c2cc48c791f6231c109821711b530c61a1823097ff2ffc1ce83a511392ffe45083af11d922c603380650729229e0128015088a01a403388b1115222cc45b88a70872078487a90e70c2643ca488c9110872246a513c067144e09f413c9102944f019c0318f5f04e63d3a1b8c71106e214d21b1c0db019e0d8a4c2c29700f52606179815292e707e44b8c301048125be8f8845a92cb0c4c98141878b2e061a4b1c1c3020e05024acc505085e1be24abc2f9048925560e48140925b1c1c8e94921836a4c5c15549198dc61d5433f4917922e046c08f8a26922f27c408e8bb891f7245c459821311f5245e10c82151139244e0328147004e037a47ec70b0e4923e627f87210df123ae21c88d38bd617e2465c4370cb217e245ac56b0caa221e21c889a8a171b7428585fe90f70f8c43d4885836a06cc02780b28ecf17e42528767105921ee04d84a98dc61d4c254475f8e421532244c16b02e217521e6c689015a0ba21b0c66f0b3101fe044808d067608941724073928224b4039807f11d6222c44c836101aa26040bd83fd079a0a944d743cd811a022c864837d21a1067e08e8c4480ff01cc496807f12fa23941ea888b112e0d7c0bd875f135505361ce890680e701fc4db892d01ae03341e6814d091201cc38c8599033e13ba43cc2150c0101ce49683cd00e60534244873711a625944ab83d50ade21e427d896290f31bfc044808b243e1b9c0e787690362045c28744898112022c2d58677036e04b41ce88f8829b01cc1e68361125a2f9c2448677029a2212244c3cd01ae033424488850e3216640f784f30b831b2c20b448986c224b45f380d5019a009c00b81ef02660ff447e414d81ae022c4b185c1091101ce1e6892d17ce03340158027002e21e403988cb029a25c444389630cee25640f78133088a25cc0ec811d087240da0a6c361011e022c04680030b32033401380170b2e244c0f78133116a21ec0a68377082e0a4c00f48b58116022448c8c31070222d480b4913819a005c045867712ca22140f791d903b2122c1c090be91970334046808b1196244c33b88d312ca22140f782a502f60764860491386c2033401380170116244c43d817b03de04cc8ec848b070230c2489c2a5019a009c00b81ef02662ffc44c48cb819a009c00b88d912c619dc0f7813318dd01ce46585ad06c224b45f380d5011e0ff403989af12aa2602465c3cd10f216643818c6b0e8a232c5c148ef8bd21bf48d548cb81aa1b1c63f48798e3225ba1e6c879079a24b20cfc5ad033d0f36294836117ce035c06a83fd0b8e0f321b0c0d5005209741b0887f8e2e16621e6c08d01160f3443f83c5027e426243fd0a30702448a43cc9810b622612245d06b02d63c82244c17b079b41cc1c090ce86c71afc279436181aa00a412a866904b9067e06b80cd011e02240158017088a12f436284f281330d4c20b40958b06228a03fcbe71196067c48983a710fe245c0bd887907aa1bec39b808f011201fc046808b0e261dc43bb83b311de111c49082a51fd20f3c869906f079a0b3c04a809906c60d84244848b05ea072491a4bf1887617e248ccfd707023f9a489c88b074e24623b7c7690a191a763b4869c833f232c0cf83a70b960f5437d873710fe1dbc5f889130dce1da43b68089011617540e781b1022e316c48b476f8112022c2d581b7025a0ecc477419f91960f5437d873717ce0e9c389876f122e05ec0c785cb019a022c0f781d9033e05448354c7f87fa1042465c3a711952d5622284bc91fb2ffc5aa83c511f931f63a887c098d3022404683431839222e044808b18d121f62d1857f10d91cee262869b0e76389a0a6c87d057e005c014808b046a222c10c9025217a05348364c33a05e064c7df48fd8112022c6198b54916b066c835489f913e084c10c88b4913f227c10a88fc8ebf0a943af4c798bd617ea637c88712f20a945ffc08d17fe31bc0c98197206531be5ff8089011a3f0c0c88ff498d7035404783fd001d31a62d381e90369166e243859a98b715bc625c4fb0a1d220e441811d023623d2441c87d023e220a622c4f90abe143a61ec2a5090e44f484b8385222530ce6188385202e41ac0cd8fd68c33186437c4c318112022c85f902703363f9a612c6e30eb61aca3afc737011a022c1e78e310ebd307634382e8909f213c3714c058dc61d442fc4bff811202340458fe92182066c8144bf9925a0f9c4a743c98e6e0f541e44b59844a0baa5aac08901162d645aa9035032e3fda5accb5921852fd6156841697e3244c2b6891897cf009c13b475d8eba143a5c1c0d7019a13ca42fc85f10dd2dde452850c96e71bec392885b16bb))) (q (ReplayFast.packedGroup 6 0xc7c18e8a9ca053141437c5019899a126a809d0110a1d213e18f884ea023045c91148538eda214a029c053036d21263a68848a01713ec243856b086a14342528753100540160d981b701e202ca801c391071e1c840a34ffd8daa2dda779c7331de5373e2bd8d0a9b8b37142b5857b1b9e34026e2cdc50ae23ff26e2cdc519f93ff62ae8d289ff7018c033829e8b3f173440c859e9fef18f431b824d0d513fd609692229fdf2f442d88bca9fd712542794fe994d60f6c5274bc78af615a45e34fdf81e60d4a7ebc08b011206da7d5c39d075e2a027d3c1f503693e1e1d58f869f23480c76c4f8787660e746064f818e6a1ccc6a64e779cee12f27bbc43100653d5e90b880f23413cee1cf892a9e6f0e744934f218c8621fa432c5b110ca4662751c5791d453c1e26984f29dfb18f431c8ef589ba1162779c7351a9d184633486109dd308641ef91ee9dcb108c24e4e5989fe39626b5c65d0cb235aa76ec70f189d3b6613b8556962b0e9c58a4ed78d0a0cf276ac33705313b4e10c821714b539662c08e588dbf1efc36f836e9da30f7c5bd4ecf8e3e17c437c4ecd8e3a163a72dc3b31cb53b2637b86f11d910e8e1d18bac93af0f841ef89d69d97469c3924ec984a2190260bc39d182d3b1638e86f89d8308645a74ebd88723aee475876f8ede20b2691c4fb09f2348a75bc56b08721432735c4391cd53aae2668eaa9d630edc5d64ead8876226a748c24f1d213aae273849a9d133a244164a65842e2992754c71b07213a9e2bd8d069a0b15dc6824ea586921042751c1e11b713a8638f839496ef1bfc5bb4c458dfe311437346e18dc20dba622c76918893a7e38d8e969d37047428a4e958e3e3a5274cc65911d53a5e33585989d2b19942cc4e9387c62c1a748c71f07213a3e08b8e889d1701440584e898ed21452217c42f0be53a1e2c8875e914b229428a44998852135424c4e858e6617ac95449198e6617ac48c4e838b5212ac266851f0a024af26ffcdff0a9d3a0638b86409cff19843278ad29cfb1c743204e7b8e1a1c3c6164e79874e2e1a73bc4cd257939d601792bc8fdb16a421f87ec9ce70f4c6324e7183d22482432c81110c939be1e98c669cdb00741194e6987563362732c33b05d9398e28280329cc300bc00e81369cbf1b4c3924e5d89e603fc0da4e5b876e2e9a712c3d307c228624face2513e9396638c854c8a2710e42894e558ed220b2729c6f70dde1532728c65d0e491b86370850e9c9f03fc2794e4d8eda1752725c4d90d5139264ac92bc9c8f211c0d04e4388721802720c10106ad0ea61d48399151d38fe2cc872f0e32162271ec5070df138ee08583949c73141c0a188909c6f10e444d885a9c6b01642224819901e206268bc68f1a2d38ce22686148d3b17b4388835d0d3938c6392870d179538be21c92069c5b11643204e2b93f60f745d64a1387a60f8450948738e6621ca714c1dd1b7138961e983e1142920ee41d85fa9c470f841ec8a209c43216c3924e1f8ac233fa70ec3430821283e1e983e1141d2e5618886a887470e8c5c349f5972a0f5c4fa49218b4e24820ffc10b03fd2b2602f8ac89c3703b494a432d85f60cb2022c26b0089386607d87c29b530f5c9134da79b4e36a20c3c1c7030d23e638288f89c2f0c247624105820204123ddc2fb0f751ed607687b48f6313043d845bd839a16f23d5c2fd0f551e9603087a49c2b19144974a1b862a286a3f9c0f50fe51e5607987949c270364032802501b64af403383c1001d1ba630e86e8915716044554e118cce116a707c31101bd135e26b849a8faf136c3eb4e0d84320b42622c11f1889382635c81cf0636105a46ac74311a938062c292149bff1d7c9384dfd8cd221fa6fdc6430b3137e621b85f89bef0c1c12d4df5840609626f8c285249d255e0fe89569bdf28cc1eb8c7a9bdb10ec51b4deb8b4614826f4c7110e1a36026f3c1691e05379632a864d0cba359a6f1c65f0cba2b6267ac43719e903be0fc82ff047d011e07780469bc308141184ddf80e22bb26eec5f10065376e210860e9bb3188442b42b784120ada6ebc2ff06fa1f2a6cbc0f700f50d3e07e81ed03ea0d3c1ab85a71b2d1a96101825c8d471a8c06e86a48dd31bbc37486f30dee0a34105830704ad374678c815b2039373e2af85651b8b15a46844dc3809a47624c2c0f9130925c630989709b83036c06c86850d4d36fe2d485249b7b13ec2864dbb903617526cac1f91b2936e690e85d48bbb17743a24db78b5621b26dac5910b1e36ce2d484ff0a4936c636286749b5f0a948bc4dad88ce42a26d5c46908de3e426d4cda922fa11d48bf4da988e211cc8c64da788ce11b423591829b4307f40a949a785f2269a6cec0db019e12d46bd84f09b373e842318f969b2f1a1c3a24d9584c226026c9c03b0901364637b86ef0aa5363e38391ac8c7f1b1c33a463b8c7e1bbc31d4d8d8b5221b26c5cfbd037a3ee26bdc025002a1a142214d639ac63c1c77781931e09358e6b18ef5032e3cda6b1c19b03223bca6a5c2190c01350e1b685fc9a6317a42fc4c9380ca018c6494d21804a00542224cb38e32166247dc11f0a2922de38d88b091571c64034806509fe154a415c06900ca018c7d68f330a5a3e7a1b1c36300d2019c03280631966153c4158fad1e663dac7cf83810a5a488448a482b86c648541b18cb300ca) (q (ReplayFast.packedGroup 6 0x9c00c802f09d2110a950c2c505e20c9a94fd29f082d2d4e5a98176a53f1d1425a92a0a53b4a7494f84b50e7a168c0e7851d0bca13443828417254320cc08084f0a53f168c9498193253a063c382813902ee1d1294ed29310fa4a7294ac01925294a760cd819319393c1611e8744993b05ac64e92831e094a6e0b18c9ca02f405c0aa8f04993b073c1548c9c932f07ec1608996a5333f147df821b1f854a560178442a527073c6e1929181f2105a88fc381223d4a3e07d807aa51708241868254a50704440a35281809247fa93cc049026d49de26a8429034949d6117848524e70154911526d82020a2c944400b801600440a95267a4ce32ec0ec8a20a4cf07840eb8a3ca4c7132c2e65259a67a0a6292bc68705cd494608581488b9f16c42e7524f80b208d2922c64311b548fe2f784550c7948f632992398dfa2dcc36986d1255128163838a04a46f0fcc2085235849e0e3a918c73703b20f5c6dc522d8646133c2a6522b811603fc9665227811a0c3406f521f80ce018c00a8023069208d414c521d867e08d285ac7ff0fcd20a6342882892ff0e7448a482b92fe0d8a2b2c97f0aca0d8c2c7456592fe0d8c90e897f01b6171c4c18065105615940ad90b4a43b23dc1d98968926f1cdc3998936a40b05ec2ce43cb86ba0f4c1e5490992120ecc9028908a23f0dfc88f5219881a0a7a902c9b50e360e7449551fd824214528fdc721116147e637783948d271cdc1ae8692a3ef1cdc912475d8eba1c928f9c68706861b328f4c71f116138ae91182329c47388c715432d838a0cb22c1c7190b0543e605690f8a3cf042c0a34a478062291a8f2c6fd243d1cee043873aa3c70df407751df8c262bbc95a824296bb1bf45ae51d786820ccc06f51cf823a217a2c1c5830b291ea638687a8a393040420b51c381fe4c828dec3d70eb11e1627d811d0a1e1e146d44ea78aea3a9a8ddc3b3077229b28dbc0d101a61aa27d3c08b01123e9a7cec089011e12f27cacda71f2a3e747d745518286364226dc1430aa6136c2a851b182860e528d7c94b0756241a837c71f049e3bf27c3c1e910b12036152880c874741bc7c383a2a357474400751a98dde0e4a318c6310df146960f482aaa3371c7c31e519983ca105a8cac3492226079442c518d893a364a896d12d19b145fe06780db09dd43de2828430a0531c848144de99bd243da8bec3b922f30e9c5405171837206d40919170859f0a94167515d889645740c04e3d8e3a38f28b8c08b00653e9e0668fa6a1e718ec8798592a2d70c1415c515f96ce444a8aec0c3245e0b142004205840a0aea5c2c3a5075e2e126e8cdd102ca0544798515ba6aa06d2862c3b32189455e1ea83d3160d455618b83fca2a70f4c4065151861e0af2157c67b055d453e95e800ea29b01940898e630291451e27388aea2870c4c12b513d862e1ab226dc4db08b544de0aa90b6a23b44745bd512d993e0f9c62a4f9d88ca3e72889d1130d99319e1ea83db18cd1a063a78680a2572a3c54b83e71555449e1ca912382261be2890c0d107f144766c382a5193d446e0918032a22f151429d86f896cf034406986ac96af2d9c5b085b116ad444e26984eea21f13442774fa19e6a14cc7d0510d99da121c69e497f930625fc2d8896ca2131c8471e4eb18b56467c01981250a41373e88485711b9d39a68868eb11cd1443666c83b317593ac61d68eb0a213347c2b58d60981b0eac53e4aa995520e841da8a8c955330341d28aa894830edc607427f94820a0c13f826f1ebd44162d3833ca1f7043c37c50f98b5a05821d4ca7d07522aaa052c0a5036943de3858d349e773cec48450a9a15232aa681c5750ad2340a67fc57319fd34062b98d00a1eb15cc2b38d02a1e71c7431c50ef8b92179267fc56719fd34062b38d009cf30ecc73c50ed84ee154a875c5a70e8943a65b7821917c5439e25d81b6a1cb108422e467989b219e2871c29f0faa0a6a6bec6491af92aee27c8abaa1c3335c1d68beca1bb1c7c31c50d9a1824802831c21916f538ce3478e3296f32de410c8bea85a7418c1694ebb8872195475d42c38c8a1a3c16144e989d2138406f50d58b5614827c8c2052431135e26b8f909eaf1ccc7ab50d38e3a1be46eec5ef1bb909262f882490c7943467678032a19f10f429250cd80b2110c864c0310461431e1d38b0aa18b0ee453e50c3873a2fba734ce6917dd4306110822900650e7e53e839f151d42a61d68bc2a0df2fbc66c839918a937b621d8e891bd90b1e2828a0485871bf41618759242e3a14425874f0d6a0b0483742c38586212c413823718f20b1c83750a38e4a469c63c4a658432299284fc5810b29426e65d83ab17ad19e60478678a1330e7460f50498cb601c48248878a12f1d94416508f882e104c184810494cb2994583508b8b5a3b5a580cb01233141f614485989077015424242cb998a0eac5ef42c38bd61ad416182cb107641ba839c3ab17a141ae37e906aa0e317ac8d54fab87563eaa837c5eb0d0141b60a3839485a30864168906318f141ae39991ed11a5418e3b8882e987f0e7461f505f887222d4038904e8fd301a43f450558c9224ba827c7e708f94126416876508f9329665283b51569410e1a28442a0831bf474250399caa180281bc43b1d7540d608b85590a1d40ce2a8855309b61712816c8530b99404e3b49012a057) (ReplayFast.packedGroup 6 0x7346cc461f9cce155a30cc61f0c312d66900922314530154099494394520f444a14a299cde2eb24f9c3d907a631624e1ccbd07562f624d8c9b107660eac65049b1973a0edc5d949af999a325c1f38c48933f310c66283e7191d26765a18b1907ce2cba4c4c98904b50b261648f4902b641fa164c17118fd0b1616282c905823f72162cfd9058a421a4c4c6a5054125e64bc89d3023e27324bcc11b023a2bd24a7c16b02b641e2372c6e50729252e0269288928b2d1458782ea8d330bf434c493587ba38a2492c925220e0a0c7a7492584f209ec7b6491d8bc21f6248cca29023e27ca481c11f023a27ea47fc8ff03c207644df48ff953e075c4e148f3984631dc1f38caa91e331ec61683e719610aa6154929b190507760ee8da891bf13fc76248cf825a211a464c8cf11e20f5446448478b563f5a40bc817108e2622287c4fb023a143a46cc089011a2d62467c3d307be233a40bc089011a205a423c0170052487411947af876e0ecc479409d932a196404e4681908e36a2234c147072502764db809d0056009c00b80291e4225ba1fac6fd1231082634491ac813b02749228ef9133a267a04ecef9013a24d43248932813b25e4104807f1df20274035846912960fd44a2407f80fe01ca234cef9041225e404e806b07fe1a044ce83f581aa0fd4014825d01ae023c046808b0c860a745fc82251206166438c85c90d5a11a44d7916d0b2e24c446c468181aa08241ff83f51df200a412e8979013a01ac321891d07ce0a74340822511be0a944cc4681811a11b489d42cf859e0a9434087ae8413249404e897911fe01ac321894f13620cfc4c88209183b093c14f49b1924a02744bc806b002e00a432189b1049e08d414e49b1813a25e447f899f013a25e447f899c931302240468c1c929f25e404e88ff1311249604e8979029a23fe32189b1129e190c43f864301aa491403580170052097414f829d243a23fa481d0d70c12432a47fd24511fe19344928399120523fe47f8399123926c606a88db07fa26c22cac71b0b2925e64bc809c986730cc8124ef79fe242f40cb902e92f30a0c462493192620a944bc49af935e181c3029110935f452c3049114934b18247d148bb832e3fca422c8bb108a3bdc1608efa908b0b141648f52813b027406688448bef3efc2fb8fc8841319244cf409d813a3be41049245133d082604e86430c92236c4c8409d9df2027406a83fd135e2f9c06a802904ba035c04686ad04123cbc30489a49e5f3d7433d8f6e84130354014825d011e3e2c7978f6704120e1448e4f5189fe15fc2a94ef99e4226da4d8c1df00e526264c4899091773be47a882cd1ee1027645d8f2101163ce44d8809d1f1225f20a6c14d12513e2606a893d07f205ec44588969363022c79c808d1eea3e241e2893c931319544d848bb917626244cec6491321027606b85c501163ce4047809d12f92626321859901ae0354014871b0d5a09747d186071ec922ee4cf898901aa00a495288bb0caa267474f825d123a3d9406a83fd06fa3e227a2c1571e894a9606a802904be095c1378f64a53f0f8c3ac4b6396c62f0294ec8b51b754a4e11c8298a34f469c2fe5287849e19b28c8c6410cd9462626e88349da731a40394bd3a34e38525b1c43b17652bee320867094e729cc5e9821515f5084e7698b6304262b32898c6cb0ce912be25780f5099a13c2897c1e90bc944a62f48c049aab34442b58d549a0b15c46824a2f945e047c4fc46eb8dca1bac03280690aa541a635091c2872f1c7c1cb43cf86ba0a941e750618d1e1aca3fdc7050ff540c610a8c78a04f14f42c942cf87aa0b3a44dc89b1c411f3600d87cca03b013c05b5017a21200ca719c64d1c653f9e59d8cc7054a318278cc05b00ba01847964f178e8606d278ac74305d13b2e8a78423001d3a6674c85711d953c4643e85a30afe3c3602b851e8b3713f42cd4f0b89be05ca781c5ab0a4932761be8c9c9bb7023418891c29b3f066c0c88fe6993b0bfc12142498e3a092491f803292cb0c4415e478d899e117a3c5c24f05351dee335872e892703fc2f24469841244bc8c386132321082610491290c0a44c2104c6090c0e46220f1cfc1204e064c8184185830a2b6432a8ae8830b197c32d8d7081cb26444728219120d000694980010a3a03940ac4173862e1aa20acc15702d605bc79841098e0a2402083c02b088503960e78001252603942d1851d0bca1344382929e81cb125c00789651b26105a000c163000102767cf85971f350006949887d000205cc64e400190fa376c949800102d63c52000c3ff01ca4a742e5929310fa405c0dd81e30f1a4c149349287020e0f940b580010bae1dec0ac40019b3e3c6c24b84c71e2e107c2cb849303060614000810907920272083c3ff01ca4a742e5929310fa405c0dd81e30f1a4a1c78581070412175c0ac846b02aa40720accf1902b23c0a083cf0d020e060c24b878b0bae3c4478c84691e393c46235846d20cd3c36781846d20413c2e94e929310fa405c04891a50ef6082424b8a390f171e2c2368f1b0b2e3c5a3c5d0690b2e41823bdc87d0b46175c2908503028d082694e85cb252608240b58f1a841301841ff80e50376078c3c58081098e1dec177816b1e220bd417f830305f63c3c7858f1f1e1a0824146862304ad405e0e79017082601940a5814707e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1840e2808301de0084013802d0992389c1e1818d0eae4a8c396852b01be03fc0808fbd1f8a386c20282bf0d220ad47e1452b8992071407781031b8e372c26684d11f9a3f442cb81830b7a0fbc2dc852b12690d2e01c81131b9a37241c686f9028600bc316845c8073044c0168dcd1b92097401c8fcb065318b431a86f88073044c016825d04aa04447dd80ef1b923734315803906963bba01ccfd509920184224825f01060024194828f1f7a3f147e981bb081603b4713875700710d2e6e48dcd02961c7437c861d1f150b5e7de81551ddd03be33182ef005a0d2c7ea82f71f8a0b5c12a828d01de3f4a16bc66306963f541818fc707123ee47ae815b05ad0d2e269866305de0084013802d01be0af47e182f11f8a18cc353834b04ad18ae31586308e5317247e8466380423f04180c3011faa134c6e1460b89b24af22fbcec91d9d126676380fd00b90416182810488df0c2c99043bd80120e0e0b88eee86530a5c145863a83ef3f0c0fb82af85fa0aba16ac4c71f96132c2618fd51f9a10a46ec410585aa041217ac0ed01d60b5e7de80091ddd00e617b8038854f3f248df8fca84f7189c12b42459f7200d41de423f82de3ef210ec4c9099613147e58fd1204e3f3201cc6b1065d0036034809d01be2844177831306123f0c7e08fc503fa003412080eb0f421d2401c867b09323f320fdd2891ddd05b626e81a481df02740b68fc305de190c0bc8fcb01de06262368eee81df0a2c077928a82db0bc417e8fc51faa04042698ec6806b00d47dc40ef851649047e9926d00963efc2fb837704f629d446d83b315b1032613c8fbe80bb05ac7de40358012055c7de40098a623f24004846f1f95002601a825f00123f4c07b827b054e3efa01ac03500ba0e0c7e2405d81ee00247e9809d006a01740778fd501923f1c35884cf1b2e100c01a82871f7e03247e382f500123f4c04e80f700c6037c913824b1f86062416081fb1f760ca416b87ba81df0c548c4405d9f72365c01a80c91f8e0a2c7e2837f047d00d60048fd301ee3f046cb825f00ba09147e785310c163f2c0b691db0faa3f0c00e80351f7e17dc0fe88571dea180c2a189a71f721e64394821d05823f141c080ee8c1714c47e4846f801211947e9424580123f4c298846f1f91017629880091fa63f2402e846f1f9d01767ea805d1f9200247e98fc10c0e365c12f80f725be3efc2fb897308ca1e847e58747099e178c33184ef0e4636d202ecfc900123f4c357846f1f9e178c3058778801309147e5800900ba3f1a122c0f7048a3f041478975003a4a22122c0f7048a3f546ec852d803a4762122cd97048a3f1c14b8fc506fa14b411f8fb88a5b03dc8e38fbf1b2e097c1228fc723c6133c3ce872d0716476400e8c7a80bb1f8c7e0805d1b2d00262968fd501923f042698008819303dc3f59289051e3f4c06487ad1f951fae0268815051e1fac7e9481580360c4c12b88151fa6189c3118fcb0a5a3f5240ac04d0fd73f24064877988ca3f2a064c06301ee027418980c8848b133c00440ef81de3f1c2068bcc81df09147e580ef23b614a400e860e848b26143d68fd281df26147e982ad1f7e09ec07c824500f61de4145883901de3f023e8c47308b610847e4423f847e0ef60ad8eee847f072407b91d9003a0ef43e8823e877b4b2c12285290c1d09164b189551f76040c91d423f85ea05d620183ee82db137407b814180c60234707405d81ee471c7df825f23c635143db879916b60a5c7e2840305fe07e42968fd500ba3f0c0318dda80bb14b407b91c71f7e190c6e38dcb05824d5c19483bd1849002607b806300123f2c2968fd5062e05b2004c06301ee28447e191c71f7e365c14b8fc505f207e412f8239001208fc3cc8b5b12ee01747338fd480bb0c5c6ec84dd0056037a006c09d0c12181c7e587eb1fa900261bc80f71f820e0440a8fb8800f072402e8385000e4bc40ba8d45001a0912003c007001205024c0c08503fa36544c08fbf04be09a41538eee9fbb05747774fd99f720e247e346338c6603ec77746338c663f2c3118f8b88da3f4a7c4c2771f71259e294853312cd25d6313897508b53dc603180f901bd3d761c48f4982ae3ee2790c46b0bae3f3a17dc08505f64bc26e1c2f305f23f149d08fc295f309f41418fc50dd23f4a506c345141906f60de81bb1f723eec29f928292cf05247dc47e38a5a3f5407b83150c460a3c4b3452d8fc614b47e247e3852e365a296d1b301ee370c7e4852d00963efc1308fc1051e01ea130c26118fe184c3f1883912e514b6294852d15f23ee2296c5330a5a3bee2688fd095f3051c00c91b28a5b14a429685331f9e2be47e847ad8a623be234cc67b12ee1eb43a486989df311947e44da1810a3682762c26b04c209a47e98fbf00f23bba255c4ab1f91399e33d8621a4063f320a9c6b10c0e09ac0a9808500123f0c022830f057e0ae20a9c2f300be054c93281f703fa0afc27a8fc2893313540348a111f8607f402282c11f7e12642558fc908e61f54777432380d218847e9809d1cce0c8a737c15b1f71399e35085b69c5337346e487449c23052c13b853f00323f3c23591b31ddd366615682631f7d325e0fe8c971f96099c4b84c9783fa0c048e38fbf04c2090433e860306f246d4641c02f04ed31fe309841b0992114263dc5290a9638447e884f30996) (ReplayFast.packedGroup 6 0x175c2f18fd11f7a0b540e0816d1f82017c13381410c061a9c18b83111f8e3f0c1be817f05f505b618a81538c461a9a0a0c2f5130205ac7e181411ddd044e7e986bf09a604044c28eef022313cc0b88fcf0bc60172081c4f10b4a13ca077c3790d960a341c48e411f8e0ffc1f740ed8022024a051ceef05ea3f141838fc104e20c147e183091f8e39bc008827706f2028c06340eb88da3f2a074c309081a4842063d23b1f7502fe0a38fb88107040423740378c263b14005c41500161142008c0371dde00247de80111e9101867e38a111f8500e61c08fc0806f39bc008c0ef020600bc0888fbb010600e401b80111faa0c2c18b8311062a3f147e38fc31f820bd41e2805f00c202fc7e5816d1fa2182c7e681870986497a05fc03900223f541858fc5062a3f0413383171f8e0c447e18837007200447ea83151f82017c0888fbb06163f1417a803701ba020c077802f1a8a0f0c9784061807200447ea83151f820c447e1830b1f8a0bd418b8fc701ba04447dd81131b9a372430183190c323f2c7e9826b0a55004601c80111f8a0c2418283071f8e3f0c7e080610f3202fc301837d12ad02fe0308799007200447e283071f820c247e383051f8602fc7e5837d0f5502fe01c80dd045901860888fbb007200447e283091f8e0c147e183c5060e3f040fe80dd01de00bc5ad82b30cf60e32008c03901ba044c017802d1b9a37240088fc100c23f2c05f8329034a050c12c40bf80c23f2c0088fc100720374017824d08b501860888fbb007200447e083131f8e0c347e183c5006e0bd404180ef00c23bbc02d84c91d8501860888fbb007200447e083131f8e0c347e183c501a2006441e8fc700123ef420382f50636265c7df8287081e2a42008c03901a20064008825f04d207ea008c2f5006e00e406e81111f76020c077802f00c23f4426580111dde02fc7e587a705ea36847e1830f1bae3f1a05fc2f50c2636543068fbe802300dc02f81111f76020c07792f125da389c41c80bf1f96184c4b887cb00220de42288529029502fe01c80dd022600bc6e68dc90f920e2c7e9854308ea3f3a030c02f017e13240308fca817f017c17a8037007204447dd8083022603bc0178e27107202fc7e3803702223eec041803901ba00bc4028fcb0c26375a05fc2f501ba034418781531f863f4c0fe8c9712e23bbc05f8fca806f00e406e80d102223eec089802f0042009c06381c7037607147e88fbd1f8e00dc0048e1706263f547778fc51f8209a405f8fcb08d63f3c29f85c8817f37346e4800d0a963f4c31281a480c3152c307403980723f3405f8e74807301847e3803902860ff201cc0ed1f96060c7ea84c501d2009c01080bf01be03840308fc700723f040888fbb01de00bc0d2860301d61ca2076c1831faa00e47e0861301d9060e05f80611f8e044c0178dcd1b9244f430183191f960e34076c0e9004e008405f80df01c201847e380391f8204447dd80ef098203ac7e880ed037603fc7de40ed81061f2c1bc8e1081d7020c0e387cb06f20ff2074c027017e00e47e08ec51f8a3dc407440bf80723f0419080be81d309b477740bf817e060c7e184bf01a601847e380391f8204447dd80ef004e133c41084d11f963f547e88613038e368205fc0611f8e00e408880bf01da3bbc07580e91f8a3ef42068bcd077a3f3a076cfbb099a3f342688fd10b2e133c7ea80091f7a06c40768fc503aa261431d41d580123ef47e084cf1f96184c0ea8a3486433b147e2826d1b323bba0c1c02d057901860888fbb020600b403083212546060c26f84d9065a3f420c1c061017e04447dd80391f82044c013802d1b9a37241a58603063218647e58fd3069e060c295c1c501de00bc6d083c389820e3695e8fcc869f09ac1388fc51ee23bba1a5c6ad00c10cb67e68187078a060a0b6c54b02d90c86017811300c204447dd81c5010603bc01c8fc100be02fc1e18027004212fc06f83211fa21ee43ce802d01fe053c07d8fbd1f8a3bbc2038269065e1abc3558603134e060a190cdcd1b92131c7e5831910ad02fe010802701c24c82030c1111f7607140818021004e00b47ea806101c2037c26784d1099a3f2c7e88fcd0b2e02fc3f887b103070af47e140bf89a23f442668fcd0b2e02fc951872d030616e40c785cb03b647d47de40619faa04447dd81c500723f0402f808301de0cb41a58e2725e220e497680610a520d3c7e5861308a20044190434f805e21c2030c0391f8200bc030861308ba3f2a1a5c111099613242628fd11f963f342a3927680c304447dd80391f8200b415e8fc306fa0182196c6031faa04447dd81c500723f0402f80ef003200b415e8fc303fa0f1419687bb057e0d2c6d0825f04623efc10a8c8e8697044401784cb09923f447e585470c1d0cb604180ef16b64d8426484c50c423f2a030c9570f3a4dd4196403982223eec041811301de37346e4803906f20e341c486f91f8e07141a58fcb00c214ac127862b1faa4d742648fc3078a16f4713818d0d220ffc20184051f8a0d3c7de45bda6ba3f0c00c8021004e038406f9289099a3bbc7e68af90cf62a52295c34b1f9600e40a181111f760084013852b01c2037c26684d11f9a3f442cb93c91a4914ae0888fbb00720de41c48fc706963f2c01682570a563f5401080272386134c7de80df01f605ac777452b84be)) (q (ReplayFast.packedGroup 6 0x8747ea80391f72002c7e580090a7a0b5c1918ac68073002c7e580091dde00440a385430a963f3c7e884cb1faa11d4089400b8022002c1bc8f890016004c01c403786f2004409d8f888017002c0048eef006a004c7e082f304d211b40898fd508ce3f2401b91df010500de0088529027a02fa005c011048a024c00584c1098e3f340228fd0801700d40098fc105e60024777826905ea002c01b860900f1011626880091dde119c79084ab09dd004e022830d1f860c547ea803505ea0024777805d1fa60a0435880a31f7e004c33d8fcd092e02f2051c05d01463f4a05ec4731f91028e10180091dde011406a8067002211cc7e4805900661084075405d808a0c347e183131f8e0c547ea80351b9a372402e8fcb0c4e0e1c43888d7085a3f3433d80a3051240a46fa40a39f860bd40048eef1f7e09d4201821a80bb028c02e8083892e3f3202ec04506263f1c1868fc3062a3f5401a82f5063619ec02e825f0512100c94c405d808a0c347e183151faa19ec05184c906263f1c06e803505ea0c6c02e80bd1f7e4a6434c84070d5e020a05ec20300b238aa051c00901463bba02ec00904fa3bba022c067006a002477792cf1f9a01747e5827d0089017603384cf01be00ac04e8fd30c4e21c2022c067006a01147e884d1244e037c7e1809d02263f5433d805d09a200247778f2109e5017604e8fd31f860bd435780131f7e0a2445e4045806a0024777801108da11ac0898fcf1faa011417b841f0982021c17a80091dde016c00892f11c4e4bb40c6805d0f4a11447dc896707120de40ba8fc680bb0bdc17a808700123bbc02d877300ea0fc43d9805d00bf0bdc2f18bcd07fe0cbc357868f09da128424740458306072c7c440359f8a011401a8fd300123bbc36584cf0221011601a8fd300123bbc7e580450d96017c02e40bb89e2040c8e940a388ce3f22041cfbd00bf0024777846b09e6178c7e740459f96011401a8fd301ba020c0518851008a0024777805f1f8201741ff80dd01b6035c0048eef081a3f1c13682ff06fa32743ce9375029e3f440e683ee80bf02ec3a18035008a020c4a280351fa6188c7ea80bb057e011404184bf01ba036c06b814f099a3f4402f8fcc817700d4022808301ba4dbc7e940a3806a01147e5808301ba3f4c0048eef1b9a028c05d83530d8e21a413c822f1f7d02ee0048eef1c520b7c06440a39f9600d40228083097e037406d80d71fa6044c365814f099a3f541a98fd11f9a0afc365805f1f82028c7df81051f8619ec3cd405f883e0024777805f08a21f743f08b5b26ea02f405d8e6e817b0dd494581f68177060c077838906063f1a02fc53300bd028e15f8dcd12e607e43cc8b5b0cea0abc19e82d91f85020e06e80db01ae3f4c12f8293051a3efc7e081131faa25cc3d087e5029e13347e88fcd0f4a2bbc02fc0ed1f71011601a80451f82017c7e5861300f3044c7ea405f806a3f4c30186cb099e1e3427980950cd9011630180351fa60a34195403580123bbc04e8035008a3f040338499099e3f2c3028078808b00d404e86070c123f547e5830b0fd100d601a80091dde01a4075403580123bbc14180451faa02743218009010600d47e0863b00be492c06f8fc301460c2404289a71f8e35140048eef08e611d47e48fcf0fae08745648fd0806b02ec01a8fca81770c1c04e81788143082c12b408380123bbc02f80eb00121f44777405f813a002477780dd08da05e47e54045813a020a01ac18900134a3c01a8fd3013a00247de806304be01147e2829105163efc7e0805f017a02ec0418fd50c0e25cc3ce9375014205e41848fc706fa10141f740a184be01147e2828b1f8200d47e9809d00c603e40048fbd0022061c9258f711f860c247e3837d080a028406341879f96097c0228fc505223efc1458fc1006a3f4c04e806301063f5430389730f421f9400884cd09a23f347e88aef0f4a14a405f405f808a3f141458fc100c60c0401a8fd3013a01147e2806300be01e60418fd480bf00d47e9809d008a3f1403c8f71097e0a2c7e0805f05223efc12f80091f7a181c4b98d45030e4bc40e08efa830f3f4c7e086070d1a021c4d18fcd09aa18ea03cc0451f8a0a2c7e0825f006a3f4c0048fbd05de0c2c18483051faa3f1c7e18607037e368410e8186808b03ec3ea80351fa606947ea86b1013a018c07d8079099e037c17782f50636097c0048fbd1f7e01147e09227062609342078fc305ca102c0d880850582004c46892650d2a2cea022c0351fa61ac417782f500123ef430381f9048201146a282c10f6e3f0c3da830f1f8d069601a8fd3013a018c07d8079099e037c18d83150c1a0a6a03ccfcb006a3f4c1e38ef8806b00d432181a50a5201e40898fbf1faa06ec7e78543130a4a3c1e38fcb1f8a0a3c7e482611f8106ee004823e836300247de81c11fa206f40c341a58022051a0c3c16f1f9d060e0e581cd1fb105fe2358471054d05068df8fc88227044c7e9814102a703fc07d805d1ddd05067e286bf09a605047e78183030e037c0468fc302fe054c7e0418780c601947ee417f84ce3f3c0c186bf09a6061c0bf840b077a3ef20c3c9a70c061aaa0bfc26705e60bd40bf418385ea0bbc18b8311062a3f1c7e18fc106fa100c133867d02ff35143db832705823efc03c838282db10846ec41418d7e134c2798fc505ea) (q (ReplayFast.packedGroup 6 0x8b6189825c843b36a43c085ce8437161439741898ac6428a0bfc18902fd07f621c843719bd07ee095851d1eed07e62b085b110d507de0fb89d107a2273a0fbc3db07aa282a0edc3e307ae2cb20e4c6ff114907160e281c9155d075604882c5210a0b3484941d1885611620e6c01b005a04ca0e5c0d103d9072621a8aac838b10e455641c18cd2236a0dfc919023a046c5dd41bd81e202d20ddc4c30919069e0da804f0365067643786d90bf106660878e62832f2814868419587ae1a020c6c04f016100162d48005032a065c0cc818d090e354c2c08d24831b16a4002818d0b4615640d381bb033a40646b081d909da21646ef928f1e8d06ee6b081d91de607c466c89352032395a0d3c197031a3bcc28d85a30ab2160469581d92446069c5e541b1a4460e745e5419999f616046724197831a146c2d485a30a52170c0cb8ce919da16c467681d924462ed408d819d2079065e0ca8529031a3bcc28d85a30ab2065c2c781991a7a07649118bd1034f1c041f08db8833b47d448e4199890e13f40cc85b11ab606742d0817b19150696215845c833b1c4422685ed10261e1c3c4878f0a6e38cc09f8d5f18723a7c56880710ca211ea0ccc4fd0b36204c4088789103614d46ad81d90ba5065e0ca818d0b52168c29485590b1e065c8868d57086e12942f587170fee1e0c6fd8df8832f07640cb8d410bd610dc6fe8acb00e2196c23e90970bf1065e24385b116010656002818d0b4615646ae8d4f1b0e160469b81d90b62174c40d8811032900160c68ef30b4600146ae86fb03b2025c40d91bd193106562ce817b1931025e2ac85d4800b00142d480970a360ecc0ca4097890e146c04b4005800a063204bc3b324462f42002c0050b52146c6798659012e0f840cad2231769025e37d8e8504220ecc1bb8bb4800b3bcc28d8097000a065c6a040978b46025c25284371aad025e37d87530dc60f849118bd6800b1bec77985a90b461d0c2ac8935032a190c32e864f0cc2001432c86dd034e33146b98d6915b622041a4869f222640640ec891d01ea3fe2002c1950c9e197437d81a5012e129c3fa87530e9e207c371867f0d0617541f183d724c60bf404281d103b6001204bc0810136025c0cc8db90dc621cc0e881930eaa167c33f85b305fa1a6c3a489930ee50666040819d07ae06642ea859f103616d42d982370cfe1a0c17e80058d3620fc3a48b5b0ee600149ab41958df6065425381a70daa1c949128863033a39320d3c1a71b72064c7ab41a7833a06642ea88192341065637d87f70fea1d4c42e880f103e1b8c39285d5032a1b548d0418d831a292a0d2c659086e1d9a0c6c5a9144a168c51e8a39090e15640d2818d149906962d48a251472121c51f81978cb210dc2f58766831b16044328a32830f19340c3418984de24920c3c65515a5060e324865115ad05f66f2817d0cb2193c6b2417d9bca05f46b8417f924a09b41318f5a82fb37946be417580620aea0aec02d003208c20acc2d30bf505562d48ed682a71a148d1414f89fe14048374141887e36fa09ed273240104ee900888f0456050c01941138daa1b4442f41118bde115431b4105809608d207cc68905d903be900922308220e4402a8b3481db00bc00e813081d703ac08e811f13ed03ae516811b177d032608e811f13d9031e2d88d38817f02fc840815b1e9502fe0b581571e6502f6378839281470a3420840939ba6375472340838d0e1a24278407985f2368203ac101239901860ac82c880bf0d741f08219079e0a94706819706dd017699a83f8808b0cec20b4039845600de0978376806b00cc8cf843d1e05004e07a80ae80231bbc1c8400d8d1e17b4167400b9ba2057c0b88de680130c5c06f400782a600e40058fcb00d200d40098fc105e60024777826905ea133c0038113013a037c1888fc3001a3684301847302810036003800b1f9601a42678113013a037c18b8044800f002c7e584cf00d20024777803500263f04134805d008a28447e180070fde351401b867c800f002c7e584cf0022180c22d84190f1a001c7e68fd500d201740228a111f8619ec0068fd3007237346e4848f094213c43fc86c500be3f440e091c51f79017e2a585db1b1500460038fcd1faa002c7e584cf00d201740228a111f8619ec0098fc103fa00e401a82f300123bbc1348011134e1e643d08b5b24d21d2415986970d5e13c4250849102fa031a02ec0071f9a021c0058fcb099e00e4034803500263f0417980091dde09a417a805f1b420174030405f806a004c7e082f305ea001c7e6808700123bbc02d80390ee601d47ea83f10f66002c7e584cf04d2180c22d878d02fe10647e785431f72055402f8fbc80bb00e401a80131f820bcc0048eef04d20bd400887cb06f20e147c4400d800e3f347ea800b1f96133c01c803500263f0417980091dde09a417a805b0d62181c006873b008b3f1c26781c9039a06fc7dc8fd11f7a152c2ed85c6800f002c7e588d70c0601147e3800b1f96164c01c803505ea004c7e082f30a52001c7dc85431f9e00241c1404580163f2c21484cf007201a40048eef006a004c7e082f514223f0c30788d70c06125c4c08fc908e23f3c2a190271f72072c7e8403980123bbc01c815d00723ee425f800b1f9601a40048eef043a3f540228fd109863f3496788d702aa1a840d38fbc808b) (ReplayFast.packedGroup 6 0x263c4ae84f30ad6216444381cf1b75198e7fd89830c86036406d80cf09e6216433381cf0aee175440e885d10361ffc47e8725130e256c36a8eb68c8b03640118e13117e19144c18c6f22fe15dc1588417115222b40e784fb0baa206c3ff8eb71165191601188bf0c8a03643838e131b62471420b464581b21c1c709806900c6105c8e285e31b3a15f47ca463f874e228231ec893111238544464619874e173c48d90a3123d16be1d9889c8737033c03280630aca04b40f78618820703640108015108204ca011c3b9004603641cd8417039e040c4c1917f0b5225ec4ae84fb0ad6175440d87ff1d6e263a1cdc25f07361b2c34d439b8206036c06784f282ff0df4331402384be019c031802304fe16bc3a386748047097c709806700c60054011839b10d218fc395817e87370ee412f8e1300ce018c48286b1073605fc493863f0d5d040e06c825f00ce019403186e502061d2431e838f081a191413f41038dca036c06781028dcb0ee43a7889501b21b942d185a512f625744a8875311c617843174753886a1bfc39a887a8dcb03641dc825f1c26009400a898f0e8e1a6c2d7863f06860424434874512ba11143728e6a8e9f03641dc825f1c26009400a80230b4e07a420b87490c5e238c4c782310d36085431f81090e8a25742228e6a8e93097c0338063002a008c33a817f0e5a08ca31ec3a50c791d1e709801500461ac431282308e5b0364709801500461cb4434473ba6d6104a396c4170e570b7c11847298d0a21a2357c6af0e891b9612f88c68d63005401182328d5f019c03286e48d431034030463d8772249a2d7c63d04da289a1b1c1ab0c5d0c3e1b185af1212159474b830f17fd1a6e06c806700c60054011827f186205fa34cc4671b3a1a5234bc06900ca261c4c5844d0d1e42ca34ac5e30c550b3621c85e905991a460f481308b6704b42d9464b8c96261a07cc0ad01f10c3e034806700ca0c3c44840d981b21a4233cc06900ce019433c469192560e844a646838b0a22ac2b246819236234c48f467f9c26008400a9105026519e688f909c8cc7019c03280631ec20e0479440d981b2019c03283f9071d191645b91e90ce518f60318a2704c618d61338f528c6709c4337463180d201940318f2308ce41ea315c06500c6253c79581571e851896343886886ff0dfc1be909089ab135489246218bd23a242fe46198b1e0182306c5e90c8a17e2052c1e50149014e02b80528c17275c57e83e313e1017e412882f252e1dc43ba805e8ba7276c1f08b028b9f1c3438789148b9b0f541eb89dc8b97172c328865b1acd172e56c864915bd16f6130917a8b730a248c845b581ba0ff22d9c5ab0a4d084e1098a728323064461945a18caa326a2cfcd6b1ada19546c141919dee066c0c88fe48b3b3fbc5eb459b81ee105a0c2c1850cb2378c3308ad685fb0ab45218416850f0a1c95f42f185e2456417e913485e30bc417b914a8aa70dfc62a40878e42154c6c886f50a95021637e86ff1a2102060428081010e40022cbd19f0a49152e814901683131c340c4454797aa08fc644453d87ae0f4c4fc453597b60eac66045339f423eca295ccdb087233ba1f3c3e71431137e8c291450cf6460226ac3812149132e1e989ce89930cbc263ca7d098b085410b8b0689870e2411644c187662c1a255cb17073a2c12253c10109e5129621d8e8917e111de2ae9207216a11da24cc6490bd237e224bc1d10c810dc62b084fd0b620dc2249c7350e6e2e32248d1eb04650c0632c8300820f005c083448d81120b92243c9031462046c5e144758cb22a82238c21f044e00ca1f3c3e7144111be390872b111d11ae8dc846a88db13fc473446b89fe47044734407945e047408d8bc087cf0f9c5044405880e1012228c451154e0ebc5d54451876a0eac53c441f876e32f220ac61d0729101e1da83ab14e910165d383af1541100e1f083d717150fc650989ef14260f5c5c743ef87a61d621e7c705105100f607f803c830719340c140058b5600121e2c70511bd0f0e07392a0859f168c16741118e3a044216dc2db1f210ef62d490ce871b49fc8ae438b8686495a1c3c71d247d0e1626c8b9487071c8c6f4437589fe3c420b9c6ed0de61a8c31e84dd240605cc007436f81fe0c5c33c932b1c2600f404e8edb011639148dc8ee70b2e474475780890e7a376c174922f12623a721adceb52406003a1a7c02b148d0d2e38b8e2c85871ccc161432f86ca29920ffc01903fd0cb63d791ae865715f468043238cb239fa190c0f106b50c4602a921a861f1bc41ca430d825604946ee43058626096a181c43b0ada226a180c6fb10de48943c186d311950bfe2bb85cd10362074413885d1cbe232a17dc8270df6232c36c875885f3425c8cb42f58d0e1fea177c151210108ee32d8715089a17a411d861685b30d1c8cc42d78e16191c91242d584a2083a169c6ff10bd0b3e2c28520859b09d471742c9928e219a162c6890ff50b0626f86a885671bfc8e742af81da110a153c5a7225d0a3e1ee886e8517110482c4283a41e14da140c6fd0c9217a48f68df884eb39542fc42718e2e4852137c3e310dd09ae24984f084d317ec63e823e84c336046c4868f1b0d0976801827684b315e42b9856719f909162d4851e83ab07541628fda8483154c08590ec847f0d741e9836e846f0e4c1ca83130141)))) (q (q (ReplayFast.packedGroup 6 0x466a3cdc65d0f42093c38f86430f351e8632183490f1630743ced2df10b11e6e1c8912126b2438a3ccd2830365197632c865c8f1f01748a7478996b207340a180868cbb19746b94781824e00ca159c4f905651de61db8aa08eeb1ccc6b74773a44638ec0674767a24e41b23b0c24704420a723aec5050d051d5e0f58755868e105a3a9c5db00c915962d685648e9f49540f747498afe11b23a3c6851b1d120e17b84828d370cec92c8e6480a7014c056869a859307a444582c9054d1cb62d2892c8e57146c911420d841a0aea049c09b01251bae02c85da8dcb086411f46b189fe1a0a292c52506ee140c280822b044600ca357c15b02a23c72350c0d303d91a6e2d585210a061a620eac84502b6075234cd23b036d014e2d585210a4e140c280923b00a51a5e7d7815b216d1a561ab82e480a7014c22140cb853a032c14d414f8dee053a24bc6f7092d0aae94382a083cf079c06f80f50555165e0ae8376802b00542cb4087802a021a2a5c0150a950c4600a831088e30054238430d802a0c3201ec01500790b2600a82c883f700540fd413b802a04ea0ccc01503311a4600a8ddc8d0700548694197802a065a340c015241919fe00a92ce8cf300545064009802a002201ac0150069092600a82488cc700548344653802a475a322c015245918fe00a91708c7b005475844e9802a13a2318c01521810d3e00a834e8c57005450843eb802a0faa0f3c01503cd0efe00a83be8c3300543b045ed802a482a06fc01501bd00ce00a80328bb700548cf45d78b1248822d7c21904d1159600a80ad129243e491581b68877194c21d85af0ac9173e38381d0860710ec18185af8da61b543b785f88acb3ab4710448b822e0dda1bec3e507950c3e910903524450bae34480ad05d5040e223904081b7089419d837705424b0c20b40d98356105a067c01521b1019e2ea88532339019621e824480c70054094911a804b094486e40239e86058c0ab8f1323ce3caa010d123028d00560129201019e008c010801500ce018c2c285d9026e324a031c0cf01b201940318021002a002c348806080cf033c06d80150042036403382a702621862033c0230e36009403380630e4e0a745ff40db819e008c0108015242a161409b8c930bc6033e06780252401033e1878022804b008c01280cf012a25b2067c1030042005434d92230266008c70980db019e13cc845917e82070094081837d00460254187c0db019e0c3c279437d92fe23da081c8b700450096709837d0046040c067806500c6122c030800b025a07bc2d188690e5e485437888e70866190c38b8709116e08440128015088635ec6e08565104a1d344d089b3073626b22b2c6810c0204fc34b898c8917040c01185850d350df6081852901b2008c01080150aca1a0c90a837d0de207a40988dea8207040c294848a8a5f178c20b4103804614bc45b80d900420054911813302064dac433452f8a5201940318021002a159409b8c930bc6002a245c82b00450e6e2f68e3286fb0364011872f24420df49308bfe86fb03640119223082e0a4c39687430b4619fa1bdcf3502d6420a034cf451e59008e034802301b2384c1bd87050b561d140f485db004200543f9923b0369008e2ed80db01b2008c1a484a686f7176c06c80230692036c2538069136a03640f4806500c601842c691fb1a4218ac1d3891080d3008c06c837b00d2176c1a480db00ca018c0108015244604cc1be80610afe129a1bec069004200541bd92230266384c06781ef0afe168c2368d9d10d10dee00a802102620dec00a802102620ecc2ed80d900ce01941d38c930c9623b2034c37d00ca019c06c85db002a00840348131192610341c78f3a86fb0054010806902620dee48285db01b2019c0328c93081a0e3c79b4069a44626d4010806901b2019c0328023071e062c45887090bb648041498211081a47a4322857d002a033c2ed80d900460cec057834900ca018c392885b104e18f41bd848b2106064c7f1437b80c605fe0ad81571e9901a603483a7122a15a42ed80d900460d2449185cf0636197472888b910c101a601080150266008c06c85db0676384c034806700ca238c44a8969124e0f8c09f839b0ace168c434837b081a05fc297837d211a1a64844452f82fe019433c8699214105fe033806500c605fc793437b8e2a04fc034806700ca018c030851d0d2a18c42eb816b017e3c9c7968da51b4626a44c7852f06f641c2011c023117e16bc31f464b881a0e3a2d7c5af0bb60364033806500c647ec1c7858f0d4116be01188bf0bb60364033806500c616bc1d388a1240247ec1c7840d00c21cb42d1858c8c8f1b4436d875c8c8b03641a486470c8a192c323c6470ca6266a322c0d9069226322d7c0230b5d176e06c85db0c8a210434d85908c8b176c32280cf0bc607ba322c41701b1176e2ed80230c8a16be2d788be8c8b19142ed80d91c26036c06788410aca13cc8bf86eb0412487a322c5db00ca018c01080150262002a30cc06500c6002a2edc0d900ca018c33184170bc6176c081800a8bb7198c06c8645082e178c2ed8a2b1c261c1c8e28ffb0bc21f7c0e788410c86018c033829904223674336852723d2045c49b8619131e22544bd893b0dfa065230cc57d0c31198e331869b9c2631bc158917e8cc7260c3228ffb0c86036406d80cf0cc6) (q (ReplayFast.packedGroup 6 0x20c433a4905a3ea393a481c8db0e3604f4900823105121ec247bc9c707ae2a52476c6ff0dc61d4421c85f90dba2dda471c73b082d237e5258c990f0a353a46ec2890c3a450a252c5e90949232e21a811d08fa42d428a4477886a113423b48898d222752422c70b0e1a32b2089c1132449158e38685632449067642d885d104e06723d9c089019a03541ab82e88adb45342a743d1917215b442283d10f6521164448b368f4f0f441ed8a508ee70f8410b89be8ebf345424c8cdc8e1f0f441ed8b1c896f2cc41ea8c5685db0894343833f05ce0bb425b925880d701ac949464581ba1912349c7010d25172e37787a6860715b418143238646172a17fc65905fd1b3e1ea8844804b17c401246838e7e456a042c6fb01090ef628083bc83f714640fd419d8dfa06720cac737032907e639a81f882271b3c08941978e0e065a322c0d70c890b461ef82d087371c441cd45138afa232c45f88df0d06488c091811724020844387883111c6193c391875f11da144c46e83d51265144e63c90a3105a1b543b4851312c11d7e127871f0ee61d7c1c3859105262102476c8e107aa24e2465c83111c61a0c32788ed11ee232c1d38b1107aa2fda47bd0c707aa0e9c5f948ed962a0f541d38bfa91c73fd446fc6831062237c1eb83e3165d237e50c83d513bd1d7e45b875f0cce3b8a469d2512445234646883e307aa2852468cb2907ae2762465ce990daa3af245fc57d117d231e0968db6917f20c4341864f118e0cc47fa88be918f20c40fb8682917f22e490082110fc631e4851882d0daa404a45cc8b916660f5462c48b987b60f4458f455b996e329c2ad8cae8e1f1c7c1279223072a048c0a3433186622cf41ea8c6286630f6c1e88b2885d71c7c12787b0857b0bac07c833105791a0e418868280731c1c01c90428d071a0c33388b90e1e488c1a4885925863072387c70f11731a0c41b883d9d4a0d24333883c902345ac14d46838d06204490082110c9e1bec37187510afa489436985fb1ae51b5e06a83f88d071b5c341475fa402088409e9223033204f438f824f07221dcc34884550ebe3c2c73e46d78e3e093c1c883e5240208442be8ef30c9e1bec912923d0dae2dac64783c91add1c3e38f824f07220e5402e935922420fe406a870f0f5e22de38f824f072a1c1c0a182c70c611c3e1bb87c305311a0e3418e7b0c9e3bcc2be92248d0722dc3418ef30c9e15f438746838e3a16ec2bf84ff10fa0dd447381270482115422b88b907ee3b2c34180cd17ce07b48ec80608d071c1c34148b980fe033a387d2250daa1c3c76e8c231d7a310a45bc8b90e46373c3278ef3116d22e62be88b8917b0f1445dc5ef0be2218245cc64f0df63bcc912870f17fa30e49188ff5141122de91286d50e1e48049118211022e48f41698c1a916712547fb48b18a0622b628080ce91573fa41ef83d914a522a64548e73175522a61e883d9172d0b0612682c11db1229668d8c77195636bc5a848a180a20d6616e8358913b052492885031bd5226e74989cd07aa278a44ac1d90ba9224e9ae829e907f262414f47cb8f960f6c1e88b2683c7078c6cf88bb217d1f8e41f87e290a321444df83db1371223644683e107be26e2446c9bb07c6293a352c34905420a7c3528313082104e609c922291130f5462e487ba2ae24fa439d20104421e92435c02f0a0a43b241bc3a714811a0641b8b9107aa2bf21fec0d101a607941fe868090cb4804911815d145119763998c4e8c9f193c32c865d06320e9c61d47f58fea0b9a415c87d01da11b2158c68905611976415865c8d631c143584863876e45e2430c781244520e659c8cbf054a317a415c82b0cb220e2415c3190c8620ac1a4883d1d49217e27280de90af215c1e883db1655215e59f83d518c9205609a80068ba7174c40a83e313ed214e36d850c90a30f8c1ee8a52908b0f8c1ef89e2907f0f441ed8b2490730c641d38838907b0ff4068824d21c520e61db8c06906f0f4c1ef8b2490570ee41d383190cb22a1a414c20304ad208612590e2903f0c2c14f481da1f604ca028c05100aa06e240cc50709b520561b283df0ba5204e19d884090231ccc6c24619882618642f24805876629e23fbd1b71e0d136e39084da8feb3a2c17447f38c5e027432187f1a3e600f470e47eb961e10423f4c4eb09c6037a3f2c3b317511f8e59c83d518bd1f5e1ed83d107b22c9c4188b928f972cec1ea8c608f932d643d5d20922111e6e72a85fe875b0eb45e4477987721de20fbc1f70f560f5c1f18b1a8c7300c400e823086330c6432c86388f2b0ecc5f240b3803202ca05ec3b314ed028605e80a08cc713fc2ab46398c9e35a223ac7d707be0f4c52843198cba11d43e5879b263218e418c865d0e3e11d43cd87e30c73027432191f30cc618ba18cc7c90e3e02743218707240204f40ae92750d22400c1ca863923360fcc3d0869f0632037c2f6879507191f8e3e487e1a40249d43d847dd876616723ebca6907aa293a3e8c32f14f91f2e3cd92230f9319643dc47bb8e0a176c4ea47b995b60ec45ef47b587a22e223d9c3db16450d3e00e834e8f630e543d7c1470216488a3c0c12f0f011eb62d186f70bde198422188e68f570f740fb44758f360edc23a47a78dee18b42ab47a580c6488a236c37508d91986786852088eb198423a446d888611b23d0c6f70a92) (ReplayFast.packedGroup 6 0x1a242088417020e4a5422185db032e1084327895704e219d401e863a8c131a2427643218446002c38386091202105c2088cd324460224190843d0f01182611185dd0015181e21e8b830f0117762ee84ec866700141158223001620c438383330e7a1d0c34484170c0a488c093852f11aa239c3d686750de214042ed80fd23e2035435486368c0b08ac111870703de033445d85db0a3e1be438b858e8667001400587070666240420b86f50bc6239a199c00508e5095620b8411132e47d41f5915105d100161158223001620c4383834305be0ccc1a0800510fe06140a2890104a9177621e8b8310c1095643f858f030a051412a89a104f715f44aa425580161c1c911834f024e47c448981ef00c1062e2d484bc800b0d0c00588310cea1c5c90a89571be6002c1a182df106219d438b92150666088c0c582551b26001419e418b8e2e485419992230f62049c28d85190dd209ec0c5833d086205dc0078cd306e606043c08193113111ce482841688c7118c7b286051edd01a60bf816b02b641ec3049074804711cc0bf802308ca01a2239c94f08e605fa07fd2c306ed015e02b84448017480400580ff0f3a4afa07fc5dd0c0e002c3f88ea506920a7c18980ff03de139406f802716b11fc63f888648c0f181c00587f111be0cac24f85dd0e0e25ae362872691bf1dec43247f18c0e177400587070d0e1fc4195849f10d2471407f91f50f4613ba3f8c00b0d0e181c2ee8707242a1bb4393d1c50ef9181e2ee85e30b11177600588590c5e21922cfcc690fe114ce27386c90bba40646c944638c0e26921c0c96b1e6a14cc1c08c2886173db47b58f651ede3c9c4bb860516e10bf602a876a81b7036c133826d1f05036e7b4827d2231002e005830b19fe118c17e891d0e4e16342cf89b301b51c9e71f87570c671f5490044638616118c17ec30b13260bf4185437b9a3210d467c417f82fe0dea1a5c8df1a350c2e900830b044a002c67f8ef311a2346c52582b31a6d0c2e0058cff06160d2c397859f13350d2e33a830b0c661cba185d20110ca16342c4830b11b6262a185c30b131a1622185c5890bc61634393866f0616193c115891d082e0b7c154858d0b1204cc017870722aa16d44c4834a861724743d883930c46261c1854961a1921112327cdf124a61042005c00b0e46193c2c6832b12c226a448e920113670a5496f89ada1fe055c85b49a9929225824d3c78d1f29268e017801d026526867d78905029644dc87f496192c2002c391832b0b1a193c4cdc91d0d2d265e06881ee931f16d492a84f292c3010400546b58d1e1ad226fcfff200e19ec80441bb92d6137c233896080831c8c33685130ce9002e02081bb00160ddc071858d0656007402b80490b6d002e005860fa5be2fd2005c041123a0cac2c681bb00160154099802f088a16de3078f9488b317bc31d8e4b086106ee900898f04be01041ff8365052608a41448295044a19b42c6832b040a265c3d888d3133607ac09c841122aa002c2da8133005e111422c85b709e24af4250841b0375266e2c681d0932f16343d888d300c107463d8814b03a11ec638f87b093270ddc02492c325224a224c7c0410ce90746482806081fb10ac8f881d0808301044a480fd11b61cbc71f898b8bc6238a4c0c27d04f209b488140fda402260438b80fd242a14bc2c4430b8e0e187408a922321f62d6207ec9810e2e48542c480411316188c185898f082603f42ef8e4b1086364c16f8868931f01044c0898b081a188c38b891d072a23a24c5c717242a16244c5898d8bc6104a4c5c865244608ac16f8717130e1c1c099898b0b26186c6c990fa93171c5c90a85890e0e3a044c4c6f30bb9261e206870724a618741c4922316b243ec4c1c37302ae0c924c0c0410cdd25fe7bc8fb10cf63e924bbcf2f1ecd251614f822d0821118e14a80db86ee012407140419bfa1c1c4a287570082236c397859901b61a8c46986ed2402488c11487d5040a04cc017844508ba178c2ee868b095a118c0b5815b129e11cc841446392d625ec232897680830ffc4a287571bfa097c1b2883112fe488490088d3052608a41448295040a1a8c20b8411244601042da813308be00bc22285b709e24af425081bb02e2106e0ad8dad215d06ee4bd81bb0fde1dfc1dd841b1e62118c796441b82be0e047b441bb883a118c20d8f3d1f4a06ec7d6441d9f363e7c79c841d037525fe4a285e3082e0a4c900497b9ee63e6433d8f9292ef3e6c7d1867b1ee925d61c6841092e7015c02c8376928b162471f9221128a48024b8c74f082125b632686551ad125ae7d48f7b0cf63eda298c531082d25a66d38d9a92cf159c56049638ace25aa4b0d18f230e19ec8a4495d9b1219546ba40378faa00dc8ec495ba4ba1d5405749578a3a488a4aac5790ace34a24a8c4ed170625362d488b1048a148421e8127019d252698c92bf06ed251e4a2866e8133037404c4945852624fe208874f082d026606991f50131031e0638d5e92771f843a788e29053480438d83f310521ec2481d2010442240a49bd2e316d9232e03888ca92671d343fe493198e20a945a4492b88723a244754927854a2d3a492c4a71247393c20b40c7818e354248fd02d0d712476900922300aa475248dc62d0729246648c856b0aba349a48cce1f1a0d24562da84f2922310e481c8e2e9213))) (q (ReplayFast.packedGroup 6 0x155a07fc97f069503f67ca8da71b5625a2028ce3d0eba00ca01bd2df01fd000600080370c1e0dda000c037000204a496193190eaa476201bc001006e01447fa85891082219c184888b09d10146000805101fa21042d381e906ee22848d240fd800204a402888410b4e07a4900835922b500de00080fd0592488490082710e5e00dc3378293131e104207ec00102123fd4195849f007e042400080fd0882041c3e6812d0c521bac290403f8e0e00fa107c2b9041d0a9e7d7816b21fd0996276802f095e125491d8e5c821300041648037000216cc19581091f2a078e2678924821300040f185b30656127c6c785ad125a00dc33a866d05d601cc439866d0bde19d44928109099e134c37885b92401078e000803700a207a415384d1239213c2028c4ed006f0144000803703c625cc9098ff50b1211042228f871082219c84580310846364c414822c83c7255c2c6403780a2000401b92150dda422c0c8d223025a110201bc051000206440f1812d0c5200dc29041e380a20cac220849f0e510646028800101fb16ac2d6844080a3064438380fd000201449098ff50b123e1c4208867067220a412d853280a300042c6858f119e04b431481e9234a14940289146832300040c8872f1fea0cac24f826503c61e34267871f0b9d078e13280fd000206443978ff50656127c434801f059201cc34281e284cb0644000872f1fea0cac7ca41e387fa1fe20c8c0fd00023fd41648259093e1c1c3ef40fd800216ac2d385890002169c2d6874301fa465407e801f240200042d585a704b2164a07ed223000206ac2e040378dea140402c8023879e110a005c19104ca078a000c00b000200dc4a483470b35007e2cf862e8003000490040058d762bea000c00100463a941a48229000a007c3ab80af071a002c2d1870701fa065c3ef829e832f3a94110883d0459008e0028001003e008c27390cc8047007c07e864f0002002c2d187070046239c37886f50dee140490a87df1dfa269c0cb883304fd03f6000801f000a03f427390cd020e3a943ab830b87e6217a07ec01f000a488c0058127027a1c1c18588e724421bc437a86f70ece1f841018289116203f4289430b8002007c01185e310b1008e00f8001000a1c1c93a85330a5d0006002838100e6002c00f802300b2255c2d1830b04421d5c4a6886101621a2c21188690302003c000838d081a0dca185c9570b461c1c86691cb04360c2a1c0c00b0046001400f89572442168c2ee838105d605f40a28869096a1a2a1c0c00b000a007c0118957244217742d190cd061706140a284b510d1008e005801f000a008c47385b700e622c447385010de21bdc90a85a30dea21a42db86c50c9e3bf422e88d3244604bc0c28de10d163a0c27086a30b92369c1c0830a8d8b19d4345807f129916de47386f1242a1bdc37a9223024e04bc38387670406176c07e85dd0a273e542be89628047002c01188d30b6e007c2c285e30a2605f40bf4513882e0404002841306120d4c469851312ba05fa304d2490fd5008e00285b70016007c91181270bc6105c209810106120d4c0a382850f621e3401145b7803e00142db46059be64d022eec6750cda0a243d845b78bc6423a00fc01f24010d06383834088b30914276410989da249425684cf0861007e005801f0212163c13d849f079e11640e8885888b3007c00581090b1e09ec24f83cf000a433422c81090b1e09ec00285938c7216da231c14700c111660848707003e163c13d849f06831b141a04109803e484c084866b1d3e1a92084c01f000a002c084872f242a1bb431c8155244604bc22188d50e0e0d063658727082d042600f800b0e0e04242cc86ed02aa488c28d83410e8901a60bf806908c50d063648333882e07468fa87d88213007c002815d2426002c36584170822265c8fa81470fb249241e08154803f002c08489510212074400f80050ce609ec191815d028e1a5a0e8c109003e1cbc91089468213007c002800b0e0e163c084822103a20a4c2cc88db0de21bb4377807f2446218428d87450d16147412a43219f6a056c85c42558f1a12b421841d18b1e001420b841112061d3a084c0050132249200fc00b003e254400f80050016488c097848503a1007e002858f1bfa1c5c00f893b0821007e00580050b1e37f400f87171be604243459223025e146c1188485067a00c48c6401f8a3a007a084c5a90e0e488c0978519046200c48f5873d1ced00160029200807b170c05f4005801620c4002803d04aa1a1c31781090b3e1bb4700867084ab002c01e800510621c1c337821b0646051448082df0822492413f81970a5e1ebc34b41978afa259a01ec0050446002c41883170cde095404788610846065c304803c862f1df43174255800a088c00588310cde0c5c12a858f082e236c4b841978e5e065a01ec58f249a00f218bc00b10620014337822305be2c3c6c9803d04ab1cbc2ee819784f6269a01ec58f0e560cf2002c00b000a164c01e8eab0456088c0478861005e1c1c21185db11ce161445d8831121206140a28901032e0b7c208864f21e60c5c22c403d800a002c12a8343007909560058223011e21842118255082e1cf43a18604807b488c1a08223011e1e047f584ec800b088c002803d0d0e18bc70e877d03d6454427387f4807b00141158223001620c419983210e7a) (q (ReplayFast.packedGroup 6 0x19d4336807f8eba21ca03ac0410072105c20881e51229010601c80012402010403a8349069a488c094896100fe32cc2c8870701fa1fe42d6883280ff1b2c03ac073240201041e28039244604a409180010e0e21cc149875d1966373c2c8817d24e21a5a020cff50073000403a80950072488c020883101e1010602080392402488c03a8001012a078c3028975027201fa020c0392402488c0008075012a010411280f180fe0d0c3178e1d24fe07ac273818c808301d401c9201244618144ba80010dda00ec90180410072480c900922300aa000403a809501e2041c4b083fc81e3480c37986ed00fe0cd41498e4b028a18dc0be4041a4e23d4201cc07500020424911813d01e2105c01c80410e0e054c390817916b22474432802f0a0e0e5430f824f10e105e62bf8749068a11b201cc7210e0e1cb4418803916b22474283861f0a2608da01cc0390e910106084920100021c8403a80f100820e541019223082e04f493a824f02f22d6401785070bc6136a0bcc7070e92049c7a8834512dd010620880011de6105c0f5920104221c8409e80950e0e050c48e838909fe1d248f584330cf2027411890e30082076a078c00102121c8403a80f1081a05e407787490e5a00e2078c10900ea000438380f102f31c8409e922324021c1c5ac881d123a009c1ca8285161e172c43285bf0ca503c62d1874910ea03c2084c0750e0e04240bc8417032e1a1c8e2419780ea1c1c08481532402065c00090cd0e9221920cbc07502f2480420b81eb0e0e04240cb896b21c505e603a8109068601cc27285ec821301d400080952402042439682250c9e19d40c28179082e09fc257822b088206ea0bcc0752402042416f873b0e0e4712084d22300ea05e420b84af00e6480400082db00aa105c2578001012a08840cc83330e3a04220bcd22300e601d40008179062e1034432857f0b46186218bc17900ea0004209927105b72194115c57f08d505e6039936b066a01d43ab8001082649c406f85bf02f2178c2a741bb838a42b40ad8f9682130d0430f40f18afe168c2324075800201d437692232402042407886770b32073448e888f072a0a248a18623130e0452078c0750376078c1a1862f1c3a49fc07881ee83c74804911860512ea041c19c920124ea3afc6c941bb80ea01fc08480752446480402a883112b625d409cc6f3050a364c1499203028a466c0be4107a446480402a822512b60d241c68ea480ff19d424e403b801e12041c68df1007501d6000870700fe1c6433b859900ea4804911813d039a207448e91a911ba0e5203ac07f00ea0c5c00087190cee3a5c4324075800201fc38c859900ea19bc471874f08220d1c0f74075800201fc38c85990cee1c1c09c9223240207341158b83020e01d423941399bfa19dc432410989ae24fa03fc109000201fc911813d027220c40dd8c69003e0f3c0f18670837701fc9008139044620c40008721027a488c38381bb170606640f1891d046d078e390851309a106ee03f9201027220c40c2867504460424344821100021c8491184ff0b5223e43038f9d048a22ec22986a30ab210bc482818b081e37cc16d914304fe06ec47b8ae315aa48f45724139800201fc390813d24464804084870703c6133c09c83cf0b2247543e98087072a00ac144887101f904e60f1807f00021c1c3e481e300fe19b40be92010442097c00083790212128447c842f0be6106421e842d0576249448284bf082e04e418d8285096a1a8c0dd44b59de60ffc1b288d10006123c3f7877f07761bec4668d8483c701fc00087210212078c1e78865094f2164333824f09e1078e03f813d2402000438381e3090a08c433a8ea10f423b3a0f1d20100022e0c45b41db9322076c8f7407f83c601fc20b81090e5213ac3d141db8b9a076c50b407f894e078c1a1834900fe480431c8870894f078c1a1807300fe000422b85ec83c7078c03f43418e0e0d0402a822100a2186c316829e86830a84313829880ff01fc1a081090002488c25a845b89c617121e2c34b094d0d0603f83c5068205f433685911b9e266a1e2c707019a035c0398ed301750d06000807f2446480402a81cd0e3a06641a0407f821216a439483c500fe2e0c900922308a7000445e88d70b521ca4383812f024e114c22d896f04460262229c5a9087a18e42298161015202ea03fc3c50212000427f870700fe25344ab85411b6a049c900842b06210f1691181090b521ca429283c5030a049c13b89050ce605fa1e2c5a90e5200041e28b831175149608485a90e52000403f894d12ae36d4093852524020884318866d128a0cd41a391cd04ee19fc33186ef21ed149603f88bd0001144e383881d123a246a207c391161e103a278d2190721135e54988e289a749c42ab4109821213b21a0c59104810cce336894482130424000871906821662084c00106660d241a181092402488c267c4cf10c9134638385910f11133e390870709fe0bf225ad2710b22153a194c71d0d221902084c333069a1c1c0848001244649c4194851b0b210ca63fc910f0a9d021e39083950406021c0cc842b065221c2257d271244512760c28144892b231c6e7849e88cb1794080883309a213c21fec461089e119489881448703135c017849c869703740698352821320cc276400b8016358a083c71d0266066440e810b0c36) (ReplayFast.packedGroup 6 0x16f2115c5871b8a170c002917281ff03bc07f8d1083ff08440f940e3906e44b407141f38dfa21bc82091ef0f0610e43af41eda25a15c447941e38dfe3a344988d0c839717bc90188b281c732346208d6d06be038a089d165022644fa0ddc0ef0303415451b8d7882270dec077893101ff10d421c8cf081df10dc21c8ce081c732341e48b6881b307fc0a440b787c60f6c50f409f83b2075c65c40618c8e044a024c0870092000404f8017004e033406b81ed016e04cc2d180610b0a02548774061813e000406681ed17ce018404f8017004e000406681ed016e04cc0718048813f20c491180ef13460734000809f00921c1c02b80d9012a18443bd9271242a11743768061039e1a840e585e103e6471415a86ab04d612b487a841b01fd036600080ef1346027c1fb80d90d4212bc0f9914f03020cac41b912d037506063838180833345bc89f867b22ed06068f0854f019e38f443840d98332027e41880490bc6488c02480d91bfa025492880ef00020fdc0cb8ef3000207dc2ac899f020e027a06cc00107ee49c406c40ef906203ba06cc83701b103be91180ef0092168c00083f7024e04bc456851f0302110c211800f24e2078c19e877b0d15078e41b83f7225a064e0c981bba142056c7c6419382be05c47944181887a033a077c0ef244505562f182a881df01242f180490b0a038e2bf8001106e0fdc92880d9a25a065a024c0010092033436b863317ce07c40cb8bf9128102de5f382a8813f23b44794049906201249118e19000207c40cc4049a446027c2c880b7009203bc07140b7813e480411480130e0e00042c881330b121c640f88181103a37f4904409fa446027c00081f11c32049c13b8060813f00040f8920104422184017809f04ee021c154409fa40208a404f80d9016e13ac05740d98a3614749008221045221842ed809f000207c43838e1903021f7c4198c8301b2163c0aa8e970e2e1bbc41f878d0862037424d40d9805e0fdc3ae80d883030fdc0b38b5306e606040c983e681b3065c083817e813f021c900822110c2027c00081f11906018204fd201044200040f8809f0552000490082210452027c43085db0e0e147428d81bb0dda1bbc0ed80d90b021d1412a868a83b71c5c76641bba40200041108229013e176c10881f71de60fdc41b81f10376065c4cf89af020e17a407d41bb80020fdc38388bb0df2059c1928dfd0aa506ae3478c4e834703742794199a4e201820cbc19702d6055c7944197a0ee056c7a0418f8b12164438c8e96831b1c64120413d8cd638fa09cd0a102ae43c2084c6550c92311c1d08cc8820f26bc324899e81f71bf495440ef852a38fa06cc66d02fa07c40bf409f99062182043c0fb0c65020663c8e151af101d669182d280df360c8208d7080db1a8c05c82930522051202dc68f1ad100e60cc82490e3a0b0408840379a1e312c69f40099a9216c469a40059ac2354c2d88d3a800713e481b4001800600041568037082d000e00083772586105c000874b06ed000601c8009240204f400081e91116169c420886707e6456c27483588003000400480391fea488c001804111b6001436580092402000401c8ff50006010446d9223000a048c09e82930e7e19bc02d822305ba01b48f8863f23a2453a036c45500da1a0c21191aa80db1cfc379826521ed016e1a58639090a4af46c9400592ea06a420b40038072488c001805b240204f40028029019a035c118885903561ca4277405b86c61892002c0030012488c0008721027a4804383800511463a5c24282fd0a760e52002c00900021c8400180ef027a00e47fa87070fa6488c9008dcf0b22001402d848505fa0e543d08323054e44cc7d79183035609b439481c480b700240008721027a488c900870710b2129c11084f10986021a002c00100121c840018039244604f4900870700b608c424282fd0ce2081c1ca8549000a3b2443486c101b1016e01c87070006488c083885880071c1c0018075001204f4000872100723fd438380030fa620c4911812300e60b1c215866f11b60422001cb83001204f4000872100723fd438387d32446048c900800305fa121437b8395222e152491081088007002409e80010e4200e47fa87070fa6488c091920106f2063c2948873116e10642158959040a042439188a311b603bc149828907e6105c1ca80c503ca06ac0d18745106a14fc34584bf09421a8c12f83ff06ca0eec3e387c50efe49a4982926f251a000c09c805b12ee25ec63f841c80b7020402d806d00de027c26f846705e240347f681c725e104e609c89770cfa3df209cc06d00de027c80784672011000e24780028213164407880fc801300e400481e911d2219a01dc10106a5002600080390012488c096804119664804635803b106201cc32781090cde0d0c31781a912e9042637986ed0dea115473e931d09a500ee00080390012488c096804102524804635873f0dda1cf437a81091d2e258431c8139035200ec73b83808273105c20985b50bd9042600080390012488c09680411966480447181a912ea0a4c1e240418b221252004c03900120104312862f0356488a03ac0cd01ae02ea039d20104461e92020c00900721c1c10484ec801301cc01c804100ea104420b81e50b6a002408488a70d9904260208075244600e420b8707020f06ac3ef40f18e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x355c4118cc481c713fc03287811b1902de05b8b41016e092204fc09f143d036666882c3168101fe1ed884e80af42ac7998467216101264d18056807f15147244039807e00e42738001007e012401c9201044a0844102807f01b20444071866b0436488c08b80f10ef60fdc70c80fc81c70fdc41b80e282234804112804900fe081400083f7106e37f4071d12d1fea044203fc03f0072139c000803f012a48040248039106e44b42dd8225040a08a410883f7088203fc89c82772446045c091807f01fe021407181bb105a1da42b9851480ff3acc383866722ce027403f4111888216341958112820f26b40af816f210503be07791008073012401f85a7020e21cc7eb81170052005c044863f17ce233c0668001106e0fdc01c863302920254096811082932f9c35183f7225a0984156412d888e03c2083d223009200fc083800107ee025470c8039022e04b4900821101e200bc0a4813d832e04462f18192820f00e43518001106e0fdc896824081fb178c0cb40f191e6267c21c81ca807300046fe8049106e44b49008831244604b401c80d907ee163470c8192807300fc02480950002480491182210452048c078803901fa21ca01cc02b08aa00e2078c0492446048c9008229007e0254000829501e203f641b89b681e30fdc0788837225a059a077c1572175016e06e83fa807f012401f887300023e9c2d680d7019a13ba01fc8310002012401f82c101fa016c41b912d1de60fdc07784330842109c0838ff5010a35d46c085e90c9204246024107805e044431d86372402076c1438149032503be01882bb000220dc1fb8ff5027a44b46ba80ef0222347c21c8d810c92459a077cdc50b0e45940ba913e80b700fc00080490c8619ac3338107106e3bcc02d84331fea02146ba8d811a6204248f6405b807e03bc02485ad000220dc02d866b07ee1c1c7fa8d751a3e10e475987de82eb10e413b40ef8062012401f810700020aec02d866b032203ba084cc6716f503be41b83f71fea35d4077911d2271041e33382ec80b7000433586670c8644b44d7899f1fea07b44798e37245100fe01880fd00020fdc02484ed106e06641328175007e041c2198ff508421094084824103c6016c0c686550c9235fa0f1c3f722f6450412c82b4821326bc4cf86490455041e07e84ed009200fc0cc81070211016e02d8d72821300041fb803104ca3fd40ba81e31de604243f18d731aae344c3ac856b109636e402d91410d6e102c41c41099fea00c4132817500020fdc08482550872459c89c82598c92195449b8d76821300041fb810922f5041e0248ff501fa13b40188265007e06640008106827317a430a890f0bf5041e4cf86fd11e626bc7798439020e4614698825923d900fe2768049007e04e20c6cef304b209548f788ed042215640c6403f80020fdc01f42779a32249c63a413980923fd415e864309da00c4132817503323bcc00083f703c604e43f18d730dc61d6c359805b80b635ba09cc277009204e407e84ed006209940cc866d1fea0af432181751de600041fb829122d244e48b1825904aa19ec16e891911d90b76224835b0e0e1c642154291809213b47fa82bd006209940ba800108720fdc0f1829084ef00041fb80491fea0af40cc866d005e480414a82dd0e3221ac5e68277032d0b760a4858903250af6000804909da267c321803104ca06647fa88f3087208aa132c225057908ae4cf86fd135e3bcc4ce8d310ea208ac37e86e305860cc2115cef310ae1b8a0ccc0fd033204440248001106e0fdc6fe912d1fea37142c38d891aea19548ba419989da012400080fd106e0fdc334912d045604e4210845521f23fd46e2858702ea35d40cc916508723462115c001009213b441b8669225a0fdc115803f8846003c01f422b8cd217bc7fa826521ee08aa132c5ad04c90ad64b68d72855b3e3c0ad90a684b3215c198868f0f95072e47988f10abe0ad20c6c377031a096207ec00107ee012407e8139001e072c2d68fa710e63fd43a38001106e0fdc35184551bfa44b411541cb809203f409c800107ee072c4398029011a005c0138be714363e9c3a188d9106e0ab46fe89ab12fa254c472893d187a24a20e5c04901fa13740188a1b1fea13b40e58e970cd61c5c9118b670d5a1f0c40f41cb800220dc89683f7045611545b387f88273023c214887281fb00041fb804901fa072c007874702710b6e37181c916ee1d442854139827237f435142919de622e43898777052104e600083f70396003c02480fd0b5a363c41b86a3236e44b409c84bb009203f42d680011f4e07d443981b5005e48ea09cc0491fea00047d381f510e600bc2f790f704ee162c6e28138839703f402481cb05b6422c3768e9685b7012400080fd106e3fd489681cb0d0a0fdc2c88dcf1d72363a0e5c0490002023c4398837005e136435486a3236e0c5416e82db0cd21c5c0e542db80020fdc89682db1b1d0b7691d84b303ea3c5a16dc17302ce0a5490040fd809203f427682c18ef6488c096818e856b267c47989af11e213e42f4879b0a210ab643991f101aa1ab2153d23b200903f602482a709da1afc7fa8441010e03f2153c0491fea1642136c7e311720cc46f6826c8523229461141e38dfa078a136c70f096d09ae6828d5484ab347468b8d1a801300246ad424987ba2772120c66d02fa) (q (ReplayFast.packedGroup 6 0xecc5dc812f1761063618c8ef3076606342438bc3176a12945f2418d831a15d41408bae808f0cec0ef8757008e0aac14c40478676011c8ec82e500364542136c3490cce1e2a135c57f105509961c581df0eae1394315425995ee0f8c4f5417582ea27ea125c0011cf1067621b819c810b021473c424987720e7a120c5210cc20abc28f402f805e206211bc5f105a90196280806483f704940fd422b8abe0aca03bc0f100ed08a639a8370844b19541664221976a12645f2420f9ce20b84875412f8ae210d4097420d8e42050c283903284030edc3f2412f8df604bc42d87250da23ff2097c7ff025d07de28a8dbd019107b6386870b075a211201ccbc7076200e20f1c6f70de608da059c0b31ce107765f483d31931076e0f485a71109075e1dc84748397226c36783e1099506ee38f80c3056e0aec15c8201041a03742fb83970a92125a0d1c87d06ea13fc2bf80ed09b604c20ccc8fd0f29065e2ba91ba83270cec05c4191880627aa0c6c5751775062e2ba818183020f841ef89d283032bd41f189e882f3279c1f183e115e505d639c826f07c22c1a0a4cdbd23fa29c2097c8530eb104b600683b707722aaa042c001010904460468fa70e861eca057c345015d04260468089019a035434a40fd805200ac2f940f1801a1c1c3b540e38ada153206ccaa9019f0edc8be40afa3d61b0a049c92f192102161dc800d10c5020627d8aba80eb00346fa920080df13f4477405da402088c43040398af615a455e40138e6a1cdc590400d8072003412780130e3a0e4400086d7001a1c1c000871d049e0e44750805d058e050c0674049825e1ac2009c00d05d600e2006c00d0072236c00680130e32000404a803924023a5c14483912242068c1fc403f8b0a4882009c00d002600e49119201024604b2009c0392446012401f80128093003438d8148807f003401c92210b0a0442009c00d0e36162407e81910b29003604980010e0e00fc2d680af00ea00e491192010e4204a4110800d00263e9c3d28591009212542a5842b08b6394a009c4e7012500360008013015e48041088831010a04247c080d902fa21bc03787830102003203ac0af0126004c00088312446480408b821101c6139c03a40e39b123364006911d1b02385441787710f222dea006cc8d1ace2da46b6831f001902be7fa803f81e200fc0bc920100721c8404986850002247407e888f246605d201fc0f1002605e491189b7007204bc01f824b0fd2024a01fc0392402088439080930d0a20c4000870707220e5489086d7015e038c4ab805d09c600fc0c54179a44603c404984e7002600040f8827b0b1e38642e1800521fa05ac7d64139842203ea078d2010422004c13086a3000220c40fb817d0cda3bac7c0886f0f0635d40be808100dd02de1fc83928127024c01c92232402048c05b812d1146000401c80932402488c05b88311fea048c09680950422045c2ac826d1de603c446d4049850e01248ec40f18422190c0f980f10dfe344a078c759103603c205bc831012648041088ff50026000407f8109016d01d67c081091b8a01d468f412d8e361664144906c8207113409c4093807220c4911901d012604b4390870701fa48045ac891d050e0a143d5838d111d03f601c891d0729024e0968677007204b47798001106207dc00987072446045c80e8d750dfa05e404980fd030217a432481028303325452281951a8d04b601c812d030204460889200830300e4096871b24460526093906d20fa4802096c001002620c40fb8d7502273bcc67d82811b0102de7798d750dfa02da088c71b123a41f41ca41038dfa1b9c37187630ea237e46758a2318da077467340b7a3da0602049c1f1016e024a06cccd519860364665409f96ea41ac5b440939682287c650809f0125004e4188001117e004a020c72510b6209c30090a3125e33d2009c0390632044c000812d0222010400980290056035c2f9878f11f1004e7fa85a90e421a143839223025e049c70c8013020610f425e920112b205143658289071a0e42081c0330c62091c0c68760809344841c840418002044c01c8319025a139c02083d10e4609ac0818ea6808300e40888113025a1a1418c8723009248040c78d8f00820a5477140498222044c09686850072063c02487070e7e1f22024d223134601240a48e77009e04ca0c8c28924010446089812d09ce044c096803902223fd4391800103e2163c0c88017004e03348ec84628323488c0938e190322091c83686ef04423b541074191825e1d4c3c041119a06044c09684e70072000491181172402084418c83830e4a216c0c887e3022106461c1872510b61ffc4138c79076e156a0c6c6cb053104b601c80010e0e06347fa81f7025a05e42be819082f31c843a48ee502f2017400741919de60c6400086fb244a1c2c6668ea31ab504b62be8039031a3fd4779800103ee0c64096418d800200e490082112446045c2be8ef3063209b491286d30e1603ec20f4175850a0a243664167850e05fa089c57d0225052608784da825b04b49124113800222fc01c920104220c6400081130fc61dd4912870b083d044e08986d30da21c2c3e580fa82271c945b9885b104e044a096c3b71089044e42b87e31c2a1f2a088c3190df6209c3ac86d90e6e1ccc3ba85fb18e60844245864681fb07840eb8a3a81e3) (ReplayFast.packedGroup 6 0x1c841ba887d0262050c1ca824f034502961ef824a8083209c3ff850d0a2a1b746a14039910e2cca017c02f000204b4017d0c5059a00e401783ff0632097c19d8757048e077c42080410d1201ac7459151014a04d4243837920a6413400383c30f6e351433e9047050e0e243579020814b080418c82cd0072010401786890676210413582dd0ab201ac1138743048e0baa020c2cd0676105c0178041183a4b7c3c5404180720b3419d8841063200bc020813503be091c3ab801f22a21a8c3fa80b90b4a1d142438e0a80830cec20b81df0e0a24040a2933d19a500e61668041218a0b340578039005e0c6405280bd0d1205d205ec0a50f16307402582bf032e032c127825f0c060ffc18c872306f237142c58ee31dc2458489982f3048635143db83271c36039c87f81ad202902963c58c1d014a03343ea40a58b561e2c60e804b049e0c6439190e301964b7c2c780a52506041a057c039059a00bc86282df183900e61668041218a0b3401c802f048e0a842089151267a0b92020c33b218900e616690c5067600e4166821f00820f348a881de808300e4108831905821c142d580bd0e7a07bc39084ff008202bc28f40418ab20664020885b0da624320f7c21107060b1205ec03906320b3401782c10b561c1400f8319017a077a01cc02f059a007c01c833b005e0b3400f803905a2105c0ef821f03de45444e04197811a022417440bd80da1d1201cc211063208843cf80bd0522156401c8721032e1c14436887709fe1cfc02c8490817b0ee405e42d1805e0b3400f84ec858b15f402041a988722ada065c24f070e032c0d48470853711bc1fc4247848e087c14d42b5804e1b5c234410f8e3e1c1c5ac891d021e3a841c982530c46187437c811522420d5a119c0df0ca648da09dc7212402088c91189a3123a04ec9248394805f00bc000812d005f00bc862422187722012029c029002e08ca017c00d005e014c40b82d1011f1d5c1858e1c80a700bc029800d0e4619b412782d1067621040ef83f304421a2434d8227056a023c27442b58e0a21f448091ff078108860ef83f3067621043ab800d0e4609ac02384410402089c12780df0b7e115c71c869108e20ca472590f68353050c750402f85a206a417b82d103521a1c01782d50d3500be0d4866700a60b4439182b50b2200bc70e83f30c5e31a4390831908e2141411082d90c8a037a110c2110e46373c0068220856b0b440d48e1d0c5e074417a836f032508860cc923910b638940fdc827044106a61688053001a0c64391866d049e07ec0ba868917061a6c11381a9028611c428284551d0e4c7419441fb80a60b44391866d049e0cec38284ff03da087c11384ed17060b141e682b50352150c0a183290d2200d41c281fa858b2e0c336870509fe07b4113800d0352050c2388131077908061d9890a83db093c19d869b05321cf4208933d1d9e454417241a98cda06261278ea08303122423e4053831206a40c48053015a1a243918181067639941e6821f03da19b48a88e1c83db454474841818afa062402982ed0e46163c24f800d0632060416290a908720bec333833f03da080407c87250bd208448d342fb801a0c6487088b510b61c949a286d51d75014e0c480530353204c1684053801a0c640ba82fb06761c8c2c7818905fe18bc70e805305ea06a493f42ff83121c8c2c7866d0e3e093c029812520d90bee391800d136206043ee82fe85db0a5c14a80f88313003418c872305a20cec176868905f6093c34d82110602023c74883f309d21c8c195818886031a2419d8705060224040ef932b01710c06344824f0d36033c2c78b830e3e0aec12782270bb6202c17ed1e71d410bee391866d05ef31a470e82f187e61fa2176c319001a15f416e42eb8bb6090216ec06b042248e44fa82dd21450b7e8ee841685bb1c346f742d585124d741c54189a4720fc44fa8189080628ca168c00d059b1c8c734408f811a005c0158089011e3c545aa42c1801a05d61d98174857b02342464181876e060215dc02d048e41b215cc7b5173d0ad6032863c856721bc36f80fa855f0a9416842ad9cea48ea155c6ed0f9d09660188e6c83a7074c12c41db8e6e0fba059c1db016648ea148cbd311f908a62f4822884cb2f5c132889480271bf43ac8b5d0926086400942858e6a2b2a02fc05f18f109be2be9238819f199c00f406ba40201ac72d920100d6388c900806b0e46033c4d8418187662e92067c0cf0afa0c640c040cf80d6033c0358723001a0e8a0cec9e907ae2e220c6c4c7247101ae0359201218901ae035800d031901ae035819d001a15ec1d98bd684cb15dc5eb419d8766067400689fb07ae2e6a12cc2f72509067632c83b30339092e10c9238833b00340c5cbb503030c04368872505f6216a0bacbd717860c0c5da412f865e48e2035d201218a01ac1258723008e0ecc097824b0632480437d818104b21ea442e81748303092c900812f06322f7c5da8bcb033a1ea2097d201031a4804135806b04ca174c0c0818b087604ba132c24b240209ac18c83b30afa121c0308bc280d7480403590c482f30ee42b48a6e825f0ecc0bc406b84960c64900834904da04bc035818d87662f7a035c3b30afa0e0c5da8bcb04422f9421b844d104a20b42f4874d0eca185c0358478825f092c18c920104ca09b413581cb031a))) (q (ReplayFast.packedGroup 6 0x479c027803c80430aa4010837302c608f2037ce9f08e500d60028035045101960a3920900410186030816b02c63c6a030d03d02ca3d2a027c8cd018d00d646d80a31d5100161148013006a00141788ea4805f03b41de4005809e001427f800d1d4a012c032864300c200ba032c349001a01943a18417048247d43ed40658692457c440402f9f0200ba025c349049e199c0cc924721c500162e180050b1e09ec76f804b013d01860e8862e80970d24382871f019e199c1368199029e012c03b404f9d4a0fcc3f482d91d4a0fcc06f8113004b0d2400680cf0cce09b40cc869f004a041201ac229002600d40308065001a018427685a90cda05f438282610d463bb43d58d8720d60fd4219847f1b6604c402781610531019600680131f021bf4437878300dd0186276806509fe093c7c08705014e3a847c086fd00ca13fc127871f001a050c0308db3048a045c098928100aa150c073829d0fee0c6c32186410bce03ec4668b7880c3093c0068433087e0184358864302e6490a032c71f0576093c2c780650442176c019810b0311029e006833b03da084411380cb0c860a5482080e717d2046c524403580263e043828229001a1bf4437878309da00d413086a300de13fc3f6817d0cda3bb43d5923b0cda029c8ec82990676224c1e6406f9b0e2fbc69d8d531b0205f463c836700dd00d62d582c5058200d41e680f9043e02f409542c58e3e16ac15d858f02550a665bd8d871b120b0c6c0425d82d2058c6dc420d97aa2d9410c854682830ef40a091f0825f2dec6c38a4d17de017c64f40a590820cec05240158a06145c28c801480130b648ec86770b86236c3218dfd001a0c6c146816d024a479c91d8299036a02fc04880090b3a17a4097416d8cee1c6c7548395081a1e6200ac01501561a6205ed151049e48d400889650a8639f201ac4ff0e421c1412782c1006a04ac43690330a3e0834767934904ba029c05c90e3263a05b46ff4035849e13fc3f68721001a00d416c8411072a476487183f301720e340a1926b26ce112c3218e4b01221e5c05e922e806b093c01a42c1849e13fc3f68347066a476401a86f31b26480c160403589fe1c147678035061a2752160ce4b1cf900d627f87ed0e4246c401a42b982fa19b483342b390820abe19a84e88533192c14c4291979e351c6408b5f04df17a42d741038432040a0cacca7198e32bc5f48439023e0652135c8eb121e0e6a132c71b0e061bdc3b3418b9d3e062c137422984523a7c1488095001a0acc33b826b055e10e432a82650c1a20b43b2876d213606062b9818085670704114429184521c6c74f800d052248540e0855904ca0abc159822517950ace1d5811f196210e40cac4f9032a18320c5c00d055e062c84d429184521c6c00681f9242a161413541f9801a426c00686fd05221cd40fc8ea319610abe5f683ab19ad0a468398cb484df0034135cbc3075632aa132cbe507563332125c57311f5040e3248102848f10dc17c84988257019431e843f0256149a114c00d1cd1062640584430a45042e085818884430064836418b8872062a037c71100dd017e10c805e832b0654416420189f2157475e419d941e06720f7c53d17320f8450b41d79da22c141ea8b98834710e40d1864900c1068e37e8d5921d210e42b5818c8333199c60e4197843203ea0bac17520c1062e37e818b0dce21bc3b487831d6e1b7432a85f8832b1da4288418d85b61b6436d876f0bfd062e36c86db1d6e195413a41798dfa07241b682da82eb21241cd416f93e60ae20accec1178104be10c8158820f10dc29540e7849e003460e81070531027e37e80e71f021bf490b880f0502027a096c35d0451041e3218211208205145f4409f99c633ac6368a23240a339a030d06b00c2027a035c6fd0dc61d44497814517c500be035802f0dfa1b8c3a8806b125e041c21b8b4681cf039c6ac406b8dfa01ac8948b6e820f08642fa8df91765039e6a381f91a6502f66408bcf055e3532057cc81179e20346a6406b8dfa3ba48948be280c33e040c6402f886e33da009c02f0026005c014806104624804009802f00c20c640cb889f119209ba030c013001a0802009c0bd000201840358013017a156416486fd076605bc0b4857513d22edc0ca8b8880c34314035802f063202bc1d98060815f02f4009802f1082029616c833509d202ca035c0bd002600bc0528559059202bc117806b01ce0dd443e8131021611bc27440e7876605e2057c013017a02942ac82c90dfa02bc1d9816f02d215a44f58bc5032a2e2a052d0c50766004c05e802f06321bf405280af03962f2c0ba8b9a814b0c64164857f1c623bcc42d887b0eb1004e05e80010afa004a030c4871786072c030401380260ecc017831901ce1cd418c802f10f604b2009c02f00260ecc37e89fb17a2072c39a875910360992009c57d005e0c6400981d7025d004e01784c1063202945e88bd70e6a062c05e802f0dfa21ec08380132472489416b86e309fe1f9c42582110da62f943a887ed0bf2093c136843317da3c0c6dc812502d611ec35984490d1a0ca20c5c02f098200bc43d818a832f0ecc1dc8a4e831b3ba45f4418b863202940c5410790f60ecc08341758e1a47da0a2c6fd056504be097818c825b23b45e1410797ae2f2c5cd87370ac5039e5b080a517a102f609682cc815f) (q (ReplayFast.packedGroup 6 0x24c0e7816302d6024400491e71e3500d623a88db244219bc2d586771de608bc2ac8703082e10440e78d97018608dc04983e90e8a1a2c00a87ed0142222491088db0e361c0c20a8034814316ac8f3928321ce3c0a049c2130122479201ec093013200f204fc71b0e0602841c740998d96236a049c77d082d00260488009263202fa048c32f0b39023e4768a6c80ef40fc13e8f0880df442c13e8f54809f09cc13c8f0e8097012c027405f88223aa41a58ec680af03a40f2838f10864da2027c9810c6a3d3a025c27304c609e47af403d807a00141e240478a760b8a01ec0050132248a01ac02d003244243dd858880433c240ad901a800b003400980050042241c196893d07a61cdc04e89ab0bd600d419d8139057900d62f58907013a0394472826900be045c08f8897108e257a010c005013a003474f871b007a008404a9215038215642c28035111627d4441892b033900f600280cd002e00f48ec800d004e1c6c90a8585026e035406b80951226055201ec03d000a035402383f91d21011e01e8005004e005c015802912de062c01e800501ae07e42e28e58807b3a7c381800501ae03540668027002e00346fe922123b21564010888b012a16140988913110608f405d80d501ae1a9c04e803d008e24ac12a4047a046056c78f403d813a2664470893904de2fa2010c0051d3e2e0a002c013000a008474f800d17de0f4c64f4035801a22a40b78887109600d41ec84090fae1ad45f44035832a0804495836b1741009632a892a804300340028943000a00340098021004a0014010800d11b6488404a86430b0a02944fa819d1c4a08040c8402583ae0cec42081ee804300140068013004200d45f7800500420f4c0128035801a37f446d92210d460114321855900ee073c01a8bd70baa07ec40d403586d20f4c01a882d0eda00f42ea8c86807b00d4413884b105a1db401e85d5190900f683081dc806b31e404940258026327a010c005001a21ea002c229000a00847c38013004a011c74f8034804b08a40028021011e00840098047002608a400280211d4a009401e4047801a3a7c5f7403d9d3e327a012c3e51d3e00f411f87c10f7a1d4494b83cb00963e1c006802502f602bc5af403d9d3e418a012d055148900861148005014a00840068013004a293408d8bee804b004c1148005004200940ef8f8107ca003437e886f242e1efc94b8c9f17de0cec11f915304220a8c1738689008d0096010800d00262fbc012803582362932012c02100263e0437e800d10de1efc5bd812f17de086411f85a08043001411480a50e36001404a82bb045248842c2855911b6190c6fe8703001a008419d81df008a1d5c0e786a322a23bcc03b819303e608441728091016200742f986f909ee121c37e86e70ec606841698a30804300149108585001a121c91085850ab2236c3218dfd006900161148013000a008401e8e9f06923a947c082d907e6037c012804f003e1fcc34382d524f61a6c05681fe809f00340d18d1e807b08a40108005002600f40278f8100ae0844037809f02d21bf408b800d031a10cc051811f16c5028e2d680ad0aca43e40db80dd0559027e7c086fd04ba3422037c2110dfa21bc3df800d0a8e01bc2b786fd10de1efc3738769001a312c3708bce80df2f0411f8c7480af0cec07c84ec809f00f41148005001a37f446d92210d46190c2ac80771de6013c47681f306da2f0a027c8ed0dfa21bc3ac80570f06212c08381fd20c21d7a01ec005001a004c01e804f1a3e047c5f7404f9de61bf443787bf0dce1da4006804f1b9e01ae21c8514807b48842ac88db0c8637f47798005001a1bf401e886f0f0623b4035836d208224bc68a406b97d22efc5dd82c315e900f632180359de600340354021845200d41a480211c3a18bc34383f323ea0fac93d4021806a08a41a4802105be0662010c005001a004c01a8e9f080e08a409a803d0041013e5e08c750dca2d3a01ec68506923a7c006803d0c86013c440403d880e3e0401e404f96ce20843f4403589da001400681350452004c0378407009e0afc19d8689006a16446e7824f0c060ffc12f83791c06381c822905105e6090c6a287b7064e386c070903b0f461d12027c0050452004c04f800d00de16447c08407026a373c0278e031c0e09dc0dd904a813f004c01a806f801a37f446d92210c861a8c03b806f01d625e40df82c3177901be2ac806e80ef0cec0ef81930d120cf4022927b01521e8a037cef300d723b437e8759109601ac5f48bbf20c22eea035c6fd0eb2212c0a282191a3a2d348308b4a80af1bf40e4906b22523452010cdcf0b22008201ec06b007a0562027c439039100d60068407026a00d201ec6fd10de1efc10686e70ed2316c14840359b9e164415c402181fe0a2a004c00902c60bba004d01f02ae40f2002c0051d3e13b42d48229000a1c6c33b82bb006a0fcc46d92211d3e37f401082d9002a037c3f691d9009e105c19d828d052605b48f3803d00122d5a027c2d90fda476425f85c30d460aec8a8870507fe097c20680b9079a019403b86f9034a48242f9923b0282109c062802f805e07545ab402f9e321a8c1908057005e070c0ad8f591f0a120c780402fa1be436c2338f3e804308a40028dfd1d3e19dc779871b0576236c3218705001a1bf401785f3120a01bc18d82970042) (ReplayFast.packedGroup 6 0x20043a8828f0c0229ac54d87731889029e004871b242a16142ac800515722b2c4e58a7d152e143c3c2817b0ffa073c94b837d0825025e38d85990c8648542c28559000a025c0548063006222ac05340a990ce210473883f31fbd025e0028096814f1cd447640978e3648542cc86430b0a1564446828511da2ae2031c063075e0ed45d14063953a0eac538403d807a26ec1d589be806300c45364011a40207c448e8167072900260538e950e06002491180110002018c04b871b0b3202a408b80050c86472c2ac83b5125632da053c0110012488c900800100c6025c0548211022e1c6c46d92150c86156405340a9876a328a04bc0630022002491192010002084408b871b012e236c33292150c86156404380a7876a24ac21c8621198d025e004801100c61c6c2cc87032446001400081170c86472c2ac8087012e24ac1da8cce812f190c82f4087876a32aa033c71b06c1018e00280092446045c008871b11b648543218559157224ac573404180c62a8a004c00900ad00c61d58a9880130024008871b0062166433280051c3a18bc6cb804105e211041d78343178610e40388f7f04e6099c03786091ec501065688a7d0c5e073c90a85990c86156455c8439008236ea02ec3b5173d00c60088005244215640188097000a236c32192210ab200c41d78bc320be2fb2018ca7d15722a5c21c873707a605e2008c009000a0044911805d0062019c38d88db0cee199400d406780223fd400081f10012021c381805d244600c40028067069e499c1b940678e3619bc84f801a80770ed401d40118012004403340a3876a2e82008c00501261c6c2cc86650c8619dc002862f1b2e004404b85c3075e2f945e5859d048e128c1588bb4802300445684067801200140338093811e30345554067800a236c91086430ab2019c049809f875e2fb2049c00511b6190c910855900ce024c04bc3af17ad024e33b8093075e2fa463c882d104e1db44258e090ba9024e10b82730b3a247a033caeb0dfa019c53e8ad1152e1cdc1e98db902c60512033c3ff057e1bf453e8ad11186230454b83690e6e076c61288cd1b72206c93181d280c70eac53b403b875e2ea2010c02d00420ddc0ae8039a0da4924234402da402488c0948123090a41b2004c02d0012024c01c8063013e00ea031c009005a024c01c803b000a019c1da871b242a162446d866510ca1c6c3819201244618e495f812900c63784242820707220e542a19117246610041f684610182184c7f34067801200b4049803900760ed401c80931fea0024016871b242a236c3328643199a24bc416876d24ce025a01dc71b242a156446d86650c86001401d8acf0bd224bc412882d0e9a1da40338ab30872404428a406791b6199456786430e3619dc55e8711089a185c11c906d024e165a01dc71b242a156446d86650c86001401d80670f4e1bf4051818d1571028e21c8ab880cf2a645518439014624ba01dc0051fea214447f871b242a156446d864316ba36ea01cc093005a002401d8067013e0ed401c8ca90cb615e421c8601014720b474792228073195c2bc80710072412421c8caa80732ccc01c8439209d019e01d802d0012001456880a30dfa15e40338a6303522adc1ed818c80cf15e40f0865500ce4a7452b40a395322a9c21c88b50caa02863f3881b030100ee004802d0076024a04fc3b5197500ee002803b076a3fd45a18cd70cb61bf418e86b91096209c81885fb0db24a7c50e403b95a23fd401d865515d500ee428857916ba206c01d40938012015e047805681230ed41d78af0811f0ed41d78bac80af00145558005181900f61da83af13c900ee93385d4805b08449008005099100860e6801b8036450c71d906c8037479c1c940118dfa2a5c5708acb158604b453e40098002236c00485c111b60024909803d000a08bc3818d97002219dc01084c507d21eac016801b01d20ce404f401b800a104402583f304ae006c048813700ed00b6002822f0d9610441c4804a8043004433b88db000a365c9098ef3045e190c23a87d107d2422c0f94011a442236c0028d97242608bc38d87030b1216ac00884c507d2422c3fd80650d8e078c208804b07e6095c016801b0416146415340118b12365c909822f0c861c0c3e883e90ff60194363841101860244008925d004100460ea8a5b242625d40ea908b14b2297c1238a5480130014004841708260fcc01d4009807a001446d864324421c6c049866f0022002426283af17d221ec820401183ca0d2c0748ec700210026002803d2442024c46d86430ab23bcc0048475011e365c11783e90cde1c6c381841100ae024405085390df218748fc40a191b60014910866f03ca10441f980df08ae1c0c0dd82371b2e3bcc2ac889109ee1bdc02880a103aa02ac34581ac81430b4c52b40578c86011c2f384751de603ea008c01100ad023e197808e812748840048588812305940a88f24805b1c6c381802d04ae449a01acbe904322982004c03d000a16ac004841708260fcc1a980f3012606d2004c00911b60014910866f007a16ac117871b0e0607946cb809100be012c12886230c3a045437c87fb002a1a2a004c8db000a488401e85ab0cee3bcc11785590e0611d401a89850696171c00483e90ff61a2c048841307e6010c1df80f3012748ec09281b881230794074805e8013)))) (q (q (ReplayFast.packedGroup 6 0x6bc58782e880730014006883b005900d6010801b0e420014006800306c2009a018caa1159a271455a86ff1269006e00d871f000a008491182fd04a6479c05b401b800a008400d402da4020012015d2230009006e00680030036009e3bc8ad9076a330a00dc00d0e36006c911812700724802010c0010009004e01a8ab0800b0014013400b8f7200c2002c0050006004c04a803c800b002c01580031aea001419d8013000648843ba85590b02105c0e7802117be0f4c64740298e4246c2009c0131d3e011a009c003007a000c6fe8d2f1ad235bc0178d72800b0014005c723008d002601d8040800b0024002800300160254018400b805a002401480030062001400188db244200fc90986430ab21a043ba800b0152013c02483af1762232c4f8400ba426001405480050b4a000c01f804f0eea1a0490988db0e0608bc48b81350092014c39e8013082e104c4c2804301e60aa41d792830712002c4f8401383d6365c02f91d10025014e2d288db0e06014c20b89851e09012655f822b138900b60048029001200b400180570062001411780030e061c6c46d804900ba1cf43638841082e10440328d97037a030c0ea405d800a0174420834d01650176002803f11b61c6c3818003122e04d402e8417130a08f403282a880bb48843818d970bbe3c1202bc009005a139c00240539b2e3c12027cab5075e2ee2024ca5d075e2bf2016c0030cde236c6ba4009801200ae00182ca80130014004809500590026002800300120294305400980062f7c0248003001200ac00188db1bfa190c6978d1319e611dc6b44009800a0acc0018049001204d448b804f0b1a34b41958d111c0a3112027c0031bfa1dd46978d13147e323c6b48d6f09f21a740cf4049800a000c01f802b17b900c60188ad8808f000c01ec02b17bd00d61d78bb280630ebc5ee402f8c9a05d2016c0031ae900160018bdf000a000c015c3b31ae900a60018404802b050c14d888e800b000c1658003000a37f456d80030029001600280291d3e08ba014c005045e236c0028293082e001400181cf2442156401487750d020082014c8db05261044321806d0512488438d85810576099411a924f00aa36fc2764005800a3a7c013c00315b600561d78bde800b019c910855911b6190c00186810eea00142c08027063600244378801119a0052013d221000a160400187750d02156420b81cf004300246dc8d56802b2f6c01b811f1a1d001646d8015051a0a5c75491d1000a175c2d588db051a3aa48e8871b072a49ac8f381b2800b000c91085590b86001405f91e700c1005620883f30e360ffc91085d7082e241416c80df097e16ac15d84f504be1c0c2e186a301721fec032868b002a1fb48ed81a50df217cc90483bd087a48ec92e802e8027013c03b40098dfe1c045dc40058b3a28fc08d8a3f191e355c6a08d2f03b20872001c009000600140098aed076a336200bc1270091002600080090006004c1d78bee8013000c002801315d9000e00480d5004e1c6c00280030002005c04a8147016d005e0158027002e00a49008231244604cc46d80010112023438d87031f4e044439f8f15242a19940108b0f20060e5407e8046805719dc010c0010e360ad2001c009000a005c04e802b0e3600840168095242a15642c28445006200d421c803d09ce000a01ec053019a005c94480d502120d5c048889f00dd00d60048021005a1c6c90a8585006200f46348034807b00b438d92150012222c0108585006202540578063013d00c61d788f4805b0084002800900a6033400b928901aa00a446d802d0cca095c04c804a805b2e0c0044021801200144624003876a0ebc0518be900062e72004c71b0012166490a8585012a1c0c002802d0cca006c0188021006a02bc32185591d7a023c34383430c5e21046cb85df0e8a04d45de823c806b0254002871b242a16142cc86650036190c2ac80af08721434401875110f213242fe85e9075e2bfa010c0050e36002404a92150b0a16640168665003602ac018401b8042488c00d8223240100c60048005005a00c4049871b0b3248542c28703006a1a1c31780a703d6365c2ec85df0e8a04d41198b53047a13343c980c8806b025404086650c8615641178ebd007a169c42089850d8e0cf401a83e8807b10e40fb88030ea234c453b8d4b14bd00c638d92150b0a00f2016c71b0012166432192150b0a1564018802d2446045c900821100ae025c03540578002021a016c031013e015c0048095006200b402e80af0e3648542c285990e06018c4208e71041e261405684410872113a057c4fb09f20ebc5e240639de61c6c2cc8643242a1564476871b242a156475d89f480bb002438d92150b0a02aa016c71b242a00142c28095005a1c6c2cc8643242a16142ac8095000a02bc054809100c6085402e84fb122210e4051876f1a9501761d7805c815f1c6c90a85990c8616142ac8ef3039623b4055c3af178500c6004871b242a166400286430b0a02540189201042200f4040830f012f200c3a88e42807b001455c402d805a2192018c0090e3648542c28559000a025c01e80a708a2018c01884fb1d762fa41d58aa4814f1c6c90a85850b321c0c4208e71041e261405681c50882113a01ec0090e3648542cc80050c8616142ac80950dfa029c01e806300621cd421c81491006) (q (ReplayFast.packedGroup 6 0x2e0018c4310fe3124007800b170e004c62985990e3230b40178c4e8027000c00485990e3230b4384887f1892007c58c8649048e040c60c868d0d0a2202007c0010011002e0018b87075e00e2004c003181e0eac1da8b87001a2a3a003c00b000e160c0018013029a001c2c1800b0026009c00a87570012006c99e87c323b221f400e804d080e00dc00785a5003212f427092bc80331cf43a08024801f001c2c1800b0026009c00a87570f8621f401b857300124cf400c840723b201340078003004210d404d9059095600a62f180448037001c2c1800b0026009c00a87570012000c014801b008a077c19d829f0542080c116824d044e1c7406f85bf08ae178c0714029800e160c0058027002a0abc208829f062613a2012c00302a615cc014839d17d22fac0128bdc8053313462880251881006e00184ab001e02d4010809b0032006c43e815f02e249c477840218006305c5d9401b8006006443e857f24e23bfc0ad8fe08033101c40a4015800609245c28003049200a2005c0070b06000401340078016000400380132186000c009800718a9004e0018084801f003c1ce83a7074a27e400689c8801f000c50383b30772278400689bc800f002c0048003043621fc0008135001e001c50189ff13fa2784226811f0f1a41743248a00800f003c0018c2d000621fc0078c490006002c43f80010012086c09a800f00260054003844d0f1a41743268c52802b000c10d800b0002003c009887f001204d400a8b8116fe299c328844d00e241740088f1c802b000c1d78a8e800f007c0048001026a000c1a486a509ce4cf4008800716122c345858b13086a113429890568027047408d8b7c800f139c003809b18223054226905d0c92304a007c39d001600045e5821b001600041ce8bc3073a002c000887f001e11345f2400f89f204fc004821b0016000439785590b321c241ce853710121ffc0cf89ed189638bc48b400b8012000c013872f0436166438b85590e12002c006800f07420e944df8a9b15462a6400a819f089a13e4141400f801600340018a8f076a303a005c00b0006003c1d58b86801f000c607400b873a0e844f28b9f17422ea427c819f027e11341414009801e009c00980d100121f542c180030296002c2cc871708be1bb439785e302fe005c006910500ea006400d83b51512193403486bd1515006e5408651181100661d083a51546193403486bd154d005e00b8003170e0e845d6401780060e741d58c0e8013003c01385830006004c0a580d10b321cbc2f187172402005c1d4800900f619440bf4017801e009c900872f0bc6086c2d38017008e0a8200bc00f004e166490085830006004c0a5800b0e2e1cbc2f18309066e155418380170062010c0774017800600cc02440138016003c013872f0b32178c2d382ab0026022c98b81e6802706d40d380f5007d003e43388410612222c005810101bd002e06b80dd01a613a4007800b102602ca005c00f0006210406e80d7000209241648559063613942748017002601040058185086e1ae442687871bbe11f200bc00f000607a400c84e50b0621fc0a5801702fd003e00c84e501ba034c00180270b06016c0a585990e2e003c1ab825b04fe000c895813c801f169c26680270b321c5c001805b001e1cbc2f1801909ca034c06e883f06aa0cf417089208033034c2d3933d0faa47643e1807b078e006c00c91a5004e1cbc10d803d0041009e0138e68808f4cf401040338c9200cc32a804707323322024c5350c9a270a023c6490caa311a021cc5303563122011c0231c69010662883a515d100fe25c8083115d00f62f1803d09da16b434c403d831e3a5c3788f02807737f401681df0d46064a01cc00314fa0e7454740379782000c1ce8c20804f003401340358caa19345ec40338caa19245f0403186fe1352016c66b003d00ae07b894a80532a341ce8a7a804f000c06c4021837206d408692788037003498c8376802f005c32f81830cb6359200bc183030e2b7200aca81027e2a6a008c45f08ba034c2964005840a2042001c00500062652002c0050022006c39092230e7e005400680030042009c04a8e950cee166490a810f002e13b40568bcd22b5005e00d87210022000c002800d0042009c90a85590cee329400a8e952402488c02a80350232045c39887e3090a0d44373839105a6112c3b484fb245e40ac01b4011803600143838015058e1c8400680030042009c04a8e95005a00ac00b80550072088c039803300a2144c01485510c3a15643ba8031076a004432f8cc08073000c002800d0042005400d802b002e329437f802d00aa009c74a87210e0e05741a880f1090a1a4475091170f42152432183290eea4c6434680390ae6036a01ccaa114ba01fc56b4035a5120a1c9238390802b006c3908005001a000c01a9223240201540108027012a19dc90a9319002a2d6401c839507220fb4935853f0a8648cc890935910aa05dc2518461096207d4225840124b6071c309826724fa01e201ccb4524922c3c242800f079a406201ac01b0e4200140068707000600ac0008027012a19dc90a8ca5006a00e409d820900760ed4662403b95aa2b14557900b159900e600d8721000a0e5429d8029001a1c1c0168639062100d6002801b006a000c006802b0002009c33b8b4500721a1c312813b2402) (ReplayFast.packedGroup 5 0x1ff434985e9150d00661d5801d0032156404a800300422fdc6138c1b0e2211340cf84f90ffa201c29b81570f0a30ba010c3ab003a00642ac811b0016190c00185e900422fcc134821900522c2a010c43904ea3a6a00dc0370062002c32180030042342c61b85e9087209d400d402180420f8438081d90cba36e200ec03b012a002c001801d180630043358c0b044a301a01dc0030b0a008c607403780261c0c3018031001600ac0018025012a00dc04989bd108207a42d3814b130a260c3a286c70cdd00de0018c430756000c607800b0cd600dc04a80030032161401e8c2c806f000c6294025802600cc01883ab0006303c0058643006e000c6218bfd16321cdc01240378e06000c0ef804500761d3c1048c4318322ff439b83d3050100ce01580388063000c5c3402b874a000c1d78b86804b0f7c01240278e221c545444023800200649108b87003200dc0188271114648845e5813f089a159c3c690af24a2416a00fc00117d900660118019242a1bc400f88e708b1007e00f802311464884013839d0055009e00f802300320d940189221004e0b2409a8033187d009e00f8023006209c44519221004d00ce82c84392131009e1b280c70b864194730839d08ba009c8c5402b9856157c60f4023875e1cbc910839d007d006600f9221073a314c1ce8365242a1bb439792210cd600ac0198e1d06861a1c00c803f0096016412c8022807f19ac547403384e21cbc910866b00560e741b2822f006600fc0258a8e807f1b2c397401f873a00dc9108c430bd2007c219872f0c8617e44518c2d105a1d942b39192803f00dc90a86f1114648841ce8c2d1886007c61c88e7007b0894611401f803e30641128245184500de01b827124420e746244037800209c45f2403184e2045c9118031007a2f92018c8a3006e00c408b81b0805701f40158416806f00dc08b803d242a488c3788271114611345e182cf0a462f5c2e1859d21ca15848c5403d873a00c2019c305006500de08f8031022e488c4518bcb007a2f5c01b8a7d09f22f7c11d89331d6d00de4518037179500f608b92230a120b2424340378ef62fb41128bde806737dc2084031a42a045c9119221170e1c044518c2d0de200cc504812107c2308c167880b0a4630e460c865d086600c4254819b0ba100ce90a8117244648845c386f121aa047c61140318b6230d2013cc47089a30aa012c5e9032d00862bc85731a15007e3248246803b000c7d5401b9a1610e41254019a516494c1734015804e00640008014803300345f7400780160e740038bd7001a002c00383a1074a000454f400b800e000c61c800f0016004e0018e7918a9))) (q (ReplayFast.packedGroup 3 0x2c1ce83a1175a002c1ce801f00160e745ef8013000e002c1ce83a7002a00cc6fe801b178619dc5f48be5005e2f2a009c00b073a0e9c00a80331bfa00d2003c00b073a00ac53e800700160e741d3801517ae02541d080030cd619a4009801917562e9c5d08567089a04fc00e8225173d00762c2889d0f1a42ba00cc00b073a0e9c00a8bd70046161400380130cd6190c04a8be917be007c5e5826b1785004e003800b073a0e9c00a866917c9002e01580390016004c33480190006312200dc8b50872028200cc0310756004c00c803b0049006601b80130c0600c401580030036025400c8a7f15062a14013819f09f2) (q (ReplayFast.packedGroup 1 0x161d2800f0007002c1ce83a7002a001c90980330cd6000c00b86a5005a3a5c38c801102962fa45e5813f17ca2c1c5cd844d054a425415b8004800f) (ReplayFast.packedGroup 0 0x18001000a003455583a10011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39992 : (runProg 6 (evenMask 217) (s39992,get4 s39992 0) p39992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h89 h93 h94 h100 h104 h109 h114 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39992 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,Z6976,(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R Z4960 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1608,Z5433,Z1608,Z1608⟩,⟨(R Z2586 u54 54),Z6148,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4069,Z7199,(R u7 (R u1 Z195 1) 7)⟩,⟨Z989,Z5089,Z989,Z989⟩,⟨Z1873,(R (R Z5564 u93 93) u109 109),Z1873,Z1873⟩,⟨(R Z2741 u54 54),Z6428,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4298 u117 117),Z7488,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1148 7),(R Z5204 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6728,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z620,(R (R (R Z4648 u63 63) u109 109) u127 127),Z7806,Z620⟩,⟨(R u28 Z1349 28),Z5322,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2271,(R (R Z5868 u63 63) u127 127),Z2271,Z2271⟩,⟨Z3447,Z6833,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3762,Z7051,(R u65 Z25 65)⟩,⟨Z892,(R (R Z4990 u63 63) u127 127),Z892,Z892⟩,⟨(R u65 Z1689 65),Z5471,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z6212,Z2645,Z2645⟩⟩,⟨⟨Z270,Z4130,Z7261,Z270⟩,⟨(R Z1022 u92 92),(R Z5121 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1924,Z5606,Z1924,Z1924⟩,⟨Z2858,Z6500,Z2858,Z2858⟩⟩,⟨⟨Z459,(R Z4356 u117 117),Z7599,Z459⟩,⟨Z1198,(R (R Z5227 u93 93) u109 109),Z1198,Z1198⟩,⟨Z2185,(R (R Z5792 u109 109) u117 117),Z2185,Z2185⟩,⟨(R u121 Z3060 121),Z6748,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4706 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5343,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R Z2320 u46 46),Z5960,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3506,Z6867,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,Z7089,(R u1 Z41 1)⟩,⟨Z940,(R Z5047 u117 117),Z940,Z940⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5497 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2665,Z6280,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4185 u63 63) u127 127),Z7295,(R u7 Z308 7)⟩,⟨Z1077,Z5163,Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z5640 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2911,Z6604,Z2911,Z2911⟩⟩,⟨⟨Z519,(R (R (R Z4420 u63 63) u93 93) u127 127),Z7659,Z519⟩,⟨Z1222,Z5245,Z1222,Z1222⟩,⟨Z2223,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),Z2223,Z2223⟩,⟨(R u126 Z3204 126),Z6784,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4913 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1455,Z5380,Z1455,Z1455⟩,⟨(R (R Z2449 u79 79) u109 109),Z6020,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3568,Z6888,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,Z7161,(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R Z5069 u117 117),Z971,Z971⟩,⟨Z1817,(R Z5516 u93 93),Z1817,Z1817⟩,⟨(R u36 Z2686 36),Z6348,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨Z334,(R Z4240 u117 117),Z7384,Z334⟩,⟨Z1118,(R (R Z5186 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u104 Z2058 104),Z5715,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z2947 57),Z6694,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4588 u63 63) u127 127),Z7728,(R u12 Z557 12)⟩,⟨(R u57 Z1253 57),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u36 Z2247 36),(R (R Z5852 u63 63) u127 127),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3372,Z6809,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z777 12),Z4937,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u62 Z1519 62),Z5409,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u104 Z2495 104),Z6068,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3647,Z6913,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,Z7015,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z4965 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u28 Z1617 28),Z5438,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2623,Z6160,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4098 u114 114),Z7220,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1000,Z5097,Z1000,Z1000⟩,⟨Z1885,(R Z5570 u93 93),Z1885,Z1885⟩,⟨(R u126 Z2818 126),Z6448,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4310 u63 63) u127 127),Z7506,(R u1 Z404 1)⟩,⟨(R u71 Z1163 71),Z5211,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z5772,Z2136,Z2136⟩,⟨Z3018,Z6734,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4676 u114 114),Z7822,(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1384,(R Z5330 u93 93),Z1384,Z1384⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5872 u63 63) u127 127),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3458,Z6849,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z7056,(R u65 Z29 65)⟩,⟨Z904,Z5016,Z904,Z904⟩,⟨(R u65 Z1698 65),(R Z5477 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,Z6232,Z2651,Z2651⟩⟩,⟨⟨Z289,Z4150,Z7268,Z289⟩,⟨Z1038,Z5125,Z1038,Z1038⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5614,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6512,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z483,Z4364,Z7612,Z483⟩,⟨Z1204,(R (R Z5231 u93 93) u117 117),Z1204,Z1204⟩,⟨Z2189,Z5800,Z2189,Z2189⟩,⟨(R (R Z3119 u92 92) u128 128),Z6755,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z689,(R Z4714 u117 117),Z689,Z689⟩,⟨(R u28 Z1405 28),Z5347,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 Z2391 126),Z5968,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,Z6872,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,Z7112,(R u65 Z63 65)⟩,⟨Z947,(R Z5052 u117 117),Z947,Z947⟩,⟨Z1765,(R (R Z5502 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u36 Z2669 36),Z6296,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z316 7),Z4192,Z7320,(R u7 Z316 7)⟩,⟨Z1082,(R (R Z5168 u109 109) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5644,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2920 104),Z6624,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z543 u76 76),Z4457,Z7671,(R Z543 u76 76)⟩,⟨Z1226,(R Z5271 u114 114),Z1226,Z1226⟩,⟨Z2230,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2230,Z2230⟩,⟨Z3319,Z6789,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),Z4919,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1469,Z5385,Z1469,Z1469⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6030,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3583,Z6893,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,Z7170,(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R Z5074 u93 93),Z976,Z976⟩,⟨(R u36 Z1826 36),(R (R Z5534 u93 93) u109 109),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2701,Z6368,Z2701,Z2701⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4250 u63 63) u127 127),Z7417,(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),Z5190,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2071 104),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2951 121),Z6708,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4614,Z7775,(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1299 28),(R Z5301 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u12 Z2252 12),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3382,Z6814,Z3382,Z3382⟩⟩,⟨⟨Z800,Z4942,Z800,Z800⟩,⟨Z1559,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1559,Z1559⟩,⟨(R u57 Z2509 57),Z6096,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3654,Z6920,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,Z7023,(R u1 Z17 1)⟩,⟨Z864,(R (R Z4971 u93 93) u109 109),Z864,Z864⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5455,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2631,Z6176,Z2631,Z2631⟩⟩,⟨⟨Z247,(R Z4108 u117 117),Z7225,Z247⟩,⟨Z1008,(R Z5102 u93 93),Z1008,Z1008⟩,⟨Z1895,(R (R Z5577 u93 93) u117 117),Z1895,Z1895⟩,⟨Z2828,Z6464,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z424 65),Z4330,Z7571,(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5216 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2160,(R Z5777 u114 114),Z2160,Z2160⟩,⟨(R u57 Z3032 57),Z6739,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z653,(R Z4688 u114 114),Z7842,Z653⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R Z5334 u93 93) u114 114),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5890,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3488,Z6856,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,Z7069,(R u65 Z33 65)⟩,⟨(R Z913 u114 114),(R (R Z5020 u63 63) u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1706,(R Z5483 u109 109),Z1706,Z1706⟩,⟨Z2657,Z6245,Z2657,Z2657⟩⟩,⟨⟨Z295,Z4162,Z7275,Z295⟩,⟨Z1047,Z5146,Z1047,Z1047⟩,⟨Z1957,(R (R Z5624 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2885,Z6532,Z2885,Z2885⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4392 u93 93) u109 109),Z7622,(R Z487 u76 76)⟩,⟨Z1209,Z5236,Z1209,Z1209⟩,⟨Z2206,(R Z5807 u117 117),Z2206,Z2206⟩,⟨Z3124,Z6760,Z3124,Z3124⟩⟩,⟨⟨(R Z699 u94 94),Z4724,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1409 28),(R Z5367 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2402,Z5984,Z2402,Z2402⟩,⟨Z3534,Z6880,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,Z7124,(R u65 Z67 65)⟩,⟨Z958,(R Z5059 u93 93),Z958,Z958⟩,⟨Z1791,Z5506,Z1791,Z1791⟩,⟨(R u36 Z2676 36),Z6316,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R u71 Z321 71),Z4201,Z7334,(R u71 Z321 71)⟩,⟨(R Z1101 u54 54),(R (R Z5177 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5648 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2938 57),Z6644,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4546,Z7676,(R u28 (R u12 Z549 12) 28)⟩,⟨Z1230,(R (R Z5276 u63 63) u127 127),Z1230,Z1230⟩,⟨Z2238,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2238,Z2238⟩,⟨Z3323,Z6794,Z3323,Z3323⟩⟩,⟨⟨Z762,Z4924,Z762,Z762⟩,⟨(R u62 Z1504 62),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6040,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3609,Z6898,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3877,Z7182,(R u36 (R u12 Z161 12) 36)⟩,⟨Z980,(R Z5080 u109 109),Z980,Z980⟩,⟨(R u36 Z1833 36),(R (R Z5545 u93 93) u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6392,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4260 u93 93),Z7457,(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),Z5195,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5741 u114 114),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u121 Z2956 121),Z6714,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z4624 u109 109),Z7784,(R u28 (R u12 Z566 12) 28)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R Z5306 u63 63) u127 127),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R u36 Z2256 36),(R Z5860 u114 114),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3388,Z6818,Z3388,Z3388⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4946 u114 114),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1579 u63 63),(R Z5418 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2548 121),Z6112,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,Z6932,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z7038,(R u65 Z21 65)⟩,⟨Z882,(R (R (R Z4978 u63 63) u93 93) u127 127),Z882,Z882⟩,⟨Z1659,(R (R Z5463 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2640,Z6192,Z2640,Z2640⟩⟩,⟨⟨Z264,(R (R Z4120 u63 63) u127 127),Z7235,Z264⟩,⟨(R Z1017 u92 92),Z5117,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1920 u117 117),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2849 u63 63),Z6480,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u12 Z441 12),Z4344,Z7584,(R u12 Z441 12)⟩,⟨Z1177,(R (R Z5221 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2166,(R Z5784 u117 117),Z2166,Z2166⟩,⟨(R u121 Z3047 121),Z6744,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z660,(R Z4696 u117 117),Z660,Z660⟩,⟨(R u28 Z1395 28),(R Z5338 u93 93),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2313,Z5930,Z2313,Z2313⟩,⟨Z3500,Z6862,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,Z7076,(R u1 Z37 1)⟩,⟨Z917,(R (R (R Z5035 u63 63) u109 109) u127 127),Z917,Z917⟩,⟨(R u36 Z1726 36),(R (R Z5493 u63 63) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2661,Z6264,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z302 7),Z4171,Z7291,(R u7 Z302 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5156 u63 63) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z1966 104),Z5636,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6588,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4408 u93 93) u117 117),Z7652,(R Z492 u76 76)⟩,⟨Z1217,(R Z5241 u114 114),Z1217,Z1217⟩,⟨Z2216,(R (R Z5815 u63 63) u127 127),Z2216,Z2216⟩,⟨(R u62 Z3183 62),Z6772,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z704 u94 94),Z4904,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5376 u114 114),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R Z2425 u63 63),Z6004,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3548,Z6884,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,Z7148,(R u65 Z71 65)⟩,⟨Z967,Z5064,Z967,Z967⟩,⟨(R Z1813 u100 100),(R Z5511 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2680 36),Z6328,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4224 u109 109),Z7364,(R u71 Z328 71)⟩,⟨Z1106,(R Z5181 u114 114),Z1106,Z1106⟩,⟨(R u71 Z2019 71),(R (R Z5652 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),Z6664,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4560 u109 109),Z7717,(R u12 Z553 12)⟩,⟨Z1234,(R Z5287 u109 109),Z1234,Z1234⟩,⟨Z2242,Z5845,Z2242,Z2242⟩,⟨Z3331,Z6803,Z3331,Z3331⟩⟩,⟨⟨(R u12 Z771 12),(R Z4933 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u62 Z1513 62),(R Z5403 u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2487,Z6048,Z2487,Z2487⟩,⟨Z3620,Z6903,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3914,Z7194,(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z984 28),Z5085,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1842 36),(R (R Z5551 u93 93) u109 109),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2732,Z6416,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z366 71),Z4280,Z7475,(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z5200 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z5748 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R Z2964 u89 89) 121),Z6719,(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨Z606,(R (R Z4636 u109 109) u117 117),Z7795,Z606⟩,⟨Z1341,Z5310,Z1341,Z1341⟩,⟨(R u36 (R u12 Z2260 12) 36),(R Z5864 u117 117),(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3428,Z6825,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),Z4950,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5426 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2581 u54 54),Z6128,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3675,Z6940,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,Z6986,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4961,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u28 Z1611 28),Z5434,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2613,Z6154,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4084,Z7200,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z990 28),Z5092,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1874,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1874,Z1874⟩,⟨(R Z2744 u54 54),Z6436,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z387,Z4304,Z7490,Z387⟩,⟨(R u7 Z1149 7),Z5205,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R (R Z5760 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6731,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z621,(R (R Z4670 u63 63) u127 127),Z7813,Z621⟩,⟨Z1352,(R Z5323 u117 117),Z1352,Z1352⟩,⟨Z2274,(R Z5869 u117 117),Z2274,Z2274⟩,⟨Z3452,Z6835,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,Z7052,(R u65 Z26 65)⟩,⟨Z895,Z5010,Z895,Z895⟩,⟨(R u65 Z1692 65),(R (R Z5472 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z6220,Z2646,Z2646⟩⟩,⟨⟨Z271,(R Z4134 u93 93),Z7262,Z271⟩,⟨Z1023,Z5122,Z1023,Z1023⟩,⟨Z1931,Z5610,Z1931,Z1931⟩,⟨(R (R Z2872 u117 117) u127 127),Z6504,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z472,Z4358,Z7602,Z472⟩,⟨Z1200,(R Z5228 u93 93),Z1200,Z1200⟩,⟨Z2186,(R Z5794 u109 109),Z2186,Z2186⟩,⟨Z3071,Z6749,Z3071,Z3071⟩⟩,⟨⟨Z679,(R (R Z4707 u63 63) u127 127),Z679,Z679⟩,⟨(R u28 Z1401 28),(R Z5344 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2386 126),Z5961,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,Z6868,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,Z7101,(R u1 Z42 1)⟩,⟨Z942,Z5048,Z942,Z942⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R (R Z5498 u63 63) u114 114) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2666,Z6284,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4187 u63 63) u127 127),Z7298,(R u7 Z311 7)⟩,⟨Z1078,(R (R Z5164 u63 63) u127 127),Z1078,Z1078⟩,⟨(R u7 Z1992 7),(R Z5641 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u104 Z2914 104),Z6608,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z535,(R Z4440 u109 109),Z7661,Z535⟩,⟨Z1223,(R (R Z5246 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2224,(R (R Z5828 u109 109) u117 117),Z2224,Z2224⟩,⟨(R u126 Z3207 126),Z6785,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4914,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1459,(R (R Z5381 u63 63) u127 127),Z1459,Z1459⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6024,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3570,Z6889,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,Z7162,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z972 28),Z5070,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1820 36),(R (R Z5517 u93 93) u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2688,Z6352,Z2688,Z2688⟩⟩,⟨⟨(R u7 Z335 7),Z4246,Z7385,(R u7 Z335 7)⟩,⟨Z1121,(R Z5187 u117 117),Z1121,Z1121⟩,⟨(R u104 Z2059 104),Z5723,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z2948 57),Z6696,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z4592 u109 109),Z7770,(R u28 (R u12 Z558 12) 28)⟩,⟨(R u57 Z1254 57),(R Z5292 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,(R (R Z5853 u114 114) u117 117),Z2248,Z2248⟩,⟨Z3373,Z6810,Z3373,Z3373⟩⟩,⟨⟨Z782,(R Z4938 u93 93),Z782,Z782⟩,⟨(R u62 Z1520 62),Z5410,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u104 Z2498 104),Z6076,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3649,Z6915,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,Z7016,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4966 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u28 Z1623 28),Z5440,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2625,Z6162,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4100 u114 114),Z7221,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1002,Z5099,Z1002,Z1002⟩,⟨Z1888,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1888,Z1888⟩,⟨(R (R Z2821 u114 114) u117 117),Z6452,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4312 u63 63) u127 127),Z7514,(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z5212,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,(R (R Z5773 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u57 Z3020 57),Z6735,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4678 u114 114) u117 117),Z7827,(R (R Z650 u93 93) u109 109)⟩,⟨Z1386,(R Z5331 u93 93),Z1386,Z1386⟩,⟨(R Z2291 u76 76),Z5874,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3469,Z6850,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,Z7059,(R u65 Z30 65)⟩,⟨Z907,(R Z5017 u117 117),Z907,Z907⟩,⟨(R u65 Z1700 65),Z5478,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z6236,Z2652,Z2652⟩⟩,⟨⟨Z291,Z4154,Z7269,Z291⟩,⟨Z1041,(R (R Z5126 u63 63) u127 127),Z1041,Z1041⟩,⟨(R u104 Z1951 104),(R (R Z5616 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2876 u127 127),Z6520,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z484,(R (R Z4366 u63 63) u127 127),Z7615,Z484⟩,⟨Z1205,(R Z5232 u93 93),Z1205,Z1205⟩,⟨Z2194,(R (R Z5801 u63 63) u127 127),Z2194,Z2194⟩,⟨(R (R Z3120 u92 92) u128 128),Z6756,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z691,(R Z4716 u117 117),Z691,Z691⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5349,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u126 Z2393 126),Z5972,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,Z6873,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,Z7114,(R u65 Z64 65)⟩,⟨Z948,(R (R (R Z5053 u63 63) u117 117) u127 127),Z948,Z948⟩,⟨(R u36 Z1768 36),(R Z5503 u117 117),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2671,Z6300,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z317 7),Z4196,Z7323,(R u7 Z317 7)⟩,⟨Z1087,(R (R (R Z5171 u63 63) u109 109) u127 127),Z1087,Z1087⟩,⟨(R u7 Z1997 7),Z5645,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u104 Z2923 104),Z6628,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4464,Z7672,(R (R Z544 u76 76) u79 79)⟩,⟨Z1227,Z5272,Z1227,Z1227⟩,⟨Z2233,(R (R Z5832 u109 109) u117 117),Z2233,Z2233⟩,⟨Z3320,Z6790,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4920 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1470,(R (R Z5389 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2454,Z6031,Z2454,Z2454⟩,⟨Z3589,Z6894,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z7173,Z141⟩,⟨Z977,Z5075,Z977,Z977⟩,⟨(R u36 Z1827 36),(R (R Z5538 u93 93) u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2710,Z6370,Z2710,Z2710⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4252 u63 63) u127 127),Z7428,(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),(R (R Z5191 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2072 104),Z5736,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2952 121),Z6709,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4616,Z7776,(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1300 28),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2253 36),(R (R Z5857 u114 114) u117 117),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3384,Z6815,Z3384,Z3384⟩⟩,⟨⟨Z804,Z4943,Z804,Z804⟩,⟨Z1574,Z5415,Z1574,Z1574⟩,⟨(R u57 Z2512 57),Z6100,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,Z6923,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,Z7024,(R u1 Z18 1)⟩,⟨Z875,(R Z4972 u93 93),Z875,Z875⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5458 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2632,Z6180,Z2632,Z2632⟩⟩,⟨⟨Z259,Z4110,Z7227,Z259⟩,⟨Z1009,(R Z5110 u93 93),Z1009,Z1009⟩,⟨Z1897,(R Z5578 u93 93),Z1897,Z1897⟩,⟨Z2831,Z6468,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z428 65),Z4332,Z7572,(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z5217,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2161 u46 46),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3033 57),Z6740,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z654,(R (R (R Z4689 u63 63) u114 114) u127 127),Z654,Z654⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z5335 u93 93),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2306,Z5902,Z2306,Z2306⟩,⟨Z3489,Z6857,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,Z7070,(R u65 Z34 65)⟩,⟨(R Z914 u114 114),(R (R Z5028 u63 63) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1712,(R (R Z5484 u109 109) u117 117),Z1712,Z1712⟩,⟨Z2658,Z6248,Z2658,Z2658⟩⟩,⟨⟨Z296,(R Z4166 u114 114),Z7277,Z296⟩,⟨Z1049,Z5150,Z1049,Z1049⟩,⟨Z1960,(R (R Z5628 u109 109) u117 117),Z1960,Z1960⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6572,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4400 u93 93) u114 114),Z7628,(R Z488 u76 76)⟩,⟨Z1210,Z5237,Z1210,Z1210⟩,⟨Z2207,Z5809,Z2207,Z2207⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6761,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4726 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5371,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2403,Z5988,Z2403,Z2403⟩,⟨Z3545,Z6881,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,Z7126,(R u65 Z68 65)⟩,⟨Z961,Z5060,Z961,Z961⟩,⟨Z1802,(R (R Z5507 u63 63) u127 127),Z1802,Z1802⟩,⟨Z2677,Z6320,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z322 71),Z4220,Z7337,(R u71 Z322 71)⟩,⟨(R Z1102 u54 54),(R Z5178 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2939 57),Z6648,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4548,Z7699,(R u12 Z550 12)⟩,⟨Z1231,(R Z5277 u109 109),Z1231,Z1231⟩,⟨Z2239,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2239,Z2239⟩,⟨Z3324,Z6795,Z3324,Z3324⟩⟩,⟨⟨(R u12 Z765 12),Z4927,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u62 Z1507 62),(R Z5397 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6041,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3610,Z6899,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3878,Z7185,(R Z188 u76 76)⟩,⟨(R u28 Z981 28),Z5081,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1834 36),(R (R Z5547 u93 93) u117 117),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2717 u100 100),Z6400,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u71 Z363 71),Z4264,Z7461,(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z5197,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u121 Z2958 121),Z6715,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z599,(R (R Z4628 u109 109) u114 114),Z7791,Z599⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z5307 u117 117),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R u36 (R u12 Z2257 12) 36),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3390,Z6821,Z3390,Z3390⟩⟩,⟨⟨(R Z808 u79 79),Z4947,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1584,(R Z5421 u93 93),Z1584,Z1584⟩,⟨(R (R Z2556 u114 114) u117 117),Z6116,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3670,Z6933,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z7039,(R u65 Z22 65)⟩,⟨Z885,(R Z4983 u109 109),Z885,Z885⟩,⟨(R u1 Z1663 1),(R Z5467 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,Z6200,Z2642,Z2642⟩⟩,⟨⟨Z267,Z4124,Z7242,Z267⟩,⟨(R Z1018 u92 92),Z5118,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5584 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2850 u63 63),Z6484,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4346 u114 114),Z7585,(R u12 Z452 12)⟩,⟨Z1182,(R Z5222 u93 93),Z1182,Z1182⟩,⟨Z2175,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2175,Z2175⟩,⟨(R u121 Z3048 121),Z6745,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,Z4698,Z663,Z663⟩,⟨(R u28 Z1396 28),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2316 u46 46),Z5942,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3501,Z6863,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,Z7078,(R u1 Z38 1)⟩,⟨Z926,Z5040,Z926,Z926⟩,⟨Z1729,(R Z5494 u114 114),Z1729,Z1729⟩,⟨Z2662,Z6268,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z304 7),Z4172,Z7292,(R u7 Z304 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5157 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1969,(R (R Z5637 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2905,Z6592,Z2905,Z2905⟩⟩,⟨⟨(R u12 Z499 12),(R Z4414 u93 93),Z7653,(R u12 Z499 12)⟩,⟨Z1219,Z5242,Z1219,Z1219⟩,⟨Z2219,(R (R Z5816 u63 63) u127 127),Z2219,Z2219⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6773,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4905,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1416 28),Z5377,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R Z2426 u63 63),Z6006,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3550,Z6885,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,Z7154,(R u7 (R u1 Z89 1) 7)⟩,⟨Z968,Z5066,Z968,Z968⟩,⟨(R Z1814 u100 100),(R (R Z5513 u93 93) u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2682 36),Z6336,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4230 u114 114),Z7374,(R u71 Z329 71)⟩,⟨Z1108,(R (R (R Z5182 u63 63) u114 114) u127 127),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z5712,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2943 57),Z6668,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4570,Z7719,(R u28 (R u12 Z554 12) 28)⟩,⟨(R u57 Z1239 57),(R (R Z5288 u109 109) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R (R Z5846 u63 63) u127 127),Z2243,Z2243⟩,⟨Z3335,Z6804,Z3335,Z3335⟩⟩,⟨⟨Z773,Z4934,Z773,Z773⟩,⟨(R u62 Z1515 62),(R Z5405 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u104 Z2489 104),Z6052,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3642,Z6905,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4056,Z7195,(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z985 28),Z5086,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R u36 Z1843 36) u40 40),(R (R (R Z5558 u63 63) u93 93) u127 127),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2735,Z6420,Z2735,Z2735⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4290 u114 114),Z7476,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1143 7),Z5201,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R (R Z5752 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6720,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z609,(R Z4642 u109 109),Z7796,Z609⟩,⟨(R u28 Z1343 28),(R (R Z5312 u63 63) u127 127),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u12 Z2261 12),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3443,Z6827,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4951 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5427 u93 93) u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2582 u54 54),Z6136,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3677,Z6953,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3713,Z7003,(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R Z4962 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1612 28),(R Z5435 u109 109),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2619,Z6155,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4088,Z7203,(R u7 (R u1 Z206 1) 7)⟩,⟨Z997,Z5093,Z997,Z997⟩,⟨Z1876,(R Z5567 u93 93),Z1876,Z1876⟩,⟨(R u126 Z2812 126),Z6440,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4306,Z7495,(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5206,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R Z5768 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6732,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z623,(R (R Z4672 u63 63) u127 127),Z7817,Z623⟩,⟨Z1358,Z5325,Z1358,Z1358⟩,⟨Z2280,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2280,Z2280⟩,⟨Z3454,Z6836,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,Z7054,(R u65 Z27 65)⟩,⟨Z901,(R (R Z5011 u63 63) u127 127),Z901,Z901⟩,⟨(R u65 Z1694 65),(R Z5473 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,Z6224,Z2647,Z2647⟩⟩,⟨⟨Z287,(R Z4136 u93 93),Z7263,Z287⟩,⟨Z1032,(R Z5123 u117 117),Z1032,Z1032⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5611 u114 114),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6508,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z473,Z4360,Z7603,Z473⟩,⟨Z1202,(R (R Z5229 u93 93) u114 114),Z1202,Z1202⟩,⟨Z2187,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2187,Z2187⟩,⟨(R Z3092 u64 64),Z6750,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z680,(R (R Z4708 u63 63) u127 127),Z680,Z680⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5345,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u126 Z2388 126),Z5963,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z6870,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,Z7103,(R u1 Z43 1)⟩,⟨Z943,Z5049,Z943,Z943⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5499 u117 117),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2667,Z6288,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4188 u63 63) u127 127),Z7301,(R u7 Z314 7)⟩,⟨Z1079,(R (R Z5166 u109 109) u114 114),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u104 Z2916 104),Z6616,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4452,Z7665,(R (R Z540 u76 76) u79 79)⟩,⟨Z1224,(R Z5264 u117 117),Z1224,Z1224⟩,⟨Z2225,(R Z5829 u109 109),Z2225,Z2225⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6786,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4915 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1461,(R Z5382 u109 109),Z1461,Z1461⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6028,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3581,Z6890,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,Z7167,(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R (R Z5072 u63 63) u127 127),Z973,Z973⟩,⟨(R u36 Z1821 36),(R Z5518 u93 93),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2697,Z6356,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z336 7),Z4248,Z7405,(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),(R Z5188 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2064 104),(R (R Z5724 u63 63) u127 127),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2949 121),Z6700,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4596,Z7772,(R u28 (R u12 Z560 12) 28)⟩,⟨Z1288,Z5296,Z1288,Z1288⟩,⟨(R u12 Z2249 12),(R Z5854 u114 114),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3375,Z6811,Z3375,Z3375⟩⟩,⟨⟨Z798,Z4939,Z798,Z798⟩,⟨Z1553,(R (R Z5411 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2503 u128 128),Z6080,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3651,Z6918,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,Z7019,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4968 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1640,Z5441,Z1640,Z1640⟩,⟨Z2626,Z6168,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4102,Z7223,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1003,Z5100,Z1003,Z1003⟩,⟨Z1893,(R (R Z5575 u93 93) u114 114),Z1893,Z1893⟩,⟨Z2825,Z6457,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),(R Z4313 u93 93),Z7516,(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5213,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u46 46),(R (R Z5775 u114 114) u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3021 57),Z6736,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4682 u114 114),Z7828,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1387,(R (R Z5332 u93 93) u109 109),Z1387,Z1387⟩,⟨(R (R Z2292 u76 76) u100 100),Z5878,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3470,Z6852,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,Z7062,(R u65 Z31 65)⟩,⟨Z911,Z5018,Z911,Z911⟩,⟨(R u65 Z1701 65),(R (R Z5480 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,Z6240,Z2655,Z2655⟩⟩,⟨⟨Z293,(R Z4158 u109 109),Z7270,Z293⟩,⟨Z1044,Z5138,Z1044,Z1044⟩,⟨(R u104 Z1953 104),Z5620,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6524,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z485,(R (R Z4368 u63 63) u127 127),Z7619,Z485⟩,⟨Z1206,(R Z5233 u93 93),Z1206,Z1206⟩,⟨Z2198,(R Z5805 u114 114),Z2198,Z2198⟩,⟨(R Z3121 u92 92),Z6757,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z693,(R (R (R Z4718 u63 63) u117 117) u127 127),Z693,Z693⟩,⟨(R u28 Z1407 28),(R (R Z5351 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2394 126),Z5976,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3525,Z6878,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,Z7116,(R u65 Z65 65)⟩,⟨Z950,(R (R Z5056 u63 63) u127 127),Z950,Z950⟩,⟨(R u36 Z1773 36),(R Z5504 u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2672 36),Z6304,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4197 u93 93),Z7326,(R u71 Z318 71)⟩,⟨Z1088,(R Z5172 u114 114),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5646 u63 63) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z2926 u128 128),Z6632,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4466 u63 63) u127 127),Z7674,(R u12 Z547 12)⟩,⟨Z1228,(R Z5273 u117 117),Z1228,Z1228⟩,⟨Z2236,(R (R Z5833 u109 109) u117 117),Z2236,Z2236⟩,⟨Z3321,Z6791,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),Z4921,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1471,(R (R Z5393 u109 109) u117 117),Z1471,Z1471⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6032,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3596,Z6895,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3875,Z7174,(R u36 (R u12 Z156 12) 36)⟩,⟨(R u28 Z978 28),Z5078,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1828 36),(R Z5540 u93 93),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6376,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z342 7),Z4254,Z7438,(R u7 Z342 7)⟩,⟨(R Z1128 u94 94),(R (R Z5192 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R (R Z5737 u63 63) u127 127),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u121 Z2954 121),Z6712,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4618 u63 63) u127 127),Z7779,(R u12 Z564 12)⟩,⟨(R u28 Z1302 28),Z5304,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2254,(R (R Z5858 u114 114) u117 117),Z2254,Z2254⟩,⟨Z3385,Z6816,Z3385,Z3385⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4944 u109 109),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1577 u63 63),(R (R Z5416 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2518 57),Z6104,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z6925,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,Z7032,(R u65 Z19 65)⟩,⟨Z877,(R (R Z4975 u93 93) u117 117),Z877,Z877⟩,⟨(R (R Z1656 u94 94) u128 128),Z5459,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2634,Z6184,Z2634,Z2634⟩⟩,⟨⟨Z261,Z4114,Z7231,Z261⟩,⟨Z1012,(R (R Z5111 u93 93) u117 117),Z1012,Z1012⟩,⟨Z1898,(R Z5579 u93 93),Z1898,Z1898⟩,⟨Z2837,Z6470,Z2837,Z2837⟩⟩,⟨⟨(R Z436 u89 89),Z4334,Z7577,(R Z436 u89 89)⟩,⟨(R u71 Z1174 71),(R Z5218 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u46 46),(R Z5779 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3034 57),Z6741,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z655,(R (R (R Z4692 u63 63) u114 114) u127 127),Z655,Z655⟩,⟨(R (R Z1391 u89 89) u92 92),(R (R Z5336 u93 93) u117 117),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2308,Z5906,Z2308,Z2308⟩,⟨Z3491,Z6859,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7073,Z35⟩,⟨(R Z915 u114 114),(R Z5031 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1723 36),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2659,Z6252,Z2659,Z2659⟩⟩,⟨⟨Z297,(R Z4168 u114 114),Z7287,Z297⟩,⟨(R Z1070 u93 93),(R Z5151 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z1962 104),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6576,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4404 u93 93),Z7636,(R Z489 u76 76)⟩,⟨Z1213,(R Z5239 u109 109),Z1213,Z1213⟩,⟨Z2210,(R (R Z5810 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6762,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4730 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5372 u63 63) u127 127),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2405,Z5996,Z2405,Z2405⟩,⟨Z3546,Z6882,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,Z7139,(R u65 Z69 65)⟩,⟨Z964,Z5062,Z964,Z964⟩,⟨Z1805,(R (R Z5508 u63 63) u127 127),Z1805,Z1805⟩,⟨(R u36 Z2678 36),Z6324,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4221 u109 109),Z7347,(R u71 Z325 71)⟩,⟨Z1103,(R (R Z5179 u114 114) u117 117),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5650,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z6652,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4552 u63 63) u127 127),Z7706,(R u12 Z551 12)⟩,⟨Z1232,(R Z5281 u117 117),Z1232,Z1232⟩,⟨Z2240,(R Z5841 u114 114),Z2240,Z2240⟩,⟨Z3325,Z6798,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z769 12),(R Z4929 u109 109),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u62 Z1509 62),Z5401,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6043,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3611,Z6900,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3879,Z7189,(R (R Z189 u76 76) u100 100)⟩,⟨Z982,(R Z5082 u114 114),Z982,Z982⟩,⟨(R u36 Z1838 36),(R Z5549 u93 93),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6404,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4276,Z7467,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1137 7),Z5198,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5743 u117 117),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u121 Z2959 121),Z6716,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z602,(R Z4632 u109 109),Z7792,Z602⟩,⟨(R (R Z1339 u89 89) u94 94),(R Z5308 u117 117),(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,⟨(R u12 Z2258 12),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3425,Z6822,Z3425,Z3425⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4948 u117 117),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5423 u93 93) u109 109),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2570,Z6120,Z2570,Z2570⟩,⟨Z3671,Z6934,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,Z7049,(R u65 Z23 65)⟩,⟨Z887,(R Z4987 u117 117),Z887,Z887⟩,⟨(R u1 Z1666 1),(R Z5469 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2643,Z6204,Z2643,Z2643⟩⟩,⟨⟨Z268,Z4126,Z7258,Z268⟩,⟨(R Z1020 u92 92),(R Z5119 u109 109),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2851 u63 63),Z6488,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u12 Z453 12),Z4352,Z7586,(R u12 Z453 12)⟩,⟨Z1195,(R Z5224 u93 93),Z1195,Z1195⟩,⟨Z2177,(R (R Z5787 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u121 Z3058 121),Z6746,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z666,Z4700,Z666,Z666⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5341,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R Z2318 u46 46),Z5956,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3503,Z6865,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,Z7079,(R u1 Z39 1)⟩,⟨Z932,(R (R Z5041 u63 63) u127 127),Z932,Z932⟩,⟨Z1743,(R (R Z5495 u114 114) u117 117),Z1743,Z1743⟩,⟨Z2663,Z6270,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z305 7),(R Z4176 u117 117),Z7293,(R u7 Z305 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5158,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1975,(R Z5638 u114 114),Z1975,Z1975⟩,⟨(R u104 Z2907 104),Z6596,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4416 u93 93),Z7654,(R u12 Z500 12)⟩,⟨Z1220,(R Z5243 u117 117),Z1220,Z1220⟩,⟨Z2220,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2220,Z2220⟩,⟨(R u126 Z3197 126),Z6775,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4906,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1449,(R Z5378 u117 117),Z1449,Z1449⟩,⟨(R Z2427 u63 63),Z6008,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3563,Z6886,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,Z7156,(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z5067 u114 114),Z969,Z969⟩,⟨(R Z1815 u100 100),(R Z5514 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2683 36),Z6340,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4232 u114 114),Z7377,(R u71 Z332 71)⟩,⟨Z1114,Z5184,Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5713 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),Z6672,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4582,Z7720,(R u12 Z555 12)⟩,⟨(R u57 Z1242 57),(R Z5289 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2244 36),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3337,Z6806,Z3337,Z3337⟩⟩,⟨⟨Z774,Z4935,Z774,Z774⟩,⟨(R u62 Z1516 62),(R Z5406 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u104 Z2491 104),Z6056,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3644,Z6906,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4060,Z7196,(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z987 28),(R (R Z5087 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R u36 Z1844 36) u40 40),(R (R Z5561 u93 93) u109 109),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z2738,Z6424,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z368 71),(R Z4292 u114 114),Z7483,(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R Z5202 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z5754,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6725,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z615,(R Z4644 u109 109),Z7799,Z615⟩,⟨(R u28 Z1346 28),Z5317,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z5866,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3445,Z6828,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z823 1),Z4956,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2584,Z6144,Z2584,Z2584⟩,⟨Z3707,Z6965,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3716,Z7010,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z4964,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,(R Z5437 u114 114),Z1614,Z1614⟩,⟨Z2620,Z6156,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4092 u109 109),Z7204,(R u7 (R u1 Z207 1) 7)⟩,⟨Z999,(R Z5096 u114 114),Z999,Z999⟩,⟨Z1879,(R Z5569 u93 93),Z1879,Z1879⟩,⟨(R u126 Z2813 126),Z6444,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4308,Z7499,(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R (R Z5207 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R Z5770 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6733,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z625,(R Z4674 u114 114),Z7821,Z625⟩,⟨Z1359,(R (R Z5326 u63 63) u127 127),Z1359,Z1359⟩,⟨(R Z2289 u100 100),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3456,Z6837,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,Z7055,(R u65 Z28 65)⟩,⟨Z902,(R Z5015 u114 114),Z902,Z902⟩,⟨(R u65 Z1695 65),(R Z5475 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2649,Z6228,Z2649,Z2649⟩⟩,⟨⟨Z288,Z4138,Z7264,Z288⟩,⟨Z1034,Z5124,Z1034,Z1034⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5613 u117 117),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R Z2874 u117 117),Z6510,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z476,Z4362,Z7606,Z476⟩,⟨Z1203,(R Z5230 u93 93),Z1203,Z1203⟩,⟨Z2188,(R Z5798 u117 117),Z2188,Z2188⟩,⟨Z3105,Z6751,Z3105,Z3105⟩⟩,⟨⟨Z683,(R Z4709 u117 117),Z683,Z683⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5346 u114 114),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u126 Z2390 126),Z5964,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,Z6871,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,Z7105,(R u65 Z62 65)⟩,⟨Z945,(R (R Z5050 u63 63) u127 127),Z945,Z945⟩,⟨(R (R Z1764 u100 100) u114 114),Z5500,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2668,Z6292,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z315 7),Z4190,Z7314,(R u7 Z315 7)⟩,⟨Z1081,(R Z5167 u109 109),Z1081,Z1081⟩,⟨(R u7 Z1995 7),(R Z5643 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2917,Z6620,Z2917,Z2917⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4453 u117 117),Z7667,(R (R Z541 u76 76) u79 79)⟩,⟨Z1225,Z5266,Z1225,Z1225⟩,⟨Z2226,(R Z5830 u109 109),Z2226,Z2226⟩,⟨Z3318,Z6787,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),(R Z4917 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1464,Z5383,Z1464,Z1464⟩,⟨(R (R Z2452 u79 79) u127 127),Z6029,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3582,Z6892,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,Z7168,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),Z5073,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1822 36),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2699,Z6360,Z2699,Z2699⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4249 u63 63) u127 127),Z7415,(R u7 Z337 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5189 u63 63) u117 117) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2070 104),(R Z5730 u109 109),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2950 121),Z6704,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u12 Z561 12),Z4603,Z7774,(R u12 Z561 12)⟩,⟨(R u28 Z1290 28),(R (R Z5297 u63 63) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 (R u12 Z2251 12) 36),(R Z5855 u114 114),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3378,Z6812,Z3378,Z3378⟩⟩,⟨⟨Z799,Z4941,Z799,Z799⟩,⟨Z1554,(R Z5413 u117 117),Z1554,Z1554⟩,⟨Z2507,Z6092,Z2507,Z2507⟩,⟨Z3653,Z6919,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,Z7021,(R u1 Z16 1)⟩,⟨(R Z859 u89 89),(R Z4969 u93 93),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5442 u63 63) u127 127),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2630,Z6172,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4104,Z7224,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1006,(R (R Z5101 u63 63) u127 127),Z1006,Z1006⟩,⟨Z1894,(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),Z1894,Z1894⟩,⟨Z2826,Z6460,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),(R Z4316 u93 93),Z7533,(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R Z5214 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2159 u46 46),(R Z5776 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3022 57),Z6737,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z652,(R Z4686 u114 114),Z7832,Z652⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5333 u93 93),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5886,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3472,Z6855,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,Z7068,(R u65 Z32 65)⟩,⟨(R Z912 u114 114),Z5019,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1704 65),(R (R Z5482 u109 109) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z6244,Z2656,Z2656⟩⟩,⟨⟨Z294,(R Z4160 u109 109),Z7274,Z294⟩,⟨Z1046,(R Z5142 u114 114),Z1046,Z1046⟩,⟨(R u104 Z1954 104),(R Z5621 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2878,Z6528,Z2878,Z2878⟩⟩,⟨⟨Z486,(R Z4369 u93 93),Z7621,Z486⟩,⟨Z1207,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1207,Z1207⟩,⟨Z2200,(R (R (R Z5806 u63 63) u114 114) u127 127),Z2200,Z2200⟩,⟨(R (R Z3123 u92 92) u128 128),Z6758,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z696,(R (R (R Z4720 u63 63) u117 117) u127 127),Z696,Z696⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5363,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2401,Z5980,Z2401,Z2401⟩,⟨Z3527,Z6879,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,Z7122,(R u65 Z66 65)⟩,⟨Z952,Z5057,Z952,Z952⟩,⟨Z1776,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1776,Z1776⟩,⟨(R u36 Z2674 36),Z6308,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4200 u93 93),Z7329,(R u71 Z319 71)⟩,⟨(R Z1098 u54 54),Z5173,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5647 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2933 57),Z6640,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4468 u63 63) u127 127),Z7675,(R u12 Z548 12)⟩,⟨Z1229,Z5275,Z1229,Z1229⟩,⟨Z2237,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2237,Z2237⟩,⟨Z3322,Z6793,Z3322,Z3322⟩⟩,⟨⟨Z758,(R Z4923 u93 93),Z758,Z758⟩,⟨Z1472,(R Z5395 u109 109),Z1472,Z1472⟩,⟨(R (R Z2477 u46 46) u64 64),Z6036,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3608,Z6897,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3876,Z7176,(R u36 (R u12 Z159 12) 36)⟩,⟨(R u28 Z979 28),Z5079,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1832 36),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6380,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z361 71),Z4256,Z7455,(R u71 Z361 71)⟩,⟨Z1129,(R Z5194 u93 93),Z1129,Z1129⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5738 u114 114),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u121 Z2955 121),Z6713,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z4620 u63 63) u127 127),Z7783,(R u28 (R u12 Z565 12) 28)⟩,⟨Z1313,Z5305,Z1313,Z1313⟩,⟨(R u12 Z2255 12),(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3386,Z6817,Z3386,Z3386⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4945,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R Z1578 u63 63),(R (R Z5417 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2547 121),Z6108,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,Z6926,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7037,(R u65 Z20 65)⟩,⟨Z879,(R Z4977 u93 93),Z879,Z879⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5462,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2637,Z6188,Z2637,Z2637⟩⟩,⟨⟨Z262,Z4116,Z7232,Z262⟩,⟨Z1015,(R (R (R Z5114 u63 63) u93 93) u127 127),Z1015,Z1015⟩,⟨(R Z1919 u109 109),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2848,Z6472,Z2848,Z2848⟩⟩,⟨⟨Z440,(R Z4340 u109 109),Z7582,Z440⟩,⟨(R u71 Z1175 71),Z5220,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,(R (R Z5782 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u121 Z3046 121),Z6742,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,(R Z4693 u117 117),Z657,Z657⟩,⟨(R Z1393 u89 89),(R Z5337 u93 93),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2310,Z5926,Z2310,Z2310⟩,⟨Z3498,Z6861,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,Z7074,(R u1 Z36 1)⟩,⟨(R Z916 u114 114),(R (R Z5032 u109 109) u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1724 36),(R Z5488 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2660,Z6260,Z2660,Z2660⟩⟩,⟨⟨Z298,Z4170,Z7288,Z298⟩,⟨(R Z1072 u117 117),Z5154,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1963 104),(R Z5634 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6580,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4406 u93 93) u117 117),Z7637,(R Z490 u76 76)⟩,⟨Z1215,Z5240,Z1215,Z1215⟩,⟨Z2213,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2213,Z2213⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6764,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4732 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5374 u109 109),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2423,Z6000,Z2423,Z2423⟩,⟨Z3547,Z6883,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,Z7145,(R u65 Z70 65)⟩,⟨Z966,Z5063,Z966,Z966⟩,⟨Z1808,(R Z5510 u93 93),Z1808,Z1808⟩,⟨Z2679,Z6325,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z326 71),(R Z4222 u109 109),Z7363,(R u71 Z326 71)⟩,⟨Z1105,(R Z5180 u114 114),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R (R Z5651 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z6660,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4556,Z7712,(R u28 (R u12 Z552 12) 28)⟩,⟨Z1233,(R (R Z5284 u63 63) u127 127),Z1233,Z1233⟩,⟨Z2241,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2241,Z2241⟩,⟨Z3326,Z6800,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z770 12),(R Z4931 u114 114),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u62 Z1510 62),(R (R Z5402 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u104 Z2485 104),Z6044,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3613,Z6901,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3881,Z7193,(R Z190 u100 100)⟩,⟨Z983,Z5083,Z983,Z983⟩,⟨(R (R u36 Z1839 36) u40 40),(R (R (R Z5550 u63 63) u93 93) u127 127),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨Z2731,Z6408,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z365 71),Z4278,Z7468,(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z5199,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z6717,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z603,(R (R Z4633 u109 109) u117 117),Z7793,Z603⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u36 Z2259 36),(R Z5863 u117 117),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3427,Z6823,Z3427,Z3427⟩⟩,⟨⟨Z811,Z4949,Z811,Z811⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5425 u93 93) u114 114),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2576,Z6124,Z2576,Z2576⟩,⟨Z3674,Z6937,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,Z7050,(R u65 Z24 65)⟩,⟨Z891,Z4989,Z891,Z891⟩,⟨(R u1 Z1672 1),Z5470,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,Z6208,Z2644,Z2644⟩⟩,⟨⟨Z269,Z4128,Z7259,Z269⟩,⟨(R Z1021 u92 92),Z5120,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2857,Z6492,Z2857,Z2857⟩⟩,⟨⟨(R u12 Z456 12),(R Z4354 u117 117),Z7598,(R u12 Z456 12)⟩,⟨Z1197,(R Z5225 u93 93),Z1197,Z1197⟩,⟨Z2183,(R (R Z5788 u63 63) u127 127),Z2183,Z2183⟩,⟨(R u121 Z3059 121),Z6747,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4704,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1398 28),Z5342,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2319 u46 46),Z5957,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3505,Z6866,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,Z7084,(R u1 Z40 1)⟩,⟨Z938,(R (R (R Z5046 u63 63) u114 114) u127 127),Z938,Z938⟩,⟨Z1756,(R Z5496 u114 114),Z1756,Z1756⟩,⟨Z2664,Z6272,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z306 7),Z4182,Z7294,(R u7 Z306 7)⟩,⟨Z1076,(R Z5159 u114 114),Z1076,Z1076⟩,⟨Z1977,(R (R Z5639 u114 114) u117 117),Z1977,Z1977⟩,⟨(R u104 Z2910 104),Z6600,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z4418 u63 63) u93 93) u127 127),Z7656,(R u12 Z503 12)⟩,⟨Z1221,Z5244,Z1221,Z1221⟩,⟨Z2222,(R (R Z5825 u109 109) u114 114),Z2222,Z2222⟩,⟨(R u126 Z3198 126),Z6776,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4908,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1450,Z5379,Z1450,Z1450⟩,⟨Z2432,Z6016,Z2432,Z2432⟩,⟨Z3566,Z6887,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,Z7159,(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,Z5068,Z970,Z970⟩,⟨(R Z1816 u100 100),(R (R Z5515 u93 93) u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u36 Z2685 36),Z6344,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4236,Z7380,(R (R u71 Z333 71) u79 79)⟩,⟨Z1115,Z5185,Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z5714,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z6692,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4584,Z7721,(R u28 (R u12 Z556 12) 28)⟩,⟨(R u57 Z1248 57),(R Z5290 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2246 12),(R (R Z5851 u63 63) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3341,Z6807,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4936 u63 63) u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u62 Z1518 62),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2493,Z6060,Z2493,Z2493⟩,⟨Z3645,Z6911,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z4064,Z7198,Z194⟩,⟨(R u28 Z988 28),(R Z5088 u93 93),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1871,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1871,Z1871⟩,⟨(R Z2740 u54 54),Z6426,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4296,Z7484,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1146 7),Z5203,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R Z5757 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6727,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z618,(R (R (R Z4646 u63 63) u109 109) u127 127),Z7801,Z618⟩,⟨(R u28 Z1347 28),Z5318,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2269,(R (R Z5867 u63 63) u127 127),Z2269,Z2269⟩,⟨Z3446,Z6831,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z825 1),Z4957,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R Z2585 u54 54),Z6146,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3708,Z6974,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39992 ok39992)
