import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s39930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 7453340371076686266388) (lf 57349)) (node (lf 8338730055520019054755) (lf 1117015862219309152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 94563772039212) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 1103466580496564236) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1188989884648439812) (lf 3416479) (lf 828759099465662500) (lf 1188989884648439812)) (node (lf 103915460010125) (lf 10469425180) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 139646433263668) (lf 121510062301325) (lf 121510062301325)) (node (lf 958565) (lf 1103486373450989606) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 13690830859) (lf 909831590682116158) (lf 11879456905)) (node (lf 136352328261784) (lf 109962706092076) (lf 136352328261784) (lf 136352328261784)) (node (lf 5839151127) (lf 102261292974138) (lf 5839151127) (lf 5839151127)) (node (lf 3162371) (lf 5460866824533992112136) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558611) (lf 6711328779) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 139651399532616) (lf 1597507) (lf 1597507)) (node (lf 140202833862815) (lf 123151745466452) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309861) (lf 8191020978444014092300) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204357) (lf 3211609) (lf 7453232285785140805654) (lf 1204357)) (node (lf 10846928735012479320070) (lf 1245238) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614661) (lf 5771804724) (lf 114912455614661) (lf 114912455614661)) (node (lf 893029) (lf 1103478675661520916) (lf 893029) (lf 893029))) (node (node (lf 1269899) (lf 94568200896523) (lf 828755801064947750) (lf 1269899)) (node (lf 11879702695) (lf 8486276978811053899804) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1008911876090232886) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 909820591472197674) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 15436177510) (lf 1044949475108126800) (lf 12013756563)) (node (lf 855787295844155546) (lf 704564) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120967241) (lf 981890277923520576) (lf 8120967241) (lf 8120967241)) (node (lf 3227913) (lf 7231862342004387381256) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 1008911876090232843) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 15033172054) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 119853479051350) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506477) (lf 6272631652368769122316) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 7674737329858134196246) (lf 1409359877)) (node (lf 10994520702001000833034) (lf 10201235508) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1663051) (lf 105559827677236) (lf 1663051) (lf 1663051)) (node (lf 139653413453998) (lf 909809595953266710) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 112711552966797) (lf 918820090991050763) (lf 7674755353052736733222) (lf 112711552966797)) (node (lf 864788446912544912) (lf 1116978477548355612) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465225) (lf 119852807929910) (lf 5436465225) (lf 5436465225)) (node (lf 1007725) (lf 134703329247300) (lf 1007725) (lf 1007725))) (node (node (lf 85771907383428) (lf 94567060389932) (lf 7674755370644922777670) (lf 85771907383428)) (node (lf 96111964126363120197550110) (lf 15435874358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 9371981922920320254016) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 891813890416492552) (lf 3178773) (lf 3178773))) (node (node (lf 778271) (lf 1117004867103031372) (lf 778271) (lf 778271)) (node (lf 918844288368394372) (lf 136354877866086) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 1144037459110953056) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 1044936278015803404) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 882806692369694746) (lf 11074183301)) (node (lf 26941055082509) (lf 1144019868669952064) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710733) (lf 136347495596084) (lf 59928551710733) (lf 59928551710733)) (node (lf 811059) (lf 134702523777060) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 11543085067) (lf 8191264189316566958122) (lf 1302673)) (node (lf 11363716796102272647188) (lf 1116978477548601372) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008921229322190992) (lf 864793388808405050) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 14093884496544902398014) (lf 1103492972534120516) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 828746454143238280) (lf 119852807651339) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 12885590080) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 1035937872303915080) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 7674755336560062316552) (lf 3326235) (lf 3326235))) (node (node (lf 1297089473536049180) (lf 123154362794070) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 98531217821732469624815622) (lf 981879282806997036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007335) (lf 1103478674856214536) (lf 15504007335) (lf 15504007335)) (node (lf 3547567) (lf 7010456383720266088468) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548869) (lf 3490125) (lf 7453376399873705295892) (lf 548869)) (node (lf 55528894341157) (lf 136348770959460) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528713) (lf 1116987273641623596) (lf 4899528713) (lf 4899528713)) (node (lf 136355080093896) (lf 1103490769752735756) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 110511187435657) (lf 3539325) (lf 8560081973902582349860) (lf 110511187435657)) (node (lf 8707655931444491223180) (lf 112160655638556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 918836583665713206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 1103492970520854566) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1106006) (lf 909834889216999492) (lf 1204243)) (node (lf 11585104751532957909034) (lf 119858310889516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 5839052823) (lf 981886980059775034) (lf 5839052823) (lf 5839052823)) (node (lf 3252619) (lf 7231790284410349322248) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 918836583665713163) (lf 120409073901723) (lf 120409073901723)) (node (lf 6644359235) (lf 123158993305676) (lf 6644359235) (lf 6644359235)) (node (lf 1008928926708908190) (lf 119853479051348) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 7231799293808627335180) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3359067) (lf 855785094336987158) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 13691453516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 139646432886836) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693613) (lf 909808496441638932) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 10201653332) (lf 855785095410728998) (lf 42334217805837)) (node (lf 12819226795) (lf 85767544537116) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 1144019866924613686) (lf 14966989007) (lf 14966989007)) (node (lf 141303956300009) (lf 134702523875376) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 46732801122323) (lf 16644137080) (lf 7453376422963449479230) (lf 46732801122323)) (node (lf 12685107373) (lf 15435874356) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1116998268757901376) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 7231871349203642138632) (lf 3178765) (lf 3178765))) (node (node (lf 103914386137229) (lf 109956800512007) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042021443) (lf 17046683734) (lf 55531042021443) (lf 55531042021443)) (node (lf 140752589668560) (lf 1144037459110920278) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244337) (lf 7010528436916257636364) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 6493992588950267789338) (lf 2483134469)) (node (lf 11611234467) (lf 139648178307124) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500754599946) (lf 109956934729780) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 202317388120144) (lf 1103472078994309146) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 7527046286980976582794) (lf 85767678558219) (lf 855785095679164458) (lf 7527046286980976582794)) (node (lf 105564995944592) (lf 8043618171436002656284) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223433) (lf 139646433148982) (lf 6510223433) (lf 6510223433)) (node (lf 2105565) (lf 111063023444042) (lf 2105565) (lf 2105565))) (node (node (lf 10256777031044682629126) (lf 1008900880973791243) (lf 8560226107782356140102) (lf 10256777031044682629126)) (node (lf 106115691405471) (lf 109963645616186) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253801626) (lf 109957874352200) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326229) (lf 1044936277747367944) (lf 3326229) (lf 3326229))) (node (node (lf 4228112407) (lf 9328836692) (lf 4228112407) (lf 4228112407)) (node (lf 112163609419908) (lf 837764092583641132) (lf 112163609419908) (lf 112163609419908)) (node (lf 107598678076773038304034852) (lf 1144050653250650212) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473723) (lf 7453367388276404027404) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3539315) (lf 1044936278955327514) (lf 1105927)) (node (lf 11068532857727317475340) (lf 112160387399756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124496039062568972) (lf 126450683002932) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007267) (lf 1103490771363348516) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 1105974) (lf 891813893100847152) (lf 1433739)) (node (lf 34638307581975) (lf 1116978477548617756) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 8486367067296275890234) (lf 5839167571) (lf 5839167571)) (node (lf 141304358756543) (lf 1103496271203270726) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 101165338640520) (lf 136348770959412) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115691421873) (lf 12885721152) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825364451415) (lf 981896874993287244) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473693) (lf 5534689831825006821388) (lf 3473693) (lf 3473693))) (node (node (lf 2885984291) (lf 9328951382) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 8043618180232095678508) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076843046387410583718) (lf 891787500862357512) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227973) (lf 7674539170375017906196) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 6272586621870053474326) (lf 286731)) (node (lf 94569074278532) (lf 10470227996) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120437257) (lf 1116987273641639980) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941675) (lf 936825696159399948) (lf 1941675) (lf 1941675))) (node (node (lf 900803497552822404) (lf 3441023) (lf 7453340379872779288612) (lf 900803497552822404)) (node (lf 1433647) (lf 123155772080156) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 102261292744758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 1103509463195516966) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 14630871130) (lf 909835988728627270) (lf 5570256915)) (node (lf 105016045559979) (lf 136350985551916) (lf 105016045559979) (lf 105016045559979)) (node (lf 5839167561) (lf 1144016568390025274) (lf 5839167561) (lf 5839167561)) (node (lf 3326211) (lf 828744803935240200) (lf 3326211) (lf 3326211))) (node (node (lf 8043618172539944263818) (lf 102261292744715) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161584323) (lf 139651667968076) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530023070) (lf 123152013983828) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195179) (lf 6272586616372495335436) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3490139) (lf 999900282413105174) (lf 1335435)) (node (lf 126455515504774) (lf 15033630816) (lf 126455515504774) (lf 126455515504774)) (node (lf 128106595131529) (lf 981886979388424244) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 1103509461987557396) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797121271134789642) (lf 10469212171) (lf 936849888703545382) (lf 9887797121271134789642)) (node (lf 1564847) (lf 864776894657511452) (lf 1564847) (lf 1564847)) (node (lf 1695947) (lf 112156897542198) (lf 1695947) (lf 1695947)) (node (lf 1153058410315284712) (lf 1103490772168654896) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182981046450943836164) (lf 94561490010123) (lf 8560199081786545356862) (lf 10182981046450943836164)) (node (lf 12684992669) (lf 12885426230) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844703002698) (lf 1144019866924793920) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293453) (lf 7453250292487068925960) (lf 3293453) (lf 3293453))) (node (node (lf 990895282651873428) (lf 112159514853452) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55531042086981) (lf 139652607492186) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806339) (lf 1144050653250650198) (lf 6778806339) (lf 6778806339)) (node (lf 3391797) (lf 8191120057635816423436) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 6494019610548032061466) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 10201235510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 1035940071326974004) (lf 14698520779) (lf 14698520779)) (node (lf 958547) (lf 1103492969715548186) (lf 958547) (lf 958547))) (node (node (lf 385035) (lf 1008892084880637963) (lf 999900283755282474) (lf 385035)) (node (lf 3557187603) (lf 9371783744745506291740) (lf 3557187603) (lf 3557187603)) (node (lf 123709085573321) (lf 1144037459110920246) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007229) (lf 134705745166440) (lf 2007229) (lf 2007229))) (node (node (lf 711652314142883974) (lf 1144008871808172043) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200551866543) (lf 119859250413626) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853197) (lf 1008916274136924232) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 7453367386077380771848) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 123154631229524) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 1008900880973856812) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400238713586335814) (lf 16443179131) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3244351) (lf 8560199054298754662412) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3424633) (lf 7453367395972985421850) (lf 581639)) (node (lf 95119232770189) (lf 136349643374676) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 119853479051316) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023635) (lf 1103496268921569316) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 12483387450) (lf 7453340386469849055280) (lf 1695879)) (node (lf 11437512784544503578662) (lf 1035913683048103964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839151171) (lf 9371864826031473524794) (lf 5839151171) (lf 5839151171)) (node (lf 1153061708849987774) (lf 1103496271471706186) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 50031738724379) (lf 5637586955) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557171377) (lf 112163608428616) (lf 106115557171377) (lf 106115557171377)) (node (lf 105784551419033653416149022) (lf 1008918473160179788) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 6272559594774731063308) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 1008926172627337306) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 9371810775139363586092) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498697) (lf 909801899774525448) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211591) (lf 7453250299084138692628) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 7305649325995941199894) (lf 548899)) (node (lf 94569074278532) (lf 1116978479696379932) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047094345) (lf 102258474139700) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 1103466581033435156) (lf 1663147) (lf 1663147))) (node (node (lf 221195) (lf 1105931) (lf 7453376408669798318116) (lf 221195)) (node (lf 3154468903) (lf 139648446742556) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 918839882200645686) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 1103489672254357546) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1106020) (lf 936859785516154954) (lf 14161191059)) (node (lf 105015911211163) (lf 12885426228) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120885321) (lf 918839883811356736) (lf 8120885321) (lf 8120885321)) (node (lf 3547567) (lf 8191029983444245594120) (lf 3547567) (lf 3547567))) (node (node (lf 1946378253) (lf 105558753935371) (lf 1946378253) (lf 1946378253)) (node (lf 15235342531) (lf 819284) (lf 15235342531) (lf 15235342531)) (node (lf 6510338129) (lf 136347495727188) (lf 6510338129) (lf 6510338129)) (node (lf 3375405) (lf 7231817308207136849932) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3244383) (lf 8191210135125922136086) (lf 1597603)) (node (lf 32438747504683) (lf 17046896766) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560226109437932765320) (lf 918839882200645684) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2089167) (lf 1103478675795738646) (lf 2089167) (lf 2089167))) (node (node (lf 112711552868493) (lf 85765396856843) (lf 7305793449980110340134) (lf 112711552868493)) (node (lf 4362477613) (lf 981870486713974812) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 6711574582) (lf 1712209) (lf 1712209)) (node (lf 1153058410180968632) (lf 1103496269726875696) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 702645114753925252) (lf 864785690750451723) (lf 8191246189211708604484) (lf 702645114753925252)) (node (lf 69823350956091) (lf 704566) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825607806998102042) (lf 9150593972437638709312) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244303) (lf 7453277314084833198088) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 1008918473160097803) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904068) (lf 139653010145376) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859779) (lf 1117012562409193562) (lf 1859779) (lf 1859779)) (node (lf 3522869) (lf 882806691430170636) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 7674611231267590848538) (lf 13221568645)) (node (lf 59926672416811) (lf 139648178307126) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 119852807913524) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 1103473179177041956) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 1116978478823964700) (lf 7305793452179133595690) (lf 647215)) (node (lf 102266595197074) (lf 9150503880653881835548) (lf 102266595197074) (lf 102266595197074)) (node (lf 123709085524113) (lf 1144040757645852726) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153055660864929980) (lf 1103492972131467326) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 84122774184073) (lf 112155286732811) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019871287689374) (lf 136351925076026) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14832738461) (lf 8265123239698251857992) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 7453376393276635529224) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 136348770959444) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 837764092583657516) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638257863) (lf 1103464381204840456) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 6051225691885624573972) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 3187075) (lf 8560199061995336056858) (lf 1630343)) (node (lf 97318390243469) (lf 136349643374678) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 1117015860944044084) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 1103478676869480486) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 12886040640) (lf 7674755358550294872112) (lf 7600842271574581133446)) (node (lf 12886417560) (lf 11543150636) (lf 12886417560) (lf 12886417560)) (node (lf 119860928987282) (lf 102261292957754) (lf 119860928987282) (lf 119860928987282)) (node (lf 17249018081) (lf 999913474338046032) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897477251082) (lf 119852807667723) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027620231151800) (lf 123158724870216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123710025195727) (lf 9150593979034708475980) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178789) (lf 7231790286609372577804) (lf 3178789) (lf 3178789))) (node (node (lf 11476983971) (lf 1144034160575987723) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 918828887755554860) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258185) (lf 1103509461182251016) (lf 7047258185) (lf 7047258185)) (node (lf 3342663) (lf 909828289731313684) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 8560145015501272629268) (lf 90117)) (node (lf 1351717) (lf 1144037459110920203) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 981879282807242796) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093896) (lf 1103472078054785036) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 145140366778374) (lf 3441021) (lf 7231916400593078714404) (lf 145140366778374)) (node (lf 130303739076749) (lf 102265050841116) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1117019159478976564) (lf 130306155323533) (lf 130306155323533)) (node (lf 958549) (lf 1103489671985922086) (lf 958549) (lf 958549))) (node (node (lf 14026940553) (lf 13691347020) (lf 936853188446388286) (lf 14026940553)) (node (lf 1531963) (lf 112161729380396) (lf 1531963) (lf 1531963)) (node (lf 6376054855) (lf 1116994970223034426) (lf 6376054855) (lf 6376054855)) (node (lf 3187075) (lf 5682227753418909384712) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 139646432886795) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 13690896460) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612367) (lf 6711590996) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162407) (lf 8559955859918876213260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335429) (lf 3227993) (lf 7453250300183650320406) (lf 1335429)) (node (lf 10847144907794593103878) (lf 12483493946) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595147973) (lf 119852807667764) (lf 128106595147973) (lf 128106595147973)) (node (lf 893005) (lf 134702523645972) (lf 893005) (lf 893005))) (node (node (lf 1400971) (lf 102264782405643) (lf 7453250308979743342630) (lf 1400971)) (node (lf 12819243183) (lf 9150359765465805717532) (lf 12819243183) (lf 12819243183)) (node (lf 12322848423588720623686) (lf 105559827677238) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 17114783975) (lf 1103503965905731626) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 16643981319) (lf 1044957171689521246) (lf 14161240211)) (node (lf 846779546229620890) (lf 14630469684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1549291054145634376) (lf 1008911876090396736) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3260681) (lf 7305649318299359805448) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186389) (lf 105559827677195) (lf 103914386186389) (lf 103914386186389)) (node (lf 42336097181763) (lf 819286) (lf 42336097181763) (lf 42336097181763)) (node (lf 123709958095056) (lf 1117012562409111638) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522861) (lf 7453223273088327909388) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 8191264178321450680342) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 10201251892) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 50033081294923) (lf 1116998268757737524) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315726385) (lf 909809596355919894) (lf 7315726385) (lf 7315726385))) (node (node (lf 6346382602072256233604) (lf 918820095219302428) (lf 8191264187117543702566) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 1144000075715231772) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223439) (lf 123151745466422) (lf 6510223439) (lf 6510223439)) (node (lf 208915397509228) (lf 134703463465030) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 85772108734596) (lf 94563771711499) (lf 8191264204709729747014) (lf 85772108734596)) (node (lf 96114251527134608856825886) (lf 16643981366) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 120410684874907) (lf 9372062987713613070400) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 909828288926007304) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 1144026463994478603) (lf 2080595991) (lf 2080595991)) (node (lf 918844288368394372) (lf 139653412798566) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 9372063005305799114848) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 7231979437793722482700) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 909828290133966874) (lf 13221666949)) (node (lf 59926672416781) (lf 109961364013128) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 139646433132596) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 101166076616740) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 1105972) (lf 8560199070791429079082) (lf 1433745)) (node (lf 1387172460461588500) (lf 981870486714236956) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1008921229322158224) (lf 8043645209526441345082) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884831944766) (lf 1103496271069052996) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 84122707067016) (lf 123154631229492) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592305) (lf 12885606464) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701911) (lf 1117002666804543560) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375389) (lf 8191264170624869285896) (lf 3375389) (lf 3375389))) (node (node (lf 158336117375006) (lf 123151745466379) (lf 158336117375006) (lf 158336117375006)) (node (lf 98531217821735768226848774) (lf 94564711317548) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781959) (lf 134702523547656) (lf 16577781959) (lf 16577781959)) (node (lf 3457347) (lf 7231817312605183361044) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 155655) (lf 3539277) (lf 7674755343157132083220) (lf 155655)) (node (lf 55528894275589) (lf 139646433263627) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259986953) (lf 1144008871808499756) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093896) (lf 909804098395127820) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 684626317392527492) (lf 3359103) (lf 909828290805055524) (lf 684626317392527492)) (node (lf 8707709976289488486540) (lf 10469670940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 102260219002934) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523817079) (lf 909818392448942118) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 704523) (lf 936856486981271620) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 123156845821996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232641470535) (lf 9371927876426256826426) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 7305577260705321746440) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 102260219002891) (lf 120409073868947) (lf 120409073868947)) (node (lf 97322144410151951708749891) (lf 13691027532) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1144037465621479582) (lf 1035947767908483156) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309863) (lf 7453160222693544607756) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3391835) (lf 891813891356016662) (lf 1335431)) (node (lf 95668720124038) (lf 1245268) (lf 95668720124038) (lf 95668720124038)) (node (lf 128106595147913) (lf 864793387331960884) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 1103492969312894996) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887652997285959254020) (lf 10201653334) (lf 882806693175001126) (lf 9887652997285959254020)) (node (lf 1433771) (lf 85767678754844) (lf 1433771) (lf 1433771)) (node (lf 1712335) (lf 109956934729782) (lf 1712335) (lf 1712335)) (node (lf 141303956299961) (lf 101166881923120) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 46732801187861) (lf 17046757502) (lf 8191246185913173721150) (lf 46732801187861)) (node (lf 12685107357) (lf 16643981364) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905947) (lf 1144019866924777536) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195149) (lf 7305658325498614562824) (lf 3195149) (lf 3195149))) (node (node (lf 121506572181645) (lf 109960223178824) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412161093) (lf 14630551642) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589652176) (lf 126450683117654) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260721) (lf 7231889365801174908940) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 7453223280784909303834) (lf 4630618117)) (node (lf 12550774955) (lf 102264782405686) (lf 12550774955) (lf 12550774955)) (node (lf 120410416455883) (lf 112155823800372) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317388120112) (lf 765696606900404250) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 7527046286980775231620) (lf 85771235803164) (lf 891813892698193962) (lf 7527046286980775231620)) (node (lf 1466419) (lf 8264979100320919928860) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292552) (lf 1144034160575987766) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2105533) (lf 114361558278224) (lf 2105533) (lf 2105533))) (node (node (lf 10256777044239291965446) (lf 1008900883859898412) (lf 8191291228506517274698) (lf 10256777044239291965446)) (node (lf 140200686117051) (lf 112162668904506) (lf 140200686117051) (lf 140200686117051)) (node (lf 990912328639266970) (lf 1117002666804412488) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 7305766411889671651336) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 119852807913483) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 864785690750517292) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 134700107522068) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 7453376395475658784780) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3252619) (lf 7453340374375221149722) (lf 73735)) (node (lf 11068532859376786243596) (lf 10201251924) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531337228) (lf 136347495612468) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007251) (lf 909817292534661156) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 442379) (lf 909828291610361904) (lf 1695883)) (node (lf 65425170161703) (lf 981870487385358364) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107603027) (lf 9150449853951027707962) (lf 6107603027) (lf 6107603027)) (node (lf 17114783967) (lf 1103503967784779846) (lf 17114783967) (lf 17114783967))) (node (node (lf 101165338624136) (lf 139646432870411) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115691389105) (lf 126456722931776) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451407) (lf 1008918473160163404) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490077) (lf 5682263784414951669772) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 139646433148939) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 9150422824656682041388) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 1103490769484300296) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 7453223277486374420500) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 828747003898052630) (lf 548875)) (node (lf 11544076450) (lf 85772108202012) (lf 11544076450) (lf 11544076450)) (node (lf 7047028805) (lf 9150593961442522431532) (lf 7047028805) (lf 7047028805)) (node (lf 15906463915) (lf 1103496267310956556) (lf 15906463915) (lf 15906463915))) (node (node (lf 900803498022609030) (lf 3473791) (lf 7305793448880598712356) (lf 900803498022609030)) (node (lf 3288719403) (lf 10469802012) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898083468) (lf 1035930175722176566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800679) (lf 1103478677137915946) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 15033491552) (lf 936857586492899398) (lf 10134659219)) (node (lf 103916399648923) (lf 139649520484396) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120885333) (lf 9371981919621785370682) (lf 8120885333) (lf 8120885333)) (node (lf 3350935) (lf 7231799291609604079624) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 1144016568389681163) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 704596) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1117015860944044116) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 6493947545257412608012) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3539291) (lf 1044936278686892054) (lf 1597579)) (node (lf 1035923583015338118) (lf 1245284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035209) (lf 1008908577555300404) (lf 128107132035209) (lf 128107132035209)) (node (lf 2089191) (lf 1103472078725873686) (lf 2089191) (lf 2089191))) (node (node (lf 95117487743109) (lf 10470121500) (lf 999900283486847014) (lf 95117487743109)) (node (lf 1450033) (lf 900805692213346332) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1035940071326974006) (lf 14966972615) (lf 14966972615)) (node (lf 9445854497302812360888) (lf 909823889604427824) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182981059645083369476) (lf 94567328546860) (lf 8191291221909447508030) (lf 10182981059645083369476)) (node (lf 1564735) (lf 13422362678) (lf 1564735) (lf 1564735)) (node (lf 12765696389844703002650) (lf 981890278594658368) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326221) (lf 828759097586614280) (lf 3326221) (lf 3326221))) (node (node (lf 990895282651873420) (lf 112155958018059) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926090784102505085681668) (lf 15033204832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024067) (lf 1008926170010091610) (lf 6913024067) (lf 6913024067)) (node (lf 3424565) (lf 828759097855049740) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3424615) (lf 7010528444612839030810) (lf 9463472261)) (node (lf 1417261) (lf 10201251894) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 1117004865827602484) (lf 14698537163) (lf 14698537163)) (node (lf 1007735) (lf 909811795379175450) (lf 1007735) (lf 1007735))) (node (node (lf 385031) (lf 1008892087766876188) (lf 1044936280029069354) (lf 385031)) (node (lf 3959873587) (lf 9150449837458353291292) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556937) (lf 126450683117622) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941725) (lf 1103489673596534846) (lf 1941725) (lf 1941725))) (node (node (lf 83573018345606) (lf 3624304651) (lf 83573018345606) (lf 83573018345606)) (node (lf 140200551866527) (lf 123157785346106) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832853149) (lf 109957874368584) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 7674728314962298044424) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 6711574539) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 94564711301164) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238713586335782) (lf 134705744666728) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3277119) (lf 5682272796012252938260) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 3449251) (lf 7453376403172240179226) (lf 1122439)) (node (lf 103915460059277) (lf 139648178307156) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 1035947767908483124) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 1103503965503078436) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 12885426183) (lf 7305793455477668479024) (lf 1433759)) (node (lf 11437512784544503578646) (lf 1116978477548732444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586627) (lf 102260353433658) (lf 6107586627) (lf 6107586627)) (node (lf 17249067257) (lf 936859781422514250) (lf 17249067257) (lf 17249067257))) (node (node (lf 50031738740763) (lf 9328820278) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197695665) (lf 13422461000) (lf 141300197695665) (lf 141300197695665)) (node (lf 105785658228184424664121374) (lf 112156897624140) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 6493920523659648335884) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 119853479051275) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177416278150) (lf 900814489111822380) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121032807) (lf 1103496267042521096) (lf 8121032807) (lf 8121032807)) (node (lf 3227975) (lf 7453277320681902964756) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 7453223278585886048278) (lf 77978150488493595035746308)) (node (lf 11544076420) (lf 1144000077460652060) (lf 11544076420) (lf 11544076420)) (node (lf 5436416009) (lf 105557411676212) (lf 5436416009) (lf 5436416009)) (node (lf 15235375275) (lf 1103472078591655956) (lf 15235375275) (lf 15235375275))) (node (node (lf 352267) (lf 105562176487435) (lf 7674737337554715590692) (lf 352267)) (node (lf 4228243499) (lf 774704901438930972) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 105558753935414) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 1103490771766001706) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 819211) (lf 999910180299456586) (lf 10403111059)) (node (lf 102816351084699) (lf 13422362676) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510256201) (lf 9150503900445091135552) (lf 6510256201) (lf 6510256201)) (node (lf 3383707) (lf 7231817306008113594376) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 105562176667712) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 16643981396) (lf 14161633475) (lf 14161633475)) (node (lf 794705) (lf 139646433263700) (lf 794705) (lf 794705)) (node (lf 3391789) (lf 7305604284502109274124) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7305793441184017317910) (lf 7158066364012550996100)) (node (lf 32438613270563) (lf 94568201224236) (lf 32438613270563) (lf 32438613270563)) (node (lf 1044945627757707400) (lf 105558753935412) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2089135) (lf 1103486372377247766) (lf 2089135) (lf 2089135))) (node (node (lf 95118293049477) (lf 85765531074571) (lf 7453367402570055188518) (lf 95118293049477)) (node (lf 1369129474381430828) (lf 1008892084880850972) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535523156041) (lf 126450682986550) (lf 44535523156041) (lf 44535523156041)) (node (lf 1040507) (lf 1103503966308384816) (lf 1040507) (lf 1040507))) (node (node (lf 702645114753925252) (lf 918828887084204043) (lf 8560181070686570725444) (lf 702645114753925252)) (node (lf 69823350956087) (lf 14630469686) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610379350219) (lf 9371954901322555981888) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 8191147077034557440008) (lf 3260687) (lf 3260687))) (node (node (lf 253979) (lf 1008918476045942860) (lf 253979) (lf 253979)) (node (lf 112713432342723) (lf 15435874404) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859747) (lf 1144034160576069722) (lf 1859747) (lf 1859747)) (node (lf 3359031) (lf 891813890684928012) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 8191120065332397817882) (lf 10000375941)) (node (lf 24741897609229) (lf 864793393237590074) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 123151745450036) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007715) (lf 1103475378200330276) (lf 1007715) (lf 1007715))) (node (node (lf 9961593105864873558022) (lf 1144000075715018763) (lf 7453367404769078444074) (lf 9961593105864873558022)) (node (lf 29140480991253) (lf 85767679016988) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322191048) (lf 1144050653250650166) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2089087) (lf 909831586588475454) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462613) (lf 5637570571) (lf 101715094462613) (lf 101715094462613)) (node (lf 9371810785588751483038) (lf 139650460008506) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1826911) (lf 9371927884122838220872) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 7674737322161552801800) (lf 3244315) (lf 3244315))) (node (node (lf 6510092317) (lf 139646433132555) (lf 6510092317) (lf 6510092317)) (node (lf 56630687948871) (lf 864785690750533676) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257831) (lf 1103466580228128776) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 6125012668180596998164) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3219847) (lf 828753601907441700) (lf 1122313)) (node (lf 130304007577765) (lf 1117015863091724384) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301381) (lf 1144037459110920244) (lf 121510062301381) (lf 121510062301381)) (node (lf 1108019663920054450) (lf 101166210785318) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9731940489) (lf 13422878792) (lf 8191264192615101841456) (lf 9731940489)) (node (lf 16644571321) (lf 11543167020) (lf 16644571321) (lf 16644571321)) (node (lf 5704933445) (lf 1116994970223018042) (lf 5704933445) (lf 5704933445)) (node (lf 17249018049) (lf 1103503968455868496) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 119856096297014) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620231151792) (lf 13422592072) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140202833862875) (lf 1035940071327170636) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195173) (lf 7305577262904345001996) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 1144034161448697946) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 8265060173910305767468) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 666609718516678668) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162443) (lf 936849887495585812) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 7305793440084505690132) (lf 155653)) (node (lf 29140078338083) (lf 1144037459983581280) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453641) (lf 1008900880974118956) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644907238) (lf 1103478675124649996) (lf 16644907238) (lf 16644907238))) (node (node (lf 84122371432581) (lf 3473789) (lf 7453277329477995986980) (lf 84122371432581)) (node (lf 6936768500368374268044) (lf 105563585773596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 1144050653250650164) (lf 121509793800333) (lf 121509793800333)) (node (lf 958517) (lf 1103490771497566246) (lf 958517) (lf 958517))) (node (node (lf 14027202705) (lf 1106004) (lf 999903583229689918) (lf 14027202705)) (node (lf 34638576050203) (lf 11543412780) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376054807) (lf 1144016568389910586) (lf 6376054807) (lf 6376054807)) (node (lf 3195139) (lf 7453115184498247565320) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 864793387331960843) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033730115) (lf 13690912844) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612319) (lf 136347495612500) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211559) (lf 5682272791614206427148) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597573) (lf 3277145) (lf 7305703369191469744150) (lf 1597573)) (node (lf 10847144912192639614982) (lf 12886147136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 123151745204276) (lf 110514274869385) (lf 110514274869385)) (node (lf 892973) (lf 1103489670777962516) (lf 892973) (lf 892973))) (node (node (lf 1663115) (lf 105563317338123) (lf 828759099599880230) (lf 1663115)) (node (lf 1450159) (lf 9371720694350722990108) (lf 1450159) (lf 1450159)) (node (lf 14027448523) (lf 1035933474257109046) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 1103509463463952426) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 16644104312) (lf 7305793463174249873470) (lf 1220629)) (node (lf 855786745484361882) (lf 15033172020) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1549304248956272712) (lf 105559827841088) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3293449) (lf 7453223270889304653832) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 1144019866924613643) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412128323) (lf 15435874390) (lf 46734412128323) (lf 46734412128323)) (node (lf 140752589668572) (lf 123152013983830) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178801) (lf 828753600296828940) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 8560199059796312801302) (lf 4630585349)) (node (lf 11745468587) (lf 10201366580) (lf 11745468587) (lf 11745468587)) (node (lf 99739700883462732043010058) (lf 1144019866924613684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315529777) (lf 1103503964563554326) (lf 7315529777) (lf 7315529777))) (node (node (lf 7526974222789667537028) (lf 85767544340491) (lf 8560199068592405823526) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 7084387479601361141788) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436448841) (lf 6711590966) (lf 5436448841) (lf 5436448841)) (node (lf 2105589) (lf 111063023394890) (lf 2105589) (lf 2105589))) (node (node (lf 1237015) (lf 94567328825388) (lf 8560199086184591867974) (lf 1237015)) (node (lf 96114251527134608588390430) (lf 17046683702) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999920078253867210) (lf 109956934828104) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227925) (lf 936849886690279432) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 9060401236) (lf 4228112411) (lf 4228112411)) (node (lf 109964384813188) (lf 139654620758136) (lf 109964384813188) (lf 109964384813188)) (node (lf 107598678076773038304280612) (lf 1117019159478976612) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 7453340366678639755276) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3359091) (lf 936849887898239002) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 109961364029512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 59928820162573) (lf 119852807929908) (lf 59928820162573) (lf 59928820162573)) (node (lf 111830139851395718072385586) (lf 1103486373316771876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695889) (lf 425995) (lf 855785096081817648) (lf 1695889)) (node (lf 34638307680279) (lf 1008892084881113116) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008921229187940496) (lf 8265006138411358617658) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249067231) (lf 1103509465208782916) (lf 17249067231) (lf 17249067231))) (node (node (lf 101165338640532) (lf 6711312395) (lf 101165338640532) (lf 101165338640532)) (node (lf 175926223028272) (lf 119859653066816) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701903) (lf 9150620998433449492552) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391773) (lf 8191291192222633558024) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 123154631229526) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1144008871808253996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 1103486371437723656) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 7305604288900155785236) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548871) (lf 3408207) (lf 8191264177221939052564) (lf 548871)) (node (lf 10773132750418740527108) (lf 1117019160754192486) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436416069) (lf 1008900880974135340) (lf 5436416069) (lf 5436416069)) (node (lf 16644907208) (lf 1103492968776024076) (lf 16644907208) (lf 16644907208))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 936849888569327652) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 10469687324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 102260353220662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147495) (lf 1103496269055787046) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 14630838362) (lf 999906881764573252) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 11543543852) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232641372183) (lf 1008908577824047162) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 7453151213295266594824) (lf 3293443) (lf 3293443))) (node (node (lf 6862900449933387776138) (lf 102260353220619) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 126457528238156) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161129118) (lf 1117012562409111636) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326247) (lf 6051225687487578062860) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3440987) (lf 909828289865531414) (lf 1597575)) (node (lf 1035923583015338118) (lf 1245270) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 102260219002932) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941709) (lf 936830094205911060) (lf 1941709) (lf 1941709))) (node (node (lf 9887797112474035109892) (lf 123155503964256) (lf 891813892429758502) (lf 9887797112474035109892)) (node (lf 12819226791) (lf 85768618278940) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 1008916274136809526) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456441) (lf 1103486374122078256) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801122309) (lf 17046683659) (lf 7674755366246876266558) (lf 46732801122309)) (node (lf 12953559213) (lf 17046683700) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 1008911876090413120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7453232278088559411208) (lf 3244301) (lf 3244301))) (node (node (lf 846763051944411276) (lf 1008916276754251848) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530505183301) (lf 126458467762266) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 136347495727190) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 7305676342096147333132) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 828753601236353050) (lf 2483200005)) (node (lf 12550791339) (lf 105563317338166) (lf 12550791339) (lf 12550791339)) (node (lf 120410282221763) (lf 1008918473160097844) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317387923504) (lf 765696607303057434) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 90119) (lf 981870486713761803) (lf 909828291207708714) (lf 90119)) (node (lf 3691421747) (lf 837755299309240348) (lf 3691421747) (lf 3691421747)) (node (lf 114912858317001) (lf 1035951066443415606) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007277) (lf 114361558327376) (lf 2007277) (lf 2007277))) (node (node (lf 84023517546408279781031942) (lf 94564711235595) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117039) (lf 12482936890) (lf 140200686117039) (lf 140200686117039)) (node (lf 999919527894007962) (lf 1144024264971288648) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 7453340364479616499720) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 119856096297044) (lf 6375858207) (lf 6375858207)) (node (lf 43435608825923) (lf 94563637559340) (lf 43435608825923) (lf 43435608825923)) (node (lf 57731273482279) (lf 134701315481638) (lf 57731273482279) (lf 57731273482279)) (node (lf 3522875) (lf 7674755338759085572108) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3375481) (lf 7674701303260138422298) (lf 188423)) (node (lf 97318390292645) (lf 123155503644756) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 139646433148980) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 1103492970386636836) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 1138742) (lf 936849889374634032) (lf 1302663)) (node (lf 65425170161687) (lf 9371927859933582409756) (lf 65425170161687) (lf 65425170161687)) (node (lf 5704933443) (lf 8043699252721969889338) (lf 5704933443) (lf 5704933443)) (node (lf 17114783935) (lf 1103509465343000646) (lf 17114783935) (lf 17114783935))) (node (node (lf 1269787) (lf 102258474139659) (lf 1269787) (lf 1269787)) (node (lf 141300197744825) (lf 136352327729216) (lf 141300197744825) (lf 141300197744825)) (node (lf 69825364418639) (lf 112156897607756) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522845) (lf 6051198665889813790732) (lf 3522845) (lf 3522845))) (node (node (lf 3422904355) (lf 139647305891926) (lf 3422904355) (lf 3422904355)) (node (lf 927851487757353094) (lf 9371783753541599313964) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047274597) (lf 909801899371872264) (lf 7047274597) (lf 7047274597)) (node (lf 3342661) (lf 828753600833699860) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3244369) (lf 7453178242589612261398) (lf 286739)) (node (lf 94569074278532) (lf 85772108218396) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899512329) (lf 1116987273641754668) (lf 4899512329) (lf 4899512329)) (node (lf 1859787) (lf 936825696562053132) (lf 1859787) (lf 1859787))) (node (node (lf 1138699) (lf 3506559) (lf 7453367401470543560740) (lf 1138699)) (node (lf 3288719399) (lf 126454307012636) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1116994970222805046) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 134702523826218) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 15033171979) (lf 999907981276201030) (lf 10403094675)) (node (lf 105015911276715) (lf 442420) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510272585) (lf 9372062984415078187066) (lf 6510272585) (lf 6510272585)) (node (lf 3449251) (lf 7305586267904576503816) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 900825483422728203) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 14630469716) (lf 13624729795) (lf 13624729795)) (node (lf 6510338129) (lf 1144037459110920276) (lf 6510338129) (lf 6510338129)) (node (lf 3260715) (lf 828747003226963980) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335443) (lf 3162463) (lf 7305766419586253045782) (lf 1335443)) (node (lf 1400875) (lf 15436284006) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 102261292744756) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1892559) (lf 1103473178237517846) (lf 1892559) (lf 1892559))) (node (node (lf 95118293082253) (lf 774704900767711243) (lf 1044936279760633894) (lf 95118293082253)) (node (lf 35737416622125) (lf 918820090991263772) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695943) (lf 1117004865827602486) (lf 1695943) (lf 1695943)) (node (lf 1153058410315284664) (lf 1103492971191943216) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86321931657363) (lf 94561624227851) (lf 7453376426261984362564) (lf 86321931657363)) (node (lf 35738356244535) (lf 13690830902) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696389844702937114) (lf 8486484164185122619456) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162383) (lf 7231916385199915925512) (lf 3162383) (lf 3162383))) (node (node (lf 8117414155484147122316) (lf 981896874993221643) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 126458870415456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024035) (lf 9150593986731289870426) (lf 6913024035) (lf 6913024035)) (node (lf 3473717) (lf 7453277316283856453644) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 7231889373497756303386) (lf 10000343173)) (node (lf 26941055131685) (lf 123155503644726) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 1144026463994478644) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 936833392740794394) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 85768618082315) (lf 7453340383171314171946) (lf 385055)) (node (lf 12550824099) (lf 9371810766343270563868) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 136347495727158) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941693) (lf 1103490773108179006) (lf 1941693) (lf 1941693))) (node (node (lf 86871620378758) (lf 102258474123275) (lf 86871620378758) (lf 86871620378758)) (node (lf 864796144299262110) (lf 12483067962) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101305037) (lf 1117002666804428872) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 8191237149027105013768) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 9328951380) (lf 12819095703) (lf 12819095703)) (node (lf 47834057990211) (lf 1116987273641361452) (lf 47834057990211) (lf 47834057990211)) (node (lf 15638257891) (lf 1103458883646619656) (lf 15638257891) (lf 15638257891)) (node (lf 3309887) (lf 7305586274501646270484) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 3473785) (lf 7674755346455666966554) (lf 1237127)) (node (lf 130303739125901) (lf 123155503644758) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849541) (lf 1144034160575987764) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 1103509463061299236) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 12886007872) (lf 7453367408067613327408) (lf 1695903)) (node (lf 11437512780695877238806) (lf 1144000075715608604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569923) (lf 981886979388637242) (lf 14698569923) (lf 14698569923)) (node (lf 17249067233) (lf 1044946172076949578) (lf 17249067233) (lf 17249067233))) (node (node (lf 85231410240267290920763402) (lf 5771804683) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 869299194305118384) (lf 13422477384) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 105785658228184424395685918) (lf 1117004865827684428) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277089) (lf 828743704692031500) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 119856096378970) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 900814489246040108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274569) (lf 999873891919446024) (lf 7047274569) (lf 7047274569)) (node (lf 3260743) (lf 855785094202769428) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 7674584207470803320854) (lf 1106053)) (node (lf 1368103) (lf 11543969836) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 112155286749236) (lf 57729796874249) (lf 57729796874249)) (node (lf 129757540335786) (lf 1103473178103300116) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 614411) (lf 1245319) (lf 7674755351953225105444) (lf 614411)) (node (lf 4228243495) (lf 8043555121041219354652) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 105558888153142) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 909820591069544490) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1138788) (lf 1044946176573243466) (lf 12013723795)) (node (lf 855787295844221098) (lf 13690830900) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120967253) (lf 9371864829330008408128) (lf 8120967253) (lf 8120967253)) (node (lf 3178761) (lf 7305604282303086018568) (lf 3178761) (lf 3178761))) (node (node (lf 1946329101) (lf 105558888153099) (lf 1946329101) (lf 1946329101)) (node (lf 15235375299) (lf 17046683732) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212113) (lf 1117019159478976596) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440941) (lf 7453178237092054122508) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1089541) (lf 3318163) (lf 7453367393773962166294) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 94568201240620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044949476249747592) (lf 105558888153140) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17114652879) (lf 1103489670912180246) (lf 17114652879) (lf 17114652879))) (node (node (lf 112710479093893) (lf 837755296490422283) (lf 7453376409769309945894) (lf 112710479093893)) (node (lf 106114751783085) (lf 85768618295324) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412365) (lf 136347495596086) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007707) (lf 1103509463866605616) (lf 1007707) (lf 1007707))) (node (node (lf 85772108734610) (lf 94563637493771) (lf 8560199085085080240196) (lf 85772108734610)) (node (lf 69823216705591) (lf 15033172022) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733373595) (lf 1116998268758032448) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 855785093397463048) (lf 3293455) (lf 3293455))) (node (node (lf 253975) (lf 112156897542155) (lf 253975) (lf 253975)) (node (lf 112713432342661) (lf 16643981412) (lf 112713432342661) (lf 112713432342661)) (node (lf 55531981545509) (lf 9372063002007264231514) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408183) (lf 909828289194442764) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 7453277323980437848090) (lf 11074117765)) (node (lf 59926403964965) (lf 1008908581313708090) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388921869) (lf 6711574580) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007699) (lf 1103478676735262756) (lf 1007699) (lf 1007699))) (node (node (lf 1187979) (lf 1144000076588236828) (lf 7453376411968333201450) (lf 1187979)) (node (lf 1387172460461703204) (lf 981870486714220572) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8265082710607389065360) (lf 7527136375461634375738) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1720444884832141406) (lf 1103509464806129726) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 101715094462601) (lf 9328820276) (lf 101715094462601) (lf 101715094462601)) (node (lf 1144019871287591070) (lf 109964048269376) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332690034775) (lf 9150593976835685220424) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 8191246156226359771144) (lf 3277083) (lf 3277083))) (node (node (lf 158333969612828) (lf 139647305891924) (lf 158333969612828) (lf 158333969612828)) (node (lf 98530627489893313900199942) (lf 94563637575724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 1103472077786349576) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440961) (lf 6272586620770541846548) (lf 3440961) (lf 3440961)))) (node (node (node (lf 145136138895364) (lf 3375485) (lf 7453232293481722200100) (lf 145136138895364)) (node (lf 103915728511117) (lf 94568469331996) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 126450683117620) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007157) (lf 134702523793446) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 13422911560) (lf 882809992917844030) (lf 11879456909)) (node (lf 136352328261784) (lf 102266124582956) (lf 136352328261784) (lf 136352328261784)) (node (lf 5704818709) (lf 1144016568389894202) (lf 5704818709) (lf 5704818709)) (node (lf 17248821441) (lf 1103509466014089296) (lf 17248821441) (lf 17248821441))) (node (node (lf 102815008792731) (lf 123151745204235) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620231119024) (lf 126457259802696) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025195679) (lf 1117004865827799116) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227941) (lf 7453151215494289850380) (lf 3227941) (lf 3227941))) (node (node (lf 12013887651) (lf 123152013983755) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 918828888695078956) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032777) (lf 1103463281961631756) (lf 8121032777) (lf 8121032777)) (node (lf 3195211) (lf 999900282278887444) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 7453367392674450538516) (lf 286725)) (node (lf 55528894275619) (lf 136347495727111) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028807) (lf 94564711563308) (lf 7047028807) (lf 7047028807)) (node (lf 15638249672) (lf 1103489670241091596) (lf 15638249672) (lf 15638249672))) (node (node (lf 110511187370117) (lf 3506557) (lf 7674638258362913259556) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 109961632350236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 864793387331960886) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 909818392046288934) (lf 2040053) (lf 2040053))) (node (node (lf 936845489248239752) (lf 688139) (lf 891820490707484740) (lf 936845489248239752)) (node (lf 32439015923739) (lf 11543429164) (lf 32439015923739) (lf 32439015923739)) (node (lf 7986667591) (lf 8265123232001670463546) (lf 7986667591) (lf 7986667591)) (node (lf 3227907) (lf 5682263782215928414216) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 900822184887795723) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033746499) (lf 119860458373196) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621479630) (lf 139646433149012) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227943) (lf 6272568601973985820684) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138823) (lf 3342681) (lf 7453277321781414592534) (lf 1138823)) (node (lf 10847144912193109417990) (lf 13423018056) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128107132035271) (lf 6711328820) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693645) (lf 1103490770289606676) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 109961364430920) (lf 7453277330577507614758) (lf 1155085)) (node (lf 11745452199) (lf 85765531271196) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 1116998268757737526) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583272) (lf 101166881873968) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004465171) (lf 16643981323) (lf 7453367415764194721854) (lf 29139004465171)) (node (lf 12953559227) (lf 819252) (lf 12953559227) (lf 12953559227)) (node (lf 1549304248956256328) (lf 1035933474257272896) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3326217) (lf 828753600028393480) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 918844280247222279) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505150531) (lf 16643981398) (lf 55530505150531) (lf 55530505150531)) (node (lf 1153045214564942032) (lf 1117015860944044118) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211569) (lf 7453232280287582666764) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 6272631660065350516762) (lf 1409392645)) (node (lf 102815948431523) (lf 136349643374644) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175202411205714526218) (lf 109956800512052) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7047094321) (lf 1103509462121775126) (lf 7047094321) (lf 7047094321))) (node (node (lf 7527046280383705464964) (lf 85771235786780) (lf 7453277332776530870314) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 837755298369716252) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510223437) (lf 136347495612470) (lf 6510223437) (lf 6510223437)) (node (lf 2105581) (lf 134703731900490) (lf 2105581) (lf 2105581))) (node (node (lf 10256632915856606773254) (lf 981879282806915083) (lf 8191291226307494019142) (lf 10256632915856606773254)) (node (lf 106115691405487) (lf 105565599039546) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867162) (lf 1008916274136907848) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277077) (lf 999900281473581064) (lf 3277077) (lf 3277077))) (node (node (lf 6375596059) (lf 5772050443) (lf 6375596059) (lf 6375596059)) (node (lf 112163408068740) (lf 94561624293420) (lf 112163408068740) (lf 112163408068740)) (node (lf 107598678076771388835266596) (lf 1144040757645852772) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 7305793435686459179020) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 999900282681540634) (lf 7231862348606289805445)) (node (lf 11068532859376786292748) (lf 1008916277895102536) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124497688531386380) (lf 123151745466420) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023669) (lf 1103489671851704356) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 1138740) (lf 882806693846089776) (lf 1302667)) (node (lf 30239992635415) (lf 85768618557468) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 864793389747929146) (lf 1728595) (lf 1728595)) (node (lf 17249067199) (lf 909835984232333382) (lf 17249067199) (lf 17249067199))) (node (node (lf 828746454143238280) (lf 126453166161972) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691421881) (lf 123158187999296) (lf 106115691421881) (lf 106115691421881)) (node (lf 52232909938767) (lf 112155958083660) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440925) (lf 8560226073697495678984) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 6711590923) (lf 2617548835) (lf 2617548835)) (node (lf 113812943986883) (lf 7084387488397454164012) (lf 113812943986883) (lf 113812943986883)) (node (lf 15503777959) (lf 1103489669972656136) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 7453178241490100633620) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 8560199058696801173524) (lf 155659)) (node (lf 10773348923200854310916) (lf 1144050654123114616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 94564711579692) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941707) (lf 909804098797781004) (lf 1941707) (lf 1941707))) (node (node (lf 900799099506311300) (lf 3408255) (lf 1044936279626416164) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 119857237147676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 1008908577555300406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147479) (lf 1103503965637296166) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 14630469643) (lf 1044942878038360132) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 126455380754476) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510272597) (lf 9371954898024021098554) (lf 6510272597) (lf 6510272597)) (node (lf 3318163) (lf 5682272789415183171592) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 981886979388424203) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 136353133035596) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621381278) (lf 1144034160575987796) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162411) (lf 6125012663782550487052) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3473755) (lf 936849887629803542) (lf 1204363)) (node (lf 126455045701766) (lf 14630977626) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455598217) (lf 102260353220660) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941677) (lf 1103496267847827476) (lf 1941677) (lf 1941677))) (node (node (lf 9887797121270128132100) (lf 136349643497592) (lf 909828290939273254) (lf 9887797121270128132100)) (node (lf 1433767) (lf 837755296490635292) (lf 1433767) (lf 1433767)) (node (lf 14966972619) (lf 1008918473160097846) (lf 14966972619) (lf 14966972619)) (node (lf 141303956185273) (lf 1103489672657010736) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182836931262867980292) (lf 17046790270) (lf 8191264200311683235902) (lf 10182836931262867980292)) (node (lf 12953559197) (lf 12482723894) (lf 12953559197) (lf 12953559197)) (node (lf 50033349713947) (lf 105559827857472) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 7231889363602151653384) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 112155823800331) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 136354072559706) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 139646433263702) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 7453250294686092181516) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 7453232287984164061210) (lf 4630683653)) (node (lf 12550758563) (lf 112160387203126) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 112156897542196) (lf 13758980291) (lf 13758980291)) (node (lf 1657384043480219696) (lf 909811794976522266) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 253963) (lf 981870490002604060) (lf 936849888971980842) (lf 253963)) (node (lf 3959857203) (lf 9150422815860589019164) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 1117015860944044086) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007261) (lf 134705074077790) (lf 2007261) (lf 2007261))) (node (node (lf 711652314142883974) (lf 1116987274916986924) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200686117023) (lf 12482953274) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305051) (lf 981894675970048072) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 7305793433487435923464) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 123151745449995) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 981879282806980652) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 134701986570288) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211583) (lf 8191264172823892541452) (lf 3211583) (lf 3211583)))) (node (node (node (lf 319495) (lf 3408249) (lf 7305793443383040573466) (lf 319495)) (node (lf 97318390292621) (lf 10201366612) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 1008926169741606964) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023651) (lf 909817292937314340) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 12482723851) (lf 1044936280431722544) (lf 1433735)) (node (lf 65424633159703) (lf 9150593952646429409308) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107619411) (lf 9150503897146556252218) (lf 6107619411) (lf 6107619411)) (node (lf 17114587327) (lf 936859781019861066) (lf 17114587327) (lf 17114587327))) (node (node (lf 32437673631771) (lf 105557411676171) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197744817) (lf 139650862661696) (lf 141300197744817) (lf 141300197744817)) (node (lf 105785658228184424664186958) (lf 1117004865827668044) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3178785) (lf 6124985642184786214924) (lf 3178785) (lf 3178785))) (node (node (lf 6644129827) (lf 1008926169741606923) (lf 6644129827) (lf 6644129827)) (node (lf 8486430125394151096454) (lf 864785693166534700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 1103492968507588616) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 7453232284685629177876) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3260753) (lf 7231862349700968775702) (lf 548883)) (node (lf 11074289796) (lf 85772108333084) (lf 11074289796) (lf 11074289796)) (node (lf 57729259970569) (lf 9372062976718496792620) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859755) (lf 1103509461450686476) (lf 1859755) (lf 1859755))) (node (node (lf 106507) (lf 3539327) (lf 7674728330355460833316) (lf 106507)) (node (lf 4228259887) (lf 136349911810076) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 1144016568389681206) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 1103486373719425066) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 15033524320) (lf 1044943977549987910) (lf 12013707411)) (node (lf 105015911276699) (lf 12482723892) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120967255) (lf 8043699256020504772672) (lf 8120967255) (lf 8120967255)) (node (lf 3482023) (lf 7453160220494521352200) (lf 3482023) (lf 3482023))) (node (node (lf 1946378261) (lf 918839882200645643) (lf 1946378261) (lf 1946378261)) (node (lf 14161600707) (lf 15033172052) (lf 14161600707) (lf 14161600707)) (node (lf 794719) (lf 126450683117652) (lf 794719) (lf 794719)) (node (lf 3309867) (lf 7010456379322219577356) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3211615) (lf 7453340372176197894166) (lf 1597587)) (node (lf 25841543503907) (lf 16644243576) (lf 25841543503907) (lf 25841543503907)) (node (lf 936859236700815496) (lf 1144016568389681204) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1892527) (lf 1103475377260806166) (lf 1892527) (lf 1892527))) (node (node (lf 112710479126669) (lf 774704907143184412) (lf 7453340380972290916390) (lf 112710479126669)) (node (lf 4362477615) (lf 85767678771228) (lf 4362477615) (lf 4362477615)) (node (lf 1827023) (lf 1144026463994478646) (lf 1827023) (lf 1827023)) (node (lf 1121531563521933496) (lf 909823890007081008) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86321931657349) (lf 837764092583575563) (lf 7674737355146901635140) (lf 86321931657349)) (node (lf 35738356244527) (lf 688182) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765696388194831515674) (lf 1008911876358930496) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211535) (lf 7305703361494888349704) (lf 3211535) (lf 3211535))) (node (node (lf 990895282651824268) (lf 981896878281670732) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681115941660810297348) (lf 136354475212896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892579) (lf 1035947767908565082) (lf 1892579) (lf 1892579)) (node (lf 3506485) (lf 855785093665898508) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 7453250302382673575962) (lf 11074084997)) (node (lf 26941055131661) (lf 126454038577206) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 5772050484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 1103509462390210586) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 85771235917852) (lf 8191210146121038413866) (lf 647199)) (node (lf 12550824083) (lf 900805693018800156) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 139646433263670) (lf 123709085556881) (lf 123709085556881)) (node (lf 1810621) (lf 909831586185822270) (lf 1810621) (lf 1810621))) (node (node (lf 86871553228934) (lf 105557411659787) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019871287689390) (lf 126456320278586) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15101304989) (lf 1144024264971305032) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 8560172030501967134728) (lf 3162395) (lf 3162395))) (node (node (lf 14966579351) (lf 136347495596039) (lf 14966579351) (lf 14966579351)) (node (lf 56630151012419) (lf 1144008871808237612) (lf 56630151012419) (lf 56630151012419)) (node (lf 16577798375) (lf 1103463281693196296) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 7453160227091591118868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3539321) (lf 8191264180520473935898) (lf 1368199)) (node (lf 103915728511141) (lf 10201366614) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 123152013983796) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 1103475378334548006) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 12885426187) (lf 7453376415266868084784) (lf 1695919)) (node (lf 136902151184537) (lf 9372062967922403770396) (lf 136902151184537) (lf 136902151184537)) (node (lf 14698569875) (lf 1008908577555513402) (lf 14698569875) (lf 14698569875)) (node (lf 17249067201) (lf 1103509465611436106) (lf 17249067201) (lf 17249067201))) (node (node (lf 85232590831888008332066826) (lf 9328836662) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595545776) (lf 119860189937736) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 105785658223678075989245982) (lf 1008918473428697164) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326241) (lf 7010429357724455305228) (lf 3326241) (lf 3326241))) (node (node (lf 15235063971) (lf 1117012563684425818) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 918828887621337132) (lf 1646665) (lf 1646665)) (node (lf 8121032805) (lf 1103503963624030216) (lf 8121032805) (lf 8121032805)) (node (lf 3293511) (lf 891813891221798932) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 828753600967917590) (lf 1138821)) (node (lf 56628540203047) (lf 1245236) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028745) (lf 5637586996) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 1103475377126588436) (lf 1941613) (lf 1941613))) (node (node (lf 1155211) (lf 1245323) (lf 8191264186018032074788) (lf 1155211)) (node (lf 11879702699) (lf 774704904525938716) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 981890277923356726) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 1103492970789290026) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 15435874315) (lf 999913478834339920) (lf 14161207443)) (node (lf 855787295844221082) (lf 688180) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120868937) (lf 105558888316992) (lf 8120868937) (lf 8120868937)) (node (lf 3211529) (lf 7453178234893030866952) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 981890277923356683) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8338874188302428700867) (lf 14630469718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490641) (lf 1144050653250650196) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 7674539165976971395084) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3342687) (lf 7453376400973216923670) (lf 872488965)) (node (lf 10994466657705893576714) (lf 1035922482496585772) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044949476249731208) (lf 981890277923356724) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 17114652847) (lf 1103490770423824406) (lf 17114652847) (lf 17114652847))) (node (node (lf 112711552835717) (lf 864776894657298443) (lf 7674737338654227218470) (lf 112711552835717)) (node (lf 106114751766673) (lf 1035913683047727132) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412361) (lf 139646433132598) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007675) (lf 134702926594110) (lf 1007675) (lf 1007675))) (node (node (lf 83572884127876) (lf 94567328809004) (lf 8560226106682844512324) (lf 83572884127876)) (node (lf 69823216672815) (lf 819254) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066907) (lf 1144019866924908608) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 882806691161735176) (lf 3326223) (lf 3326223))) (node (node (lf 516127) (lf 112159514984524) (lf 516127) (lf 516127)) (node (lf 112163609419970) (lf 17046683748) (lf 112163609419970) (lf 112163609419970)) (node (lf 59930430971941) (lf 1117015860944076896) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424567) (lf 936849886958714892) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 855785094605422618) (lf 13221601413)) (node (lf 59926403964941) (lf 1144016570135068730) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 126450682986548) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 792723702625468452) (lf 1007667) (lf 1007667))) (node (node (lf 1187975) (lf 11543830572) (lf 7674755355251759988778) (lf 1187975)) (node (lf 1387172460461703188) (lf 1008892084881096732) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 941365585509941392) (lf 864793388674187322) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884832141374) (lf 1103490773510832196) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 101715094446217) (lf 5771788299) (lf 101715094446217) (lf 101715094446217)) (node (lf 1144019321196232862) (lf 112163071557696) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690034767) (lf 9371954905720602493000) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 8560181037701221892104) (lf 3293467) (lf 3293467))) (node (node (lf 158336117096476) (lf 119856096297046) (lf 158336117096476) (lf 158336117096476)) (node (lf 98531217785703672605851654) (lf 94563771793452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007367) (lf 1103473177297993736) (lf 15504007367) (lf 15504007367)) (node (lf 3522881) (lf 828747003763834900) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989884648439812) (lf 3391869) (lf 7453250307880231714852) (lf 1188989884648439812)) (node (lf 130304007577741) (lf 10469408796) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 136347495727156) (lf 114912724033677) (lf 114912724033677)) (node (lf 991349) (lf 101166210834470) (lf 991349) (lf 991349))) (node (node (lf 14026940557) (lf 13691314252) (lf 891817192172601406) (lf 14026940557)) (node (lf 16644513944) (lf 105564659515436) (lf 16644513944) (lf 16644513944)) (node (lf 12544308434414017740820) (lf 1008908577555529786) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1157564758855778496) (lf 1103509466953613406) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 120407194837147) (lf 123154631229494) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620096901296) (lf 136352864600136) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140202833862863) (lf 9372062994310682837068) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260709) (lf 7674512144379207122956) (lf 3260709) (lf 3260709))) (node (node (lf 15235113123) (lf 123154631262304) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 9150503889449974857772) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 666609718919331852) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244363) (lf 1044936278552674324) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p39930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4be60358045082e01fa90ac361058d1e2e0359253107a1e2c1108015000e4852929c06b0e4a1d4c92952f7832a077a3e9c8590fa5487606d921d03c54bd61b092f384a60b02918d23105814bc613c82c8a5df043c0e1809b060a0ba40ba92cb25db49143ad52238036036c9118704a5d720f43cb52e982264b9e03a81d702a11fa643587e8a5cb07cc14552e382264a12970c07502a51fe63eb87f8a5bf0dac16352dd822604fa91fd23f01b54b6e02e92d984e24b5e0f98210a5ab1cdc06d52d381fa0b02968d27903b94b3e03580ab00fe4b3693b872ca597043c0a3423d860a08f2964c4ef0aba14ca963c55d1b814a6e03b929aa58b0a8c1ad52b981e64ae2961c09b04794a6633f9298a5830ce41b252bf911e1f1644087c4a57b49143b952bb90b21e5295cc0e1058d4ade40c87d70e654ad603c84a707db0e341f652b380c204fa958c797107a1cc2957c0fd04f20b02956c2a1058d4aae04f80fd04f24992954c797003620f438652a784f20b12952c2a104554a8e35392a18d8621bc440887ea4970384076924aa53f01d494ec11302a54a6e15091fca5331a2c3535297911e20ae440882a90e321cc438473d8e7a036a94ac685059e0b7a8e0c78f23820aea949c1eb24c3498490246e18d2a158c3705291859e0b72947c5ef22c54a36169833d0615222e446888b23e51d0e3a1887b0e3d4a2e25580f8a51312dc2c6528781f61c4a8f0c68523c14a1603a81d5029d478616791e0a50708fc940c0db24461e4293fc8790f1d49f607d808aa4f721ac3c352798ee649de4358720a4df01bc93752758b260782939c06d01b6490c0a651e185ba478418547c3911a1f0a938c68505ba47c4353526f808201f2395c87b0e55459e33286c322ce21920b9c7350f1e036c0b98242a4db1c6c370526b8cfe1c6c8f95269a2aa210a905c6652416210a933c0ff24cb01740615263813601bc0f5925524c308fc92fc78524bb21ec3c8525b80de495291fc73510f21ca2389c09f00a6030a387c7f901b61c4c39f47038f061e2c381870f0e3a1fdc91f47f38e72036a384c0db0e6a1ce438187090e3a1fcc91fd23f0101496643587f2a4af1e0c92ac1eb0445494e03e8005028d494602b9190a49f02ac15d872b249b21ec3d3524b80aa022a924c0a5094a03e2923d24301b5490692080daa48b21ac3a752438e9e21ac39c52418e7646bc0a347ad8e1e1eb291fc00907bd48f643c874aa47701b4021923980fa480606d92010e3948de156923580ee08aa919c8590eb948c61b081dca45f1fbc3b75211a4221e0a916c1c3028d48ae43c8782a45301cc045522790f61d62912c4af0b211fbe43c87eea44721ec39b52218ede077a90fc361092a077406d921da4021dba0c8c0a10321486e1af82a306fd486607082c0a42f057c04547518ea221643c45215828e01f4909c74b242321e438e520f8ee2483643d8742a417223443252098e1e1e2a903c0530115086e3c580db0e1e1cf2109c2130046086a0c9c0a1032548160f582208327046c0c952038576036c3d2920190f21cd28ffc077055a47f60f8822aa3f701cc04848618c961c5e38b8860a3f301e41c683f0a2fb01648be51f78dbe1c6e445871b10fb21f436151578142064a1acc68b22ad0d5e1ac80f306ad1f0607a835a8e331c643e051e1a3c21f0a8eac32f23a947d605b8492a3e71a2c8f251f190de1ec644087b08e2b21c438a87dd06c947be1598364a3db03dc2c751eba34600ea8f4c05d0429479e34b86e08fb31f643ddc88d0f75479635d86e0a3c7222c8f0c88d0f5d469616f87b38d8646943d9486790ce199240dc873103520a6414888d0ec5477e0308214a3bb20c442087caa3b7223441451d98e2a1efc17951d790e61eca8eac559016e06ca8e9c32f0db147461548250a39f18b42a884510911139635d86dd0c92222c446885a89b7136c07284e4a39b1bcc35951cb804200dc1e051c983ea07cc19151c786960c7a8e2c0730202022a8c0c39523011ae637c86b8a38746dc7b384071eb5470643c87a4a37f0ca419151bd81c203942c4519fa33e1ada8ddc6f723730cb436c51b7883210047af51b580f20fb28d9c009000a000424c84010a120f740a491b18fea46be42c8750a35b075c0ab51ab81d603c401d51a98c421a042e491a78d86211c8d2c8731105468e0fa81f70cf5468603c84ad07d9467e34f8586a33b12dc07c519b823213e28ccc555091d465e37d86b8a32b1a8435b5193806e050241ac879106946460398433011d463e31886d8a31b1a1c35c518b8d0e1a7c35a51898952138a8c3c0730202023a8c2c0730862023a8c1c2a50c81460605284ad08ad45fe2cf859d0db145de052838f22ed162e253807908420e341f745878b1603d42c35173894e45ca8bec073020610bc047517b80e6129c21483eea2f301cc081842f011945de23684a508ad45d6253842907d945ce21484e2a2e31b0c1b2887f11021f6a8b7c55906621b628b6c5590db145ae29891698d8620a48b3c88d10f945960fc8250a2c719fc35385c510de21164408844a2c309948afc6c30f3e218c442515d8c62155436c515b8bce08ca8acc4d109b203e28abc6a70dbe21b48aac88d1115454e33a86710bd20abc11551518c4a0ae4327514f8d7e0b4c19a8308846707e41538232a29b1af42ae84ef0a61) (ReplayFast.packedGroup 6 0x1c4a176c2ed202a0ba40e481eb00a603ec14b836307da21ac1e7906287db026c07d87730f26077411f819504a61c4a1e7c06f00e61d3c9c292171fcd0bb60f5809b052e0c1412187930f2221ac43d874f0ee2071402980fb00e60b94816836303ba065c90b8fd685cb071403782e9259505ce8279021021e01b40e290a3060a026c74580fb052e05cc0ca92650f261e443cb886b10f620f43a787370f9e1d7c965814901b605ec17684ef0ace14c44188841112a0d8c36e834282e7408408781c5060a026c0ba875910f61dc49ac408181020b9485b90f120d643547a69037079e070c0f58099052a01bc0b990010e7205cc800805b038607ac04c829500de3b6c76b81950eba01f404183ed008a0fdc07f80b7224e44b4202930722511d7608781c301321c74390887910d61d2c3c78773263e08fc0ef825907eb45a48a643ed81060fdc1f6823f0f2221ec39b877101b6077c24a8593097e138c89643ed80fa01148938083013e094c063847f225a14ac202912f225201e425983ec82e7043c0f58099052a01bc020926f0e3a21e4380878302e6006c111849507020f5c894807907e90f3e0e181eb01320a5403783cf032a065c80087398e72498c11f85cb0f261e44435887b0e421cdc03e808301b601141e893908e7307ac14a806f013e094c12a909100ba030c06f80e501fe44b43ae886b0e72036c24c912923260fd603783ed07ea1c742e5887924ad0fb603e8083008a0fdc1f691268ebb01bc39087870106088c1fb84050b960fcc894452ba6da166439a88790ede0ae40f143cf821e070c04c806f02ee1d6c3ac886b10f61c843a787870e6e1dc403e8083263e088c06d81df008a0f3c2e584bf271d0b960409275214e428c796904f20420a5c04d830500d60714087929305da0b943ae817b02ea14a41b181971fde14ac861934f0f2221ec3b887cf03c60d0c2c986db0b0d4d3e02d809b052e090c12081e503d2094c108907c8a57043c04d8e871d1614ac1d18243048207bc98952658136027c121824103d2094c932907c87471e4c3c8886b10f61d3c39b83a302911d76182809b052e1d7442c8795048609040f281e904a647a483e5293838a01ac182829725961d2c43c871d00d6026c929883d0f2e4d3c12152758102027c037829d25260ba480a90271e2e408c04c81c5060a07ac12187930f221e5c435887b107a1c843c387370ee21e9c3e7875f0446036c2e58495272614a49cc904306c60d0c15d86db04a6095480d864100ba038c07980c30b1a065493a539981b615ac1b18342a72702640bd800500f94c1602d8138a5274a4c78f905d202a072497d5293853a01bc04c9399038a4e4c863408181024a4c98290a721463cb48278fa7052e026c9cac305007e095c1208797107a1cc40cc80aaa60b0ba49829014a52702049498081013207149ca90a721463cb48108fa7052e0c14035825704821e4c435874f25954e560e2809900de0a749ca8f39218e409c7da830503d6043c01f82430f261e44435887b0e0e1e1c39b801b0452036c9cfc38107ae172c24a939da1ee4e6e03c83f4a72b0a740378099272a4e6618281eb272f090c3c9886b0f0e48129cac1c52727408c97d8f308747159c06d4081a16e43c483590d51e9a40dc7e2806f052a02640f581c3021e00fc12b823f24c61e4c3c887970b9621ac43d883d0e0e1c8439b87310036020406d80af07460f349c8c4c1271f449c894858b22594a4e827905d1f3a415c037829d012e095c949538d84864aee95d875ca60b0264037829d05d23c5c8118f8b060a07ac01f82430f2621ac390807c8fab20f43ea437d853a01bc0e29305240a1e1c43587d086eb0df4365837490031f5c40051c580ae47129afc05526bd4e2e43c8756a713025c130804901554e1e435877d0f0e083c2f68222845701dc01a822aa70b042c0a35383851a4e0607e82c6a6ff00dc1e3537d8142074c9b251fd80ee47f29bdc1f126f30abc91a537785420b129bac1f1042d4dce07080e50b214a069408242a6e301648bc536f80e6015c047536d8936036a39dc73b01b54dae0ae927ca5df01bc97753698856023a9b3c105094e03e29b2c10526c712a407c523fa47e02ba9b0caaf06762b129afc15901154d7615282c68e8f21643a3535b85460d7a9acc36303b94d5e3f7871c8e1f01ac04e870f264d4d5612982baa6a74af40f15351870e11229a7c00700f94d3614c9204a6971fc43fec87b0ff94d26051829f01f14d1e03580db0e6a21e438e8081000e4c32921c0db248605229a2c0fd268701dc15080f8a6831044265533f81064cf693c81e2a667071404c9332a677039499cc0f705894cde2548590a66b0ba43c55333821e0ba49395331848600540ba423180ee08c2997c03f015d4cb607282c6a65749dc3c95327892e01ac1c39326a65301ac993c40507bd1c2625085cf0e114c9606d873924ee0202991c27923d14aa6035804303d24aa4121473f8e7e036a990c25305894c7e0358148a63b044c0a0531b81c203cc162531986c20b0298bc33503b94c5693b88148e13102c0358708a62709648b3531181e603b4115530f8e6a036a986c21b04454c2e19c8b2ea61311fc983c38d07814bf603592fca60b0c141a05303a4ee1ea2900d20101054c060358082a5ff143c0ef52fd808601f297dc2950f15)) (q (ReplayFast.packedGroup 6 0x20fa413c7d7104d20663eb88188fdb1f5c3f6483d907a215a3c0c83d0f0120ee42c883a904b2164412477590b21dd2382c87b0e091f9e43d87e68ef721ec3bd46c391121b0a434c8870d85219643f86c2901f2214361480d91061b0a332c8690cc91f8e43286648947203c2514711901a128a1c5c7e30715006e388801a8e1b1c3400d470b8e16006a383c70700351c16382801a8e031c0400d415380d6054a933c06f269948b6087806d24590df60dd837ca4ab03ec928c0532451481603b92a4a3a31a1494851cd8d7a4b22370c6bb0dc1470605191d0a3431a1c8e646b98d0e1ae28cac6872329465e3439196a2eb01948c2517380f245d28b2c10322e5115e05284568197027c06540c7813e031a8adc07722b508be03b822e845b01dc1164251814609423e7c0a322c91ac634386b087df01e41f7415780ea055a046c0730119024e0398092818b027c06240c3813e030a064c09f0191054603a8150811f01cc04746b38d0e1aca35bc6870d6d1ad634386b4831f02840c7418d814206321f8c07907e10fce03c83f28f3f056c9714797872a46823c8c057230d1e3e0819250846701dc11947378dea1b620a7c2b12515036e0398091892a020e15880f88103020404190b721e241ac86a806f052a02640f581bb029e3f1412b8199047e1e443cb887b107a1cdc39880db015600f401f804b008e02447a6414fa1e241ac86a8edb1dae053c7a6875720024a7c0ad91008f07470411f4757837607ac04c829500de04340cb804124de1c7443c87010eae1e0c3c7801b06fa05dc92a9205047e16cc27983070d364c4a0a7c14f0e6b0574880414f80a601d493e408ba25a10a489440838102022c0a78735052e020c8278f9d20ae025c12b81eb2525020e0e2879f00de020c7988faf007e0d8c0cc8153a5a201f2041c29700ea07ac04192cb02a51e9e037807d007a04e23cfc099052e428c79693951f4d1e1e1298210829f02040a78735a0ba429c8638099038a0c1414e81eb04861e5c41e875f21d60df47f9815b06fa4a7c7f9437d813204340cb8174829f022c040814f20ae428c79881c506c60df47f8929f02b64332390c59b08364cfa2b2c5b900750df60cb92d124dd0bae3da81af90c61e7a0a7c08b0102053c3c380831e3e1cd47f3815b20c5020e0f5806f01360a5c0e28305035e090c3c9879110d621ec39087370ee21e9c3e782eb02b6020c7a142eb860a0714037809b052e3c34041c36303c6485c06d837d01060d0c261825905d6107c2b284e48f0f0a5c82781c5060a0d8c9838fef02b642ba0a7c0752662053c78f8735253a3f9a39ac363037e07ac037809b052e027c937871d0e4221e443587350f1e1dcc06d823f03c60774129825509860654825926720e906be14b81eb021a065c8ae414f852e026c0f5830504861e4443d87cf0e6e1e4c4358787038a01bc03a836301b649541a184950b961b6c32080e301e606bc0a75331852e01d482781c5060a0d8c983929d1fdd4c1e0cb91318eb207720aac07502a906be0848021060a026c14b809f048645743c8819510f6030c3d393548117020403a808b20ba429c8638099038a0c1414e81eb04861e5c41e875f035e3ed4898819922ba04347f98159269d44c604c8109022605d40cd8ff2835f1d3c875408b810244c40458363260e4cc486641ad835e1b5c0d6533182ba01d49988113269f492c0a753319f5e415c0cc8a2514220cbc0d653078e9e4332926c06f270e1e4a045c297013607ac926808b1f3a095c949d293047d022e0f5829701163ef412b819924e94b2e084811322ba1d2e0cc81971ef9022e0ae8297013607ac18282430f2221ec3e787370f2621ac3c381c500de01d411185cb2596095c12a8fa306c6015c06d83430116125436d874aa5970a5c04d830504864a4e3c8887b0f4e485a93ac09b060a090c3cb883d0e62457400280aaa42f0a5c90b524da49a1d3c83152658c5a1222926c1eb013601bc14b81c5060a090c3c8879710f620f439b87710ebe49348ae8179021204343a7829700ea3fe40ac836303c2053c06d81d724c3157c88d524d81f601d43a7935f032e3fe290bc363057545e612b82551f45457604d81c5060a4e340ba5131852e428c827809b038a0c148988fa704ae06641208797107a1cc43af9216a2631d3c857475981361dd43b8885910f61e543ac93308e9f014c03a936a8e7349343c841738dfa0cb48ae4081810205cc85b90f121aa1ce481b4091a24e4004880807302be02448bc8425225a12648944739a0d6043c0e180990e72094c12a821321211ce60f5829500de01cc11f92630f261e442e5886b10f61d3c39b814901b60f6c24a912907e610ac21491310c8e44b20b9c17320ba429c863902701320c1414e81eb04861c4e3c9886b0e9e0b920b9c1730e261ce482b90231f5e0d8c0cc9257838a0b9495e81dc8e730a5c04d81eb0e7240547c581c5060a095c1218797107a1cc43af8199242f02ac00281748f4b0d8417c474b81c6190239cc2e903d6026c03782970e723e7412b92608e730ba40f5809b00de0a5c18293968e270a5c851904f20423e9c04d81c5060a043c12b82410f2e20f43af819902e90f3e25082eda18210a485e417382e60bb482b83cf20450fb63188488879f071407d829705ca1d2c43c876f0f4a0d8c0ee819526aa) (q (ReplayFast.packedGroup 6 0x7ac14993c7279b03ec07f8f0d1ec2065c08693b30606038407181bb00de0a4c04d835506be0d840ee876f0ff6126c9e253c985620d529e3c1eb05264f1c11f825527914f2e1c181310e8e1c2a9e4c25324aa3c9402e9393a726030a9e3c1bb00de0a4c04d879524ba48cc3ba92d524aa3c340cb810d06fa077c0bb81dd0606157c9e153c58dde3d8a9e1cf6306c24f063778356a77f0e349cd53bd805608429ddc1eb24fe090c1818354a77307ac1498873047e1e4c2fa8718a76f172c9cd8fcaa75707ac1498873047e172c3c9927727554ed63778590a76705d495d8242a76349dc03f53af871a0fba9d3c12f274e04c29d5d26f26024eac20d84092016162c80453ad8b964e6c84c53aba4de01f40229006a7530a4c12a9328a74707ac037829301364e8c12a8feb1cd639bc086926f00821c7438f922b24fe1c04906822124b6090c2d9812f02621a6c18393a7a3a213b49d2c7e30f5d4e8e0f58293265208fc7f5879324ee49ba9d0c6ef06b54a369468792a7330e0c1ef5397894e4e6a9cac62f050d0a2625a80f8850b0a2436a8284a727031c2ac81b10daa4e4610881f70c394e3e3108840875307ac149825510e60ea411f538d80a603ec04d83610f06094c94380c7270f15649c2c32f03614db615886e706b54dae1c6842307894da640884caa6bf18b436c524d8dde0ac41ae43a983d60a4c3c9927b04421a6c3be874525d601bc04d804d249a0ea2932d1a70b8d45d6039935f223a1e3c8ba9264a6cf499c3a8922c87530134386820d041e04c42d982db0c420ea42e184ed24154d7e323814f2231403e80786470b9e402c2149008a6ab07540aa5351806a05029a7c6d925a30db4968534d8156001c11f533f821e06ec394872f27161dd40ba81dd26670c0c998c36106a907be8ed855f0a61036e04080db1e5a07bc7d382570332199601f80ab0cca1cb20f7c1ef215d494e26181e28e3349dc9804665a4ee01f2176c1bb032e01040a941ef85260ccc1768fef00b61e7c81081ef04a60954109907c83df06ec7458e8724a607bc38e807d260201141fb841b081242ec8609309217907be087923d24fe2204120823f0d3a140418381ef05e21c64332532f81fe11fc063532b87ee101485e875d871a0f1211dc10f03760a4c38e938b02ee05d411d875c8f4b1e943c1532983d2010c11f932b00f90bb603581bb0526026c0cb810d008201f40a9871d0e460d849c587fb0eea0df40bb81df0606157c1ab86ef2185036e0dd8293013602041768fa704ae0664857932902ba057c8108fef035a01b402388b30156036c394872f020602243fd877521822a1c25f81dea6533e9c12b931f9422287419892ff8c5e0a2a958c04903d20f3e05592b1047d0bb604f80fb24aa42bc06dc1bb0526026c0ae815f20423fbc036810f032e0f3c83e936f01b61fec3f9876f248a077c0a4859b0a120bb21e7c29304aa07a4026823f0f261e543a292450eea04c497f814881b7036c0ec90c309360f3a989c1310a220522987d32b00fd4c361c983910cf54c1e02e8283090e031a97dc1c70ff5494e929922d25d646bc11f8723000e01f2971c07d242648b2968c6af05f54b3e15886e706b9462e379918aa5931eec3d752a98efa1e4a952c71b0db949b60cd926ca53f492c0a8524f80920984927529d88564dba949c80910d14a4608981508e232104388528da4f6499a93ec195018549d61299216a4db04348ae43a383960e8a390c06b0e411e0e1498782a4d70a6c93a5193804a464a927c097249d48fe04b923ea4c701bc986523b8d7649b2903c09b25511c2614a87088e1f1274387470380e21c0a8f3c1bd2475457614d915c847b026c11e51e1813a4d428e1c29d266546de35d926aa35b025c96743598d760d628cfc687233d22362f591c2911306f49c2488780f24da2442c101240d220e03c9366910306f498f487f837a4bea43dc499265121e604b932e90e70a64931486b8d7e4782433c6bf2519219635d91e690c7106c8db485980ea46b203ec06b00f901fe035807e8a731af429c45358d7a14d2298c6bd0a61171e34085c682eb02640ba422180de0882057c097015d08fe04d823e82ef02640bb417b813205ea1f0c07107c10f7e03883de8157025c0554447813a111a1eec07107b90f9603883e487c701c41f14179813205e2112c06f044908a60378228844701bc111422780de089a0a6c06d029905260368148829701b40a5414780da051a222c09d088902b604b80ac8163025c05842e18d0a0b8216fc68505bd0b8e34282e289ff1a0c27f42dd8d0a0b72121c09b0485112604e84488d4f19fc35346dd8d761b72184c6bf061114de35e85368a671af4299430f8d7e0c3a186c6bf06190c2e35f830a8dbf1aec36f46e38d761b8a120c09b0481172634085c88b871a042e145c58d02171242bc07526bd2156439886690a721cc42947bf90e61efa423c873108d21064408864900b2204402479b91021e6a3b2c8810ec91c1e4358706904721ac411477d90d61df23a2c86b0e891fee43c930e8e0321e438047e190f21fea3efc7e10fbd1f363f087cc8f731f843dc47a38fc21e8a3b6c7e10ed920c64208830903b210440e4809908220223b5c8410ed50e2e431838a909f218c42a480790c6201a424c86310911f8e44687e2907f223442747d78fae) (ReplayFast.packedGroup 6 0x6f4173871104a60964063847f20e2011403e871d24fe39bc121436d90aa4f04040836d24c21e7c02d81bb01fe140438882530186031c0ca81a9035611fc2418e43207a011415c81529c8706ec0f5806f0526026c08793b30d7e390c022807d0e3a08ec91587fb0e02496c24a83810706172c9cd8ee69c873b849a7471181fe07ac0378293013608fc439879324ba172c93b92d500fa4c0424a804507ee0f4426f847f07e644d2280c79f00b606ec07f84b900de0a4c04d914504a6096406180c7032a11fc24185011c86390481e904525f21c74391922b0ff61dd492d81df0b9e165c388450180b61e7c8a28253018606540dd81eb0526043c9d986bf1cd63bd4280913ca5db011403e4e6b8526016c12980c3032a06ec0f5810f27661afc9d493911cd6425411d92f8a28b06ec0f5806f0526026c11f93b910e61e4c92e90450b9649dc92292d5021e2204980849507b60fdc1f99144a4c303fc930805d25da4eaa42ad3c103d601bc83c808110aa393c7298f1f20ea4e4c7f3879f202a06f49d493c720964f3e1298212a72707ac149833324de1c74915927f044208fc1218259213b0b4c737c30b0f8621f242ace6f27820a4c040836d0376427442a52538e3a1c8c3fd93bb0eea0d84929509d81c2038c97b48559de6094c9d4821321391406022823b00f9128e037809b083e4c0438e923d24561fec440925b0a0a142428085cd10aa128a97bc72108360d8498093bb0e3945061c691b49cdf4f040f5806f20f202041998e6f1e3e41d44358fe700b61e7c80a81bd1ddf106c2cd93c72602094c39180c30eea4bda737d3c101020db49e88eef0f3e3bcc12980c3032a084c9d4901b1cd6427473793ce9de706ec0f5806f0526026c11f8873278e1e4c92e85cb24ee4b54980849507a20fdc1f991409ddf06ec0f5806f24c23bbc9e3825327253bbe7778ef30eae402a435c1eb0526010493793a90e3a1c7c825922b24fe483402e822124b608fc121869b04a621ac16980c3061606543e3812f0f7e042c17953d180b6017493053cf84764f3620d9300a78f0a4c04d823f0f26497493b92d509824c029d1c07f00120f72930d3a92746065c7f5507981f6014c83c9261214e4174863806f03d6026492a815f1fe6065c086917d011e43d4214804f09fa4f2c87b53c58fce11641da5261a0f2014c07d926120ae06ec914815f02ba3fc48118197021a49f404752bd8b2e14140ef92bd029149f6217842921b6437402784fd0a1204c40a4923d0e81498683c805301f6026c14993c100de07ac930922902be05747f3927d202a042c11f81bd0f264bac92281490a1241cc214917326de0e04825804d0e194f0606d904ea0f303ec039809f010241e4853905d218e43e4037829901324f0c92a815f27823fca9e1c49b0122076487d507981f601cc04f808120f2428c82b90df00de0a5404c938d24aa057c7f893c18376065c2cd93ad8ff648829c6c49b0122076487053338b82083a83cc05301f64984827907500de07ac92a808f02ba40540de907924fb094c12a8213209541e6149809b047e497432392d520f212642159072a4c301ec1b6517585621902804c293013608fc92e92d522321264323911108564472792c0db03d602049c692511e4a095402982530186031c8458559013e05940ea91749eb313f40984f25837607ac0378293013608fc3ca925d24661dd496a8ff906fa065c086830303be05dc1ab86ef24c1130e26181de86db06ec06d81eb00de0a4c04d80812012016c3cf836d01c6038407d80ff1e2e3d84087859b1e4a1cf43fd92eb0ede090c99981e29e4b1e7c78b849b24fa3d8c12982550dde3c941af835d064e4724108436d8102036c804879f00b606ec0f5806f0526026c9d68def1e2e043c7ac8f6106da1cf43f992eb248a08fc0a482530a0a030c0638f63035206ac24181d9095245fc2c786e90db10db63cf8f17021e37bc02d81eb052649f412980c3018e06540d481ab09064ecc36c830306da1b9c1ab527d892a07ac1498873047e172c3c9924502920ac4320850527893d6604f809b1eb2166c39e87fb25d61dbc11f81df04a649f27acc495093612647b18f5903b201e404153ad80b640360af9228a01306ec0f58293279a4f1c0dd81eb00de0a4c04d90091bda37c47868197021a4ecc1d483031e4a01748068f61213e08fc976c253018e120c9c8514b83be1dcc3a2927b0e0e496c2d993a6a28705249768176a13f06ec3ca925d24661dd496a817703be1254294855f0b263d8c821c1d90b114036149809b201a08fc12980c3018e156429581b11ec60cbc9e0500d8f2a49743ba92d503ba126c9e15009813e06ec0f5806f0526026c029938d02ba402411f824304a6095418180c3018e06541098feb021a0d5c806909d08fe425402784fd02621d0491587fb0e02496c24a838107ae4eb2806c25500de0a4c04d852b0dde427a804c073037601bc149809b0f261e5492e92450efa49ec919877525aa496c24a85cb201a40240cb810d06fa077c0bb86bf0abe4f3c8a581d9213e410c9b78149085214248a1514b80e6020a804cfd7021e0524284900908520fca806c1bb201a065c08681df02ee14a42af93d103b2166c8a553d18b2612542cd858922954f3e0f58255009a0ea4342820ca01b1254805849b201a076404153c78376)))) (q (q (ReplayFast.packedGroup 6 0x36c10c80810f4a06ec04d829500de3b147648e4304a609649438195257a446c04887fb0fe61cec3b792452466077c0a483f502ed390e0f5809b052a01bc11f88730f2649742e5924525aa052424a8505223612ee377917484c7086470587a50432036c25d829504c606ec0f5810f27660c1c35f82590102026c037936705de3b1495e911b01221fcc93192450e0e05242d984f122cd02460ec80fb00e6027c0484e0b81f60864792426381b608640ca8197250e094c13184bb0f4b03ec9288159205912ee037809b03760a540f5823f24ba4b5424a8793248a043c0a4870707aa0e048889173201246d2131cff90433020410c8263214e41748638fb5013206ec25d8f39007e1e947f9879f1c86409a3d2c29903d606641b6825f007e0f6c0dd809900de3adc7598333021a4ecc18390450e021fec1c084950ace01fc1fb83cd21c5159e391877522e2077225dcfb5214e0a6482e819907b6421425d879f02be409c02b9229020643e407191fb249606640dd933f0ace012c87a8425236643da2b3c0ab04a6084401a813e89773ed4853829920ba06641ed8ff3008e429c14c81bb03d604349d98307013201bc1999045247a4e2c3fd81770976052481381d502ba055225dc529092a159c87d81d927690f6e12d92b0879f49dc3a29245262601fa1b6c03f079d098e10c808101b60a5413190571f3a07ac12b823f0f2649dc1b68f1f075300fc03e436d852a415c7ce81eb06da3f9c12b809b02be1e921b6c19d008e0db2131c3a907b63ebc01f81991d3a3a840dd833302a601f438e871f27161cac90680ab04c61b0c3e684bb1fe21e7c811810f10fe453c0ba44bb821a0df409784a3859e0c221edc29503d60f6c01f907887b706ec04c82951c16383c3ab8f7d0f3e3e2c08793a91f460f6c0228fc90946084c1298ef310e610b42e5860689470a540dd8f8b021e21fc17382ef1c1e382c7e8864709450f6e0f5806f00fa1c7491e922b0ff61c04440925b092a0e041ed93b687530ea47d78f31033212ec811815d1f9912ee1d48faf03323cc425d80471fe2057c7e6485588c602b225dc10f07523ebc0cc8f310376026414a806f1f9a057c7f881ad11664af487081d9201e41fc42a936f150e038c081933f21be02b42cd84bb2759215608781bb0132022493e90df0b3621549d6500f840609841428a7c9f9b3ebc98f825304c2084c83f4ef581c20d52261c10323210ea60f5829500de0ea47e6803d201e3bd4261500f9e0a3c5c023879f1e19130e261879f02be3e2c12b8199263d130e3a581ad0986011c7c5815d14213f361d481eb052a41e47828f8b02ba1e7c3a581ad14210ea60f5829500de0ea401e909f1f9a3bd6081900d020600f48c882950e963bd489e8257008e21cc807936f1fd544f67be804f22fa3f2284fc10f01323c1412b8199213e08fa7e6c1eb01323f340af913d050a45e450e513d82be45127e6c1eb0376026414a806f0e9606b42618047009e3f347e4859b2366077c7e5876f084a1fec2608a8689871d2c0dd80991efa402c12b823f0f2a49743ba84c325a93bd612a92b1009a3df21d4c10f03d6026414a806f20f2382c7078f05227a1d2c77a8f7d02060ea47d1936f22fa10a47e48fcb09fa4f2a89ec1eb02be44f47d1914585f20d849e78782a27b080c12a8285143941e60cc836c9deb4d9c17782e7021e07ac0dd8099052a01bc3a593b30d7e0db47058fcd1efa0ea42cd914a86db095c1e740dba09e036c8514219810241e410c90a720ba431c79c836d1dea43e289ac039042d438e8da90f6a1bb129c8da50458e821dbc09781dd207b0b743d887db06c93bd607f81bb01320a64037809f1dea01f438e87fb092a40f4813807503aa020a81ec0991c87043c7214ef581fe0a640f5806f007a011487a847f018e094c11f88730f2649742e5927725aa162c98083d121ed390e14c81eb00de01f438e922b0ff61c049cf925a86db06ec04f8e43204e07543cf836d1fe53b9e2cd81de86db01040dd809905320bb403e83610e3a0db407193ba9cdf17649cd4e43821e0264721804521ea39bc770c71d279939be14c806f24561fec92d84950932172c9df90f69c870a640f5806f00fa1c7491587fb0e02496c24a84990702390a735d1af0e15390e2e5939c90d7129c26e436d853201bc03e871d27761fec07793c2843341e4040836d21463a7c82b8f3100de0a5404c886b1fe2016c3cf90230386043c72190df0a0239ac83f821921c64b4414082128433016c280879f20460a540378e6f0e3a48f43fd8149092a3b840f282191dce142486e4ee79d3e0a0c14086e722ea177c30e4ee1892a48ac03782230b960f6c86e939b0b160e0486d80450e0139be02d930125f20fdc20590db26124372735c06f03ce4bf402191e70e3a1c7c3828495247a48ac1c0814904460f642e5939b21b9390e3cf902320ae070c02d8099013e390c42a849b01c6038487086ef06ba0d843904e438ff61c7403e9301008a0fdc20290db0eba4372435d05701320a540378333021a01040dd819724de1c7438f872327161fec906877506fa05dc097813103be0b3c18484eb0abe1f2c418853090ab4e3424c807921b90a0614182810db1140607f81ab090203121b6c85501fe4f040f5829320f20204199836d1c9e394c78f886b1fce016c3cf901510fe) (q (ReplayFast.packedGroup 6 0x483492e92090e764d3405681310452097c1d284ed0b660f5c1c5880e82f30ba40888f9d02f2412c8e2815f20c505e614c81eb04b64a3411f411182f20ba4088806f11121d4c904926682f340543af906282233f9c796906281170f0c14c81eb013601bc040808b037606642af8ded1be23d34182915d24d61d64121811104be077c3ca925d24664b5443e81ef02f1157e14c83db0566157c8488791238a1cd414c83db037607ac81b810f27660c1c7929037021e06ec8008047208a48f40a48509225210a4212912d224e166c2318e0a8abf0a641ed81eb24da4bbc2af88571ff23fac442c15d2389157e7eb901b238a057c81644bf854a0b0213fc2a50589022e1e1829903d6026c037808104fe06ec0458f4d1e0a0c14977809f0eb2090c78b81df0f2a497403a923325aa05e424a855f1ec6075c1a1c2a501f1022e1e181eb06860f0c04084bf01161d7c880408b897e3e9c25f9037053207ac880810f00a606ec0478885011608fc1299287018e4e1c160408b8f261e5492287750292077c284859b0115221608781bb257a44bc0298885047e094c94380c70ab206c41b882c8910b03dc079810f0f2a48cc3ba817703be14a42c98588897f07ac8ae92ef021a12fc3af88571ff11d7e039815d110912fe7eb8f2d20590d0e7e2915d25de04347c588571ef909fe04083c3053207ac04d806f032a1d7c0dd84bf1bde3d347828305013e0f340cb824304fa09fc78687930f2a4974190805b248a1f4c96a80c505ca125478b807501f2075c7b1849b1ec212047e886d90db61bd41a181db1e86056c52e44bf853207ac74584bf1f893a2e0dd8195053207ac04d806f250e094c11f925d25aa3a2c1634fa7a2023cb6039815f11093a2e0f58299032a4a1c129823f0f2a1f4c13f81bb06c24954745819720023c960af91009d17125414c830506861b6c7e84e87838a070c81b475f854a020225fc74b060a215c12187131f150f360ca92870186016c0cb8f0c87870204743904f1d16428c3af8f2d079a3e9c01f8f25054606640dd907907860b1c0728105218212fc03f91ad0e3a1c8c12f823927161dd40ba817903be04442cc916a897f0fdc20e8411080a431485d90bd071a17641f743c38102413c851875f1e5a0f347d38f2520f206ec0cc82a3007e01ac04c83db20fa12fc070810521820f0c03f871d0e3e1c8c3fd872b0eea02b425e81de878700fc03583f721c610442028fef217642f40868065071a40841e1872908b202b225fc081097e3c9283cc36b215d40869c580990ff605d424d83032742430a792c75f1e5a0f347d3803f2146413c04090b705360c140e2902107b63acc3ac907d0e521c7405580ad00fe094c22c83f720f23fbc87190c1020a3c940ef83610b260b0407b84dca1c70184208932b217541e67598741021a49b409881e50756084403290baa043413c1e681991f4d0f3604080fd079a12fe15192df215d0f361e690a3209e42dc83c904f214642dc14d83cd0ebe3cb41828f2506c206ec3ac81df1d661c7404080fd013201fc25f92f120f912fe1fb859300d607a4121925d25aa125425f84e321810f3604080fd215e1e1c04080fd032a413c0cb8fef00b6030c129875f1e5a06ec955907d215e010c85181e900d6026485b829b060a08f43c9925d24ee4b5403f83cd0212043c81090c782b604ea1e6c3f7092a428c9038381079a46d485e50a783b20d5284fc06b0ff64ca42af825d22d54216759871d00fa41e6002800722b93ace182829b271649fc759801504853ace18281c502e91d7e82780811d6642bc7d381990202428c3af90b70f0f0dac764475f85361d7c1ed8fef20fa057c8e2475f8336043414d8305038a49b40ba81e503d21d7c83e92eb00ae1e1c1204ec985460b1a759c081209e428c8578eb31d9242da813c34901f1403e13d861d03ee085a804c2a303b24d927f9c1e9047e4aa41074fd18c823f362db861c9f6b4cc40ee4f398b36132a792c1bb22613bce1c183dc9ddf48a4508805503593b26039809f110a057c0ae90211fde065c08681bb020201cc95e90c31d6f076411d4eb3860a0a6c0dd8073110a014c0af8fef021a065c9d981e503d241f413c8210843318bc1464081843202048754e438226055a0a7c1d500ea053a705c1df015a1e9639587708103086404090cc8f0700fc0cc8152897712dc25d426389664e6a11dc2b12339036e25983f281231d1439640818432418c06d81eb052a020412b823f25d61cc43ca8775013601bc10c81bb033241e40ef873d06da02c40258593092a116425e91091e864464081842f09b9020610c906304323ef406d8219010202447a181bb04c608ec14a902d03aa1e0c07180ff25ee44623c1c1d52752422c02d81eb052a01bc3d291190a021e0c06180c7032a11fc884804502a601f41b0871d05624eea3c1cec703d6026c12982810f060d8496747a580b63bba388c41b0b364c04295d27903bd08ee131805b037608ec07180e101fe4464323911d0a5601f49808045080a44249b591108a57026c14a806f24a508ee7648ec504c6016c0dd852b0e22094c06180c7032a11fc11d92ed221114ae7648ec50376026c14a806f22323bcc12980c3032a08ec295807d2602446c02283f7080a44248888757871a0fd625991b484c73b1476487571ff102461318e0b000a) (ReplayFast.packedGroup 6 0x3fc2058c08b20ae020479880b1219a0a8c080836b079a0e8c13282c120463fc47d782530386043c023819b01561cb4394872f267e49149c5877503b205240bb82eb83be1574870426587463fc40808197079a408c08781c300e6027c95e8eb721c104468e882eb04c902c604590d501023cc41e190cd02024d7482b83a31fe202c47d7819b02020d84777925702ba408a058c3a31fe204340e2810100a61d7c047902305ca065c91e927d0ede3b9c86f408b8786020404580b102220e941ea8f9c89e7041416343d5807e01f438e906303d60a6493f823f04a60a8c1b5921927750e96088906301fa0a8c1b592af20960a8c14c92f3265104460dd8110860f108c1f74111860e044212fc49b0ff504460f58299022208fc1d2824306661afc1598fbd0f06097c7629170874b07ac14c8111047e094c121830305460dac77a82c0860f0a64183871d03d649fc11f825304861afc3918775074a13cc7fc8ec507a913ce15180fd00b6030c0ca923089db01d40ea80f8874b0c1c38e829903d649fc11f825301fa0a8c1b582c0860f03f415192fd27020dac953908a816302c483581bf011602c404083c3060e0e94835448180c24d448ef43a59f3a00fc14c81eb02224cd403e8243047e405438e825b2456412c933833520c6054c0ca819d074a3f9a183d06b037e41ac831829903d60c1c240871d0e4648ac93f877524ce4c5c121448181fa4bf403e904b007a011413c907107a34c1c9c8430781fa394414c809b00de0654955904b26524bf4129871d0192030c91587fb004a496c2e5830707a241d4241848105920f6e1b886d887a3125424c939b20e502c604583c3010202c407e810503760f447e283db225912f601f841108c6121e03f92cd01590f6e0cc871087a306ec14c81eb060a044412143a580c2044c863430786e60b220d5c11300b6431a058c1bb0786022c14c81eb013601bc058811104860c147e2803f00fa1c7438f87230ff61cac3ba8495033202b40ef84590b2612f4270912c82230a6404d806f0f26497493b927b25aa01f4980925b092a011401f83f707a2172c7e493af1f9502c604083c3011602c40d5910103560a640888edb1dae0e940a282b307aa400402d815b018e2894183909123be07dc1ebc62d0c390c1e14c81eb25fa1c74915927f24ce496c121869b060e0bcc3ec836487ab0a640f5809b00de0434020819700fa4ecc38e871f0e460c1c9c5922b0e0248343ba817724ce496c2d981df09e61a6c84f93a6874b0d841d283d50f063f121eac29903d60c1484292cb048606543a5879324ee01f401f8fbd02b61e9a1d2c361053206ac176900100b6044406380c3032a054c022912708fe1c8489641ab853207ac04d806f060a421412181950f264974955927724f64b5497e807d2602496c24a804507ee0f442e59095275e4262058c29903d602c481b8305210a090c0ca879324ee4bf403e901b007e06aa058ce87053207ac159878b05d23b5c76d80b11f8a00fc0cc807d06da097c2b340b185323a1c3c582e9021e0e9484880b125e10e9614c878b05d207ac04d806f00864bf438e923d24561fec380814924b612541c083d50b964e6c89440b186c20a640f580b1206e0c148428243032a1e4c93b92fd0f06406c0d5d2ab1f1502c61b082990f160ba4880837306e20bb480087831f8a02c4088c25304f24ca484840b19db2016c06180c7032a06ac0a986d9008a121c893408b8786020404580b11e3e04041518111058d0e8e08083a482230dac83140b1853207ac05880e1020203f478281990376044478b8f430f3e07bc7868303021a4eca088c1bb05460a640f5810f27660c0c1aa836b1e8502c605887871e8502c6151811101620f340cc81bb05320f6c0f5908b00ae0e8c3b781dd06c2403c16043a3a4fe0e8a1e6c15d250a05e6010922881630a640f5806f037602c40cc817903b240b408792bd22350e2e91e922082f301bc0f58299037602c40cc83db00e605e4816801f00620a8c14c81eb021e4ecc181908b0422094c11f87950eea3ed20bcc1bb05460a640f5809b00de03e424a92d524ba090c181838a8163029c151809b06d60e94160874b04a608fc3ca925d25d61dd496a8731015602c40ef8047009612f4803917d2015044614c81eb02f204440dd88570e963df408693b306063ef40f7c1d505460dac1aa411183aa01cc151829903d6026c037809f01f212540dd81110e7a1cec0ca92eb0eea077497a823e82f30a640f5806f037607bc7c58fbd021e0a8c04d836b0582094c11f83a50e964ecc0bc8303214e3f3a1d2c055201907be0dd878703de40b404f807305460a640f5809b00de043c9d983030716076488d817907474c8411f438b8532026c037838a83df1e1c0dd82a3053207ac0378195079a044412981d9047e1e4c92281ef20590e2e07c921f06a907be08781490a0a446a0bcc7952466043c1d18176822301cc04d809f250e03e412984952505022e1e1829903d6026c03780810116040407e81051e3e3d3478281bb1ec20c140cc87592766090c75981df000a497439492d5097a02b2045c3c305320204045906b1e3e04447ce8179202a07bc1ed904b238a057483141ef833a215c7f3417982223e740df8e531c9e0a640f5809b00de0ba40bc8fe7008e0674444810b0e9a1d4c8d7870b0e56))) (q (ReplayFast.packedGroup 6 0x6647d04911814a028436c866b2486152c4598911013e02840b88e01033a3862957c91111664aa604f80a3014205c40548fdb1f2609547c852a784a64612946c629137d46ce19780eb01d2039c013809f014246440d68ded024a257494a87b923661afc33f928c92bb258c28e895ca51b18ac361489f85ee227a824cf9104c241427edc09f014602847c6904704ae41227e9c01f006208427c2cfdb05d23f4c0ce8f84a503039c01781568bab175433d4fdb813e02847ed819d1f1d49f640787170c9149be196809f003e028c018926d842e0a32430c861101d49ae40788490b853f7604f80a301423e440ce8fdc92f727ec19e897aa4c30a2c07480dd058d1e7e24e879ea4af007c0188216a4a7188c31089bea29b1afc4204f97813e02848a68f96a3b3476444852518c4621a27f0c7b91fc1492e469851d118d491e16791a4a36f156c19e91b6a48700bc00f8140a4631584299521f807e01fc43cd2cd10f1486634882d305be481e96482f2a3ab0b4c33f86bf0a3a46944ae51b3937614744d8519d939a14744f85191813e02842ab81b29f3f06740cb8f9ea30b03a406e82c4a2f31b5c1bf515d908a210432d85c49fc321dc3534f979fc206747cb514d832e06647bb514b80be031a8a2cb9917060eb45b941ff83fa07fc33d513d81360a4c39e51319f6a0cc4062512f8b1e44b607084e0a25304142704307871a0c1a893c10f20c5440604e849f0ff543ee14e81cd0fe543e62cb859b1ec908360f3820ca1ef016c87950f58b2a15d2879c0fd04de031a875c1d106320632871c6930dbd438625a83f2a1b70a7c16250cd83e60942863cfc1008e3ffa862c621200d222e445886ca18713ac29950c188ba116c7bc50bd857245c285dc64b216f1c5c43a50a78eb20f72851d2970a65427e17c86b4a1331264202875907c5425601f845d015942462968444a117179c1165085a59a02aa7acc04f1eb141fe05182a901f141f627e85228e87105427e874300fd41e6085810f1ed51d0e3a18130a0e7120c27050718242455a831c06d2485415e15f832d0c6202e4145473985260aec39c92c2a09f0a4c0f48255047d412e0e790458236055a81bc1bd248e052a816c1d106320aa41aa502386324702164c0fd018d0b0e16480e305851f768eb87dca043156406081b6a0372cac80ac5f7164d403e1bf81d526b540361bf90090b55401e2d785c4907f20fc42150018aae16920a1c6fb0db104f60a1802102793fe6310887c9fe30ce436187cd06193fbe341880e9fd712dc3204fe781fe13820cfc76d033d0f26342880e877f0efc01283c89faf203c38b864e9f6b03fc0634fa7871e0f027b1c2cd0f720b727b0c81d10d13d361d884688a7315a429c4f4386720c32798c09701363b62796c6231c9d3c96166833b05e51f1e3e391d725293c7e12591be9e2f17dc3534f0d8aa211442a24f058ac214d2187c663061d3bd6154835a9ddf131c31184669db70ca436c4ed98572099a76bc12b033d3b163e187629d3b20c429b4e8b90fa0b3c3e1830e9d0f092c18e482f900e20ba728c2cf061d393e04e8097098e119a705c4eb0a6d37c603787f724b248243f98011044537b62ac91d5065e03e404f81b294bb1b5436b8488911315442a547d980be03123d3c061042d1e9639587f08f3f0e1c205875e8f2b06740554341852e0d8c39e87d506811e2e22f804b015d1e1e2ab81b68f0701141ff875f87be1d669ab807e8e97102420a90f28e6b153c2aa818f00420312398c05301891c86050857f0af603e4014818e8bbf073c08d818c8b5318c424845678b521b242d1456581561e940ef455f820213c602c918482a70d8c0df815287ab012c23180ae87a306340c881230a890f3602d813e8787041416243a5808601fa1ccc5bb0ac90e5e294858885df12a42c74119806e045c08c939b05db177c2f1867a85d70e641cb867a85cf026c14d830525010b06908822284fb0a8c1b584f283df4c341e04111894e0fba058c27d03524a1a045c505029102061e18081011602c408881ef21990996275853083df0ccc82b8e9d1d420acc0f78ff10f3e408c0e182651f5e00fc03e871f0e56066405580ad0c56159a132cff10f3e408c08781c306d60a8c04c8e9d1d4201bc07e92af00b641fc0f3804325fa4b8c38e871f0e460bbc173923d27161c043bd8775029213c4132817502ee0c0c1aa81d905d509960ca80c304a6083410782df0b624e920f7d057008201f438e938b05823ebc0cd81ef20464b8c17382648583010403e871f241a1c749c59057021a0dac15192af20fe065c09782db04ca408c0f7c1ef06060df2132c04100fa1c8c3ba871d271648f40868333038605240ba817706121f2c418914d03bd044604590cd01160f0c0588111010106ae2c984e28223415c86a81c5053a4cd481181ab1f5e00fc03e871f0e56066405580ad04a618ac0888ff102b6044c0a880f301c24c643c1411180fa1c7c906871d27160a740e282b3021a0bb40978175066a0e8c08841aba1aa0a7482b81c5266a408c07e81ab04ca0b047f8815b142228940d4832114460cd41d192f120fd0e8e0f392fd24220882160c29d038a4cd481181ab021a010403e871d271648ac0ba82ed066a08840f281e7264641fa132c0fd06c2054c01e8043008a41fc86d827907a106ae0ca81970356) (q (ReplayFast.packedGroup 6 0x3c406f84e2941b1b449364a098e461fd420293a2940b002403f4a01852a498a381c703044527fe33a8679040127ee194831e93ef154c0db49f587060fec1ee49f187be036411149ed89964ec440a49e580a603ec04649df892e116c22283b30fd21ffa1f7d1ab07dd277623b89d5871e115a4e8c53f22ad2736195916c939314b40bd49c18386043c0a649bf80da072c39e439d873a19ea4ddc0df01ba0e3c031803a936f15048c049b1853208a24bfc063078d25ee08f815692ef03ec047497389ae169a4b4c33103661e1c08a915692c7291450b812b14dd257603b822d006203e24a7c3270db1251637e91b8923b10ec9cb843e922f01548fd42e18cc20b82481c5570b4d23c6228849091bb2024425446b901e201c23548d9866218c4060828a91af00849bf40cb80be032a465c0a501463f321bbc3770566192a463c6851205217e79390ab07fe42b2108c21101020cb4052809f014618bc30e891d05160a342d686210566080c32585c50d67211c42f42118d6608442f98920842317ac108919712511ace35986a1116e24a2359c6b3116f17dc48e46b3842217ac49486fb0d650b06160807e842b434c7e0825721dd02064788211042a1bf404086b501d603a411cc6a10d3e1902040c2151c0223b40408211129e236411c84e78aaa231a11cc09f0142270405484e7047227da273ca09138203a4073809f0066007c2a78fa113b20f1c1af8a0f07620cf47e1423982e23e5210ac081042a253c47682d30d7e2764341823909ce189405280a30c5a18742d685b722ce1a6c506452f92d204ac46c44e7814a028427384eb111227da11cc0eb01ba13841088081042a28044e089d90066007c2638a09078e0ec48854215842a0cbc37d821101d2039c35a869f0471085646e88cb042a237410888b701d6039c05089df0b12245a10ac21111ae085429748d791ba251446b494b8b5e1a048b349458d3e277c4f2856113d924fe05280a10aa6152246ec8dd065e084437d80dd04fe0dfa46ec8ed042203ac07480e7014222dc2c488d70d3e0d7c49f9067220a0cf44bd817111b924fe49f89f10ac627ea49fc55d0ad2281248bc17120cd235e108852e91a700c491a48b78df6084410a86b48a5f1bec35a421581d6039c05280a10ce21a7c2c7854c810302044b9851312ed020610a88b70cfe1afc04089ff0c521b0c3dc893f12c5020610a88b70422245c29788b3014a027c0508081118e27544d8862901523e540b889cd1f4215248db89dc82df134c2d54081842a22dc10889170a5e22cc348867f0d7e231c040861f0daa2104437816f1e2e26fa0b7c033003e231c1e386fd042203a4073809f014202a47ca817102de3e8411cc35f06f105be054867f0d7e21a440480a501464a0404f8095014227d41d88fab1f1211ac7e48f990a2608e4087849702de418a040c0a50146028430e86750a960202467d1550dbd231e052809f0066007c31689448a5f085445b8211122e234c2aa854f0da60b4c348867f0d7e020405280a311ae231c46784eb0c3a16b48b3408185a61afc348867f01d2029404f80a30062028430e85ad0b6e08b4040894b0c5602a440691671f2a211c29789cd13ea17dc1d885c292974a344d8916709d626da469c6d305a61a4433f86bf014a028c4e888d30aa227c4275861d13fe16b4314916691a7084446989bb0152274404f8033003e27fc1e383b11f71245e700891712fd24fe10491d091af18a446b49338ab2123a48bc2d30cfe1afc07580e901ce009c04f80a1035a37b4092895d05be1ee4361862b251922de28e851713910856108893f042a22dc04f802f003e028449981410256227e7ef81991ee90856700851d12950846940889f125208444788215122d2516248848f09a60f1248bc93f0a26251210ac8ed1fba03a4018923506d6027c0508917035a08544594917824a490c07580e901ce009c0508e011bda494c8ea8916842b38647cb830504293f7604f80a324ae0a127edc5c51fa721243da4f93859a0b7a7c2c09f014206b2108c21111e138061979190922306647b64211913e24a48d982111f25230e33f833d06b10846074825301ba0b14108419f833e1b0a10ac09f01423e147cb4211842a1b5c364889f125203a4018825301ce007c1bd835f04221b2436b91b306f61b4c12980a5014602847e9861d0dde19d42a692af118615548ce81712495240e3d991d0842b227c49491b3042a240c4888e009f2722cc9218e189223094c07480dd1fa60b147c980a5014603ac07492af118618b448886f71fa1230e4618171136d3e4e07580e7014a02842a4858f0dee1bbc1bd4e0184a6007c0188e01254e08467c982111fb53806074825301ba027c05180a11f223f4c8238261058a4142481c09f014602841b88e01120641247c9c09f0142096c12a8f9292070d9c459924312063862700c36706e222cc129801f006208447ed8e012486240e1828f96842b227c49491b31166094c00f8031042a08441b88367113e24a48d992431c323e5c1828fdb11ce082448e42158dfa227c49491b312223f74459825301d2037400f80310c5a085416292a912053f7644f892923661bf4488825301d2039c06e801f006218b410a82c506f60d7c7d092af136d3e8605280a10af6152270ccfdd03323f7404f80a3032e3dc2700c09f0146) (ReplayFast.packedGroup 6 0x4bde909807ea5eb0e0c1f052f382aa390c0b552f181fe03223afc255242d1c0e3af8702a08712dc82149b183d626c2977c6f50de14bb60308140a5a304142b352818bf24b426e2c5f90bea17f46e2488da5022232975c101058d218e94088631ecd4a062049280a5c72dec968c5fd17792dc61d883af16e135962f685f90bee35926b0cd630be635824e8c12313a108ee03980fb04754b2e3a8814aa593014c2198976a563079c14e82208e6303ec39852af80aa044c0ac813aa5530e1422d8444a54f0d7c1ae8327064549b62ec83f0a4b7074482252538bb608c2921c051081e17041da51d5895e15042c651b794fa2a4c1048a7e9a7346dc69185131a7146de28785171a5146ce1258286a31f1b7c44887bf10a60bc433085d2a2cf0cbc8a3c6f706f144f602f80c2a273024c8fd80e5004a46d2892c6270b8543e61669166a08315640db48a7833a229a500c1e7140140fe31085c8a0571e141115025a412088a80cc541031d3f5696192eb22793f1e13782c49f571e041074f6588da137a79bc1cb1e4714340a44f1588da0f02453c261015509de13b88a69e23105c76f49e1839246e24e2c07502c622724d5c6210d8523d62a8848e914f00749de402d805a229c47a499b833a02b2382c09b03d61c1247ac07300ea049447a49098e8a1d6a454c45f0159229e016807300ea04940b188a88123011c04845a385d221fa260c261015d0f6e6f6821b86e60f6a076c33b21c501a63dc82e2805b01a41fb802d003a03b42aa8557078200a400e814100f201cc10d8f0b082a401210dc40907f63c22076c3f700ea01cc0768163114d03b603483f701da03c406f91d509b903b6076855b0ace086c26083f700f201d44d5841b208214144e2421b8ab6159c1fb89ab0a062712034c0ed00d2086c484855b0a06168c2cb89e0921301e4039855b00ea3d6c78a85950a0a168c4f0421b80f201d4204841b12124102034c99b0812266c1fb807900ee01a420a91b7217101a6076821b13360fdc07880df00f201d4034802b1e223f548128415052a40ec3d384df203211b402181c1207e01f4880871c9e2324240764de98d4e47c416f4a0f852a1fec831871d000a01f24cdc99b01d926b620384131e9d266e03c807500e6266c78a89098a0a24224cdc503121123d60b188aa843703b403c807500e6086c788807900ea01cc204902b0a0a05a445548df8812106c889421b81da086c1b98dec9137105420f913a8437156c2d28ded07ee283c039889b114e100417b860d0435226e1fb8a0f00f21304940860d05ee229a260c55b00f201d403990f91e2a14144f0421b880e10247b340ed84361024076447b83d6498a188cfd30b9103b6489821b09820fdc03c80ed082a106c7d5913684730a6492d40ed9226086c26080f101de01d403980ed02d222ac28c88af04721ad2076c21b082a244c936847b0b3a130492183f701e203bc06f807909be266c76f80ed0e9613cc1b8918f058903b603c8075207606f476f80772172037c07884df10fe0ba489280ed06c20d9c0f186d90ee6120c93b83a91f8d03b603c8edf01be03c426f80ef01da0d549af807906520c447b288df21b2095c7e3447b89820fdc03c8415083644e48a3847b0b49130620480790982445420d859f2225130637c86fd05f5086e489926d07ee01e403a8073005623d444691b3135a3d6c78a840d1e9e1e9c79181e71f561bf437a86f91bda3cdc44d84c10435226e03980791bd224ac1ac892484370a540de806905d20d8c110889b043546ce03c8073111a0fdc20083fb1ea63eac37a86f9125624947e4c68b253221b48aa86dc9117222c94c4fab8b5600b400e855507813d7e7a084011e8923d603c807500e623d4788cf411e2205a492948f587ee03c406f88f509bd3d567af83fb1ead25061fd8f3691eb244c936894113363d5447a4f6581be00748d94f5580f201cc6f583fb1bcd23d61fb80ef00f201cc7aa8f4f08263d7c316860d22fe23d479b8f5d86e213ca47ac07900e603bc076889d05ee23d415c836311be3f247a54f5580ea01cc1fd8fab1e253cee34f86b09e3306f40f1499b87ee46da4a0c3f701e203bc06f807900e600ac7ae8f1908020fec7b28f550f4e11ec2d286c70d961bf4279899b09be3cec23f82b9051e250223dc02d003a11ec1e0528d8a564bf285fc65905bd26b603c8077135a42fa940c41b083e4522936c07300ea058c45588a98a2222a2929c5091155492e3fa9259235e1fcc0078148a487164c48951d5805200742ac8140a3730a7499a51b7805a00741e251b38352030a048c19d01213e6e0ce81971f3540de174829d206d468631880c109254676195835aa2db0e1c22251278386449a783c7b105b93c0e7818f0103323c1a781c19d032e3c0a824c2090c521722048c0ad012204c23afc019000e1d7a823c69f234138661958e18a07b0114810c07f076a1f9c38f4fdf8f4a02b27e6c2cd20793f2619483548f070e0c3c149ad80f201dc039840108363caa4d5c9ab135a14444f049ab8a1e146c4d54fc3a18a22b67e982dc914f22b445385151155244e48489130a1e241278cc07900ea01cc78c85091eb93eae2848908829b08a43a8814c9f430cec4328f8986ca1f7c44b4f178662408270cc553030a06c26f6c0ef01be0b1a522c32706f5285e2a986d8941f))))) (q (q (q (ReplayFast.packedGroup 6 0x4c62a21c5e9288312d48da543fa7620cec7c453c189de4f02a1ec32b208150ee092816d036150e610485f70d1650e2a00c3270c321bdca004fcd857208247e65439a5323c1e8b1886f0cc23c1a456c659115950de02d80c2a86b189c43454338d0a1d9c3b691d70d8650c632f82dea77b15849de542f86761b82a16c20916150b868eb82e0a857082458854298ad215846d3542784122c22a12c4190826101c89b54238cee0c72a10cfdb05c53d8e3428f62a83f0cec8b8541da3ae4fb2a0dc685108150662778c008e2b1c54353541789de3612a0ac6291081504e36b8557031e0c8aa08c4e91b45503e1048afea3eb15648fa540d8d062102a05c68322d150262b48da4a80f144c6d45405831e0d7419054038a1a3e02a00c34b26fd4ffe0119204a7fb158c36e53fb83120d4c2a386710de14a3e2d7868d251d4fe6166869b0fc547be19991eea7674ecc6c853f79fa60b8a9fac51718ad4fce289851f1aa1237615991708b8f11a446e85c6a7e3144c66253d78d1a4f5a9f7c20927db0b3416e47998aa60cac3cc439d87360e72034c0690d854fae289851d1b494fa60c281b2a7cf19ac36c4f639ec61b0a9f2c05d01894f8e28b8ada9acf145c6b353e185660a1a69ccd391a594f7e1d8812b10d24f5416f881d27bb198c27f53db81fe03129ecc20305b94f5e2f786a6a7ab1edc3dc881d0d86197427f52a9a55213fa6d6cdad1b7d4f4e21a805908794dfe9bf86f0a7a3144c57253cd863a07440c753cba34e17129e3c0bf05154f0e25284e2a78315a429853bf81ea0d729dec5631b41050e1968142a7771bcc99f53b983a20d6a9dbc103011d135626a80f8a76b1a1c37c86d8a767145c6c14dad8a1e36b29d8c69706761b7a9d7c831112a1b72923c6bf0d0a491a9d5c4ff103a212a8f8d29523e24a629d4d1e30dbd4e9e0e7811b031d4d3e35d934ea17f2104406886f23ae42fc35353a5903a13fa9d1c5af0bda18849354f619ec213fa6a2c85d0c91286e34986dc911b04ac50d45218a2e14846a24863911a218a9d0c56922094e7e0128216a73b4bcc0b45397857e0a3a0a1c68702854e4e0328492a71b0ef424953778cfe1a0c6305351a3ae3e4a9a7c84110de4a6299fc69f0de14cc608a81409aab146c28e850f1aa94cae28d850f14c94ca628b8a6aa63f07cc10b52bda57e1b7a954c66305bd3a2e35f8e8aa5271a0c095819ea49b1a2c3488c28a3ab14742878c6a9f8717b47e149698aae25a28e3c1c125790b9e0e282e68267013c0994a0d8d9a28328d9c6930ba1277e1c289dea1f701bc87d512f895244ba8d6c49b21e91c860e98720823312d408c423b813e08ea8d0c62f2365130602484c08e0b01bc382489b8812226a4e4c1c7139123c62a888f0a0e703fc839420d8086083239ac5570e691e5602387948a7313bc29c519f82be0be211ec29b047944c601f91ac86b319fc1ac50df8d72467a3d1c5530f45431624b92a8a1170a849294f3b83a64752798c1d32031266e023899a9d4315648d04e5382024dda728c5ed2189393e157908a9c9b0cec4324e0f83b249324e8c0ff2261221e0808886939f0c9c8e349bd83a627424bbc6f31e75202e02989768a03016c28047cf854e1f3a3d1c1850a911e660c285470cf20c8a30fc0990136394229ac4b708cf0aac07c426991ca26f430f809d012e026c31787990d7a119c4a389f3139608241d882690f4611a2233c8e521be1e6472686bf0d7618bc29a89bd08b21b54363809d012e026c2a089cf1d42383c23380c9266203f418c837a8f471e8c40549cf937a187c0c28e532662393c4e7479991ca1a1430f929308cf187c36386d311ca26f404b809d1c9e119a29ac9bd0d0a187c04e8097272618bc29a86c3101e1e8c4038f3108d24d3c99f45358c3e26f49c985350c5e1e644e7809d012e1aec35e931f08d24ca450583b113b54ca62bd939726514c7e40588070f464d44798932a8f33393c40587a303b63cc445a446788ce4c7c4e745358c5e4e4c4de86850c3e027404b85351e624cfc3cc880f100e11a49a7c3b112791e6630f86bd0d7e39344a38185269d14d62ad89bd0d0a187c04c809d012e1e643d087a3035e476c40486c3271a14d472784690d76273c7268e5313e64e5e1d889ca9ca715ec0c289929c9b026404e809b1ca6184c72653938ab626f4342861f0132027431793930f321e840d791db101214d4727899f139e15ec4d293878d76203a86fd0df11c94cc640588070f464e1a86fc9bd0da61b1c30f809d012e437c99886850c3e027404d8807101e183c3088ea0a727025c04d8939269a268a86fc62f137a116430f89cf098e393c40588070f46437c9a853918d761af44fc50df8c22027404b809b0c1e18e486f8fe71f5d4d46342880f0d764d429c3c62f270d4e3634286bf101d4e1e342861f101e1afc9a7537f8ce60c729a8c097013625449a68a0aa69f025c04d8991126e4d361048268a67f18bc4a6533188ce12e42d349cf937a187c04e8097013618bc4a489fd041209a43d0880908d20ec44e7532b8af6251a994d32b13f926f6994862d13794cae2bd89f2a6534ca4470863112014ca630f809b012e082413493238f3a475c3d1868505ba197c361531f897216aa98cc6950db94c5e1508230826713f40995313806a008410b530983e208ba983c6770bd1) (q (ReplayFast.packedGroup 6 0x5596152932d23053ce62008f3885eb01b403782f4a0571c148154e6b85ea55940368e6aaad3114444455678a9e15ec2a34f07855e08c2456cf070caa22b2783cf070d4d559617882f503920522ab1c4af08ad20de2b88177244e20daa1cc62528710dde199885d06ed55864278892aabf11542a2555d839a0cfc901555b8f724742934d0e324d23942aacc5e708754d3e33f934ea407126c901555780ca535a7f3c4731fcd555637c86b0aaa714b48265551852a1c0a8ecc69723b2219218fc32b063e19b44e6c62d1399553e1c280510e154c960359324aa9b0104086819702ee53fc03f554ba73600e41174db5839614146da5549894227d2aa3c4990a1227d29b1c10300e607649b15545893a0e1c1ee554388421d5aaa0c10d037605daa9fc41508be121aa9ec5972a7707040ef553982363cc23a1c0410e8554de0e18148aa6b0e0c1fd953389fa0ecaa98c0ff094a11cc062802508ad0cde19b8364aa5f1a548ec86e0aa5b19e418f552b82e24732a94c12b1f25549ea008544aa4b0b3c1854d8580ea3612a91c1dd24f349e403f55218f8a0c228d3d1a7224942de85b86a68fc71afc16787e2aa3f0b4c19a82f09d0f0ca474348a7808e229aa4ac555292952962a994a4aa3b1bf4481423b83b208ea8d0c329234123c631688f0a9771be4800533f8de64cfa925c5532975342e35d8d0aa1f31a1487c503780de40da920c06d24810d060df8340891b01b4925448b891a1b4c245551b837a36d2a8cc4112a2f011403f55158f121c8c853c07d000e088a504ca09080a46bc4408017000a429aa89c05723d550563409414a2bb1a048ae5511857e0af407c55078dea153ca83533f85624cfaa87c12b2529543603183c0aa170aaca4583210242063aa84c34f069a03e2a83c57b0b4d54162b08864a72f02d49cb550380b247ea6a3c32b01ce03a41ae8d46aa0303ec06354ffa44e1c7aa7ec32f0f0d53ee27584fea9f3156c2d24a4b8672292aa7bc1d906b553d60db81b3022a4acaa08d4111a8553ce01d8181289d53c60478162a9df0b3ca7154ed84aa0d92685c6bd0d7e342aa75c235094553a605080a30645539e36581b6a9af0294a6b54e583b20c7aa71c339061553861778548a9bf0cd461454bb830652eaa6ec58f0a9121560258854a9b7073c08d8150a9b307448ab54d7871e00eaa0bc149001e1fea6dac10b02910e6e1cd84569b4750a46d185631b694dde3429376a51b06ec9464f258d2e3c92893c50d224d504668a833519b53636a0b94111b1933ae0bf8546992b325467554d5808201faa67cb4516b60cd45b7530ba99e4c2c59854d3823e19ea997c05f265d53460eb816889bb12a426e54cf86760cf45a348fb805a23ea507c06f141d33ae675833d194d533619c91e5257e0c32995c0c112654af619c92bd06193a2e3428e8a991b0ce419d8c8c94bf0cd452f4a6ba65629aa986c2d92619532e66f833d1935325619d8339192953263df8890a98f155c9da4cc78d16331aa62c5530a89530e19d8c1ca3c7478c9d854c183d60b9aa5fc6230d8552f605a81b292d303e405a8968a97713dc2a354b986722c5a7ebc6231fad52de5908513163d52d65b0851316c552ce2898b36a963306c19e8c2aa90b0ceca4254afa4fe1dba813c347204d52b60be8320a95718bc2ab8944a9530cc405a82bf051550861049420a94f17dc5fac33b06b128f617d8164947728ec2898a3c97e72fcc28f851317e92fce600851917e511c623886d886230c4416e53d3887a4f4c91454a5830a152a332c2610cc9528e07180e106b95286151835ca93f0cec1b2549d84122c12a32d46510f9331e34a8697198d526e3fe8812a9331a8437c94978c021ac2851c6950ad213bc85186dca92b1be40b754938d2a47da38dc33b0e36438aa48c88f0dbd523e37a948d8aae16aaa0cc4eb2831505e2759416a9170d44155831ca913135c26780f8915b22b42e254878a2e14746004cc18d1e1a4466054858ac248c494b8864a90714745cc5481a56e132a7eac2931fa929d62898a74a8ff51943d74fdb9fb625da42dc8cf10b551f634a84ef0ad2428c8f25041817a4102a3dc8471ca151e61048b12a83b0824a0e46578cae14caa3bd2d50ffa4312a3ac6950d2e2f7a8f1d1e327d951ce34a8697184151c6257858889ab133426a428980f20a227edc2dd0bd63f6aa31c2cd1f85427e379869f213d0f360d883cd036529ae5358a6294cf518c533546f8bd625daa36c4b70b1151ae15c8b64a8d348343f8546785722182a32d1db0a65518e2888a7494d71454535483d8ac6286a2ffc83d0bfd518615c864aa8bf00d401c84f8a8bb19c42a542b5856a1ceaa2dcb0b28b30ae45b351d583e217a263ccc6123aa31e29fac51d27e9515e072858ea8ab210444786e2a7e721d442785d2a2d30b348d24d718a2635c2861d169218548c62759230a31f197c16e4d558d2e463a6a5c2cd0d220bc26a3c0a1004e513a290cd471aaa14846a54d8580e605a26aed44b0639351e6a393f31ab9351e6c08d930a32351a6aecd5d0a22369a6a5cd850a2a352aa29c51718c95146348868f1841513e18f83210146512aa26c0a101460c82899c5970b3644caa25c2d505ae00ea0dac0a1013e06d28d2c6852349512630b867aa88f04c490781dea88b1bdc1a586f09f133e2436f53198ad2) (ReplayFast.packedGroup 6 0x4cba2eac5d70ba934a6211926c9a270cc405a81b6913f3e3c44f4d1186722d32652cca51a260cd466c4cd799ae34fc19a8d1099cb324c651833d19cd324e19d833919212986652833b0672324a52fca4914be2982524ca4914b1325664a94109943328419e8ce494970ca45254c439bc20d8c6f24a739a522b4c0958c42911b22345394ceb8aa633aab1bc5590911402eb1b900b08be3dfab1bc46308b63df2b1ac305048558b67198e692c5a386ab19cde72bd637ba727c4b51c9e179c01c939aac6306f4284814aac5f497411e562d8a12319ab15c065078d58a602d8140abd7017caf5562790261ff4223562580c60502af5c38f2bd5284650f8a2b02562842b11c6872c462e5c2898bb6ac471a1c2878517173558865cc8bbd2c3f144c5d14e458a12140c72255d38a0a319a71fce3f1c4e574c6335617896a4e6aa6ec5131aa551be34382fb1da1503e02f875ca7bb418c2468a4d802e0f72525d1bf03a20c72524ca4b149922364468a489f2f080c8d04c8f86720cec6474a25946228940ed8a108b1b16347cb80f8a60f04840c64a159426144450a4d31997e33f419a8d2a9a0b341466483351a614b7658c940f16d114ee02c808e88eb11d429d9596a2df008c01c83c4a17b018c96e48dd82564f748d248b786662372013c8b7004d3f9609591a49fb3155c39b49298d1647da013c02712513e5e07580e7014a0284a6e4027804e03ac019939b0bd61a8407580e9014a028c4bb86b10d8e3f427c2c62f119524be318916e9223477429b48f980664e6a476c6252179009e013892891cf24447ec4027804e03a407388f911da3e1445988e728de0d74497833b1f2d3e167c288e7824a23b447c85eb11ce0b3416f87af12ee45549d8892e804f084401380e701d6037407485eb11a6028c050961306964a9c98396168a6713bc2994f9b9f363f92983c673260d58767b685c11ef1586e2c7854f0a95586619e923aac2f03ac0748640ac2b06640ef561381460284b075611814602841948320ac1f0c9c190560d858e0a1216cc039006e0b62ac0c03709ea2224ac08544ac170ca413782a30646074407c544f8652513c1238d5ca89f00ec0c5944e889718c415e95112912112c8cc560984960ca48d0828d05a303f4062412785a2049c16f56078cfe17cc43056019bf2580477e560584de4a1a630c4b122e9314e6298c60abe7101420895f2810319b436886cd0146027ca74828b0101580e0958a80abe757cc7765601880a3bb263ec5f70be631f2629c3b118a544d62e58604844b079c1124fe18d223f849f64c6798ce2c827cac065226a0f12633ca2d024a319c0b1960120963e52a16d42d176558065c9812b1519577633082dc9b030dec17d4c67945a577436786c5172613f46338ed11dca05748be8e470b563bf4a8d81bd0b3649143b98d811dcd319e5168b9309fa1b3c36295ff086210cc7608ee30b5605742cd8e3d2a3606f4633924502561dcc77355ff8d0e1832afec057042e07cc10986d10d9a202c3c8828aabf71fbc40f55f989fa2e6a8c7c6210b9221343dc918f235157de31088acabeb4d5caa255cf8c52573a905d20b0b8557ce77280650eb91fde3fb81e7052a4092af8c1e72bdf0a5411155ed8fde1f9277dc5970b363beaaf5c477078d576e21d843d2bb657a623f87d8abcf10842138ee49fbf551422e8fdeabcb1884af1c5af24d5578636786c503b21692aefcaef0256364a6cec5f71a9127666cc85ed1b3914be2f985f71b2d06d609286cf0da21a1c0da852f13b157763438ba70bee2e8aaedc0ff01f610f2aecc4fd1725575e36786c52bab13642d55535809e54d23a9c75305d21f541a24d8198ce04ac6c055d38a12141477555d1822a3cc29f0c335229e0d9411a93e0ab9f082445655cd848e46faae5c6bd10191e8e22887a2a9cb074ca7255c98b320782ae3c06b05261cea927c363052e493a36ac6d30daa06caae2c039006200ac011832b1ab9570e0f887a6a6074c0c97e4af18bee2bc2a23c10b037a511aae0c54f0aae063aadfc6d30dae0a2aa80c0532a0156f602e8fb4ab7718bc1258321063a19dc0908f310c3956e62f6869309c93e5636886cf03613e3e0ce8f949a8306740cb8f8e99d30a741134ca59a8233a419e8ca4ab6f1424a8d5021808a0e1422f90208dbb129c1f946578ac245548ed86570db956d637b95090de10eb61d691249f33065c0ce8f989fcb3f947bd55b3a1ba56c6012808e9fc706647f14fe583323f927cac1971f2956be01b8156ab5b56a45de85ed178156ae5de942b165542de85b864eab5317dc2f98bba91a7234c07c55a783c21eae3ba87aaab4b00fc05555a3821e0522ad0c10f02ed567e19781b2ab3b07fc128559b895e15044ea559983a20c641e85597895e2752acac1bd2a45564e0fc85db04595646294818eab1f095c14982baab1b07fc8e05303a6060aea90ec2972439562e21092b4ab130e1c24e83deab0f00fc03f558581c203d426f4a658a122992ac1c2d3061556060e9818caaff026c04c8f90a0570a64815530d807200dc9865353837a4d4c0a3557da2fa16aaabdc1e7044555e63f68732aaef015c10b5575866218bca6355738df216aa153c1f9054e48d294fc113253d4ab608092acaae3015409f556f895a0e549cd556d8852023a6f8cdf107be004cab5c01924c5))) (q (ReplayFast.packedGroup 6 0x14147c0565180563dbc0dc91b8aa6f09b41e1414d829a00ac7b781b92a6e3dec2e7840b1be20a747bb83252c6b484c9805537ac6a3df404e814d262300ac7b793111f02107c980871d24ee48f487d8f7703aa07447b48f6b0a0a41e4a9b563580563dbc0a6879708423de4022877f0532394e30c8f708eff00ac7b7806f037248e404c8f6b039e0744729414d81ea03849888f81093e3df43bf83f7082e05323bfd3111f0212847bd877f26431c74980531180563dbc0dc81d703b23da4791d1b91eed394e99a8f76844f03640158f6f0b9e12841138f8103ae07647b4888185d23dda3bfd22b247a03640158f6f0efe172c11c8223044e3dc400a8e531ed20ba47bb81d91f0214144404e5383ae3e0424f8b4f8c323df23bfc02b1ede06e43bf8f7706e23e040eb91b91ed11dfe0ec8f8106e3127cab78f7c864b06e40ea81d103b23da483c8f231f0107ee0ea81d12d123da2015c02b03f63c02015c3250056073c7b581d51eee0384079807d0e3a1c9493f87ad246a0a9c0f281f11ee23db43af823d26423dca192c0f30086594210cc5dd045900ae0fd8f691e024c440f881f91eda3dc4021807d0e3a1c9491e87ad00563ddcb1a875f2d0d00ae0dc81d1005641e40a441fb81ea03cc91a82a703f61dfc7b88f7b06e23da4284821903b2074c7bb8f6b064a0c145a74219854e03cc91a81fb01c2008c07a877f1ef60dc47b4823123fa023c7ba85091f02165c5d08567293210cc10c8ba71f0617dcb2c43719ee207540e781d71eee3dac1928f81060a140c5a7421981e648d415381f109e6394c1b88218ad1f0b147b956879f065a1c7b9568d8a0655242ba883b0fe95a2e28683e2ad0f038407985db04fe0b1c119832d043158d6b438f011eee06e4079806b25363db40218f07246a0a9c03e85e703ca3dc438e92771ef60a6cb31927f09423e040e996351ed55a269168f6aad0f03cc7b996859e023ddc1b1829723fa3db4021930304aa3dc48ad82331ef6172c30c879f1ef9500e153809b1ee103562848f68805707e47b881f11eda00c401596850bce0354a018f7aad0b00e4b0b85091ef55a0e2f39616acef0a4c7b980d52ced4ab695685cb1e0d5a060ea8156a55b5a047b9929b255a3db2b40c2932cff0a9c7b8567d892e0e142235679801e051ab21c4292b6245eaa69c2e924ce1e343fc850925e9479e2148f7e829b590c26f4011839201b417480110fe649cc93d80150451004600780110299270617482290ea227022f2c28504aa2c0206ac5db1f06039407080e301ba035478081032cd21786b298f7e81ab179c7bd85db1f06010c205807f0e3a49fc06a904f1ee503560828f7f01aa12642f38f7a81ab04147bf80e501c2010c2e5809b1bfa59e47bd8405213201fc391877523ce035414d8f770bc21794a698f690a1a3e043778e0f0b1e0d842c981e2a9a7055c08e94d2a3cf01ac8f396490ff559e60828f7f008617747c1841d00fe172c38e922b2cf259ee2f38f6eacf307a414c8222a423484403f5677820a3dfcb3c81011e0204147bf96771ede038cb3e8f7b2cf608b2b3ec1011e0206f403581051efe1014504850d074a3e0493b966309763ddab3dc03901ca4e6ab3cc49709323df4ab78f7aacef026c0de829923ce46e424d8f751eee3e04b3ac36b1c1d59ce286962eace34c04780566f83b21bbc30c961b0b2159b60818f7f02023dcc21590c0a82f20544089245282d59ae00f80a501ba009c7be8f83011e10cc7bf842b0ffe3deab34c073020203e2b33c195031959960df82970ff5598e04d829b0fe5597e1ca9172a183191c7c147ff88020e1c0388497013a43047b995932cbe1ffc3f981b9037e07040de81bb1eee3e047b48f6b092e112429493a70326410c1958786a183592c2af90c1020201c424b809d0b363ce440888170ff61dd41489215a42a078ab30c5032a89597eb2f81bd03763da47b5941129b5597eac98071013a125c3fd8811070e49641ef85cb2a8a125c79c850921823da421895030a76182c0ae80e301ca462c320559385220a4c14a8f712b263dbab1cc1cb038e58e2b2ec2551ee14ab6021879e992707e40f882851efe1264038825319260cb414686d3036e4ab4b2dc36b1ee9595e0de962f82ae3da2956c1f91ee2026c0fd81e5006a3ddc18e81bf0536063496a962f1ed5324e0fc81f1255a0a123bfc03103e23db4b2b81f90046023c2158f83084a5874b2c93431ef2014421481e52cb6094c107877f0eea06e47bf81fb03f2166c5d981e30ace16040e981d9177e46fc6498f76acb707c40fc80231eda595c047842b1f061094b0e8e532cb33dc47b68f73050a0954586565783f23dc410180e502023dcc14282552cae10ac2128f832c3a2c32b2bc039236959568da80e5011d500e75b9402a6c712849b18f80aca7191c7b953ffa7fe023ab28d1fd1ed9593e212853aa4c701bc39f926310020064224447b813611eab26cf71205a3daab25c1bd2c9306ecb1cd6391ed1591e04d809d1ee23df4252907eac8b07642548073020641fc15886ef1d6e02940138f8308663f4431684dea6c7127424c8f7d1efe02949b1564388da3de2160c00300220b02b20c6471efd4cd699a8f68ac7f07540aa8f752c7b05742048f00ac7706ecb1cd04b1ed5569e049941182ba3dd27c7d21706c606fcad345d784f2) (q (ReplayFast.packedGroup 6 0x53047b849c993923e04250900bac2e3dea4e4cdfd2c2e3dec4e4849d1ef9272632086150dd619ea3b0c291006a48d43b049a7806e5a0a443c9c91ef91d867b782991ee20a747bb89a70632221c00887611f0233a6377966f09ee16423b0cf6f05323dc430c8f7d053a3ddc4d383191ed60c0c14a8f73002200bc14888872cd23c0406c8109006e14b44e4875b0ec249dc400844900120e1c7bd944113eb0fdc03f49a79ede0a547b98011005e0a44443829d1eee00a407c82991ee200d48e082bf06a9221e7b7829d1eee0a44008863906be12c47be84b51ef60e1c25b8f8105323dc414e8f7701b2042418183191ed614b44e4876110021122442c6ed289107ee035849b03f5220601c9616904f06fc7bb47058e3e09f4213842d1eee3dec7bc829d0706209c7b881eb0e0a042415288271ee209f47bb87230eea1c7493f801109e60f0c1b08253258608f40df83031ed6599c0ee4827853e54da3e8c7f91ef20fdc2cd87d11ef601c424c838313ea0f7c28185cb1f02186425d8f711eee026c0df87d386c648723e8c6471f061dfe2ec956e8bcb12e47be900b092e132a246c4b500220a94b34801f004e221c7c1440f820a0044039966b06e30a9494542298b9608a41a1d3171edd08a62e5849900e2004425b82a5230612ec36d8f7704524d2407c8f71014207ac1738f6a84530a7403a8f6903920ba46f68361068a1f443e992452cf21cea10fc2a52cd106ae08184a901163dec0398011043e3e0c01380f904523dccb2282af05563ddc7b78f71037e0d8c2e782390f121dd40d581e2845301cc254810300223e0c0138342843f040c25480730022087c7b9966b0685087e8be878f020612a40458f7b00e600447bc83fb043e3df405280f905663db415585e51ee1089e24683dc843f022c7bd8f7907f6564c081809d093a3dd481b8f69037a14249ee408b87ea00940458f830986053601288871ee6564c1ca8f7d013a0e347bc803700223dfc245900b092e166c20684cb134e2044b2b87fa81170fd41ca8f7d071a3de41c0808b1efe402c24b8f7f081e166c26588150fd2490c7b687912ca5022e1fa81032b6100ae17492cb19d100460158f0100220fdc0458f7f01c214ec2068f7880570044045841b1efd00460158f6f01163dfc008849b1f0207647bb81d71ed20ba40e990790b36089c9a9401181163dfc0dc8dff00223ddc0ea81d103b23da483c8f810b3214140a487551032209c3eb84cb0a4a148c8d68623281a1a2ca48401181163dfc0a6801100563dbc03781b9053a1cec3ba821f1ed2075c7c0859903c6089e07080f306c20d8c1638f72843f00ac7b7806f002206e414e87f324f60ba41148015248100460158f6f013203447b581cf03a2074c7b48f771f02141400841fb8fe649dca8c414d8b9605347bd808b1efe07ec780821f084a3de42cd814d1ef655bc0458f7f1efa402c1c296270995087e0a68f7b01ea0fca0fdc22700563dbc14e821f1eee58d40fd42278b9605347bd80f5044e3de41838f832622000c3bf4227808a1dfa0a6c22702990c961fc8ef2829b022c7bf814d1ed2075c7c085990ace10042818d50844f022c7bf8499029a3da40e78f6b013206e40158f6f00de07547bb829d0e7620ec3f9925903ae3e0407a80f307ee140c8d683e30db6172c320414d8a12022c7bf8401093200ac7b7806f037237fc2cd82270eaa49143fc8819104e0f741f184cb0a4a004c31187f3052a581a045c14d1e024ac43aa808b1ed2089c7bd842906e1089e0158f6f2c620c94440408b844e3dcc0a68f011eea569c0458f8300563dbc07081d5110a05747bb8f6d24520a740f3802522f6088aad3c78d25631fe41b8808b1f060534780802b1ede0fdc214842f1ef63de42e792f50a061424b288f80844f022c7c1814d1e0200ac7b781b9052a0dc41fb8429085e3dec7bc85cf070637c411384a10f1a3e043fc81d701aa0f828bdc5cb0b9e45ec7bd4371829a3c04070936f01163e0c8be961d1ef2104c5bd408b829a3c040158f6f1bfa05cc7b98295011505ce21980f501c203cc16284f309c605ccac2408b829a3c04219802b1ede569c7c092f706e202640078f6b039e07447b48f7701160ba495855a7ab4e59460eb8f68ab4f074c7b581d91eee00ac7b782e905ca4ac63a892b0a5ef1284b488f7aa5633ddc0158f6f029a3c043c792b11ed90dc60a68f01086600ac7b7806f03721cec8d792f71ed20dc47c081d903a63ddc1728f6aa5ef0384ad3503782ba024a1b8c02b1ede022c83c81d11eee141481b408b8372022a0a6c02b1ede01bc0dc814d1f060dc47bb81d503a207647b48f6b20f23e0404c92f72ca23decb488f7504fa4ad47b98f79052a5a4e0229238ad23127cb4a8f7caca30dc47bb81d11ed602640ec8f8103aa3da483c802b1ede06e407984a10a1a3cdc5079127235e3dcc14c87231ee24bf4a9b8f6ca5ef0fdc21684271ef23dec02292f71e6d0dc60a68f8300563dbc0dc80f3053a59447b481cf03ae3dac7c0809906e23dccb4996970ede5a42b4bc02b1ede01bc0dc91010ff63df42508f7b084e5a561ca926cad270d842794371aca23da40eb8f8103720d8c1b896918b2e078a1b8d6511ed2073c7b5809903ae3e040158f6f053a01bc0dc876f0eea1feca8a84a10b960dc47bd5689a42e5a1e312927cacb3) (ReplayFast.packedGroup 6 0x20e7808f7301aa3dbc0a38f7706c63c0404180d92d0a47f47c18f6d0bb64c0c119965c828f3c0406a8f6f092a004404186ef0b1e3c040a2801122b2058c25d85e71ef6102453240d581ae036400885a31eee383c1b0808b0b26078c25d87750b965452045c6ef092a163a041c2af05623dbc2d18f76805f00446fe802f005200dc4008f6901063dec0458f6b0242048c06a84950942127424c8f811efa3dfc2a084570c2a19ec3758f3b2912134c15782a505623dbc7b98f770356179206ac14701aa20047b48761021206f483140d581063dec40080d482f747847bb4147813602745a78f708117020c7bd88011ed201b43b080990386022c7b784490486172c0a38f810a1a128439f87f92ad60f920a3c1471eee00bc2248f73044200a4008816d01063dec01b80210dde05ec24e87d51ef905ee0a38f770dde00bc2248f73044200a4008836701f220047b481c3013201b43b0810925aa489c1af830302f614a49b9414788923dcc0458f6f10023da417481468893022c7b788011ed2070c04c80831ef61d840848029005e0044152836701f204147bf84991eea449c9208f8105d259d47bb436790023da40e1809901063dec0368761092a12c425b84ab0e7e3df47c08f7f0ff20d9a121c8011ed2070c04c80831ef601b43b0887f0e7e1fe412184b1096e12ac7be8f811efe0d9e1c3850d08020f72121cf7310023da40e18761013201b443f873f0fae4b5492e808b1ede11247ba82e91eee08840b68037004200a4017801119d23e044438f710fa2022c7b781eb01063dec4008f690a1a070c3b08037002237f436d86e70aee15d4294852d1efa115c307824306060d541b386d90b3211bc7bf488781063dec4008f69002205b47b982210892022c7b782e91eee3dd46748f810a1a070c3b0809900da21fc39f87d725aa489c08488870db615dc2968b4e910f00441af86190606221a674c02f005200dc01086ef1c1e0d7c1b3944b19d20c8a43fc8011ed2022c7b7844905d23ddc7b9822102da020c7bd8037004200a40178011094212747c08f7d0dde1f5630c87d186be512c95344499ee608840458f6f01063dec4008f69028e3ddc224936310fe3c02224cf73028e3ddc4008f69038602640418f7b0ec20424939850d068b12ec7c041478442022c7b788011ed2070c04c80831ef601b43b08029005e00443e892d50e7a470c0a387fd0faa14347b88f8120f203e430c8f7d070e112429493730db60d8c1a247d181063dec4008f69005200bc0088495093203e47bf81030bcb168c780422181163dbc4008f690386020c7bd87610212004407b82b105563ddc7b882e9060a08840a3817b094214a47c0863b0b210d069938f7c84571bbc9b9414790023da404c806d060a0d02045c2af0455020e4008f69037a051c7b780831e02022c2f285cb0ec200dc25a91b507ee0b049a341478bce1792041c14710023da401a80830fa23dda041d00b0bca00a4017801107d659b4041500b806e0084b2a49a781ca46d2045c9a701163dda4d3c14710023da401a87d185d24de47b7408b8fa23c0424a8029005e0044041966d0206022c7bf849b1f011f463e88495006e46b23e8c07b092a051c4008f690e3a48ac8058f7f09363e044d38f6f05d21f447bb8f752cea041a805c037092a042406b88011ed21c7491e8149236a01ec00884270a0a3e0480584d90b1e058c4bb8a310a1e145c538500b8e3a48ac24a85e52cf61f462f285cb028e20047b4802900220ba411c8f7720fe3dc22f2c037273620047b487610212125425984ad1f023df40e5809d20c620047b484b32cb1051e4008f690ec204240a38495096612b47c08f7d039602742829272828f00dc8da83f7028e46bc3919671028e1d5440c83f7085210947bf8f790b3617943e8848d1ee5051e4008f69037a20047b48109028d08863ad927b03d60ba41104801806e45ec80580211002038c1578f6f02363dac1588f7705563dc418281eb0ec23dd490e8f01248658f4980871d24fe090a921c01102a948760ae9228a2f720041578f6f05563dc41588f7702363dac2e5917aa35b4c041fb91b49be306ec7b549c99efa172cab74801900246b43208dfd0022046c08e811f13923ddc90e8f7d0b960bb46f88f7aa43b185430c92430cf537c64e48f7704563dbc08d8f6b0ec212740dd963f1be120064e48f7704563dbc037811b1ed6026408f811d0ec200dc6fe86ed0dde19ec7c081c70c2a3df424f852d0e7e20042db921ca4871bb495351e184fa3dd28d6d63b092a08ac7b7806f02363dac04c8761235941e624a84b5096e12c47bd8f8120f23df24e4c22b1ede01bc08d8f6b01321d840e289c9092a46b625a84b709621cfc7bd8f811efa200483cc52d23c1272608d8f6b038a08ac7b78099023e04743b080111bfa27242e582ed1ef645ec7b890790c323e047be84a10a5a498a8bdc76103d60c1411c878524ba090a83cc6170c3218cc33d961b2485272608d8f6b04563dbc08f811d006e272483c917b1ef941e601b91ad2c2e3dec08d8f6b01321d840e2822b1ede01bc08e811f13921cfc400838700de00446fe84490a52490c33d861720f1490e3758590a35b046c7b580990ec207141158f6f00de00dc08e811f13921cfc4008f81235a3df4296921d88920e1c80551ad9ed645ee037861920f3)))) (q (q (ReplayFast.packedGroup 6 0xf2c13b81511eee0ac410d822d1ed2103c276422d83960d1210dc0771ede026c24c814d1e0210140338295043301ac900415180ee3dbc04d8499029a3c042028067052a01ac0df920080ef0abc0a88f7f00ee037c00880272515054603382b302a2594c7c141518bb605447bd8067002208b4183895c82a3177410c40679ee605447c1821b00ce3dbc2ee931680cf3dcc10d80790022019c25a934880cf3dcc10d807900ce05447c1814d1e0201ac0088f7101360a6411c9209054a0a8407c849509661cf47c0963b137e3da2150c5d91241086e0a880df043509ee31889448437086c7bd806700223dfc1a08f7d04f63dc4051934926863dbc20180751ed2053478081bd0e1e0a741a1427b9ef6019c0a68f011efe0d047be935d05423dbc14c827b2c921c3a150c21b002201dc15088d286833dfc1a0935c880700446f693488683086c00880a526863dbc7bd8067054a03e403a8f691ca609ee24c814d1e0201ac7ba836b1eee209c174966324f626c210dcf7b01ee086c163849500ce054413d8f6f096e12c41a08f811efa496404e90fb0687596c7bb4341829a3c0406f84b106823dfa13dd3390dae1b4c114c2a725360a3210dc0671ef605347808dfd04523dfc13f935d09623df499387f90e4e07ec0218f6d04f6086c7ba422982a2037a0fdc40500fd019e9ae827f06863dbc2e581511f06004415e80df1efe100c1148f7b00f2019c7b8809b053207ec7c084b311f203e20fdc4231ef20534780963903f5019e0a88f83084601e40a6802f002209b49a4806707ce22048d5422988060fdc0a883431ede037c7bf8253029a3c0424c82291f0211247b8861904da3df47b6804309e301fc38e87ef2cc111267c0814d1e0201ac04d829903d6596c7bb81cd2505100e0a885cb0c0e3e0a1f7c1e7008601fc10783df8f021c921a1c5cb262d05460a885cb0686054401380110b9e3dec144c2a50511089611283db808648420a8cf7502a20f6c07792de87b7053478080771ede01d47b489e11eed08be205870282a3009c0a68f010022020c1528f7f01f212c47be84b51ef64c9c3fc8727083a59c40a6c1510b9611240a683df1ee5053622481510b960f6c7bd814d1f06009c039802f002208bc7bf84ab22fa03e47bc82af05560ac41fe8f6f1ee23ddca69962e845f05348604151829a3e0c1f783db1ef605347c1822f1ede173c0138073005e00441ef8f730c8e3dfc255917d01f23de415582b107fa3dc47bb836316d6534c1ba8f6902ba05421efc3db1ef605347c1802700e6004404182a5043e0b1c7bf80f91efa0d8424c8403096e0e1c7c083df038216643fa848d8eea078a117c3db1ef605347c1802700e60044157822f089203e42558f7f1926191cb474449829a3e0c1f7c101020617821edc14d1f0612347b983db020659021f2c05725ad0f6e2468f73096a05347c1802700e6004407c8291055e0aac1588f6f1ee23ddc0f583db0b96088c93d87a90ebe3db432391e726dd0f6e2468f73029a3e0cb2082278206590a0a6c3e5044e3dec215814d24d9089e1f78f732b260f947bf83db1ed2004e24c81bd08021424113801327b9089e200822687df59ac1f28f7f0022123410f8f7b0ffe3df21f2c5eb01bd087e258821e87b700bc008941102a1089e0de8509044d0dc624c83f9273109de7bd8f6f052a01c424a802f002212c425b8f7d1f0202741c3840104ed0c1e2588f7d096e3e042008387013a01c424a802f002207e47b8829304ef58e43f992592ce60f7210cc88104310966259954a84433da40e4933481bf0dc47c185d91ef6172c12c81031e0208847b984ab060e3dbc14a84b91bf637fc13b93012aa21c9406f87ad07ca3e041b083631c1e3dda1b8c25902063c041108f731f0612ac7ba80e3097237ec6ff86410db609dc98087250f5a0dc4213842d1ef63de4b448f7709763e0406f81c10b2e5a321b8cb7d0c16289c17b816316ba2c6c0a28b3306c60b3416f869b240d0c1e071925284b312ac7c18011060e3e0c7ba82211ee60dc4780829500de12ac25c80111bf637fc13b93010e461c943ba87ad07b610b47bc804504b25a247bb89c501f20fbc207c0a11be10fbe255801101f2591c045923887cb5a1c15d42599bf637fc15882ab1eee3dc490b825924f90f6e255801109c623f447d859301f20ac47bb83a3837e051a1b8c4c3086613c401290371ef249b47b48f7b07f60d9e2848b74860f3dbc15785db12b909de20a84091ef23dec2ec830684870e3469442219f0612ac6fe8105054a088412184df03563dd408284f3043618c416242438bb63dbc2078f010b960fdc2168f79008a3dd413e8f7700fe0a7438e8705245655ec7b64221854a04147c184ab002237f48c1895d1ede3dd42798f5d04fa3ddc16281bf053a18bc8dd81ab07ee10cc2168f011ef2011403f8705051a4d2403a93348357137c2aa84e282f70704880414786c6078a06fc4a11ef6109c97b40d5805a3e040a281630b2e28c2041c10506e100b67808083005a3dcc0bd80791ef612747be80d900ee3dbc7ba80ef01be12546fe82e907463db4162827704f60f6c8bf846f09c1020e045801101060a949b2408b805e00c400f8033014a009c7be8f83093a3dec2ec842707dd00b606b801100ee3dbc2d1802d1eee4c04707872306c21dd40f185930115) (q (ReplayFast.packedGroup 6 0x1bf44b94d599a9e356c2b18d589ee71e5c95a848e9ee3084c10b81f32b7d11262a084489edf01848f54f6d8386568a7b5c49f08b61664862949b26813da62aa85ab0d8e12227b2c2572b493d762528f6486df074483f436986d20dbc36c4f5b9eb6102420083fb1ea53d6e7ae8415081a3d6a7aed13708363d3a791c2ad04613c0615b864a9dc30acc25c864e9ca71efc17849cf8cf219c4a22853f139d37fe318831b278e512a6fec5632c3137ee8c484a901c2163a2f0c6230bc1100e37e8557065e40342014df18aaa1cda6f6c17128c9371685d86a69acb18c476d4d618c024652694c2091f85347e25584e299d318e407c85852b6932762d78a1b2ac246ca536c61d14d70aac320485b90b61922533ca6b14ce29b2649c09b25052df603183c496e3438cab085d2969f093c1004a7ba7ee394253cc1eb205529d62d7857694cb1a4452fc67f2545296e2638fd694932c142878b068e371aec38d4a0f80960eccabc80ac93931a1440786c310921ee44e44a098c52082442287b1139357742e249c5845a19d4ab4495d86721b82490c2b103b21bbc490895d0dde076415884b70b2206141af49bf893228224d8c1bd03bd25760d9959f233924862a9855720850c461678310903f176c78343ab903e0eac5c548fd85d646d21d5d145103e0eac5bd481f96e245121f2c26d07c9148e291881f10461fbc3b983dd01ae077a47cc4a10b2e140c1ee95fb0a45234e9e486f09133460421b8887894a115a440c41510ff49e4a9e48279dce483c7ac4801821a1d0a3ffc49f21211f5607a912c8fa306cc02d81b08eb31d64aa2471383d61c4c11e4781901a196c2e14761822a063a39ec05b27b51c3e02d80c48e130bac1f84705991a3272381cda31b85022e6e2808a8dd715f4675427b8cce09ea373c0390d670aac128469b863226f2305c05723f51796317824b06520a322f0c4c70c911776311934e8b471a148b84577876244922bac65b22c514f619881b088f7018402b8166827300dc012813888cf1b5c1bc440f881e29ec538850f14f111260e99470881f103c53a8a6c881f147499444038dfa0cbc1bc43458c62137a1a1c6210bda16bc32486b30b850d061988181064609c40d643078f72189436142c185e6141443242a1821e450a13bc1d90b1d0966317824b0c3908b622883d6844303fc061421b8d7a1a0c86142198c624caa0cfc49b039a1fea0a8ca4914be0cec19e8a5a829b067492740df865e0dea06ac6c929cd022e6b28d6080f3017ca6b40678c8212c430e402d81fa09bc86d401180f23dbc10c8f690022019c016929b1eda59dcb3f402d80f23dbc0a68f010022019c7b98107052600b47b88f7b01be4ab45a740799eea08640a68011053a3ddc14a8f7306d600be0b182f8805b00441498f71052a456c7b740118022053403c8067020e00b47be802f1ef608647b4879709b20352016c2191ed2053424f802c80f3004406b82191ed2019c0a68f01020a3dfc24d80791f023dbc7ba96751e4501e60178f7b09363e042f38258805f08647b4814d093212840168f7e802308647b481bd00f205447b78011029a3c04035808b24710046033802f0022026c04e80991ee23df47b581f9063243ac81191570a7a344a0a8c2191ed20534780806b1bf637fc10d8f7302a20d84110871d0e461c943ba87ad057606f40ee86250ff602640cf4221829a3c0403e964b000608820a8c07904323da40a881bd0443086c7b982191ed2019c072814d1e0201ac3fd87f32472283c38e927b000e4c0411183f707a6172c1f98f7a843701e47ba836b02a208647b48067037a04147bf814d1e0201ac3fd8ee082a3026c04c964c80f308647b4814d1e023ddc0e4807923723dba03cc14d1e0201e4045c0431eda07c403380e3246901e610c8f691eee07240a68f0100d648e410c8f691eee500c7b782e911d501de28b851d1a3d019e03381511ef601e410c8f690392070c0e58f771ed63e040508eb680cf086c7bf808b02a23dec03380771ede0a540a68f0104423de40228411264a0b0404e89c8844308b47b880a3011605447bd807900ce01dc7b78295029a3c040358011071a08843f9809d1efa12b4233422f87ee1e5a110c1511ef608848da8151096a3dea116c21b1efe022c0a88f7b00ce01dc7b78295029a3c04035809b08f61fcc2e592772a323de41c683f10443053478083f70e31086e04581511ef601e403380771ede0a540a68f0100d6004425380df004e03e41558f710136086c3f9847b24ee172c97c858b1ef1086e0a88f7b00f2129c00880df004e03e415888268117086c0458f7e8437086c7c0806700ee3dbc14a814d1e0208641108f7702a23dec03c84971efa029475b408b84363e0403380771ede0a540a68f01043208847bb81511ef601e40458eb68437019c03b8f6f052a0534780821904423ddc0a88f7b00f2004424d849f1efe3df41589248843300bc008815682a3592c017801102ae05447bf806700ee3dbc14a814d1e023da410c85cb01be08bc250802c84333da40a88f7f00ce01dc7b7814d1e02037c2e7840b123e5544384802d805a3e020a8c3cb00ce01dc7b78295029a3c040088277080a126438185cb02a23dc405182ab01f201d47b4821b1132086210dc1c9045a3dda0a8c0771ede05347808067052a126420287030b96) (ReplayFast.packedGroup 6 0x409e00e9026a9130074a444969803a25a226ac01d09a9512e00e944aa69300749a4507f803a41fa75bc01d1d6d402600e9008a6fb00749be5365803a4d9207cc01d01f1456600e91588077007401d5153803a454aaa0c6292a81490e5b994791aa545469219150aa83082497b55378af63c32a8ad55b10990f461e88548aa275614481550b86ca08d415988d8a9ff53746a441438c62050a6a9d2e316fe32ae6a98621124a299465554f38c6203041464cab8a2632aaa76c0a70359539e3108a5ea9bf1a3452f54d387624e8a6b1c0ff09bd354e6a985131ac5353e2968d4ea8070ca4a0154238496508c12c54c1854a4b4aa5ad4b5063255a2a5ac22d0b6e12ea492c9250d762e02a4dcf0d0f4619d4a304d579aae144c6a65491896e163a492c92511c651fe5bc8b730a1e2dd2a3cc6f30d3e1ac43198606a8e30cac50b54618aa2114411695990a9151161d88342a2d700749b1955f0075238e2a788e29893153c2bd86750c2a15121ccc01d0731311e6248513188d2dde15c8b00929f15449af49258d7a2dda48cc5510c5a253a474d4450ce2153ca9348e38af64d2a455c62f0db1227635e916a80eb0c640c84073803a4bec12582590cee292c041401d80e6007445582f7113901ce44e892511c6246403a807311d2058c34882cd024a17dc6f452138bee573a907c55b2001469e22d8530a2571af452f5039821e24aa79ac49907b936162948456925714a40bb4913818e06b200ec01d1139243619a94ed229d23ee31085f714bd007600e88fa920b44ac81c48ff859a483a077c331018218c4147401d803a23a4455807500e60bec47182cd12265264a5d949502c603bc47f81251256188c2bd91a50d7a2432014d2131ed9007603a807300520074078c14102c503be07880ef0db61902457c6270b5e469a455c905115e361428988aa915f3cd403a807302d222baa29c6a10d693cd647d918b28a6180407780f10c8125064a08f34a8a71ae448954498c4217dca16c6911b894fce2d793f2a82716bc2f685c2a82319e49b19409849e0c8aa01c62f04963c7c190866d03b24b3c36c53a38d024e8a9ffc67b063656728a3d509228d4ff6346869116813d8630e82ab2b3930367bb82df0cbe198c7b04c05a90e30342898c04a7f701540474f8da85a2c92473cf8d11cd4fde0cc819700214f7636581b0a7b705c47454f8d833a065c7c653d5a5c63b429e4c19d1f814f1e36286d106fd4b8e9e385f725c54f1e9408b7ea73310948fc49a7871a10944d3539788c6012c1fc838306e257b41da4f9d812e02747ce53798ff23f5a42dc62110b54dbe194831c99931a3c66452b7892e117426592b7015d3de604c8f78a2571414284912a8f4b14243d2536b89fa23e21dbc4fd009e0eda9b1c4f709ea00ea9b0c5130a3a2e829a8d4b516d94d3658882b916d94d2e37a85a4a68f1af4af24485890a1f629a2c4b104b14d0e02e82169f2f0acc7cb4d158d761afc68a53398c4e3a2a99ac1eb053208fa995cd4729fe49e2994c6e50b1d3c3e0dd81bd1e1d4c46b1a8148a60701fcac3804100214bee194824b25fd4bde342812b00d11e9619287a507a914d60518534a5bf026497d52cb8a0a3db295ac1d1062e4c1a958c4052aa1479e07080f509c5291e8f38a4715a13706a048dc0a55b15842ae8d56a54751e4596529f826a06b2945c0eb08a63adc2a4528386ae440a8d8d1b11ed949e6020807ca4e7026c14987f2a4db3ddc16f5263967a2d0c28e8b369f5b026c04b8faca4a742449a59544a49f1bdc1a580dea06b140c2829034a27b123c89e8488a48712e4a83524186622a5a91ac4b113a94876311887c840309242dd820098631af435f8c30a4331a04310914ca3bb47747825211854a13ca907c6911bd142fe33f90be98df514c6375209a47a546a184c4b108ad0b4e348833505a6486416f8de90f5e1eec3e18d4b0be60c22903c09f05090d6e158835aa40333046f451fd82e251fc94a519da33a1dca557cc19155e04ac6454cfd986e2b440958cfca3f72b0c0958cbea3d701949b551e7948e4d828f0c6211fe51eae15d87ab03c546769228f6c948f46745238ad4a387472cb124a47867a2ac250cca71143204ac52351b9a9be30da32cc3390d7621f491d87c30cb2538a0e4c3352b0500ae0e4802aa35b17dc456519d86720cd456151898d061a1458f4c778c422e2a620cc77155a076c620517ba6a21d9a672c691196d335e14e829b21411d466728cd68613560c1848f6d0ea208e28b6c11d2d01456e22e921e8dc30cf43705145867a2192664c6910d1633228a1ccc70d3a336a6decda31b7944de0dd9614a25b1894a304c9d8bda3272893c1bb2a9922060228880a24b1284b4551018d2a4ff2226c44d2b0143ae19495baa1871884adc50c18136571a85dc32f272d424624e916ca0f3116cb3e5043883a0e9268fc1051a3d400637e9000a06f13642b3427b8aaa09ea192c499064940ae08093fe843f029410f44bf820a12fa806c09f2689402e0ac929e9fcf12947f34fd78a0655226a3c1972a8100ce0198d4692e715544b94f83812e55fa0c9c1cf03253e0607f95e89eff0d44a854f7d80e6544a1e7c10b079d3dee19594f29ef312848934f778d064f522e3c6270b8d3dd6314934c9ab7153ca094d47803e351a0b7c55502dd16162c293fa92e7))) (q (ReplayFast.packedGroup 6 0x151a6dec3bb0c5a113c26996369a7703dc9df483f8b5e174441f85c49a1f040c27046e78b721b9c6d14cd19a1e34ec19a8cd09a0b038c072864099c30e640748dbc8e0b1c146824c8d8d2e1b7c72988908e0b1c1419e8c8d19c144ee35d92a49b1f1aec35e8d8e9ecf50948a4913f080244ea665c6bb0d7a332a5fbcf670c4e18a45fb5149881a0fec8a443e7872a0f9c5364f67980e18ac6b64d319a62344668894ca8d671acc1eb471b8c421c6a7abc6230c4235f27aac6812795342635e86bf1a1136ee9638dba9b7b16e48d586409b47113c1eb4bfd8c4a188c3108bfc8e07368c3818dbd0aba36c27a9d02f22060ba485849ad8952137a20ccf57083e104c20c8f529137226c4d68f549eaf3d5c20a840d1ecd3d5e7ab841b227d514e01b83c4899313242628b88a2a7454c7934f2b8df6514a794cf2b07f63ca2b36d121221e118c7e0566b8956137a956c02507e10f7e1ef820ca2a742b420290b0a14f460c03385b92355096e83d8fa504b642826afd10520620ba48594d59ac7e0de23d4c29505761ea493b927b214d35466a88d59255a357a7aac89b1ea93d7e25485a49a5f19d4338915291bf237c7af4d259a4a144c69754efa9de065c94a566799921a9ab30c6a70f0321bc43888450f014986051809f24c159762ad8566acb71afc532565990160a3ab0cc0a3013e0a326a4c80b1e4d31361668d489897312c28e8c4c9ad7366c2898dae988f311c28f851918ad359e6b38d6aa9ff5864a7f5657832e0722912c54103a64892b2ac06125ad594e4f28917036d30eea068c3aaca319c4977564d9d42535c10c4ee19dc203bab25d5cf17b9586e05a80f8a2331bd488c47e38d0a1f8aa5ec32d2979450e34791428aeb194c2ba50f5893643d2ae4c3f72b91451e3399146ac131bf4a46407583a201d2a09c6212825508e2ab9572a4730ca4a11444d8aa211327cec0991f390b0634a82c08f031a043c04dff80d648e2189c3131bfd505e0369416aa97027caa54f7f81e63dfaa9fc04b2a7d20de0e38836879f01041e755f38086054a1a0c2d7068115d6360857484bf070412f50f5838243d2ae4c41d2be5559e3179608a7f31a149fc4f3989323ce2aa7c1c12b91513e04e954e918f1afc46353e3ac22513a6aed44d1ab92b7e56f851d27c5451e33c961b2acd361e31e91469aaf355c28c851f1b0d592635388750e2e44b2b23c5ab081d4b0615c92c0ac8b332452f49138aae244ab21c55729fa0454acf55fb81c257eab20c6c70d960a1a489ca3d02d6412c04380890a7a244a9adc1d926b50b2613c82c89bdb13bc2b48decac7f05a4b179680ac7b1a4459c4af18be62bc2b1dc6fd0b5558e637e816ea7eb4fd45925635984a147460f52638d4a498a9f8d3f1197158c63478691198958be0b5811302d1587e2fb961f17314ef62fb8a769b674ef46d954cf83ae075437854078d221a3466953eba3a24fb46484d239a461474a034ca5831232942a4867929c932960c4854a94c3298465253b3a7d64eca68ecd1d066a33c28ead30b299d454e8ea9152ac4f0ec468e526d859a04ac1d8926cab3356641434cab8d4a32aab0ec87d22aa165c726561b8af64ad49775521aa42223a444c68b0dbd061e9b181871111586628c851f1b0511f623e83beac2b23b457c560b8172123aaddc05d00c206da8e9c5570dfa474a9e8d3630a894d862898ba49b2b0de42d290090b5535c607180f709c1169e2a7857d0b4d34b628e8d7099ef4d84add4cf399e6145c67b4d239b2a145c6c3407780ee34b42898d2295bf4f4456f435b83a20d6aaccd3e5051529deacc8a76ac0f515c89e4dc18a9e1b626d9cdc11b6557ee197855302fe1f44063959ea76f05940b48055276d57a60b28169026e023aaf2c6750a8927de19789f6a84f509c591545781c2515aae3c5450d9e19eaaddcb930a2e2e5aadcc38d288156d62c781d30a95290e1439343051529065208513148556c62768168ab4f076407c55a58dea4464ad1d1590b5556762a785ab0b4a15f48ac55998a2629ba81bd373206d1f768e887dd2581564e31195caab0b1bd42ab948f22324562ac0c57908a6151231fc63f0c7a03e2abfc6bb23ed483e1678fe5152542de2ab86fd0d16483c2d583330972353415990b6aaf7190ca1f5579a9f248eaa6ec5550b5535466ac85610ad235426cec331018215640d94d4d8dfa037a6a4c12b1bd132ae9218cab1a9a35246ce9560995753742fb8caaaad7188453255618c424d3aaafc5552b09100e70084032001483e907888aa93f0ae4a4f555b8c6a18dc07c55578516468c9a155278d0249aa88cc5810b493ef60be95109f7344647de845d08b63ee27ded10908c63ef288ccfbf2232117c8854b0196022c6a4b4c57f0b020d344b44ee19dc23a82580c209160153ce19894f2a7074e0c14348fda9b606c216cc2d911f9354e6a98b72939f273ca935365a002523c2c0936491d315ec47440c981fa0322a08c203200d007600e94108a6b007429a5147803a451a9b1c01d26c53dbe00e8f6ea5170074945436f803a0dba201c01d080533a600e8ce89bff00746ff5249803a492203cc01d00f1553600e955681070074041554b803a582a225c01d0895513e00e944e8b1b00742c65549803a56d26aec01d1ab9544600e9510aa130074a844f7b803a3deaa6bc01d29ad) (q (ReplayFast.packedGroup 6 0x1a9c43787b1163a54a45c1520b8bee49ac31395cf04221a9417d934f23760ec459b8a650d7a1afc6e8920b169a2e5c5ce8b95160a1bd42a7862f1db549ae31391bb07622c7a905c6910d4e21d48f0c7170bc146ee33f96610caa194c935516b8c4e49b285fc6bb101942ee50d8503236537a60958a41a17e194c32f8de8947728ec53b95cf14812d3e2dd8b4e927f154c49f41878042061a2d3c6fd0b4d368e2dc8da29fbb1aecb0e4fd38d7a51927bbc681268d37f6340920a9aef1a546fe4d098aae06c20c3c0e7030d3016700936494131afc9d148e9a6e645aa2eed4b5293515de24c92b084bb09748f0434d81ca4a2a189c0a106250c2e07e954a8423177418588e906960d3415f834f042231da1a6c8e90bba1bbcb2885770dda0c2c7ee834b069a2824aa484ab2a3a33da504c32f217602d436986d5036e0454a6c434d869a154c31790bb237649bc3338ce891d30c2c2ee96510aee1bdc06f82bd057e0e641088c7719ee56142c0951286170c2c5fe85dd2ca218cc474834b180923a62ee863317fa59442bb86f701be0acc9fe8dc486171774b2885770aa61bdc3198d0906660d2c37785a517fa4ff44748fd30d4e37a44378875024a1f1438b93851aee05b4504830b16a93426afd86f701be4614041950719ed30169fe8c051eee23a2602cbfd1a12297a474cc050d7e2c5a2bbc8e90bba15dc56e937d2cf258f452f4dd38c4227226e0c6912c6915de47485dd15ba370419686f70c5e58f435285770c6618126e0cb5b056658f46e2457794be15dc6e98dc0a6fb0cb437b920f869633e612590eb26fd3016a6f8b2895fb573c60248e991d233e45fe920f2b9e2bf4b2d8afaa41f2ff467c8b172cb62c527e9c2cd059e2cba7bbd5cf14be1af45844cf98bba2d6c31993fd17fa0acc6e248e991d24eca5adc34b064e1bdc1bd48e997fa23a45aa86bf2c62297a474cbfd0bba23a4319940722562eaa44cccf90a2634022eecb5b0bee4ecc5ad8fd30d4a2264a0a85f70bb9226631785eb295642ecb0f866b0cce19a4ad682bd26fa18d4375861d2302115c2f48039240917762ee889915ba1aec5aa920f173122667e98b5b004e1a948d085e52ace59d49e58731004a4b8c44c93bc96b75a2469195812d1217747e98b5b295618845c88b9d0762144c6338f7696b75a14ac096890bba18845ad86bf059e2a647f28b9cad0b3f4cb4485dd2d0a5a365a28a99189a2e72ac0d689177d0e6631791a10bca42ec04f80bb1f7a409c9a286770732060478f46eb9c02155cac086eaad0b3804a55866d0cd25a12b45c259268a115aa0dc62728355a2656e934ead0f1a4465f4c6d8a2e31b22eec5dd16595a1631790bb234217949a2954b1f791776352901b2ac217727dec24b2472583c2588fbca6fb0af42ab832d04de06ccb1d937d20015a0e317824b1496556c033561fa95618bc1968d4d23420a1c15495e106bd226615e86fd02d6567444c836b2471177680a85dd189d4f0e2ba93c314bd314662883b118bd3f4eb0f8fd2a82b17dc5df50498bee2c327e9d415173a2c4c5df8b91168a2cb41d893ef1fa64122b3fd5cf18c52f8e6038bd3153e54a45f153ef96262efc9f78b2cacfb13640448106a8730ac41bd4d57a9fe2fcc6ab9439188d4dce05080a50a914b469b992d0a7a3535c9e84f5f9ebe16aa3f1c4e90fc51f0607b87c0a06f4614162959d206d24a633f8928989b1a44626567ba8a2297aa18c12b217d3dde85f8f77286159e635f8cf2a29b45346164c658c462c725fdc6230c4a2fea555cc6502e22aaa564c6bf15910f46228855104b229b425b80f507a121e643c83a88f570a5c1b187aaacef1b5c1475675aace017c2f2567383a603e2b38cb1d0c562be2a35d46b161144f62288a6d1a0a12ac89e54158d161aec94c8a5f10de59c4a0a8627160559c6586862b171555662ed9558acdf135421e560d8146027c06e80e92c19499e92a91c50515497e933925f26693e8e231845b1f4502a654b8b8f01522c42b28c6332b5135de58185e1161531de31d863901f10b2602e82c895c7188c6bb4add8c4631da56dcae315b613bc56e563d8d1e58f2b1bc6250c422c32b03c2bd2b4536b66d68d98abab11442a886e50a912b8e27584e915c522be1d888aeaa6f18a43158d729b7f36fc57981db1a7933b667b8bb7174e143c5cd4be98d7a1afc5f445778d4e297c43786bd0cb61afc684884519ea15dc6764aef95de2b842878ae89a1f10d421d84a51a1d532e35e86bf16a1221e26988869b27364c1d88d78a8cf1894a33547ba9124662932d47b101920fe5248c1287a70f4c41f4fe38d024992671c6bd0d7e338a7cccf991fc60042a30c73d0b5550960c881d103a61bc29e5d56700b617920fdc04303f54f0e32a8f548ba716bc2e94d07896e29b267fc5f319a527160e489c5229d33ce67985130a3a33fa624c6bd0d7e33d428e8d068af715ec624953728c25942668c62d1be13286312862117dd323e6688c8f1941271611a816d13894efe42086c30fb61f349f053ab87624eac2bb46eb8dd603e29cec31d06ba4b1e18e81d10645325669887050a263252952c6250c4230528a4c51115c13d2e36b86cb2ba933862dd8ce099bb53449ce4c99882a0fec7a54c8999120cf419d8cdc9913322419c8c98a27f0bbcb034e53a786124249fc93f26c6) (ReplayFast.packedGroup 6 0x16b610882030c424934353886f108a17248b188750e2e16b4947857b0af231443758c4b0762178462d46eb8c5e253c19785572c1252acadd866b042e07cc31b94a90c3a59ac3758886929f00e49cf48c3a952409a456ce0120023534471924f12d1161694a943b2a49160e4a78f7a8af7084c10845798bee15e42c288ad118615ec2c186910d4e3f8410180b9154a188447f812b2b9e2bb453245838d221a9cae78fe110de21d410188450e2e02e4310858322562a722c1ca470c660e84a098aa08af72a9c46188ad0b0a160c2bc86210af62ac447f86910d4e21bc3e296570c4204ac53286bd19e92ac6348858319c6297a2bdc6910d4e21bc3e288ff025615ec558965719e52ac690c8cde954f22b434885850af218845538ac914bd2a9e2bd8a650d7e2b2c28b8ac6918722b434885830d4e16142bc88c3154a188434886a710ea1c5c43786812786210410186bd017230fc8968bce954b21d438b862115fa291e8e784b90c91230e45685850af21a4431088c31862297a461c6910d4e21bc2bd92191866147461648ad9186573c2c28579148e2a9431088ad04062a9c05c8be10d7a50c4b2540b98652092c2f280bf0172368c04f944b258e31da553c5792b9e290409585dd17b92a962bc8a9b0c4218cc2ee8abf15721a348954a478b0a18cc9fe86a710de230c3109219155e2902461c5830b0a15e460d86211186308c35e967a91872a9c2bd81db184916162c185790b0a230c52395cf154a3f84101830b18992a9646186bb2ad50c2e194824b234217946d1809f017e512c6ae8d3b0615291e34886a710e21a04ab08c450c4259245eb85dd2b9631d2461c5850af2230cae7956117ca18842ee8ccb2c892716165820323dd230e9268c290d4e1aec310886f281a307a2c2c583154a2f1c558869111fe1a9c43787c50b0a230cb2b956119f9230e34886a710de1ec4a948cdf118634aa2c2c5830d221a9c43687bb22aa21bc3e282530af2291c6a58ac3158a27148a7887321c61612562d4a715a12b0e56a88c315892ac65e38ab110de599a558d6670f622ac45618bc924d6543c65f4bc9992e188435d940d19152b0e2c18a4706b22b0a558c5831952321c55891f10256326a5e3c5830af24934353886f10e21f145e38bc917a2342c340862110192f464e294a7186d2f2662288c318552f1e92686a710de486460c4aa58b062464353886f0f621f145e395cf179223fc5e88aa52cae55845f64aa5a94e2a925e8cbf111862f9a5e4cbe515362f6ca778bd8978f160c48c86a710ee1f7c4378579178e2f243108be297931f145e889c51792527c61b4bd1988a328435d8c3a978f306c6148c1925822f1a5c1c5af27f12bc6125939c95db1af4601494f849e357248cc68b0d222fa492645838bee160a226c5b70c5a15442ee8b8308a2113431b822d049200ec0c3955b09aa582a2c2cac315da1a44310912a8b07160c2c2832d12321bdc9078af1129e1a44931494f8c422bc448c85790d021a9c437894f189221024a7c94f15fb0e843c04af18af224642bd85550c6225143108a412996297c3478c6695931af456449cf8c62155427389450cda19a45784919aac25a322c2c583065a246437b920f123216142bc862123760e844a78c311b82297a4a7c6f7065a18c4228894f11e249bc3338669017218741228ce892331614ab08c6c8b0b15e4318855509ce2514336866915e215e4ab08c350af630c4310967a8b0735cc57e8d730b062f3428e8bd08b0735ccab085790c52364463696350d2246ec52f83a10d7a31bc193834b289a1bdc2a88585139e473c47889190b0603fc336948b01f131b66368c7a9b231a04b1a86910d4e297c43786bf229a14746194d738af235ccae7963917e531365f28c0b189a2a926b9c5792c72311a61ad24d186e1afca734be9ab9e2f925f1c68110824574618820917d12f4e3f09368970702fc1de88f08bbb114412c92390cea1772578c24b1d0e4d1482b9026959b1a049c74aad849618dc9ce4a9f806e063a2bcc5f70af20bcc44cc2032bed15e658e82f30406189c8d690150c4e0bcc10193c285e70b045c18d730a2635b2160cb8305820bcc28985171b210bce5c182c11b4a14746c142c197060bcc1608a9f155a144c2bc94150be618cc6cb457985e62a7c5c182c1155a188c2898acd14ca1af46c4926d1706188c17982c1153e2ab42898acd1bd2299435f9147170658c435388750e2e21bc3d888990af245445f14acd970632e2556cb831b5e2ab42f986331b552ab65c18623148204ac6c14a9f85822e0c93696310c46309c6408a9f0c6631f254fcb8314ca1a9c35e86bf10ea31c461a8717228e15e48a88bd285832e0c93686230cfe1aec43e8a9f155a52cc166833b05812ab633f86bb1082223c9d88cc4953f19fc35d8841111e4ec461342f3970649b45568b83157a0b3457396310b26188c9458af505e62b3454f863315e12a7e5c18a650d4e1af443a8aeb0e2e451c2bc9151153d0bce166867f0d7e231c19a8513108245a402687bd288e0bca945c67f0d760cec160887ca4db08445c18d24858345543dd82c0a4d721bc3d887c529dd37a69a78d9b1bd2320227fc3b109fd15e62f295671e3e3a1c8d0830b004207440c795c1268a15e422995e4a3df3a1c8f791a0a4170ec48dd4b838bee482c59a86911512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95c5bfc619214109063cb87250f5a1c7c395871d24fe040c79380ff1f4a041485280e109b2186485082931eca095cac78195033209041b08a25209a0c0cb17818c8bc71c7c39580ff1f4a041485290af16fe42b42f184212156117c3c584c104a6095c83d96552141178e8578b7f0bc642b25bfc71d0fde040c793806b01fe3e9404b8105214a1274aa295892cca140c2e590a9097642ca2f1d0af0e461dd438f872b01fe3e9408290a50bc6164c0f182b90f16562c8554b798b2e42ca2f1d0e117da2dd42f186b716f2145c5bf4ce3837a407c08180e125e5337e825901e99971a047fc4cc99c621b6265fc6870de62732655d515200d32a619d8f888f3306141258798994b0cd464546eb8c5e0cc4147939501761baa64dc2130586422264bc41b13d91e66a0187988b0b1a1435f8623243a1b0c3e185848c9b0d8c3264c8b9e2e049494a87af0f621f0c3ed950b094530363418c0c8b0b1ee42c24c83865a3a1c125923921d6368c339832120ae12c4aa49183062526ee196862f049648e48759401096234148c1959889ab18c426a89bb2c9932060b6923098ff1aeca0f489b967e0cecabd889a98f70bdc6b04c7597662e8c2878b9898df232caad4c6d8bb64c2215ac5030569318e89090c7223a4adc7e044618c1a4f5215ac3fb1fae1fd44128524846f1504ab142058e5e118424f809d0f2a1cec0ee8205046e0ad48b04c5b8952569a552caa518fd1a3634693f327ad0bf6352835f05f9248611d892098a31dc4913810f02ee31362948586989714b441b4c4983323f025ead2a522752ae655c8bd49877084cad58e74986f3b1476b4c3597ae58ea619c1d920fd30b637c86b498571a5c17894c910c930964a7968a9847528c7644c1b978e2da260cc69516712bbe194824b28092b7e56f8aee981719ec8d181212a9930163969259226a0dc2494c1b703660454ab84179851a0a3c14f92ea82ab055497080e102f11c0e36586c705864ae49a4828c88e31c0c1af84711b6636ba44dc6bb1251044620c811111352fc6310926493a30ca437b834b0bc233e21e8c5510c5a0f4489e49739e3e19dc12c47a3912e2572225c32b0aa618b4228844b0f463294335867522fe25ca46ec3b111b90b6616c91b480d31a14034428380ba2744ade828322fd09b6136821297db17648704a4d892e116c9a04317862e41c2250d23d0fde14342508a4d1e6d2fa6a2f91a288e336cc6dd446f88de11c2175c2eb2c2d241681a890497cf091414649c18a1227025f2cb0705722d8a5f1c0f726592f86153931705092f760109452873b0e7422b4709820616aa356c4191eb61ab438444059e062bf42028f9a97b712ac3204bd78d9245e25e8d0ad094242ca5b8c06f16e12f2677a92c505152f1e15c8b0c96e307ac14c8c92969f04946894afda7ee3e7c7f441438aa2050a57ac69316e12bb62558a6c95ab1a1c379892e95a3548436f4acb95ea32040958d9a9593535c2474ac7854a429a562c62f08aa341c4564ac382562e6a55ccc0902562a8a4e7c629139d146e287851b16e92ac63498aa78d2a2e9250ece5309b523f651483b1145523c64788a1c915f4a4447e43d384120f4a2f8c681115d0f4e2f883d2953b1a043108a9c954b17b46414aa18d7649f254ec6991539212e3cb8f730921170e2d786810b86578c425865d27492a762b1913a948f35fc1d88d9e88cf1b242334a3b9e1a08b4ab4945703a614d24e7c6bb05c123c61048a1e8d6734b46b3422188a2473c47886b300460882170c2090d020b8244ec4d30aaa18b424484412cba227248cc5130a3e2dd2428c62d08a2473c2668a6d0cea55a478681d305dd1bae12488ac8b93040c2494247848e571226bd16509150e6e30e863507350d76428888f217508660519206817b0d7c2bc8cf706ba02f478b92110b9102f6077821908a218b405e80c1066215642b39313042e06cc0fa81d322ae383c74340bd8ab202f49c9435d86ba4ef451d835d99ee0d742698cab0a32147c5c9435d99ee15e4a6e86f506ba36f46ab435d8af20d7c67b856709ce537436584cf0dea1564109835d0bee159c2ad89190d4e21b48aa84d686bb1bac2c1944b29ca00ec1ae82ad169d135e1af89cf0a26135c69891f2939f1c144458ba88bf717ecae749bb8ab202f49c649738c5a46641eb80b70a6925a61749352889f113c01d44f3866253d2077c0c1066218b42ac94f301de3c5c0d98245049213cc08a82c7126626ec24948e9a59a561a1e2c8e906560f12474c62d0ab20cac47493e7089523a60c295d4915b154c92588e886bf17dc1af42e1901a0b847aa46eb830204d40d8468ba4360de21f3c3e907cd19864a78f6e8bc33ef497d45c991b203bc2d6c1f30f4d135eb3f8c0a899f04dc820435f86be33da225c45129490f162ac84510f463294a48435f8b5a0d7c2bc8e010dfa1564197862d26be199c225858118ee038c05b84d723ea53f4a3d8063089e58e41e2444b9c0254744b984cf2a910d7e2bc85ad0b921564060959f2c8638044e7900103a60d7c8ab844b1a9917262d685792c12134c655851f0b92573c6058621216d172631090b718c50d7e0ec82b106bd16b610882030b5a57dc9fa45ad8b5a15e42bd82bd915a0af460245ad8422080c2d685c90bc218848b1868b19c917863138cc922c5172632a866124e1) (q (ReplayFast.packedGroup 6 0xb0479380fb1f4a0074502824121623b9c3bb88190a7e17541c6838f215a42bc22e8f388a7f0904858801d140a3b9c3b8872b0b360b0479380fb1f4a04048528565015a14fc22e838f215d28160df81bd215226fe8b6901e8bab03ec7d2801d0ce619e406e8e7d0092011c83d8fed022e3df2160c01d0ce6090485880e501c201ec2ea901f037a05a42cd89bf215a0e348da84230d6e078439187270eea20640ef819516fe42bc4098fa5140a11dc0fa8a37058228a2409c19d10252dfe12090b1092e33ca4dfc509137d281600e8ce301ca01e44ee8117024214a47f689a7a24e41322eac01d01c204740ab453f803a038c06e825304c2095c83d90a103ea0194a258250875314a41d443a3803a19dc339867901c639f4129825707450ea686290ae87474ffc85041e19e4e338c98040758b364cf403f401d83c23c9c6719301048242c41d48fa5134e42ac02f859b01fa429403a8e7d0e461dd432390b5003a0e8c854401d81ca038406e86ef045609dc8ba854f0b56175436586fd26da14fc00e49a783c23c9c1d48fa5048242c42cd807519c60e8417695170e4e206452690af072a1e5c13188a78bb210fa2b9c497215d0ea60f08f27007e01d467182412162166c03f871f0e461c9c3958775103244dc82688a721560ea422c845d0ae50ea66718241216203844cd80ad09963fb424b83a8914f0784793803f19c601fc39388190e3e1cac12090b10b3601d4070846310aa29344cd88a6902733d47f6477fa15e14a424b8bd32189078612090b103c242b408090a50c8e42d4232c42b17d9078607d8fa5012e04048528075048242c43bf90ab08ca116422e90af071e565c11b8529209a06640dd81e11a8e05dc7f68109021e407c0ac92e683c31264038859b24664e2c39d876f056e0782232c2412162126407d8fa500ea338c0708f39102a204c92c87fd0e56266c7f6846500120f74284901f02b24a42232c0fb1f4a266c7f680e1015a11940ca8839833214a43c1c76120991dfe07d8fa5048242c4231804b1e72205440992590fd21cacaa39535015a407c7f68195255d1cfe8268573ab3642ba232c0e1133602b484888a685db03ec7938241216242b424c807119c601143c1807f0b961c7493b87e1097642a40df966320f21194850417b8c8e429203ac241216242cc2cc90b300ea42b40bd8fa5012e01c412090b10936338c0e082ed04be1fcc40881fb09963c9c22c845d08c6040485790ab214a016432390b508623e9a176c2412162126c67182ed1e4e04048528297052642a48508573102a204c92c87fd0c3242bc1c3845d2a8a1ffc222850d209a14a480f8319032515ce67182412162132c22e84658c3242ba176c1c1048242c424d8ce301ca39ec73f81fb102a20e4265845908ba119423190af2156275430c852919ae15cca49857083f7338c93b958682f701d485690b305da42bc07d8f27048242c48598ce303f605ec85541fb8936011422d89ec82f742bc1c381c101fa429403882412162126c671817b214249cc92c850307b905ee02f90af01fa429407d8241216205ec96c8f2703f641ea0bdc1c100e21c74391817b0eea0adc0f142ed838203f48528071048242c424d82ed24ee49cc5bf42ed838203f48528071048242c424d82ed0c324284939877f24b21cfa3bfc0fb1e4e338c502473f99c6090485880fd214a126c2658459038203ec79380e501c20f7443d850d0b96407c30c8d0521421b6c860883b0ae614a4ad7845685db03ec79382412162338c3bf80fd134d01d68598cfd00ea42bc1768fa501fa1cfc85242eda16633f403a90af05da3c9c08089a7a14a0a4c5bf42ed80ea42bc12090b10936338c73e89a70e461c9c3ba8819099611648c0956f05da150ca9e81992099269e671958680eb0904858849b19c633cc40a881324ee1ff43958075214a03f40808ce91f4901d6671824121620a5c14990a92142342c7d280752156561c4d38f2680eb431442a85290a5a065403a904c9a17338c07d93011e4d33ce67182412162132c22e845b1f4a42ac07e8cf3214933f612090b1216600347d280fb01fa3c9c8528cfd0c8e1cfc85a90af048629348554cfd9e4e09048588ce30eff01ac40a881124ee097c001807e8e7f090485886470efe42d2006c241216242cc24d8ce3012e003480f806d03961fec39f88110fae132c22c845d215e460429485050ae133ce32382432169003604b8241216242cc24d8cf30fc2097c0068cfd215e11742234cfd80d63c9c3cb808902a933ce671824121621c7440884cb08c6117485590af0f2e1094674d5871e4d338e12090b101ca0fdc20684012156450485648a79fda0ea667a90ae871706741c5951a848303fc0818fa51e4e0ea40818f270482178e20a841f081242ac85a82432159090667187230eea1c7c395871d2716040c79380ff1f4a041485280e304823fb40ce88a70f2a07747b2907b04a60d8c85090cd03e642a4181902306fa4132120c71f0e561c743f781031e4e03fc7d28105214a03842f18241215a33a4679842d21563f5c8598cf51eca2dfa67ac1950332413408a901899e71c7c39592771e4e01ac21d91770c3242849398f6517a206642a0904c99d3041485280ff1f4a040c793871f0e56178c120927700d6289cb178619214249cc7b28bd1032a0664798904c99cb) (ReplayFast.packedGroup 6 0x14140cfc595174101d60e090b10936165405890ab04820fdc00088571e4e01ac0ba84cb08b21f647d28097007e561c03a871d06c20ad412f41758e322052058d0b104820fdc00080b12166165424d8175203e215c793951911021c9c0ca88190eba4d020bac1c109361654282817521ea15c4294819f209a043c96591c70eaa065440c875d0995067e08a819f0eba063c26581d1102a505c8549245067e052a0cfc1950342067c7d2417590761f5c40b87770996204c4d840b18162407c0eb8e42816342c42cd824107ee05d43ae80b1209a04540e98f310efe063a058ca052162166c89b8fa502da3c640ba875d048226fc79383f7141e205479c84cb215a125c21590af047655bc67b80b11ac2333a507c00102ea2814858859b226e3e9404f816d1e3226fc793824124b24914aa3922d215a10ac75b80b1a16a42a419a8363214a4aacb0280b120f60c842e08d0c940b42c40ba875d048226fc793859b07ee39f43b987710eee496439588192a8e132c8568497085642bc85a8647214a087c98d825307aa3e9408c962882eb06f4858859b032a3b9c3b9877124b24914913872b2a8e21548568fa509660684826810f18a248b40ba95a1231614a42c481d92152459c19a8d38937f0514858859b00f621ae0b48a30902706543ae47d3a3620c923c1c59909421dbc4d8475d80021164231870f1f490ad614882b7058e4292120c521048242ac000918b056a299c3ae90b127f6161c2948f272a321c743f090c5215e12bca68858e856b0ad485944bda7f63c9a15ad18b0d4a090485580010b2e0ad48568797215e0e1424f84bd1e4e011420a807f1aa21c7429487e11ed61114858845910d512f65338241215605648b2901f216214142068b748483000403184bd215a1e0c859850304811e0e290918b14ce12f4856875d216210045ba8509203e075ca48475da3160bbc0eb93b68cc34cc482645d588fe11b47d281fb215d14fe917954484832dd42048240897b018c3ae448d80c6045424695e9027d1236031813b0a7605a2245c50507ea42ca18dd5190e4e2064526831a87530004206841b21563c9c031808e86eb14241ba8159203d0e8e24583ed250d0dd6281850921664ba480f431b8f2e42ba18ac4291e4d0bb60008251894a1382120c08f1e4d08ae0ac937083f710240c641e19eda41320c6d5f52b0d051eac590ac803b495c330400d88c6283a000c1471f4a03ec793806b01fa429400090b3038209048588599001a126c00e8ce301c20784850818d04a64c043d5871d0e4642a43ba831703c6413415b92de83c301ac0e0849b0e3249ca0c6c1471f4a03ec793806b01fa429400090b30382090485885990936007433b86730cf2038c73e81fd04a24ffc18a904d215202643e94147800242cc0e082412162166424d8ce3028e132c40b877503be06347f6800d01c206540cc8782828f09048588463028e42aa0c6c2412162000485985990936338c023819d033e42ac0a394810159051e00682412162039422c845d13aa42ba05bd2cd07a9003629480b7001a41340a381991f49051e00e8529001a413405b8195032e3fb408b9628801b02dc0ca824121620004859849b003a038409092b5031a42a418d81cd214200347d280fb01fa3c9c85290c10b320d8c246400d803a02dc0ca92b521520484070818d0636428400090b3039a0904858849b001a42940808f2700d607ecb31400d803a02dc0ca92b52152000485981cd048242c42cc800d028d02de12090b1000242cc24d801d0b32070405b90a922da407c0f085710fae1ddc0ef41e180021414859419f88c6520442a40b7800242cc0e082412162166405b8fa503be003600090b3038209048588599012e126c671876f0eee2064265845d215e186466b800d0ff601c485640b7848242c400090b3003a03ec07e8f27214a01ac2cc80b722da42a41ba8363052e553c3b7819f0ace268205bc24121620004859859901f6407c4d8877324ee0782000c01d19c609048588a05000242ac1158f272a2e011438e871f0e464e2c39587750746413405b88552a46077c7d2859301fa46f4852852906c605dc854810f137d02de1768fa5074641340cb8fed003a045c05b9628874700048558ce3048208ac79395170e3a1f8405b801d21620384090818f1e620ea2176c0012156338c120822b1e4e545c38e87e1016e007485880e10332204c82690af0242063c29490c4845702dc00e80fb1f4a08ac0cc819d209a3fb409082c180aa0502115c0012156090485880fb1f4a02dc00e8a0510aa1ca49c582c122da4ad4115901f20724132160c241216203ec7d280012156215439787750202429400e8a05000d02de00090ab003a281412090b1032a0b0405b904d032a0004855801d140a338c12090b11e4e545c02284bd0e3a1c8ca918fa527161dd407e81df214a164c1b191bd215214a48b68177021e407a05bc195000242ac00e8a050cee19cc33c8ce3048242c40718e7d07463c9c0359517097a49dc7d280fd05da02d405b90a527fe26dc85090af092e49ca1d1c195000242ac00e8a05048242c4160c10101f642947d288550e5e1dd44908007a6b242a2000c2c11e4e03ec7d28101214a00745028ce3048242c4070859b0a7e06540cc8813209a42bc1d19307092e4adc181831b0002001c7ea90a08a7f))) (q (ReplayFast.packedGroup 6 0x473e81df0ee649643be8fd721660a0c254917f20f6137c13a80510866428485a81e9266500a60028fa5034241340dd8195002600a4ac5822b062b45f4793422ba15a164c0ef87730eea49dc115907b08120e92115d32f08fe39f42eb8271050642948508bd1218100a60028fa5034241340dd81950026164c0ef877324ee00a41158f2722a64c02115d0b1005242b424c80130b2606540008401045500a600080292c9e3c9a014c0051f4a068482681bb0026164c0ca81df0ee649dc014930085db116423b8573099500a620d90b0800b004c2ab81950b26029c01490ab000a3c9c17690b1062a0fdca4691530d8e0e347b9950c862b561c388872321661dd4a9d42ed85da41340028f27005242ac00980a1032a164c000958b215a1024ac3871f0e461cac3ba81df2a7a06fc85990a909520dbc80490a11eca4292176c0051e4e00fc05380130aae06542c9800102da44dc0d987730ee21b2c93b872b2b0e02b41fb8459291a26b42d242a1838600fc20e84872b0e116422e871d215e4e2cad082418a5248d2002c0052162004c01490ab000206542c98567016242b42008499045704e40f0c857203d04e60de89b10a121dfc3b740b1884a1d5a002c013005242ac00081950b2610bc115901f13621dcc9228005215a0e34246848b03c1001601490ab0456407c0ca80130b2610bc4d887710e561dcc92281bd000214240a48005015a1164b354029800200a480f80b10272054682680130b261054ac387230eea44da09cc8571e4d02c666f80298096065400985930052142428290ad216602c44d887710e5602b422c845f136e42ba058c04b032a004c2c9813908b202c209cc013009606542c98139016302b4058872e82730514201804b014e065473e8e7b1cfe118c22f90b1215e597c2cf91810f2e3c9c47186d502d251c41fb91312b2a054447640298026100c025819502721fd4397802910aa02b485690b108b2117c85791810a52090482681c3054109062538195000226dc8598881062a137a09cc1950026164c058c775136100a61c183fb0096164caa383dd2a8a42c406b90af0aca094c25f8ce52149004e0008e7d04820fdc00980b1215600a409c819505da11642398fa50096121c793842910ae42b480f8509015a1cb4394924509423db4859904d03463cec372846e85db004c1768028831b4fd463c41398052004c000813908e61c3a09cc1391e4e00041208013085242b442b901f0a1210cc5468ced1742465c09dc1db16c504e61208fa5002600a4252813904820fdc0098029094a00042708459243e094c240413987ee3e94ac3871f0e56000483d84e108b2487c260825304b6429498d9348805302c485580010052215c793804504820fdc09d818d1f4a000401480b1215642bc1c2871d0e461f843ba813903ae073c859904d2a7a1ffc0ca84590e1d04e60c68fa500520e5c09c8001002600a442b80b1048210ec253818d1f4a41cc2808f27215639f40ca81a90db2220499490b2872f044cb14418d827242d401380010052215c058824108763c9c85590af070a004c1fb953f08be487c81e82530b8241ec03092d72142066412b904d214a073c15288828273000401488571e4e02c485590af070a004c12083f7084e42b424e81391f4a561c22f818d0e3a140c3f090b3088a12a40eb8396827342bc1208013084e42b424e80b12156000401488571e4e0114035809d07ee027c09c81950342413403f888103761c7485987fb0952075c128c29101f104e602d931d005342bc05890ab002609041fb901f0052109c21990ad1e4e14240228758805342bc05890ab04820fdc85a802900b601540308fa51e4e41ec2e090208053407c00982410052141428490b3215a12a4214825102d204e420791952735094679390af016242ac00981952a7e3e9428081a102d2103c86f945d0d6d00a680f90af016242ac009824107ee00a421490ad2a8a1fc43fa872b235e3db48268251032a06847d2804b1151094612083f7002610a485695450fea46bc7b6904d016242ac0de8149000a094422c845f0e623e92128c24107ee55143fa88250fe21f9c05890ab070a494c1da85290af21d8429281d316f100a680f90af016242ac12083f71e4e0114014813b0e3a48f47b68660827701fc7934029816242ac022824107ee0654a9f8fa503424134014807e8163004c12083f7085e108479390ad0162407c284813b215e0634aa28fa50fea3e048d781a103c104ee79390ad203e14242ea82ec8163004c00080b108da0942058d0af0482004c0898421215a10bc793806307ee02c47c0813b1f4a0634281853e816309040098421215a42bc21783f7032a42f4058853f99ba42ca058c5030a7e54f2009d0b10b36004a03ac45d1f49004e05890ab216209041fb800100ea10942188857215a42d480f85090932004c0de82910efe1dbc78c864706c24bac852477f8fde48f41ee801702911cfe000870f0e33116423b90af092e05d4265407580ea21aa388c03f2b0e1c7c391872b0eea02b484a913708b21cfa03ac11300ea21648594075a162000403a81950e32407c42b8f2703821c4238cc075032a09041fb81cb0a0a1c64793833f247a0524002887e8e3301d40ca90b1016242ac12083f7084a1e0c856433f87ee4c8215ac423216901d68588075203e) (q (ReplayFast.packedGroup 6 0xa8600680051fda011c85890af08ba005c79380ad0e66206424b80010996143c7ef964f2159005e20d8486801b42c4855840d216242ac0028fed10aa1cb43a284fd1eb2005c00642899e4e41ec33290a4840b4e9ca1e8192825f06f40028fed021601b40ce8047013a000473d8e7f2a360e2c3a69245235e164c395920d0ee6266c097845908be42ac02c842f078213741c090b3040a1c2a0e1c0051fda065c08681c31eb23c9c13a90aa850700147f6810d03761d6c0bb852903be164c25285970b1242ca003c2a50562001c8524275871e01642178f14838700147f681bb1dce42c4a9e8801216642acaa19177215a14a4204912682eb06ec0028fed021a407c0ba8f27079e20043ad90ab02ee14a48bb4175800a059480f8fed021a4dc48558f590e8248f4adb8151acbe42b203acfd728d23d62009c0010026593c009838d288242c479380051fda01041fb842300fe42d4391877500ea023601380010c8e0a2485240758b26159c02dc0051fda075c0e9901f209a065c4d84029aa324c545264013800a3fb4855804f2162000427e840d0026407c0858567037a12cc413819d032e3e9482681d30e6a16ac37a8028802742ac858840d000a3fb427e804f0ace12cc0eb80130aae16ac36586f5036200a62c885290a82277c85740138ace42ac0028fed09fa004c0b58a8b03ae00147f68001033a065c7d2904d00a6031439a95390745004e0028fed29b6284c0cb904c800b001402d90ab00ea407c089801321621d749578f2703860232009c01300ea407c089805b215600149578f27082a0542009c029215a129c00991b5000a464a009c001000a004c269870f1f4a1c8c3ba8075203e164c89b8119a096413203ac075005242b473e811880eb016c855800100ea0fdc20a84bc80eb05140028075209a05d41608f26845705ec85a417580b642ac00280130b2601eca8b81690e461dd489b93051f4905460029587011b58a47d2407580ea051401490ad000a004c0008567011a05a409e408d80aa55b203ac0a1028a01b401490ad00b642ac00280010966074c798876101f242bc2948291013a04f40b481bd00aa023c21490b1092e51da014c00500523e9403a8397203d01d60468001000a00a47d294370c62004c2aa805b21560fec2848b7509a642c424487d3209a045479885668053023402d90ab07f6004c01490b109a601d4046801300b6029c2aa81510c5a1242046c05b21560fec00280010e1e3e9404690af08be05d480f92af1e4e54fcac381fb0e3a140c3f090b32122075c41c4175811a42bc24e8001000a1c3c7d2805b2156117c025838307f6004c2c985091de61fc43fa87e7104a0ed42bc8524811b0004002870f1f4a0f2c009859302a2407c284808d17a205d4ae8904c82eb467489b415180b642ac1fd8005255e3c9cac3871d0fde3f5c859953902a10236002805b21560fec00985930a123bcc3fa91af104a3db4292904d05e60454976402980b642ac1fd80050026164c00084990eba00a42658f27102a215c92c9547203d01d61b3901e80b701d4858805b215a45f4793840900ea42c48be8f27000a3e047d2805b215a018cac3871d247a05040898115203e41342848f6c80eb016c8568005000212642008075102a204493b808d215e05d47d295871e4e215c80f8509037a1dfa0bac4770e1d01d602d90ad00ea100424c80630026164c2658459078d01d62008499000a00041c790af011a20540ba8f270a760eec3ec80751e7105d60098593045601d4265408d88020014009859324b249dcaa283751e4e561c39f8fa480b7018c000838d00b63c9c212808d02b2407c245817521620ea45ba417580b63c9c1c6917280b7016cac590b080b705d47d2805b0026070c22c845d215e029425691810972000412190b50c8e429415280f90b4e4ae20e1c41b2b0e1c9c40c87230eea001400985930996126c24b90b3215e3cc489b904c82eb00147c090b103863c9c20d81750455070e0318001084a023a02dc38d000a004c2c980010212044c08a901f209a070c02d8fa50e1e3e0485881e1091605243aa8819045614ec793422b800a3e0485880010e1e004c2c9841b05d907861fb84250e323c9a02dc113203e0454826838d00b6109421184211e4e42d485881990541016e089901f022a41340e181090026164c2458149248a1dcc89b4029800a004c2c9875d2a324c549a04005802600147d28275005242ac02d90b1034241340dd8593032a077c3b992772a323c9c3bb881924b21dbc206856703c208ac8568375064908ae11591810996116c85741e1805242ac02d90b1000a3e940d0904d0376004c2c9819503be1dcc93b95191e4e1dc491380010a5256840f0422b892e08ac8574275805242ac02d90b1000a3e940d0904d0376004c2c9819503be1dcc93b95191e4e1dbc2b38f69045708ec30c90a91d66428202dc029215600147d281a1209a06ec00981950b26016c793804503be1dcc93b841500fd016e0028fa5034241340d4805b032a004c000822b094e10a40468159203e137c08785931cfa11cc24190af22fe42cc2968505093e20da115c029215600147d281a1209a06a400985571cfa42b41fd822b08e6134c24190af22fe42cc2a485031a9d08ae01490ab000a3e940d0904d037606a402d81950026000406382530b26) (ReplayFast.packedGroup 6 0x347c964842f216a04848554151837e00147f6819d001a1e549ac81dd04a642941b084be8267065417687d88263003c8578385000a3fb402783b30fca1fac3f08747088a04c42948195032e4e9c826409188be0242090c00f215e0e140028fed09fa013c1db83b30b821164164907a815701acb49408da166003c85780051fda000404690ab009e13f41c280ab1e4e1054a8b871f0fce0ecc22f8120815700147f6808d215613f4859800f215e000411d8eb71f4a028422f8091021a4132046c133062a04cc0468409028d02360028fed008242cc0ec8001026612a483f90a100fe1c7c395808d1f4a06740558f6504a6429415183c2811b00040464133a166000400681219f4a023604f8eb680fb0fdc206840121561d5c856400d800a3fb40ce800c80eb46bca8d4047ab6a161a009cf370a1a1d543fc8ef2801f011c7d2807d00a601d400790ab08ee10947d3400f8026065403a8395095a003c826808d2166071c0028fed021a011c7d28f590e824e2c0bb852908ae11cc41390b0802701d40238fa500fa014c04690b3001e41340028fed000203142398477216242ac206859509fa048429386a50026065c56f4121800a3fb40868821241a065c7ac4075808e3e9403e8053011a42cc0028fed000242b42818075018a11642398477216242ac19295ed2a6901d604690b3215a140c5e8807d000a3fb4007904d021a011c7d2819500ea42ac23b827521621654120883680fb0234859844100f902360028fed001e413408680471f4a023423b90ab02423c9c0cb8742824302340238fa508ee42ac23990b108b200147f68121215a54d43f488151e71048604680471f4a048406080051fda11dc85584fd009e11cc858840d08b2003c826810d026641ec0a88f5915ae1d2421587ed216a17041dc4151800a065c7f64133811a011c7d28121018211cc858800125564a741154121800a011c7d2808d08ee42ac0008fed001e4134086845908e642c40998121018504ce0028fed09fa013c206805300ba3c9c83d95190e3e1f9c90683b9293a04ca046c0051fda023485584af001e41340238fa502a2009402984571e4e14a420a912682a3023485580471f4a00040628121832a00147f6800f209a04347ac87450376209c858815103ae05d2046c00f008e3e940028001229611d429e87d8801f011c7d280a50002003c859854103a602340ca8f310322008409080c31d6e3a1a046c08d2162011c7d2800f216612bc2a089dd215600147f684fd009e05ec80f859b288d05ee00790b302362162007c08d2162011c7d28441000a3fb42ca807d040a070411781df0ee649146da901f039e046c00790ab08ee05ec0528001046e03e2007c5950382077c3b987450ede029422080051fda00047ac800b001e05ec128825e840b011c7d28441011a42c403e8595093600147f681950e62116423b90ab009e13f420684cb102a1fa441183b90af2149a046c0471f4a11040008e7d08e602348598205032a096a102c2050a8639f400080471f4a0234859847304ae33ac3988f811e4e220485542579cfa00040238fa5011a42cc23984412492095c12dc73100f9095e1028e7d0002011c7d2808d216611cc052844124960704117807d046f0a4402995010076094c12281e5214208fca578006845f165c0028fed07020e3c1ca90ab215a13f41fd85030a45081673e8001008e3e9404690b308e612940028fed13ba460422b90ab215a0e040e1c4fd07f623e2046c473014a15040e982372a6200940d280c70c5e45fc63b9288808f00147f68001014e011c0ce808d001a42cc0e1904d0a82074c8bb9249215613f4102901f288e164c22442058a8254e4102819306561e1c6b841c3811a42cc0028fed033a003408681bb02ea075c0a887451eb2070c855877122ee489c49541518ee60a0a046c44100fa00147f681c1033a165c00681df04ea1dcc85592591fae054203ed0af000a3fb4793804100fa42c420d859500fe1c743f7817b011a42ac7eb90ad0636229cab7417b896242ba046c07d21621654793841b093600147f6804100fe1c9c40c84cb08b2275429483bf1e4e42c420d80051fda010403f871d247a36d480f8119106a1fbc2ca849b011a42b421e85030bd63cd41f185710ade0e240e68af4811b023415a4119800a3fb40e789a680fb3c9c00084a500fa13840028fed00821164239846d1f4a42ac20a819d090d01f60028fed1e4e01f4269846d215602b620a84fd02d6298a03ec0051fda3c9c020807d0e3a1fbc91e88351b6a407c05690ab1fae42b48c0852920964cac82640ad8b2645dc294855b014a00047ae8421215a2f442818571039a053c8544017800a3fb402084a5094e42bc856840909e100360028fed001a042c80f810d02310036858800d002e08bc0568f272262094c0bd806504b6429412b92d72141096e000827e82f7094c05380010512436c12d40ad801a0004b2780ad08b242c4856800d00b2005c1c780a500020f0421890b50542140c28490b3203e12bc0eb80f9054a05ea150d0b1002e00341c780ad08b201641e08431098e42d400280a70c8e429491a821f054a4bac2d389f715c902b685890ad000a3fb402380ad0e66206479c422f880208bc8564017801a42c40028fed008e0004857845d015a1cb43a28131002e3c9c15083f70a75)))) (q (q (ReplayFast.packedGroup 6 0xebc58084d314824d3c09592a3291e46da046c621237501f6581920b160900a696e800b0572521c006400b8016016c006800f1642573c583400b80b61884006800f005223c40058125148252dc0064029801e0b0c30680288017003402d82c30426002c17d80bd0af2244c28b8f8c80b728cc02d860d07ee181460d800f001a0b0c03e808d05f6172c10990811e6608942ed8000811b0bec0b5812511fe2c9a03ec05b0c1a0fdc30285cb1836084c1618431086610ac17d908121ce43b48748051272e0dc41c18fb30fe24f14a80405b9836003c161802985f643ba00bc5550aae0bca007c00d26ee56b417d9049058617dc5b48c1b1d5617dc59f86250d86226c3dc863327dd0036161934d042656ac005c2fb2101001e32f8fda800b01540af813e8003002c0068fa5002e00040358d488003001c00590b10b32003c857849f038202740028fed00b61fcc96a93ad248a49740ca8197209a023401490ab000e00147f6838d000236d480f40018002002c0068fa5005242ac02f80c304a6027c08d93a70bbe00ec9f183030632079496190a080b700a4855801700b6407c03e95b9011b002c85890ad0802003c857838724b2002c85880911e6901f6005800d1f4a00a4855805f013e001c85885990382156c00780051fda00043b981df03c606540cb82b70186121482690a504de09e408d93a727a227fc2a2405b8522002c00390b10b320704000805b214a01f49228773242901f60028fed021600a48558017000e3cdcadc90ac80b700147f6810b005242ac003800b216216640e08647056e42d40f182430ee642b49228f368053005c005800d1f4a001c8588599001e42bc0148d48802f001c00590b10b32003c857849f000a3fb41fb80172156013c1c2845b099620543f49532802f01f485683f7001600347d28007216216640e080051fda00042128f2700b6078400b407d87ee002c0068fa5000e42c42cc81c1001e42bc000838700fa42ac2818f350fea49643ba881502663b9a03ec00f215e0e1c003800b2162166424f845b0996205404892591e69005e0ca87d88027120c1a28fb48017002c855800f215e00147f68007002e413403e800f215e027400590ab000e127c0e0801301563c9c0028fed09fa0e141fb842911f242b203ec09d093e070400980ab1e4e412c03e4017821a065c2968f591212351a009c0070002004c00b8f27011a0244ad990ac8123140c003408d8852028200bc0130522001c00b8091011a028628190ac811b0fdc0028fed0002129c21390b51b6a009c80f808d01f10246005807b0121023600790af039e554c08c4013800a3fb400590ab009e003c85780131e4e023405090ad10be1d62050c4a707e62dd420b85d92169024679390ab000a02b47f6408d800a3fb400590ab009e001c1fb807f0e4620942cb907c8027003c857800b21560e1400380051fda004c1fb842926d642b2009c013203e02348528291001642ac0028fed0122043482680a1039e220c85683fb16e90246009901f011a42943c8907b01a6002c85580070382003c85780051fda000404890a119ae07a4854944f029e347c3ba80a1013e164c6a081de8123004c80f808d214a028c00790af000e127c0028fed0106347c0e78593209a065c625408d80020a5c14990a92142028c0a74013801e42bc00590ab000a3fb4003951b002e3c9c0978fa5101600147f6810b001e42bc24f83f70852004c8564017a35e1c8c00292791fd9002e00380051fda002c80f80172a3646bc391917d24f23c9a00bc50d028d002e005917d1e4e023482680a1039e01ac00790af000e127c0e0809d0002165c00b82512759023679380051fda003c85780070a5a4caa02dc0410a5601fa005c0051fda06540ce8f811f49001e00790af2166002c24e8497215a42c400395432155001e859800f215e002c24e90ad092e42c402d80051fda0234793804100fe1c8c3ba871f0fce1c7493f80d7092a000427e83850766116422f84431f4a449c04f904d03a614d407c80832142001c8528195209e4f9483d408da166003c857800b093a42b424b90b108521d5c855807d03ae56bc86e407d800a3fb427e800f215e407c0b2810b13ca02447d2405b87ee1d5c855841300b5002e859800b011a01f4858408d8016178c793808d22fa42aa046c00b07ee0fec20990ad00b72fb485a400b811a42a40df90b3001e42bc04e80051fda00040058f27008201fc992871f0e460a5c66b872b0eea429429a815100b6074c7d2859b209a09bc858819710024cbc855400b811a42a4859800f215e00147f680011cfa002c090829719ae429429a83e503a6075c83d904d02ca04340cb80b102e64dc485a90ab0b820e147ac83b70fda1d22058c0051fda42cc000808d2152002c0908cd70a6a074c8268197021a075c80f81bf2162166c4138139215602c4856400ba166003c85780051fda01b40058071203e42b40ba90b1016242ac27e845b026105d603890ad000a3fb4aa18429215613f44d44121a16612dc04690a9037e003c857809d000a3fb400087f325aa1fec3f4872b0ede05447d2809f00a604840ca8197018a413422c81d301f20a94852836303c6164c2cd808f2162459421790ad2a6a42aa090c1bf001e42bc04e92d50e561fec3b781511f4a1fcc3f493ad26b23b9c2c990a52162) (q (ReplayFast.packedGroup 6 0x4940508a2b04f20d1c37d86b50ce605940b5837f2096040444f8fc7064509e68c586fb201e05920e7c1cf03aa049458f82cd14561b5c1938b4d067a059417681452a5e2e5a050c0a11516075613c81d508061bec092918d14fe04840b5816505da412c2aa8bd70e62157c27e8f9883ab09e4092812b08061bec35a866f23160484459816505da1b5c2a7846717ae4b440ea82a30d1613b49a282c484f309e4590812b04f22a34050c125014109e613c83cb8a1e2c9213cc125025609e4050c0a1024109e62878a90839f2c541f28b3702562adc0e7850f1575073e13c83e5162a2cdc09586fb156e0f8c35a83df0d12073c55a949504f62acc1e58a9a87cb04940508a51080604940508a530a1e29521f1cb15024a3cac65d812b157e028452b4279a31630a48fd918b024a2964050c32f0df61ad4339918b04f258fc1bf816501420a8c080904b03aa008494f82c51b3a43cc95343df984e04ac55e40a18df602841bc43d19d6e0dea1ded29516a50e8e2fb8cfe868714bc4ec43118bee2f02164ca931506282454a426787462cf2128c3df25f908863618fe30f7257720c3c187195e2e5c1d8918e830f188434389cd16a6061c66686a10d62180465682510621061e5a98621195505c68e88b528287050c22c8623098e145c2b186950db6164c89d84e50d0214540b88ef91ae212ac32084e10b96040c6fa93010bfe1c920b8c195225e515c25b858f03a639540cb81991c5a1c3c708414387c60b240ca856307ca0fcc0b8822102860f9c44791450686334a0a1c62d0db6164c2a8845110a20f441de8675062a3c340c3913f0286143c693422182e20f8c35d895d0a1e223c5668d9682e3076c1f283f30c021a84164862d119616dc0ca83030d7605c4228844d045a1f3c11082350bd2108488086b111ea223c37d80a70f362b346508bef1836099a0b8c3e507e60ffc0b890a287ff180435086b10df634cc34086211aee327a1f9c5630d2a0fcc340862122750fce28a8b7a86871a0431083430a1e362a1f3c3e30d7620ac566952b1b6d0f962c9852105920f8c28b8bc1032a158c34a83e507ce223c8a28cd50d0218841a18bae87cf145c35d882b159a54ac6dc43e58c5a232c226937717a90f8e16485cb107a2a74447882b2a56143c6c481950db6164c2a8845107a219d478684b7008d0b261f285630d760b241f183e707e645144478acd1af631ec53443f3996631ec52743e78606158c34a83e7191247921f3c6bb111e2b340ed8d188593065428a82c887cb145c2878d6e87c72a742878d6c87a71d2c4a043cb8c520f4a1e2c6a1292d0f0e19888aa87771a142d188c70d860acc10187cd29d60a1a1dac56128a904865158121146e144c5164121878628cc47e8a2b1452189c50f8687076a0eec51a85af0be2170c35d86bd0d7e197c5088a39145e288c7ed855306561bcc4558120876b28cc1e18a290c4e1a042f5897714721aec420888f14563fbc427887d07960f141da43dd8d760f6642083cf911e4ec21e5c6bb143e28cc3508a35145a28842d793f90bda286c28591b2878728cc1e180bd146d0f162f5955487770ed451694990776004a1e1c3b5292a004c51683bb8a2228aa1dcc6bd24f90ede2888012876b28c4515850f14590ea627785692186286c44788451056469ca0943a39662076c540439796d6076c54a40b18d3202c21cac1bf26b102461988090871b0bdc61a438b8c5e2f9a1c0d30917c10dd608b92ec86e7112c1e24187806a061a18bc1d1062d0d9e1b99606868b36541bf43438d7a37b2192c5ed1eed0c763128ed8863716e41f343158b6e3382176c6f904ad0b062d783b11bf9095e35c95730b4a337421984c3276e008442c4013a8fe004c9218b808027289c1648d53284652ec599855b0582004c197833116ba095c7d04013a84652ec25485570026531a160cb3305822d246a9816d2096219c9db87cd05ee225c7268b5c85830b246a9832b248651fc2ab94c7284652ec25482c084f30bdc13c42c996662c6c1668a87124a2dcc7f2862116f50b06009818502fa4cda15acc8313750a860b889111e850a261ab832915e10a0e2f9964884ff188457142798df60de20f6c6bd0d861f3432c94e31e8615ac0f68c9284eb1a14312886884d709d43148209057209ac34287b3033a0b8a13ac2090c524c8a12dd4a90da652f212bcb7716b9024e4f280932a061722128c3af172d0906a09884510ba210c8aa862121c60d0c50d80ed2aba192a11bcdf9045f3bb41ff8ee4845742149814205943215e44b141e1a2d2333a0eecfe1143d073e1d885af0bda504c422835c82f715546b24177854a4e020bac2a723fe0a1a0b9c6f90d3e234caaf85a482a32abc17141478256303209fc6f122da19ea09ccc4920d104ce1a48a4482632c5457d8209167d04be9518bbe824323c4519411ba36e3e340ed92dc82331b64336831c81af1a0c3428c1e802706cc3e880ff0025034e069862127e1034e31094ff2766134c0698d2529ba159c37a855b1ad60cecabd888a81a71884061d4ff2c724eca058c3d90b661742056cc7d154902ae8278043261d0286b408164812302ec145408d8aaa4ed203ec5530f31016e21191f880530ae458c400f8016016c007800d0c424f0a005c00d00523e3496e800b0572016c310800f00fa2c1457c8621011a) (ReplayFast.packedGroup 6 0x13b48b49447202109be04a8099013625cc1258fe720b20c8475b859920b502ee0d480c10aa602ec26e80c10132026c03e84a109e2142c82c906d04e209bc15494f70dd5142e04c809b098e270c4c48f430f9a225c4ae89b289e3030427884c713860ce44c444f18132027404d90750c32416226ecfe70faa5382250c0990136265c4c286231d16255a05dc1a9017603044dc862300fa280c35d89a10132026c5a98f430f9a225c250893f0ab645144be44a18132026c1248e4b0d8506a625086c70de606a426e817f030602d405d83150c3a092429a88ac89bb06a425086f30342030412981950132027404b809b09ba064c278830f10063bbc4cb89c30a0326244da91dd1e850c3e04c809b0f860c3c4cf89f91e86263a187c7c323b6026404e809b1e0a14dc187899289e3000c06680cf01a2026404e89a11372280c4f78b530c4607b43418e41288e38a226ec1a909421bcc05d818107530c5412c438d8132027404b89f913d63bbc41791cc83530e3425086f31e76068405d86870352150c45691a30d56412c0b281208353137425086f3071a080c0d080b50176030404e8097272213c40d489c314160e6e7778681089906a604c81a9134626444f989e7067251f20d4c193230209c47f386c70d0e06a448f86a10b6e0e6c60583a90c0210d21d4d4f114cd06a610186930132026c0d483a90ac6265ca66898889e3030405a809502fa556c48f84f11346265c1d489a489e346249c884f117e2282a278d18917e202644c089d3290a27ca1d4c09d012e16bc2e383b1138e0ea44e544dd89421bcc1c68f3b016a02ec06082530d0e033406780d1012a02644d089b9140609fc4fe868109ba27bc0f68b5302fa556c48f83a913c513764d08099013606142a188ad16a6468c34492bc871b128437986c70182025404c809b097a0e344d08a0304fe27f45a986bb0d023fc225ec0b50176030403e817d0302092c8d0955b07962b1a1c6c4a1071a00dc22a91570c324ae4b20438d89421bcc79d8fe70d8e02ec06084bd2c820e344568be308ad0e3605a80c1071a05fc2298c6f230512f637982452772475489944a1834e1a1c1e1448784d21b620d1d575034506a64f3898d1366271c1d88a088347113c13484bd090e52642ab86f9298e0caca1184d10b4a06a40d181d3208a128421986b112ee1644337854114d906a62ab86f90b4a0cac26e81a92a023ed401088590943058c2508a1e89bb026404b809b09973e4430c8f9c897b1be40b7848791ca12f424344bf812e026c18e44bd865652ec2ad84bd097e262c4c38511131912fe25f899d132a14444cc44bf812e026c24f44bd8132027404d8939127a250c49b89350c3e1a743e594cd1062254470588e3128d12ce49a8697299912be18e862522bd128604b809b114a2284451849f8c3e12363e4848b835e0c72243c269298d1216a058e0a8903382c4148ed688eb4d14239c62f0496230a237cf75283a1e72233c7c70c3d113e0508926889b2024928444b927632fc49b440384d2285a03bc35f080601da221c6a5001d105e8a788732a3d100e2fb857906be100c221862723764f0c1d88203089a1af4225844f1482049420b8e191805105e329807d082e363a227cbcd00fa3162225c62723760ec4225444d94ca498a225c6bf1699110e05e86b2884715e444c8417849618bc19591a10bca586415980fd0e2a31dc19994ac8807484c9fa43bd877a2c921ffc0a3014a03a40758fd083c3078459243f395b2346c0ed8d7887cf041426d863114390f96aab828687c7357454f832087bf4b9414743cb80720e321d1c6c314be1ee41d193ed18f90e3631785bb04920c221bfc03b289657321bbc0a5089d0c26184861c868f2db454b81db176d0cf671186d8865b331c8a18db0864f07c49a142f7876240fa176c2a7262e0a1a170c1cf0279028605082f70241073e92a892882d7218c8fc8418814302848c58b2d0142287c5908b27039e05ac50d88930e2e028437d918d0bd61884861864b09720acc1c682a3964a143c58f416b8142156c2b1816b164909ee98992b284f312e446f80128143462c13c8b4504f22cfc13c8685039e0284310827b065a04c453d427b8df646342f586b50d121aecabf884106ed09e613c85930142462c63a862122d21aec5d4850f173909e60e780a10df646342f586b5231609e45dc82a3176509e620182cd04f21aec1518a9317323f94b1b827b15b90a8e35d862122d109e65d48b9d177e13a42d793ab1a522e4413d8b1284af3ca420a84092171073e37d81cf01423cac8c6918b04ae094c10982a319b2371c09782cd0c5209e2151c5eb139e2eea12bc257039e1a14795918b176a2f0c5d28b4117760a8c3108d7685471bec35a8f2b23162c3c337867316ae4d148ba8e8684f3398c8d242579e56095c31186250c4235ec79586fb0d6a09ec13c8a3e84af3cac8c58257178509e62aa82ec84af1aec0e780a11e56095c8b48cba84af073c05086fb231a17ac35a8f2b04ae100c54a81d505c22e3413d8b0e84af073c0508f2b22d2334a0eac68527bd073e0e78f2b18bd073e7958c6907961bec50f816b04ae462c79589670df61ad433786730a9e119c5eb92d105464d6cb4182c482d71bec795918d0b4a159c36b8d590866181a050c1d5172607548c58b9d0df6073c1bc81cf03aa))) (q (ReplayFast.packedGroup 6 0x25445f80630bba26140a1899c80c7025422780d50d76265c7968623100e018a0d1cc370c3d025606a81db0129064e34089aa812b035435d8003013a025c04a85dd11820e6c46a40958006035445e809511921f343d140d58c5e249c3438003089e026404b80d5117e268437c854f1db626140bfc9570c3e1f2c3b581239dae266206ac62f0d76249c06a83290bba048c4dc89fd0c4e1a0404e8097101e201c23483b1172d048e2a793b481ab000c22780d5117a26344aa869502fe0cec091417f8132025c4c58ed7119e1d8a06ac17f01a9060e76b8b9682ff000c458809901363d0c3e688970f961dac04b8ed7276225c206ac0990136257c34a92bc812b000c2278099013622f47a188be80e7153c13493b480c70f244ab4003924e113c0d18095121e018c0398cbf0006035435e8099013a24c44ac895b0c56121206ac06300e6000c4838685197e1af41818099013a382c418886901aa188c22540d58c562402039c915000623dc04a890f2722025c04d8073019e25444b58685095d01ce04c809d130624d40398952819f0cec04c809d1e0a4a5ca82409580c60cac343817f00c6000c1b988f7012a2e5c501894912fa1a0c5fd82b918fd025604a8951126224ec35d8685019d025604e809701360254312831d0f42202477789c312b21a149c34095812e026c245407384ea20c4782406380e6018c001809d012e026c1ab809501aa24dc4c9896d067643547e282b921e20a7c96940d58006018c04a8099012e026c06a895113060cd4246958281ab000c03180950132026c7a187cd112e03544be895d12e9035604c809b1e861f3444b87c9035e12fc4a4942f1285025604c8985134a26844b788670f9a225c370899c80e70264039855b012a03544c2896f10ce4afc8a240d5800601cc2ad809501aa060c47740d58132026c259893681a3026c3cd831c812b000c03180d080e7018c00180d1013618640398063012a26141ab896d0676435a04ac00300c601cc04d80d50132064c34a94cd0129064e4ce8063000601cc06a81838672064a06ac099013624e449b84b312a101ce03180030306035403989490ac6250a039c00300c6060c06a807316a6158c4c6407380c6000c039800300c6060c06a85610132026c18687c9100e064c4cf84511e5a265a0c9c09901360c343e481af012e0c7206ac099012e026c4d2895101aa264a0c1c063000607b4496856300e5048e4b7833912d90356246830c81a3025c04d89a512a2264c24f896a80e7026404b809b1342280c5a98949091a3d0a031c0030132026c031807301a2186482d8f830132026c7f394c120b241442cc89a105722522068c07300c6000c30c86ef013602648298f83298241441b18939130a02564ab86251d1501ce031844927764cfc0e8835480c71bcc001868700c601cc04e8099012a1bbc83b85971229025600180630132027404a906b298241741b188f6812b000c03186f30d0e01ce0d281a7090d018e34f8687013a025c04d8faf1f3a018c9dd89bd0c22185c7b040638d3e025c04e809b1f5e3e7434391c12b1a07f434d8fcf0c660bac92d8fcb1f16143448540038d0e027404b809b000603440318073012a3ebc7ce80d52776536418b8123110903560018097013a02540318f9d06b63f1406881931f1601cc7e7850503d90256258807300c6034400186870c323e0c04a869f15aa4eec18b839c812b3e0c04b809b06b63ea406a88d92572025206ac09b012e3e0c0c98f871f6246047d6850d03d902568ab8037022a3c5c22b40738006026404b809b00e6074c265407381a251b2031c18300c605f46ce4063830636740c18cbf00c60c64a5088d880c7091c0c18063049a0a9446c40638302000c0c18687139a01cc750964d00c60352039c09503021354039855908da0f9c97d40738c5a025403989328307000c06881830bca185461241838006025c04e809b04963eba068c0030662154c9f483310d0e03440bfc6f3080503462a98003066206cc0d4945701ca154c3178183000602540bf94c501a21864198828d256606da068d4c508aa18bc2a983310d0e06dc09b88ad07be09248c180d1051905fe198800302fe18bc5e48553012a027404b809b0a863ebc7e28fcf04924d8c0f6830f04de22ba187c09d012e14147c541ed933a27ac19c898c83530254001855303da0cc40d4826f826e06da0f6c62f030605fc198831503da00ec1ef8249054a31bc03341ed83060c540bf80392ab62b120d4c1830aa6000c19881b7256618bc147838b058d03463508f6e80070cc434380030de6100c06880c10352026404d826f03da26d44c7933912c107b604c809d0d7a07b4705426f8132026c4d7898b2672256a0f6c681106207b4a1a895883db20cc3e688310d02187ca1a89888353034404c809d132227cc4b2861f0f9620c470589d281a3000c0d480b50662025406640cf889a3cb2066c24b06420d4c63b40bb8c3e25aa03cc9850c3e255a001c0c104a6033406780d10132027404d80bb00f2000c13789a1137227bc5a986231e8607b43e586511d3909be04c809d012e026c18788031dde14044cb407994060e344e14003866206a405d9391016a030413789b90c4603044dc80b50662065400180950132026c78f89730796092c33b82d700f227f41909055268a25f459283b10562) (q (ReplayFast.packedGroup 6 0xd7c06140cf85e6080c06783170c660d7c36d83f700da1af4352867f280e56b41d18c651fc20c3218bc35f29fd0c561529438861f544415f85812a910c363118cb086172c7c181c50f16410bae34c87e2856b0cac9da425f8656160a120c1bf052e0e543ba82408007000c12f42a9800637fa150c0031cd50a7e001922284ef000c99242758006480a137c003140109a600190fa849b000c831424980061c2a00dc0030035091e00187008483000c39d421580061c320fec0030e0d07b625b86ef04ed05860b08a3683874c2417641af814218120d4cd3f2c4e34aa0c1c6db0305069e2c08566834b01b45cf85111729060e03683f728f22ec20bfc0a1213d001e3608006815f3624575812b240101b65d880af00da050c591817f0306330447d41838d7e2d442bc8621198217dc3538781074215d410188750e2e21bc4228ee10c66108c69a8d1714ea34820bfcd890a2636820a1c35f175504e61a59611012f0d2c04b8633056901b65d8806d175d02be5d88b2300da2ebc5d58621284e46b2042c32919f101b6591801300da0d843798977078a17ac5ca8bab16762eb431082cd1a523f0c5848203015e1afc0428b510c764e042f240af8be23f945c38ad5151d021635f91a116a101b60508b648013202c7e0814301c203940818101224243bc0d281a7010a060c0ac817f000640cc0de806d0b363f040d4819502721d843cb8529223a125c22e80090ee24b5415b8f1880131ff43958445001202ba0d4c1bd0aca012c8a0910e8307050c0d38085034a0404081880b1ffe060c9e48fc11ffe1e5439787752242166c77381c122461d5c3cb910f081a318a0d3d139034b445c0a181032242068e2008012830743bc7e0817f84a6098410a92d7211d050e047853b00aa443c7ff817f2246050c88b83830385050e04780551ffe14ec012880b2792050c8da417f811e00940bf83f5222d05fe29d910f02e30fec0094143892a443c7e084ad094e4474890966d070a2154099c7290fc2111a091c3df2aed035615480a32b61034634f8cec819f238c67b40bb82e22c9205ccac316550276254967281370cbc1a4817d026606c40d9831f21ee583a04cc191031e00841f1409786960cbc37b89d104964dfc05a832103a631da04ac003048102367f289c525ed01ce2db822c80c71a0c361400380e621bc00188eb0d221a9c2f9891f0c6624b403188eb00e60f3a03cc0b9061501ce03989d300e601e404a89ae80e701e4046882b0006026404e8e0b012e01cc05e89f280e717743e28003017a01ca04bc09d013220ac70587c50eca018c1b08097136a256430f8ed7131201f44604095817a000a046c907011a24ec498809d013220ac70589470f8a1d9404b861f1dae24dc1b988b4811b025c068806280f31e6c0318097013601e4046831d1299023604e80991056274c70584590f8a0254101808c812b018c1b0800305e627cc03e8072811b1ec44b293ed130101e64028079120d018e001806306be246a03cc09d012e189c7a6407392ca187c4c8406392ae25bc039893900c6268a039c9a3000625bc3488099013a15e42fb86a710de1f14415807900fa267c29b84ef1339018e04b809b08dd000e001844f11ed000e00188e1012e026c031848b0ed1018e0bf8099012e241c76b88e4800701cc001844f00c6255c45c81db1649018e046807300c6113c04a8b9703b6266204ac099012e3b5c04a876712f2475ca9440958132027404b8480811b01cc00188d101762312039c099013a01cc3b3876323ae476c0468063000623344b089cb02563e4c4bc407380c6000c04c8097012a01cc46689611dae272a04ac003089e026404b88bf0246255a039c0031162026404e8073011b382c29b84ef138d01ce48388330f9a476c35e807304d2249c3438099012e026c3418ed712a6453c4aa83291be248744ac407380c6000c04c809d012e01cc4fc88db13b6382c419876d028501ce039808d012a018c5cb89ef0132027404b8e0b10661db476b8b24811b0254031844f0132027404b808d133e033c70588330eda3b5c4ab40cf889e2662046c09500c64e440c180d5138e060c06a8099013a026c3418e0b09d620cc8ed82a10eda033c90e808c8307249c31786f900c6026404b89cb030615544da8623252625820c1c063124e1a1c76d898f12c204ac23340d58132428a046c62f124e026404b808d01aa3b5c4ac40d58c5e249c04689ae819f0ca44c64095812a20c4067409580c6000c04a88cc819f000c45d844f117e22549d840958132027429c88c880e7018c001844f00e622fc46d88cd019e22ea039c44f00e6076c4d2407383b6018c2278099013a025c4ab899f1e0a20cc3b6812280c7018c039896b00e6238c06a8b2480e7113c04c809702fe025403989991dae04ac8bd407382fe076c03988e3012a05fc04c809703461edc3b581828347238ca948b9680e705fc031844f134a076c0398a02812b018c0d180731406276c28789ea80e702540318993065201cc49341a391c625f44b8850f12e905fe00188b0812b018c001809511b6238c46888c5000602ee28788c8812b025404c80970176238c59281a3172d02ee0318099012e276c05d87cb0ed6050e76b896a8177018c05d409583b6025206ac95b0a1e257a04ac003089e026404b817f117d018e001844f01aa) (ReplayFast.packedGroup 6 0x199c336866b062e3b3c10f95c70505081609080cf0da200b43628d58819f00342e582a5005a0d8409083f70d9e1b141b582eb0b26575cb1d96390b4a0b14ad1959d0866109c04e81d70372058c1e587a7019e08146ef8deb1bca37646ed829d03ce2702102d33d0749033e7248e331cb23994087896880734ecc6d6402d854a0c34163400d819e00e4006802d040a3b4415280f904da56a2102c00d0535033e01c8687001a4ae417f80630d9e1b44362837903b20744102831712060f3426980ce85371a1c17f426d801a00b41f584ab27a500e60068687146d00b634386cf0d8a0414b23400d801a00b401c40738bd256b201cc2a5058a0a6c33486cd054a4d74136800d0cce19b436886870cd656b431a86330bd25444b41822925360a9c902861d004600e4af582a100e60ad42be8d0e85431a1c80d8b9b1b1a115c15094f3063204ac19e42b599d63c3416842a18d9e0a0c443963a85374d74136800d07ee1b3c14d84b7056a3bfc150963b0c720a0a14dc27504a63bb433482a50cce19b4a8882d32d06460c2e585e9054e481475281e505c60b9476e829b060a08fc72b879303a6412c92c8eff224a391a172c36b1da10b8e3438b5885a706e41b086670d8a1b6ca8486330de23b7411881d303ae0b92136c2d319ee4d7436786690da21b143669639068a16942bd821106ce15f44a7826d06110b4e006802d8202041421e400d854a00b495c8be301f2575c67b82a5005a4ae45f180f92bae59a444183f701fa0b4c18d956f04064c4c13686331c9e515c0068df91c2e3bf47528e911dfe01acac3829900061c72006c00d0d760c72006c6872036003495c86690d9a0a9415986cf0da21b1433e866b16da0d0c5ac8119066645c41b28f570fb628ec3d88aef169e0b8a1a1c68723a21f743dc81931b910c6e343800d0da21b3430c828c85a71b3c34386cd05a6123c7ab402d8cd21b3415286cf0cda1b44362868705d6575cb1d96392b4a40dc44184290b4a5674af0831b2d06156c04e81d70612058c016826d054e04940d982f31b1a0cf46fc8edd1c8e2784748433d8d0e406c5ac831923fa2eba18bc6cf0da21b14335837903b2074418b8ece863f065c72b431d8d0e36c46cf850f1b850c663438a96862f151c14142e59c8e395c74882e5053a1d4a186d5d705d71a1c67642d38d9e1b342478687001a094c169901b17360bac1868df31de2384c22f814722610c3634384c7176d0bae3438b8e85a737e477e8ef70583456c70b42b581ea020a150c6690cce19b433584532b8d0a0e3438470840b1b3c36886c50d0e1b3409e820484eb1a1c61d42498d0e56b2122d5ab1c350816102833c83933bf46fc80132c0247e42088ee482df091415292fe825b155c15a40d38d2642fcabf8acd24fa44ec429885d039a174c325829d04e9034634283dc819b098415d40b585aa5022057c32b013e02d4066817d18ed018e0318cf681172c942518b5280db16bc17540638186018c03683312322022c37a8557078618cc35280af0c0651ba045c6330d4a022c057c557049101b647186db01a201b428f80ae81a31af406888fb0d1e1a44a28921317bd0346057863b00c6144c4f4958529fd02be0618b6101a21a3c0578c072c921a943198342815f238c05e85f70cfe1a9c057886e81a3300462b92131b0502be42286db17ee210435e865b1b1201b41d68d68815b3eac10a40638d4a18cc03195ad0af2501c47186a50cfe1a9c43880af18e2564c0568c4e815f15e44719407059a3f8405782030d7a0bcc0698a5e80c715e49f840178cce1a7c9bb80d111c61bd400b806302de0a0c061812d061a0c546328c3110fa1f0c2898c21187a30bc55581c8825b0a0c06180d111c6018c0b780170d461a24b3893610be6297c35e812d187d0a0e34f8063165505be031816f0d3e2caa056d377015a034c05e86a718e221c4ae5416f81a21bd40b78016825b31cc1418bce80c7005c06886f500c604b40b7c16f123104b6031801701a2238c34f93770d461a2436d851f0a2601b45d286bd09d60b0409685ef2b9e17c45fc412d8a26303c662953721f20b34532916910fa16cc2da85cd025a04a43dd82a08583018c00b85130186034437a8667061a0c542bc8ae71a4a3314680812b05a5092631d95a480c70c6403192430a22005a031c69f16860c7400b80d111c61b6c1fb806d06321a7c6c686a317821bd4344866700c615542738cd122323d2c63b4063859a1af49bb8f57062e0b045038d3d21f2018c8d288691fca16cc2da87df0f721f34096812910622bcc12493ed0aae0f0c91985a5182a156c486837d0a650b0635e85ed05810c5e7ab83171af90c7606888e30db60fdc03686bd0d3e36343518bc1002e1a24b1c95ad1eae0c741668bbd05822e3a18ec69f16850c6634f8ba6862f0b344a540178d3e005c5cd43158aae0f0a00bc0d10dea199c00b85790aae0f0c18a8bf3248617ec6234315862a034437a85790aae199c1e18bf711c61a2436d83f7062e44ac0364017862a034437a88e30cce32e462e8d890d7a0c5c7f08a6504062fdc00b83c305e50c5e351869f06850c5605e8b98861b19cc3768e86857b132400940dfa3d2477c00840c386be030c9d940cfa6260842061c0c3057a030c2bd80cf0dee0d3c98d80de819f1bdc19783151c025224b0440c3819e))))) (q (q (q (ReplayFast.packedGroup 6 0x11646f78dd5093a012413081bf247d0336009800d082a102476f8eb1077e11fc22c8e0904c221e203dcddd081239a2016c015005a1a1c213860c805b37e410f84212bce0bac73a8043001a3af41fb807f0e4a1eb439188250eea3b7436786d10d8a1b342c984d3005a332427e852705e606540a9402d824a010c0068ebd1dba1b44362837b00f5006601686c500321b3c2d240ab81563a9200cc6c50cce00b43788019010735c45ed40198d8a199c01686f1002a003436886cd01060a3c7f3801881071b14333802d0de21b3c36886cd019a020c5358118810703343628667005a1bc433486870d9a29b4373846d0106004c30183f1046d020e33486c50cce00b437880cd0d9a29b47f38459002a00341fb80831bf23af473a8e1701b723a426040cd88b200b400a800d0d0e125425384cd0026180c1368df91d7a39d476e8eff007e09840358297039a48fa016c00d01063af46fc80151cea3b7401680310da21b14343837b019a036c39287ad242e094c00740db80fe0fdc06d40cd837e003475e82971dda08bc03f82770e4a12743d68ef70ebe186475240838d0e181203dc687052e06fc1b1815303c62d8406681950b26147403d8dbf07e613ec2de93aa80f73b4c7038153242e065412992f080630a846f380511bb900b6343858b005a10b4301402d802a39d476e8eed005737e4021800d1d7a0a5c36786d10d8a1b340df802b093a3bdcaf5838f08da385c4bf814d199100ae6fc840904ed00560188014803319a43668aec802b00b41028015024a058c08a401581061a1cad681150106009c03d83f7005a003436786c50d0e05d42f3801902b600546f08e391cf2278475680450b4a037c75d4015822a00b403d83f7010605d42f3801902b6172c01386cf0d8a1a1c00a8dd9005601142d28df701bf00e42cb85050bee369a015cddf1bb2003436886c50d0e37941bd8c4305d200ac5b08513194d011636786c505620764ad181ec802b0454016807b07ee020c0ba85e70032056c2e5802704064c0438e872524561eb410980450b5a003436886cd051639dc71b80ff2bde27840de80151d2e4c4475b85051d4501161298027001a1b3c36886c50d0e1b3411a829304720a2c15d8dcd01fe0d8c3218e811d6e1694034818c8033172c00686cf0da21a1c3668dd71b9638847128e1d25f2011414a871d0e3e48ac39587e70472088c70f81e5003207748f480df0c3206dc71584910f16117ca9f9021076615e4aa08c5283bb094c13880110f16186471541758bd605d20a2c5cb2b59045614d802c82270bf453b408380f60fdc01682030d9e1b4436286870d9a020c21395e71bf201140a28cc900fe1c7438f8725247a1cac3d6827b2566044c08a8e471cae48b40ee8a3684f7003475e95c31d220a5413d8361279e0aea13dd23d001a3af40ad8e472b863a444f08edd037a09ec0a48f6d0212395c97681a1205a065470b8f651d4909ee2828e0f1dfd05160a2807b010600b421395e7024a37e413d874302c6412c18f427b82160814723414580f6020caf384fd04061a1c5378a372bee287a041c07b0106051421d41af9486084a0bac6690cce4dec2f44145805a1a1c0ba82ff005a06bc0a28162835f4c4c1099257001a1b3c36886c50d0e1b343d392ed07be07cc46c84ab01fe13842d28eb71b0105d6343802d0c0a172c10982532626495c00686cf0da21b1436681752b861e9c97681af1c6a0f7c0f988d91c7212ac3d480ff09c216941b18eb71c7505d6343802d0c0a172c1098253001a1b4436286cd04f6388417d836106f61ea40ba8e1c84f71a1c0169313001a1b44362827b06020a24942837a85131a1c71e84fd14e20d7c537427b805a058c102d313001a1b44362868705f65a041bd408380f60fdc01686871bd6379c6fc8383262618142e580831bb206bc6eb8c670a0621646fb41af82b609ea041d3130426003436886cd0a12319c1f08dd70fea1e9c97691af07be3db40d08dda80f7004caff829d094e253c8da402d805a3b04018c065001a1b443668213129e085c1e3847f07bd00b6101800d0d0e084c7548de3008a00b4768860d0c0a109c1fb85cb1d8631b4000807f2aa21c7424e922b1d8e08e430c8e94805b00b40068ea90c861a1c80d95ad25c6374401884d300f62ef45cd83b1171d01ee34395ad0cda1b4403194150c6e2ab498582891d7d00c633686d10d0e231c018806300ee2ab45aa40319ec62d0a016d3c7001b06bc00686870c1a0034016807b205637e2016c07b001a19a4333802d040a510c6fc8025230d00b603d802d001a199c34390e10c123bb46fc880b0062020c2558d1f25724c6c1879182850715ecad5407b8506003403d95ff043f004cac582b480f7003414187970d9e1b3403d821f109501ee102800d00f6004c1df8418858b183477e4283801a57fc0068013050610247764283801a107c009422f80f60a0c11742b5883e105477242a1808a010c733426d84da4cbc14ec23705070a0c7888dea85070ff42058de684db385c704840b1ba9087ea078488840b0034aff41af801a033e34392e28063004c36786cd1dfa37e41fc8ee5077e2f748b7805915910036006802d803e028c018809f141a4612006c00d2116033c01681af0019033e016800d0d9e1b440678205020210ccb1d8d870da21b141bc81ed0cd2) (q (ReplayFast.packedGroup 6 0x181477e800d1d7a1914752801903d600ac101802d17822ef4728884d0f721a1c595800d1d7a51bc1b091d10e7100b634386052b5a3a9400c887324be4a3c7f08b268057006400686d10d0e1b3473a828707de56ac1af800e802b003436886870d9a087400a86052b5a08cc00c802b1cea0a1cad58b0f0d1a2c32015c00d0da21b340f881ae8033094c109800d1d7a39d412a8ea4802b005401580150bce01ac00c800b005901ae005868707ee1834b00402d8d0e003c10985cb0bb63bf477682751cea1264108804308b2426428b89ec8033005400c802b8bb637e200cc0150032176c7764019802a172c005800d0da21b342ed8efd2c02004c21c802b051e39d4af5804300fe3bdc9ab9326802b003400a8de100163ae420e80130bd6179c21e40158bd6172c00580150c8e179c774840b002610e400c802b80ca4dd200cc00d0da21a1c3668e7100861e7c77895eb1c260a3c13090492b55005600586471be5002e00a800b003200ac01680308057002c00c8015001a00ac72e8eaf008b1704018c6872c4100ae00580450032005401883f70d0e01fc38e922b005656b42e58ced09a601ac5de8b9b171e0ec473395f11d0501ae343821105f60462015c0450032556401540498bda0c4201fc4fd248d00660228421009201ec0668015007e002c2f580450842576c03d804900320abc1fb802700d6010c03f80ab0e461dd4051409d8952027468484e08147065407f95f32a7a3b5462d8eea80d7065407f806b08420abc1fb80271cd2127498082410e4639943ba8c5b2a7a39ca01fc0a300f6012400a800b008a108406680cf1cd2380c01f80aa819f1b3400686d1051e235c1fb8687008601fc38f872b015638241309389032a58941798ab91c4d02ae34380aa819b0054005800d0d0e3ac472e8043015705143cf40a380f6012400a800b008a108400c82af07ee009c2f5800d0d0e1164269847f2cde06e40518eb11cba010c3cf80398bda00e2051c0a31cd2380c24e803f04ee1e7c3ac82970b96140c73284bb1ce5028e021807f0e3a1c7c3f0872b0982382424e8387088d01ee024804507ee0054006807b08b211b423f8e6d1d6a036c706407b8092005400580450842006415783f7004e17ac03d80ff2bb657ac0ca8e6d008601fc39187750956138407c85930372077a03dc049002a01141fb807b002a0bcc366800d0da20a3c34380a32b56380a051c01505e61a1c054407b801a065403d8e6d1d6a38341d292cd271101ee36786d1071e25fc0db4049802a01142108019055e1b3c36880491bde0e3caf5846d12fe06dc03d40498092002c0068de1008a108425580270bd61b3c36280a301fe576c99784e101f2065412985930b4a3e3c0ec8de48147012402284211bd600546ee800d1bc20fdc00586871baa01ec0ca93890e5a49640a2958880f737740068de11baa098436686d1051e235c343962505e62ae46eb4049808a10846f58387093a00546ee800d1bc2116423f8dd502661302022c0cf001500b66ee85c11bcd00ae124800a8033002c2f586690cce1a1c039400b805a002c26882ea801701240168019002a033405580a3085a00c400583f700fe1c743f7922b022a0fdc006802b1d6239e4757838300f500ae1fb95f100563a0cac48fd71d1201147474119801a000473095f11d51002e00a802d0032012406680ab014610b4018800b03f248da005c00b0e3a27d2005c00d0da21b3414382ad085a0fdc3f7811500163a6474d8fd72b123a8c74f81d9014a45640f6411587ee39a473395891fae39b47398045814a0112005c7ef00d60fdc00681e900163ac4757838325ea091c28481092d0238e2005c3f70d0e0a4c12a807f0e4a1eb415d83610015028e1fb800d1d7a39d402180a281570334024802d07ee006400a800d084e108475e8e750062028e03f871d0e3e48f4915872b2be23a4405582ad1cea003475e86d10d9a07e405180ff051e385c81193890332395a051c0a318b613b41b78eff1c8e4b2c72b40df9cea003475e86d10d0e1b341478e17001e56ac2bd8459098103362e580190d9e0bac8ba84bb269501263438df9226a00b46fc84271bd610b46f380151bba00346f080190092377c15887f707ee4bd4ac48fd72c4637bc6fb84d903b24922024c02d002a377400686d10d0e1b3417584d31bc60a9c143828305f500b600a86870c1a37e473a821f019900ae0068eb12be23a1200cc0190b960054016804907ee00ac6ee8e751cd210b4018807f0e3a1fbc91595891cda176c72c82390c32396a015c02b009237e42168de7003200b46f5800d1bc20fdc2e584b90da21b142ed8ddf2be21e343fc8fd72b124bd46fb8def0a12141cb1180a51bb2134c26c81d715ba0dec31f84e5188606a2015c04907ee00b400686d10d8a1a1c021802b1d623b5403f87250f5a0dec93a800a8057012406f842d00563b7206fc043003200b402483f70b96003421d80df1d5e01fc38e922b2be2176c74140df8706037c02183f70b9600344fa871d0fde48ac03d85db1cf1037e1c1804307ee172c25c807f0e3a1fbc9158fd72b120f8428485072c46134c26c8add09ca01ec2ed800d0da21b147408e891d1e38d405281d70c7e0dec1b18b6e80f7079c4f84049805a0054009807b002600340668de11bca37ac14b807107f6379c1df846d08fe) (ReplayFast.packedGroup 6 0x5403194150056018c47f8579002a2b2a015c579164d005600a85790d222fd4015802d007239340ed888f11221ec43e287bf18362ecc12980311c1e43ac20b8b54807315e45fa802b03b6156c5d9833b0d224ea4018c6a525c6159c26982f304064fb480d402d8d2232a2015c5791525005619d8014804f4ea416f40158be60d62006c5f3001a21cc646400d89461f3444b8888801700ac00586cd0da200c41098057042e07cc933815f001a0f7c3a7803d005a00542158e3f08661b1436785a5004e1a1c77d8e451b4d005600a803d001600ac36686d10062084c02b821703e6499c0af800d07be1d3c36786c51992391cae98efe802b002c018802d0cce00f436286cf0b4a4dec01386690d0e17ac00a84290bd200e45e0403d801600ac36686d10062084c02b821703e6499c0af806b005900c601e802d004e002c3438031008a10ac21295f91dc9011601e8125004e00ac34380451432103c005868724aa53f41804045807a319c01381b5024a00b4015800b001a1b3c36886c50d0e1b340ae80892c5a56acb11828f050e16ac26985a505560274398403180be00f401680270056002c018842f008a01ce0ae8154808b319c092962d008a3b7c2848e3c8063017c2f5802d086a002c36786c50061017e01e802d004e002c214842500be00340228e5d0c8e39c202fc00d1d5e191c77140458d0e13f42e08d98807b00b4005803d0866005600a82ea807b002c36786d1007a0b84366800d0da2011414780270d0e0912022c03d24aa002a01ec0270056002c36786d10d8a1a1c366815f1c3633245de85c11c4a00c6abe82ea805b002c00686d10d9a00c4b2c802c806357f4005402d8016202c005802b005a057c00980270d9e1b4434381b7006200f40228e03033a45246334045804e1a1cad5403d801a386c7108261002100c6009868718121444608402d804e00ac005800d0d9e1b4434386cd0c162794b29828f143200f4122402780c600c42ad8027005a3f2402f80451119017e0188027024a017c035c00b011200ac0ae800d0da21b143438a3d01020f4202fc0270026146463340278056002c36786d10d8a1a1c36680270026017c0af85fd0c1a332202fc00b0d9e1b44366860b2ca6024c1794027804e044c01540278056017c01e80310016003436886c50d0e0574044806b004e3adc1bd8a3c80d700ac02f803d0062156c031800b0d9e1b4436286cd19923f2421985ab1a45017e018802b0016003436886c50d0e24841bd804502ba057c51e404580161b3c36881ce806300c4175403d8016057c09e40318d9e1b142d2402b85d6005400586690cce1a1c015843308523b44039800b005610cc768842f1d824dec0228e6080571a1c2304023881a004a00cc4b51cdd005636786c50b55002e00a800d0d0e00642e5802b001637847498e79047248ac38e930107ee4a043068ebc80171a1c01580190b960054005800d0da21b3403582131486079401e80231d1a57bc915871d26020fdc94082c48047017c00986470d9a0034368821314860794011828b129e4c4c2e593010e3a48acaf7803080bf1a1c1fb860d2b9100f601586cd001a1b4403582131486079414586870032172c00a800b1be6377c32395ef1bf21e3430685d90ff20fdc03f403187ee3a442e580311d06546438e87ef06e217647424031a3d657acb158e851d12030499381410ff2387439394d4805700ac96d800b03e6085c0328061007a084c1298019002a1a1c018805f1be637546f3864707aa37e460285d91bd5017e36686cf0926017c7098ee31c5e0eac1fb819d0455017e2e5864700be3b9474185770bb23b7a02fc5cb2a321c7438f87ef0e560dc41ea8e170bb23822018c00d1d7237847028eaf016e5462015c0190b960054005800d0cd2199c36886870d9a01ac75c8de11cba39e402181e7006217a40158ebd04a60a3c971928120860fbc1f4871d0bee17049158b9b174e3abc111805f01b20f1c22c850f192d00c6006806b1cba005473c8de10086002c6e78eb90d0e00642e585eb0c1a00c41fb8253074a08941f7871d0e3e18843f7877b041a512416685d917363ac484c837110f61a7427483891bf901ae34380150032172c005800d0da21b3403d806b1be6377c32395f11bf21e3430680310bb21fe41fb828f00ff37acac483712c6501ae00c8687002a01ec2e5800b001a1b44366806b1d1a191c748860d006217641fb828f1d0a0e9438e87ef264e0dc474495eb1d0501ae00c868700f6010c2e5800b2be21e14915872b0e3a01fc1fb928100d6183477e80df2a32503c772407b8b9600540058ddd1cb239c42bb86471cd2176473a40318032172c343860d07ee00c42f58015001a58dc03d8de11cba39e4112942d2b5501ee2f585cb00f6377472c85770bb239a203dc6872b56018c09783591f920a5c24d81cd04de377c021827680630054005800d1be63a3403d8eb8805700642e5801500161a1c01592810062191c6f98e8d00f739c41ed95f080631a1c0068e5d2b5600b62fb80308057005400c800d0b96002c75e8efd1d2239d413a95f100c649ec09783591f92126c1344019802a002c00686870c0a56b46fc8ebd1dfa3a4414a81c907ee006430c8ef7005639d41d2872528de1eb41b082bb04a609d42bd963919ed00ae10992db04a60b0200cc6872b5a))) (q (ReplayFast.packedGroup 6 0x1a44353886f10da21dc42287c50f761f7c0178cf1082e50449f0402f996e1a44017912b0061028e2bc809100c618bc1ff867f0c4e036c01780310d7a03642fb80a281b7036406d85f70d7e189c33f80a3a542028a06dcb4d01b3189c1d885f72375032e3188329049600ac5214099a4ae5832048c35f088501fe15b833680fb322468e40739c3200c202cc18104960ea412c80910b6e559201bc68510f900be0c28553049601f4b07825b069a409a00fc0af0bc90066318855501b1004688691090a5a4182002c69f0df202848c58005003e00dc1c88393002245f400c85570b3a589409f802e803325dc002801102fe45f400f869f022a00dc88c815702c610b4b12847d0259004600f80370022462c0508005034e055c4719423031e25dc00c80310d7a1be4a6e9625019600bc218801300b225dc2f580a1231229f4a338a8480b32bf42008f9a803f004400280190df2007c0399423034e53741e080cb00b2041a039c01f000a01cc2c0807f17ba055a03fc00502fe45f400f8b7d02c501ce002917d003e462c050869f0df24bbc0b985a506a615548e5950d0349007e8c58977000a004421681a70862508ca4a818c802300141218976800b462c03f800512ee1be4a3c83c50022109c0d394232c2e00dc012815701e10046a3c8019000a238c07284d30021007696e8b3116d22c64a318b6a80232ff407284b912ee17ac0189189077100164bb846512ee001421984c30206007c37c80111ebe446431d80f8802312ac0d54005803a028400c82c3000a02640718012800b462c4bb801901424b74ab991890df253742ab85670ab6001447180372ac601cca8085eb00621af41618bfd0132036c008816d28ce4624a0c8fd28133462c05082f90df25374ab986d70aae159c00288e3006e558c03980192a02462c0d3815f2cfa004429a8191013101ce00c95012316028400e807301f9001605080190ace15fc2ad95730aae1be4a6e95012316069c00e88e300621a7cae08157000a004456d91b701fa11040ba8531059620b48eb82dd14fd004637c94dd003a25dc2f580a10032238c01886bd15fa3e64473918925ba041400884fd28ce2c12082c46328ce2c0a07ec2c3236e045c07e90872136041480e41178586420c8499017020b14245f240fda36e3e8c54440e381c6425c1fd909a81c71004206909281b7057c48b401d8426006637c80db0142462c00c801d013e053c066401d81b64c4c4a788e30d3e038c8cd801c81c7036c8c580fd0b024c4c0ab80e3014200ba07ec0190956038c06d918b01421a7c37c92ef267e169413e86d30dae0f7c93087a728f21364276802e803303f406d8977129e006207ec0e301ca036c032821711c61a7c0a940e59eb610dc00940e381b6238c34f805702a6085a06dc0db01c603f40828101057e039407086f92316523ca6e8117078a047cb0b818c823f462c01b91930349045e08390e12282056a083c0132ae61be4a6e8f5b2396470cae08157080a058c50a40e381b60a9405082c681b7036c0cc828501c64d2c2c0853481c7036c0cc86f90e1218cc07184d90c0e25da071c10701b7462c05080e30da61b5c1438219029e069c06d81a90afe159a06dc0a123160864071814f034e1b4c36b82870d3e036c0ab811d023e185c05540db8432038c2aa85570e620674050918b029e02cc01785672316069c398869f2c52464c08b8263031a004c06d815483530aac07c414f8aae1554398869f01fe1cf42ce92ef029e00ba0ced4990c7a0efc6b1815ba932004c4bb85d91eb5038e37c800b01c505365d28ba3170a17c45c940e38432238c9a585810afe056c071819d029a004c37c949528c216048c580a10e62031401081a582ae00ba0cec3291efd056e07c80ff2ae5053637c814d1f0216aa0a6c17f04321a7c1fb934b0afe05344bb881f0df2238ca12880b0b02462c12980310b263d6c12b953101fe14d407c81a5024a056c14881a91e1e06741fd8f511e363c4c24e810f0a1209320cec3d31e9e06741588c9883531af420a840921b2424c837903b26ce010c128825d22d10696148859302c6055c08481a5082a1024802909320de065c94641a5834a3c2c78e8f4f09fa065c54541a580de0fec7978f511e123c8478d81eb070e127402681bb053d06760df87aa83331b4cb3b419183b2238c0c883510e410636050843711ae055cb12802e8307238c018400b80160c520bdc00b07c905d6005839c82bb002c1e1413f801604fa0aac00b0d59054e0058be8829b002c16c401d801600720a2c00b1155050e00591d2827b002c4e6413380160da208cc00b0e6d0456005930c8227002c49740df80163df206dc00b03dd03660058944819f002c0ff40cd80160a0205bc00b0db102ae005867a8147018c94c96870d4d02762a880308127409410a4081801652aa03fc0a105f100c601880a116ca2c8c59d80311756060c5d8807b8c42034203bc5f5002501ae19c83ba80632eac005803100d601eca3583310c5e2ebc03b85f719823f643538bb110da45545b293b1167501ee5d78bab0bee2ebc5d58cc10c423712035c143175d017e262801280632cec01881a5164603443108baa808b0ebc009403180622d9201ec6810e3500e6005817a806302845d78579175500b63dc94be805716ec01a824f05aa02d411693cc802b) (q (ReplayFast.packedGroup 6 0x4eaa013c1b5002e045cb1081ff03aa2d8200bc0170ab207fa00bc24f26ee022c00b86d3013e3254052818e802f030c12780af01ca005c9bb808b0da6027c10d816d0d7a0444923803f024a53b42354017843e155c12786bd26ee21f48ed808b015e02d4132800f08b618ec31c880d103653ec092821b02da005c36481ad004e533c51e40b5898e2e5a057c5590209029635e9454811702942ab824f0ab2022c0d7855d0371022e31186c90ab6005c378833326ee155c12786bd0da6027c36b808b015e157469c8b5307762c92057c24f0d7a1b4c04f86d7039e07641dd8b6281171af436187b910fa1f0c057855d1a72022c05d817f04aa45c2057c1cf16c603f415c85a2814b155c0aa824e813f027c0a18cec813f4d44063862501c6002c0f680c30d0631fc02c818e81370ec4192408199da002c0078081014a027c2ab86db0d8e026c07385a4814b0294005800f003318cc00c40a5823e58840638209010218b4314809f0d7a084411040818286020204fc55706560614048809f016a0294a7483230c2609b41288d09007604dc1e640a58656061405a8557013e19e416b826d014a02ba073cf5f04ed03765c18218818f002c078409787620882048c18500b2093c04880a501ba039c07480eb0066054c0a1858c81230cac12780590122050c05a809f012e0944057c7d10075025e195824f013e02d4005826d04c206cc3e880c729463dea048c0590122097425b81528123093c04f832b016a1f447bd944b00760c8c0489457186501661958097030a093c05a80b7013e02bc05287d100b102be12781850656054c13686e92a59027e12b825904d9025e00581f90d7a002c31982192c4216bcad682148103002c007405984be00ec3748090806f1af41234027813e586a005c00b04a60cac0ca862f0c66007c12580af2b5a070c302925725f6025c95c82fb0002434c7e0829903d60db47a4806325d6471404483510471002e01b8081004e05f402c92cf001501667438037004e06140b68081026620b4448862f00b21104705814f16c24ec40ce4133a3ae00dc07282cb004e02049ec862f006612f42f240278656009c069c24b0641009e6ce80370aae14f40928333043a07fcb108f1f05960394013814f0422303201bc037049e0614195824b12e6057419080a504ba11cc37f4037831e588431080370d761a04195862f04963c7c1ff83210cee0ccc23a80e5076a034a01bc19101ca063c0b686bb026607fc32b80368267092c31780c10ab204f446c86ff026609020a9c185049e09c2069c1531a7203440ba401981a6006410c9621004203941068a7a81a758840ff95ad036208642d78021020a034c0c180c309d64eaa069c18d04a61a0410c8361031e1aec06941b18042588410c85af03fe56b4b1080f12842039207fc1ef02e6325447640218042028405cc0b903550086800812529fa58242ab80a1065e06c40e9808101fe134ca808fb50042055c0b1821e81ff53f4b0480ff0dfa155c7af84df0906050a110c68104410a46a518d3b09c50a365a085ed167d0a2e7c9833b27510776809852d206105560ee81530aba0552144c3f72601004e2048012850b10540094283880e004a140c413002509f620d801284f7145400942778a52164213ac52909f100c62a3803084e31524018426d8a9600c2134c54d00610986228803084bb114c0184189831200c212dc5430061096622a80308317062c0184185830a00c212bc4f50061094627b8030849f154c018424d8a9e00c2122c633048909267c2955a848f1a045f8424586522ab2120d6130bc108e6b088c76846f1afc84e41e183c2003459242338bf2004a08ac06b022908be59b850f167908b619d8b38845710d47b3801282d705ac0094015923a005210ac2151ea9003600695de844b00341a34223801a20fa0b0c00d02c102e600680b8843f003451b421d801a0cb20f0c00d03c108660068bc0842b0034ad540a9801a02a2108c00d148d0836006942a840b00346c941ff801a3d5a0fcc00d254907be0068d1483db00349a641e3801a49020efc00d14e50776006942883b3003468141d7801a369a0e7c00d18d507260068d6e837f003465a41bb801a2ffa0dcc00d1ae906d60068d1a835f00346bc41ab801a2a5a0d4c00d15b1069e0068aa2834b0034653419d801a32f20c8c00d176d063e0068bc4831b00344914181801a30220bfc00d182505de0068c1682eb00346674173801a350a0adc00d1afd05560068db082a700346e14151801a336a0a7c00d1b3d04fe0068cee825b00345f54123801a33ea08fc00d1909045e0068ad2822b00345674111801a2d62083c00d15ed04160068b8e81fb003460840f9801a2e9a078c00d162103960068b2a81c700345a140db801a2ba206cc00d1581030e0068b9a817b003457040a3801a275a048d24b0061018e4058791024500be9f691d102a100b69f691d117b100560888012801b00340179482801b0054006802f17660064a5b82110406030c017867f167e2efc5c593ed0d7600b200ac00d005e2ecc01794ff2c7215ea006c02f0d4a2c9c5d98b3f001e0b340178b69002a1a44129833100161bd45df8bf506764ea400682dd16aa080c125862f050e05dc146402f8bee028c05e835f16be188405185790122018c31783ff066202f41299561196e) (ReplayFast.packedGroup 6 0x3d4c0a5401b801601fc0108d612316006c89080490406253c98480010146585c88985cf16522dac8f18b408093002c010801b0d7244848c58d611d963b348468043851a01fc0518c750b7e17b41ec8b6a8037002c03f918b1d9617ac025908d00360b0c09792dd21da01245e3401b801601fc010918b1ac2006c8678a6b04961f04021401b801608d4129804b0042358400d8001009e1ad436386cb05d9013e005807f0042462c6b086731e4646fc021d1d52205006e00580210242462c051804b211a07a4832806f009e1c743bc80431e8a0224218842b010e442c88980510706083c53c801b26f2430a021c04313e9012e0109257129e4c4c109825300c600ec0f981f1219e00040258f45067e013e93f9334809701fc005802124ae4c4c4a78063007607c4000806f03e6433c0f2821306fe094c090918b20ca0224218842b2216444c1c18087009607f43c9823d2505012e83281210532094c025804f1f7e3fec0ac902f0e263de4881823b223d021e087810d205e215c7fd406380420484832808700ca01740308f452216027c4008ffa8043002c03f808f0d421ad436386cb015e202c0318179001601fc04780af0d421ad436386cb00c6423461682c31f1a0084876406380c6084a057c00b011e46547a2801322260a14121910a811f02cc04780af1e89023e005918b1a0a02cc956808e8167444c00580131e8a05c48c5910b1a0a14ea057c28523f2442a053c07f0652512c9ce40a3973a2ea4051850f1771028e0058bbf014e2e445ce83b1015e52645e180b30d7a0934a09884d0f72197c37c8b2d05ba028c0ae92a28167002c0538b91177e02bca4c8bc329a62e72057cb9d076e2ea2054d4950015029e0058b9d175252541db40a395322e74050c6270762051a04dd3c1252e4c62048c6230c4232c203dc07b172e01fc0ed8b60811b01fc194824b0c5e18ec9c1408184f62e5a03dc00b000a2e7458f8b9900fe2d8403d8b3680ff028400540498c422a8200fc32b289a18bc00f824b0bca0e6425e8320807f2d845b1850f16cd00f61178b38806f0edc5d04027801602841ab8b63174a1c148998da5198600f46d4402184f62f9200cca9316d2005e0ed8bb2801f002c0508a24801b03cc8f6400b81ca030c07c800b0a1e0642005c00d0032002a006c18f0d76002c010803722d2038a005d351001e009c0728017006e002c31781ef001a041c0f18114801b039401b8027001607bc061800d02561a14434881d0d861ee47f2950f0cc6028c09f400d81ca1a1401b8027001607bc36187b9018604ac434881d0c5e3f94954800d0cc60e84b108045113a134c052400d8f72002c00b800d0a1e0122013c027002e06aa013c0e5018600dc09581472866491c1d08027281a1f6cb10826b007e0234088403f825a00fc1114027804e18b435e818304c2027424880a71dae076c0b68b5312e6003a01fc027007e003a00bc081006e039403f801701c63254048868501a203fc0bb40918d0a024200bc07f192a03943428037002e02460d2808502e5005e03f8c950222039400b80910136322c0df409b8662005c2c24091866200dc65280d10b0a056a03fc0270222039403f8b61033a0cd465281811f9a588203fd3510222024427580e5006e038c34286bf0d861ee443e87c310821f6c19a8f63229e3e4c03f88ed009a3fcc31980dc81230394342803702221afc36187b910fa1f0c0718335046e3d8c8a78f9322e2351c95d904e810b1a5cabf40598c5a09842db861d046a2b42024c1d70276036a01fc00b0dea00e201bc6212c41003600683bc804f009c2c98cec804f064431980e5004e08640c181ff059e1afc07c869909de252cb104027804e044408281ff006e2d6c99d80810192039405480e3010a1af40c181912252131c70a403781020b0c01b81ff05f63aac75386c30f72039401f80e2806f0acc5ad81ec804f094c31780370d7a026c0728329027201242c980270231012631780590c6607fcb108105043216bc0728685101e078402484c70121028e27f96208137048c01b813f2c42026c31982188123212438b85c51f2e193a01bc1830c5e04440488139044900ae52181f12c81002e10e80b3015e528c005824b0c5e0ffcb10832901464684acc820300ba00ac6d1944b00763c7c122818b006e0862051c0b3015e0ccc00596210d024aac072807903fe028cabf814f02a245ac0ad40b3815e528c76492fa815f002c125832926de0c8405785e525f605bc1ba92eb05f6412c0b040af84964dbc16a82d7247212c419483210c5e0ffc05780b3031202d405f8376816b03140128d848167092c9b782d7247212c419483210c5e0924ac8918304c25662057c24b26de0b5c194832124720384059959104b2512a052c09d04c21222051c10701b2034408b409f9f7e41940cd8ffa806b00d416a91c903e64b1cac8408b84fa3d02042d3770d861ee401fc0b91f25009e01393772c4207fc00b8085049a1af4361803f0fbe1ee40d481c90376543c046813e810b005c5cb800d040a303201fc017101a206c0428633007e091c10c4085834e23740c0403f840e082c10180170d861ee4407871710921b2431982190092504c2f88f01074e081405e80a3049a049c0fe8793047e4f6c0918085116e4682013c1b52c42005c013865b0cba077c5b086330092)))) (q (q (ReplayFast.packedGroup 6 0x8040a891ab004e04242b490a3220a3ff40e28197104d015e31880bd0d92590424480cf00ae186c0554057823a0dda023c009004610cc218800f0ce202f436386c92c82011c30c8488808f003c0048023086610ac01580372342011a02ad04b03420592023c00d088219c405e86c70cea006c09680e314da341c07a897b029e16546af803c8047062408a8c750c4200f401f80d100fd003e01b800f021e02fc08a86c70d9619bc01182272aee07cc1ef80471fce0f5a011c00f021e1b2c05f866f0d8e015c0118055042e07cc1ef847707ad015601b800f00464e6402b931f008f04540068441017e19bc08786c70c39008e05f866f021e1b1c01b822b2aee55bc0f9861c801f015c004842b086610c44a79313042e07dc0f9800f0d8e1b243658107020a05ec011848904ea0982011c00d08821872007c0570012085c0f98431086610ac00792290046523402386d30dae1554acc4047801210cc02b800f245210ac21885ab0047085c0f981f700364c4c4a7809904a604b401180f701ea05440538157008e033403b800d000611047dc807d1f6e43f43d29028808f04b407b80370da6019a011c21703e607dc01195bf008e11e41eb40478da604b401b800d088229b2011c0bd0ce2085c0f981f52626080c09680cd00ee003422080471f720154071807d0046441202aca4b00a901de318849280e3006c096805b8b36053a02ac01b0bd6062435d815702ca04940a0859b02262c945d9827f22d205e2007c00900ae10cc07d80891ee213cc2d5800e801300dc02d80550012181c08a405580aa181c087405b806e181c08a805a806f03fc08880db017a041c01b815b1a3e015400d8187228209e2015c02b054e01c478380ff017a0c9cb20407182a6056c806402b854e0e0407f80bd0d8e1b2c114802a80ab056c080403781fe044406d80bd0027041c004400d8012004c0968023001a44bc6b88036801b04b400480130006008c00d8499001a022c01bd11b0c1e185430c8066801b04b40048013006e0004038800d2236186463090d1220a07ac1739067209640c46af8509167100de15780130461008e00480030a06008c0cf801a8047004c096808280070024009812d0006020c00d401381b60442001d0e9001204b4323911701b6207c682808b000244540378295093616545c481190026444422e845b1f76441c3ec81c10006065491040138c32318486590ff039a2dc2004c16f0026202c096803700aa00240d180231bf6006a02ac79709ad008e40581a302e20a0c00d910f221a439c081878f0a06138c0c184a5033216a2004c013006e441c01182810036002426180551fee0204aec4037a2fa006c2cd80368027004c02dc0770036016c0b540778dba136c06e846d08fe02045d280770c0e44747e0911703f63d22009c1110bb203fc05e80dd1f2a04b413c801b23ce0bbc06e86cb0d8e028c0b7847f051e062c0098f4703023cca0c5d0e9030244520b7c2bd09b6006a080c1010f22202c0b741818306158c0c04189825a028a045c00d1fd5016e0c381a300b6022a0c3c02304fa3cfa06ec0dd1e820a1488340dd82e2004c79f4049809246e406e4081876e0202021c6830d0a010a03ec07d029632da0b4c1690241053e071814f120a2e8201bc037172d01fe1518b20807f01fc01f401980fe006208dc07f0521002e03f811a800b0014005401d80fe007204cc07f013101f603f807c800f001c005418380fe2f920c0c07f28b505fe1e2800a82fb01fc1334179830e002a0bbd555001505d603f8396805301fc0144173997e002a0b7c07f0e05059e03f8c1a82c301fc64d415b80fe2f8a0accad50015055603f91d482a701fc95c407980fe01e2077c07f01dd054603f8d3a829f01fc647414b80fe32220a1d423001504fe03f930a827b01fc620413b80fe1d4209cc07f14c104de03f92dc826701fcab2412faaea002a096d18b001500ce03f8032824f01fca51412380fe344208fd4990015046603f9458822f25dc00541158d72002a088d1950015043e8c6800a821b1abc00541078df2002a082c6a9001503fe350800a81fb01fc59840f980fe2da2079c07f11e503c603f8b6081d701fc5af40e980fe30e2073c07f1a31039603f8a8481c701fc1ab40e180fe34da06ec07f1889036e300800a81b301fc65140c980fe0b0a063c07f16cd030e03f8b6a817f1adc00540bd8d6a002a05dc07f179502e603f8afe816b01fc64340b380fe2d1a057c07f19cd029603f919e813f01fc611408f8d2e0a2a03dc07b1515021e03f8b6280c70c2c5928b150016013ca1180430d061a5c0288c652cba48ea028c00b0df25372027cb150676012e03f8b18809301fca5c94b0808701ec55440258c5a0292010c24d0b41006e090800b0042462c05180430c0217ac00d904b205e01240259423009e1414284911f2226098c21580252662059a027c07f15622d8c5d1833b10b5012e005807f0042010c300918b0146006c825902f009231d4310804b222614245b180d11641012e010801b2096010c215816880932cfc59c8b410a0a142464e40438016012484680211d963b3482391210d7235840214049801600846b0800b2316006c82581212612084c00d847b042e07cc0fb8049223e48943178d068093433c000902f04a6072c282862f266a019c3c982b1248a) (q (ReplayFast.packedGroup 6 0x39c07080af2a0a0162008c621002a004c008800b012203646458c90802b004c00580570006080c35d80150c4a00b43d7915528ea1b7a00ac6850d86231c3dc93ed005a23b405a4013827e015a008c057027e000c101800b005e015c00087af22aa1b7c34b817c801f1ebc8aa805721c62a9c36f40018016015c0018203022e05dc07f8689001e00042ab824d0026004401787af22aa479487180308027000400781770ce6004c0014001801e041c00580570006080c08b8001002a0ca40a2401582ee1a240088018800305dc08380cd01fe044c198894f036e58ac00080148033041c01787af22aa53e48f240118d76004401787b9032604ea008c17701fe04e409181070286044c09d84b9288a052a007c2130005002e005800f164a05dc07f80030406015c59392691651003e02b800f009e008a007c01100ae0064632800e803300442638b1c8023166c02b81170022012400c8023a312012c011864328e655fa011d1890d7645c4310943f184d00668c480570d762c9c310927c8023000c4a782130b26015c08b83290022018c08d8d1f01a60c4c74340118006084c1948631129e015c08b8011004e01946ae8217013e0f7c23f80628023000c109832924ae015400880030426032c08b813280230484001931325da084c194894f24ae004400c816320965a04069401981fe037c2148d2e802305fc36480ff04260ca44a7931324ae0fb421f957701be472401a825a801b4724006806100ba06b2006c033007604d41a0400380ae1aec00680110d0218840018b150d2e47da001c00d0022000c02b8681046617b431080190d762b34068888f18321b7a00cc0fd01861a5c08f80c7008248ea008c0f900ae003435d918911da462402b86bb167e2c9c5cc8b0d011e0f640958add01de2a4a006c05700460034001800b00ae03c435d82330bda188409f80fd01860b340bf811f1fca031c0728ccb22d2476c0928011190201ca006c00300ae0cec14680ff02ee00f2005c04f00ad000e001800b02ee03fc02b8b1f162a012c59480ed111e2114593941314ea01140548b1c8007002c0bb80ff00ae1a1400680030032008c2d786210d7621041ae402381f20cec59f401996820cec061400d801a0484005817701fe041c08b80190072044c07180470056400c8c9802301522df400a402b825613f41644019801600342aa868502ee1a2408380572c6e55e2006c00b02ee2b7434286892afe015a005c00d00561a1400c80570d2e002c08b80432afe0ccc00f81548087006400580ef15b900ae00c800b005603bc632402b8056462402b8085001900ae00c800b022e0ccc00f80488033015c00680c900321aec015833b00a500ae09b80bb0052422200cd6370d0a003402b90bf01a2475c09b93ec801b015c35d800d019204c484481670c42272458a400d80ae035c00586bb066203bc317809110c249f415991a1001a00ac07e400d801a2c92005c00b00ae2cf45488b97164a04ac35d91690c420062005c07b0016015c02180511502034402dc62118e90146072804383b6143c043400b801600a4159811700ae1aec5938acd111e2be48d080490b2e1b8a005c04300ae1aec52d805100b6002c0b04051822e015c35d80e918ca01448b8405b80ae045c02186bb00f2012409e862122e2012a02bc11701450156090894f022e18c478b80c1099e1e9c12f809f07bd014e8c4961500950146a618c54808f04bc03d40418ac6021a01bc1e7012500c62b48ba4805701ac597402780ca4c7a000c0a50001008e0af800080430434000401d849e057200dcb53098e2d2a009cf1f1d0e092c98981d11ab5004636493dc801b131c60e4009ac062c52001c22d010d00060048003022a00348c4800109a62ff42f584b915420622007d1891541000e01b8002801b000400680ff0222036c05e80c9002500360c48001000604542f5805115621aec0a6800d2c6e462489d400d820e156c2b48020800700040c49189003a31d401e862101a23f745924001805604b40008003001a412c007801101ea12540ad8e4302ae04744fd81551e7a417c8728ff5052a010415481c7096e4412008c037025a04cc00d8011001e000c004802b0002094c09681551e7a4394864829503d60a2438e927f047d006e01b812d14d50046007800d20960ca4069400f801a412c001812d02a2049c8b6935501c603548df400d82d2000e01b812d0266002400180a90006041c00480230866003c00681990b55003608380fb00a6523406240038012008c219801b086210ac096804700620034001844100b6495407d8053018a01540138011189a093c1364011888209a400881dd08b6015a013c0090046016c92a8053006203ec0628055066210ac00684410866006c218800f006e0624096900b0a7a1b4c1278287189a004422d8a6b2342054403e93a1004d016e0048023085610cc00d800f00b6402c82581ad113e166c548405b806e04b404591a100e1015e2848b848063002401184310866003c018819900ed00c600480230866006c215800f006200dc096808b00f2016a018c0530c62011c0048023086610c4215800f006e0624096900b2096015c339810500ce0a1c8df86d714ba110404580310136009a033c66f0ce6412c318812d003600dc015818904e602dc23c809d073e31340088a6b00f2) (ReplayFast.packedGroup 5 0x2417a8417006e006c32682f080132cf40048b40801f001463a400d800a17ac00680a1002d0036002803d028e0e84095924722d254a435e87b50e2e02343248b4b09720092005c007000a00fa004c0db0a35001e8c48003000e04dc05180fd0d2e0b3407886bb0006080c07c86211fca55fc00480e4800f000c0008007001a2cfc59b80a30d7646242f586212afe1954349800b2a4d003605186bb231217ac1b18b3f0c422182004c333003e04fa003c0a323120cec16686bb0bd623b40688621000e002464681c106761a5c36f943f111e224413795f10f621efc2b687891f2601d4792400986763554871806f03ce223c44887b10f7e214c7c98f25009a042c10780ad0ef202c490440078c420cec1668fa110ca30ac8ec888f112201bc0f381bd0f62214c7c9804d0216083c0568779247a48ac0a480b12bdd000e0018007014600248f18003000e028c004833b0d7600042f58b1f164e49a40064009809603c400380a30d76000c166800900323f92004c00701461aec001801304a603cc0788001004217ac011801101f20ec4a0d809510ba030c06d805f0c91001e00180010042003c025800901ca008c0038005018e012c46380b302e603ac26385eb01f2506c6a2402380961b0431180110025002600780090033188407c40098096065400480078cb6001c07c400f800a000c000800f004600640158a9080330014592815904fe0062015c005004600ac3108bb28057001459281950012196c0038bb28047003c0118159004e003c011815900f6000c00082cd03b6146c06d81751f862a4a011c02300f6000c000802b0a1e2e12015c5eb03b629fc9f691e10f69009e0ed8a7e8047003c00180010046003c0018001163a2b7400c4023a31200842f5862300322c7c00a880d108e0bdc59340199ec6008400ac6bd0039003e0029189000203240078a491615003e2f594670572084c72f4003801e000a008c0e5022603aa007c6bb0cb6028c58a8007167d002e0058b408007000c58a400da3522ca4005c0db0089000e00085eb1ba62cfa000c0570d76000c101800b000200243108b3f00ae1aec001820300160004004862123c603e2000c00f0002002c02b800304061aec09081170022478c009894f0019004e34280b9060e4fb2008c0030426002c59b800f0656045c01980570006080c35d8055167e2b7404b8b34801b080c34b91e301e20034063400980f61a1436180690f724fb4004400d865200340c2816d0ac24ebc918400f80161a1402b800304061aec00786c3118e1ee49f68b2e801f004c000800b00ae000c10186210c464fac00887af001e1a5c16691e322aa))) (q (ReplayFast.packedGroup 3 0x26003804b231218940148009014631fc58a4009963e00141818b24800f001c002805b2312001c0058009000a003400280031492082463a400d9f1a000a004c00304060004010800900f62cdc198800d011a18bc9df8b4c801b005403d40098006080c0008021001a00240468010801300240008003040600340028021001e004c1988113166a2d2c31793be802721f45418a931522146c06d8a9500da2a32007c00304060232004c0010006080c006800f04160ec460682db02520234129800100420024008c6bd0d7e00745414009800a00042f583b108b2000c420887d10c217c4a9387bd10ba1f0c15b86550b62) (q (ReplayFast.packedGroup 1 0xec458e8159004d00360028b25163e146c06d8b291412023458b400b800e2c7c5938001001a036c005400d9652013c3498621231255fa005c3b71641) (ReplayFast.packedGroup 0 0x304060004003800915f2002c0518b27000a2c9458f804b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39930 : (runProg 6 (evenMask 217) (s39930,get4 s39930 0) p39930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h8 h12 h16 h20 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,Z7139,(R u1 Z3 1)⟩,⟨Z859,Z4668,Z859,Z859⟩,⟨(R u44 Z1823 44),(R (R Z5268 u106 106) u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2700,Z6038,Z2700,Z2700⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3875,(R Z7512 u28 28),(R (R Z164 u8 8) u20 20)⟩,⟨Z1119,(R (R (R Z4906 u20 20) u84 84) u91 91),Z1119,Z1119⟩,⟨Z1965,(R (R Z5407 u90 90) u114 114),Z1965,Z1965⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6414,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4147 u20 20) u84 84),(R Z7735 u28 28),(R u71 Z366 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5061 u20 20) u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2193 44),(R (R Z5553 u107 107) u114 114),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3317,Z6713,Z3317,Z3317⟩⟩,⟨⟨Z631,(R (R Z4347 u91 91) u114 114),Z631,Z631⟩,⟨Z1659,(R (R Z5137 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2437,(R (R Z5754 u106 106) u107 107),Z2437,Z2437⟩,⟨Z3495,Z6898,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3726,Z7221,(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R (R (R (R Z4753 u12 12) u20 20) u84 84) u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1845,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1845,Z1845⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6126,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3983 u12 12),(R Z7568 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z4932,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z5436 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z6471,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4172 u20 20) u84 84),(R Z7761 u28 28),(R u65 Z430 65)⟩,⟨(R Z1497 u125 125),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2259 44),(R Z5609 u106 106),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3353,Z6798,Z3353,Z3353⟩⟩,⟨⟨Z683,Z4443,Z683,Z683⟩,⟨Z1712,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1712,Z1712⟩,⟨(R Z2501 u108 108),(R (R Z5790 u107 107) u114 114),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3533,Z6947,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7273,(R u1 Z37 1)⟩,⟨(R Z1047 u53 53),(R (R (R Z4789 u12 12) u90 90) u106 106),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1871,(R (R Z5346 u90 90) u114 114),Z1871,Z1871⟩,⟨(R (R u119 Z2876 119) u120 120),Z6209,(R (R u119 Z2876 119) u120 120),(R (R u119 Z2876 119) u120 120)⟩⟩,⟨⟨Z293,Z4079,Z7618,Z293⟩,⟨(R Z1229 u84 84),(R Z4964 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2036 56),(R (R Z5473 u91 91) u107 107),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 Z3181 62),(R Z6538 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4218 u107 107),Z7818,(R (R Z491 u90 90) u106 106)⟩,⟨Z1574,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1574,Z1574⟩,⟨Z2336,Z5646,Z2336,Z2336⟩,⟨Z3412,(R Z6841 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4548,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1760 u106 106),(R (R Z5185 u20 20) u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2576,(R Z5842 u114 114),Z2576,Z2576⟩,⟨Z3579,(R Z6999 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R Z7354 u28 28),(R u65 Z69 65)⟩,⟨Z1088,(R Z4837 u12 12),Z1088,Z1088⟩,⟨Z1934,(R (R Z5380 u90 90) u106 106),Z1934,Z1934⟩,⟨(R u57 Z2946 57),(R Z6362 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4123 u20 20) u84 84),Z7675,(R u71 Z320 71)⟩,⟨(R Z1312 u28 28),(R Z5019 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2080 u120 120),(R Z5512 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3234 u64 64),Z6606,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4283 u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1606,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1606,Z1606⟩,⟨Z2404,(R Z5693 u114 114),Z2404,Z2404⟩,⟨Z3449,Z6869,Z3449,Z3449⟩⟩,⟨⟨(R u16 (R Z782 u8 8) 16),(R Z4594 u107 107),(R u16 (R Z782 u8 8) 16),(R u16 (R Z782 u8 8) 16)⟩,⟨Z1789,(R Z5214 u91 91),Z1789,Z1789⟩,⟨(R u119 Z2652 119),Z5986,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3620,Z7059,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3677,Z7152,(R u1 Z7 1)⟩,⟨Z882,(R Z4688 u114 114),Z882,Z882⟩,⟨(R u44 Z1827 44),(R Z5275 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6074,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z185,Z3879,Z7520,Z185⟩,⟨Z1125,(R (R Z4910 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1971,(R Z5420 u91 91),Z1971,Z1971⟩,⟨Z3018,Z6426,Z3018,Z3018⟩⟩,⟨⟨Z387,(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7742 u28 28),Z387⟩,⟨(R Z1469 u30 30),(R (R Z5065 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2198 44),(R Z5560 u114 114),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3322,Z6740,Z3322,Z3322⟩⟩,⟨⟨Z641,Z4379,Z641,Z641⟩,⟨(R u1 Z1675 1),(R (R Z5141 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2449 u107 107),(R (R Z5762 u106 106) u114 114),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3503,Z6909,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7248 u28 28),(R u65 Z25 65)⟩,⟨Z943,(R (R (R Z4757 u12 12) u20 20) u84 84),Z943,Z943⟩,⟨Z1851,(R (R Z5326 u90 90) u91 91),Z1851,Z1851⟩,⟨(R u62 Z2790 62),Z6145,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z267,(R (R Z4010 u12 12) u106 106),(R Z7588 u28 28),Z267⟩,⟨(R u71 Z1169 71),(R (R Z4942 u90 90) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),(R Z5442 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3102,(R Z6494 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z450,(R (R Z4184 u20 20) u84 84),Z7776,Z450⟩,⟨(R u126 Z1535 126),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,(R Z5615 u106 106),Z2295,Z2295⟩,⟨Z3372,Z6810,Z3372,Z3372⟩⟩,⟨⟨Z695,(R Z4473 u106 106),Z695,Z695⟩,⟨Z1720,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1720,Z1720⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z5801 u107 107),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3547,Z6973,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,Z7309,(R u1 Z41 1)⟩,⟨(R u117 Z1056 117),(R (R Z4798 u12 12) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1897 u53 53),(R (R Z5354 u90 90) u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),Z6238,(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩⟩,⟨⟨Z297,(R Z4087 u107 107),(R Z7643 u28 28),Z297⟩,⟨(R (R Z1234 u84 84) u120 120),Z4971,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u56 Z2047 56),(R (R Z5480 u91 91) u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3202 126),(R Z6547 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4227,Z7825,(R Z515 u12 12)⟩,⟨Z1582,(R (R Z5103 u20 20) u84 84),Z1582,Z1582⟩,⟨(R Z2345 u125 125),(R (R Z5666 u106 106) u114 114),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3420,(R Z6846 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4556 u106 106) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5194 u90 90),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2586,(R Z5862 u114 114),Z2586,Z2586⟩,⟨Z3594,Z7010,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3841,(R Z7360 u28 28),Z88⟩,⟨(R Z1101 u30 30),(R (R Z4853 u12 12) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1949 u46 46),(R (R Z5385 u90 90) u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2951 121),Z6374,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7690 u28 28),(R u71 Z325 71)⟩,⟨Z1358,(R Z5027 u107 107),Z1358,Z1358⟩,⟨(R u57 Z2086 57),Z5516,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3247,Z6634,Z3247,Z3247⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4308 u90 90),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1634,(R (R (R Z5121 u20 20) u84 84) u114 114),Z1634,Z1634⟩,⟨Z2413,(R Z5709 u106 106),Z2413,Z2413⟩,⟨Z3455,Z6884,Z3455,Z3455⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4600 u107 107) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,Z5227,Z1794,Z1794⟩,⟨Z2663,Z6001,Z2663,Z2663⟩,⟨Z3635,Z7063,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,Z7176,(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4733 u12 12) u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1831,(R Z5283 u107 107),Z1831,Z1831⟩,⟨(R u119 (R u117 Z2749 117) 119),Z6081,(R u119 (R u117 Z2749 117) 119),(R u119 (R u117 Z2749 117) 119)⟩⟩,⟨⟨(R Z191 u84 84),Z3883,Z7533,(R Z191 u84 84)⟩,⟨Z1129,(R (R Z4914 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1975,(R (R Z5425 u91 91) u114 114),Z1975,Z1975⟩,⟨(R u57 Z3022 57),Z6442,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4160 u20 20) u84 84),(R Z7748 u28 28),(R u1 Z405 1)⟩,⟨Z1475,(R (R Z5071 u20 20) u84 84),Z1475,Z1475⟩,⟨(R u44 Z2244 44),(R Z5576 u114 114),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3327,(R Z6754 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z649,(R Z4399 u114 114),Z649,Z649⟩,⟨(R u65 Z1694 65),(R (R Z5147 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u107 107),(R (R Z5768 u106 106) u114 114),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3519,Z6920,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R Z7254 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z4761 u12 12) u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1860,(R Z5332 u90 90),Z1860,Z1860⟩,⟨(R u126 Z2818 126),Z6162,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4051 u20 20) u84 84),(R Z7592 u28 28),(R Z271 u8 8)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z4953 u91 91),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5458 u91 91) u114 114),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R Z3118 u108 108),Z6506,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4191 u90 90),Z7785,(R Z462 u12 12)⟩,⟨(R u126 Z1546 126),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2316 u46 46),(R Z5624 u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3378,Z6823,Z3378,Z3378⟩⟩,⟨⟨(R Z701 u80 80),(R Z4516 u106 106),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1729,(R (R Z5171 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u57 Z2515 57),(R Z5816 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3564,Z6979,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,Z7332,(R u1 Z45 1)⟩,⟨Z1070,(R (R (R Z4803 u12 12) u91 91) u106 106),Z1070,Z1070⟩,⟨(R u117 Z1905 117),(R Z5368 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2936 57),Z6270,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4095,(R Z7649 u28 28),(R u7 Z309 7)⟩,⟨(R u57 Z1245 57),Z4978,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2061,(R Z5493 u91 91),Z2061,Z2061⟩,⟨(R u126 Z3206 126),(R Z6562 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z541 u107 107),Z4251,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1594,(R (R Z5107 u20 20) u84 84),Z1594,Z1594⟩,⟨(R u126 Z2382 126),(R Z5673 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,Z6857,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R Z4564 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,(R Z5201 u90 90),Z1771,Z1771⟩,⟨(R Z2634 u55 55),(R Z5915 u28 28),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3609,Z7025,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,Z7371,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z4866 u12 12) u106 106),Z1108,Z1108⟩,⟨Z1953,(R (R Z5391 u90 90) u114 114),Z1953,Z1953⟩,⟨(R u121 Z2956 121),Z6382,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4136 u20 20) u84 84),Z7699,(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R Z5042 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2097 57),Z5541,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3260 u125 125),Z6654,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z609,(R (R Z4331 u91 91) u106 106),Z609,Z609⟩,⟨Z1643,(R (R Z5127 u20 20) u84 84),Z1643,Z1643⟩,⟨Z2423,(R Z5718 u107 107),Z2423,Z2423⟩,⟨Z3470,Z6889,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),Z4624,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u107 107),Z5246,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2669,Z6007,Z2669,Z2669⟩,⟨Z3644,Z7112,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,Z7208,(R u1 Z17 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4749 u12 12),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u44 Z1835 44),(R (R Z5313 u90 90) u91 91),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u119 (R u117 Z2761 117) 119),Z6106,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3903 u20 20) u84 84),Z7546,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z4920 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R Z5432 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z6462,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4166 u20 20) u84 84) u114 114),(R Z7754 u28 28),(R u65 Z422 65)⟩,⟨Z1487,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1487,Z1487⟩,⟨(R u44 Z2250 44),(R Z5602 u114 114),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3339,Z6761,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z654 16),(R Z4431 u106 106),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u16 Z2463 16),(R (R Z5777 u106 106) u114 114),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3527,Z6924,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,Z7262,(R u65 Z33 65)⟩,⟨Z1025,(R (R (R Z4767 u12 12) u20 20) u84 84),Z1025,Z1025⟩,⟨Z1867,(R Z5341 u90 90),Z1867,Z1867⟩,⟨(R u119 (R u117 Z2865 117) 119),Z6190,(R u119 (R u117 Z2865 117) 119),(R u119 (R u117 Z2865 117) 119)⟩⟩,⟨⟨Z289,(R Z4059 u90 90),Z7605,Z289⟩,⟨(R u56 Z1197 56),(R Z4958 u91 91),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2030,(R (R (R Z5467 u91 91) u106 106) u114 114),Z2030,Z2030⟩,⟨(R Z3123 u108 108),Z6514,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z487 u90 90),Z4203,Z7800,(R Z487 u90 90)⟩,⟨Z1557,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1557,Z1557⟩,⟨Z2321,Z5636,Z2321,Z2321⟩,⟨Z3385,Z6833,Z3385,Z3385⟩⟩,⟨⟨Z705,Z4527,Z705,Z705⟩,⟨Z1738,(R (R Z5177 u20 20) u84 84),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5826 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3570,(R Z6993 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7338,(R u65 Z65 65)⟩,⟨Z1080,(R (R Z4812 u12 12) u91 91),Z1080,Z1080⟩,⟨Z1924,(R (R Z5374 u90 90) u106 106),Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6350,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4116,Z7660,(R u7 Z316 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5010,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2074,(R Z5502 u91 91),Z2074,Z2074⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6578,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z574,(R Z4271 u90 90),Z574,Z574⟩,⟨(R Z1602 u91 91),(R (R Z5113 u20 20) u84 84),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u126 Z2394 126),Z5680,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,Z6863,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),(R Z4584 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,(R Z5208 u91 91),Z1779,Z1779⟩,⟨(R u119 Z2645 119),Z5962,(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3614,Z7054,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,Z7386,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R (R Z4874 u12 12) u107 107),Z1114,Z1114⟩,⟨Z1959,(R Z5401 u90 90),Z1959,Z1959⟩,⟨(R u121 Z2963 121),Z6406,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4140 u20 20) u84 84),Z7718,(R u71 Z333 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5545 u106 106) u114 114),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3302 126),Z6677,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z623,(R Z4339 u91 91),Z623,Z623⟩,⟨(R Z1655 u80 80),(R (R Z5131 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2429,Z5736,Z2429,Z2429⟩,⟨Z3488,Z6893,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z849 65),Z4647,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R Z5259 u107 107),Z1819,Z1819⟩,⟨(R u56 Z2678 56),Z6022,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3651,(R Z7131 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,Z7143,(R u1 Z4 1)⟩,⟨Z864,Z4671,Z864,Z864⟩,⟨Z1824,(R Z5269 u106 106),Z1824,Z1824⟩,⟨(R (R Z2713 u114 114) u120 120),Z6046,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3876,Z7514,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1121,(R (R Z4907 u20 20) u84 84),Z1121,Z1121⟩,⟨Z1966,(R Z5410 u90 90),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6418,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4148 u20 20) u84 84),(R Z7736 u28 28),(R u71 Z367 71)⟩,⟨Z1447,(R (R Z5062 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u44 Z2194 44),(R Z5557 u107 107),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3318,Z6715,Z3318,Z3318⟩⟩,⟨⟨Z632,(R Z4367 u91 91),Z632,Z632⟩,⟨(R u1 Z1663 1),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2441,(R (R (R Z5755 u106 106) u107 107) u114 114),Z2441,Z2441⟩,⟨Z3498,Z6899,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3727,Z7232,(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4754 u12 12) u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1847,(R (R Z5319 u90 90) u91 91),Z1847,Z1847⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6130 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3995 u12 12),Z7572,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z4935,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1998 u55 55),(R (R Z5437 u91 91) u114 114),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u121 Z3055 121),Z6482,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4181 u20 20) u84 84),(R Z7766 u28 28),(R u65 Z431 65)⟩,⟨(R Z1498 u125 125),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5610 u106 106),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3355,Z6799,Z3355,Z3355⟩⟩,⟨⟨Z684,(R Z4447 u114 114),Z684,Z684⟩,⟨Z1713,(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),Z1713,Z1713⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z5794 u107 107),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3534,Z6953,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,Z7280,(R u1 Z38 1)⟩,⟨(R Z1049 u53 53),(R (R (R Z4790 u12 12) u90 90) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1873,(R Z5350 u90 90),Z1873,Z1873⟩,⟨(R u56 Z2891 56),Z6211,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z294,Z4080,Z7620,Z294⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4965 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 Z2038 56),(R (R Z5474 u91 91) u107 107),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6542 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4219 u107 107),Z7820,(R (R Z492 u90 90) u106 106)⟩,⟨Z1577,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1577,Z1577⟩,⟨Z2339,Z5652,Z2339,Z2339⟩,⟨Z3413,(R Z6842 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),Z4551,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u114 114),(R (R Z5186 u20 20) u84 84),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2581,Z5852,Z2581,Z2581⟩,⟨Z3589,Z7001,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7356 u28 28),(R u65 Z70 65)⟩,⟨Z1092,(R (R Z4839 u12 12) u106 106),Z1092,Z1092⟩,⟨Z1937,(R (R Z5381 u90 90) u106 106),Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z6363 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4126 u20 20) u84 84) u90 90),Z7676,(R u71 Z321 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5021 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2081 u120 120),Z5513,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3235 u55 55) u64 64),Z6610,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4288 u90 90),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u16 Z1614 16),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2407,(R Z5696 u114 114),Z2407,Z2407⟩,⟨Z3451,Z6871,Z3451,Z3451⟩⟩,⟨⟨(R u16 (R (R Z783 u8 8) u12 12) 16),(R Z4595 u107 107),(R u16 (R (R Z783 u8 8) u12 12) 16),(R u16 (R (R Z783 u8 8) u12 12) 16)⟩,⟨Z1790,(R (R Z5216 u91 91) u114 114),Z1790,Z1790⟩,⟨(R u119 Z2656 119),(R Z5990 u28 28),(R u119 Z2656 119),(R u119 Z2656 119)⟩,⟨Z3627,Z7060,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3679,Z7158,(R u1 Z9 1)⟩,⟨Z884,(R Z4691 u114 114),Z884,Z884⟩,⟨Z1828,(R Z5276 u106 106),Z1828,Z1828⟩,⟨(R (R Z2717 u84 84) u120 120),Z6077,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z188 u84 84),Z3880,(R Z7525 u28 28),(R Z188 u84 84)⟩,⟨Z1126,(R (R (R Z4911 u20 20) u84 84) u106 106),Z1126,Z1126⟩,⟨Z1972,(R (R Z5421 u91 91) u106 106),Z1972,Z1972⟩,⟨(R u57 Z3019 57),Z6427,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7743 u28 28),(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),(R (R Z5066 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2200,Z5565,Z2200,Z2200⟩,⟨Z3323,Z6741,Z3323,Z3323⟩⟩,⟨⟨Z644,(R Z4383 u106 106),Z644,Z644⟩,⟨Z1680,(R (R (R Z5142 u20 20) u84 84) u114 114),Z1680,Z1680⟩,⟨(R Z2450 u107 107),(R Z5763 u106 106),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3505,Z6911,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R Z7250 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R (R Z4758 u12 12) u20 20) u84 84) u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1854,(R Z5327 u90 90),Z1854,Z1854⟩,⟨(R u62 Z2792 62),Z6146,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4014 u12 12) u107 107),(R Z7589 u28 28),(R Z268 u8 8)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z4943 u90 90) u107 107),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5445 u91 91) u107 107),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z3104,(R Z6495 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z459,(R (R Z4186 u20 20) u84 84),Z7779,Z459⟩,⟨(R u126 Z1536 126),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2308,(R Z5616 u106 106),Z2308,Z2308⟩,⟨Z3373,Z6811,Z3373,Z3373⟩⟩,⟨⟨Z696,(R Z4478 u107 107),Z696,Z696⟩,⟨Z1723,(R (R (R Z5166 u20 20) u84 84) u114 114),Z1723,Z1723⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z5802 u107 107) u114 114),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3548,Z6974,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,Z7314,(R u1 Z42 1)⟩,⟨(R u117 Z1058 117),(R (R Z4799 u12 12) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1899,(R (R Z5363 u90 90) u106 106),Z1899,Z1899⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z6245,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩⟩,⟨⟨Z298,(R Z4088 u107 107),(R Z7645 u28 28),Z298⟩,⟨Z1235,Z4972,Z1235,Z1235⟩,⟨(R Z2052 u8 8),(R Z5487 u91 91),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 Z3203 126),(R Z6549 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4228,Z7834,(R Z518 u12 12)⟩,⟨Z1583,(R (R Z5104 u20 20) u84 84),Z1583,Z1583⟩,⟨(R Z2346 u125 125),(R Z5670 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,Z6849,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R Z4559 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z5195 u90 90),Z1765,Z1765⟩,⟨Z2613,Z5883,Z2613,Z2613⟩,⟨Z3595,Z7016,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,Z7364,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z4859 u12 12) u106 106) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1950 u46 46),(R (R Z5388 u90 90) u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2952 121),Z6377,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7691 u28 28),(R u71 Z326 71)⟩,⟨Z1359,(R Z5030 u114 114),Z1359,Z1359⟩,⟨(R u57 Z2089 57),Z5519,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u119 Z3254 119),Z6642,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4311 u90 90),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1637,(R (R Z5122 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2415,(R Z5710 u106 106),Z2415,Z2415⟩,⟨Z3456,Z6885,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R Z4619 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,Z5233,Z1797,Z1797⟩,⟨Z2666,Z6002,Z2666,Z2666⟩,⟨Z3637,Z7089,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R Z7178 u28 28),(R u1 Z14 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4741 u12 12) u106 106),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z1832 44),Z5296,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u117 Z2755 117),Z6082,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R Z192 u84 84),Z3884,Z7539,(R Z192 u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R Z4915 u20 20) u84 84) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1976,(R Z5426 u91 91),Z1976,Z1976⟩,⟨(R u57 Z3029 57),Z6450,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4162 u20 20) u84 84),(R Z7749 u28 28),(R u65 Z415 65)⟩,⟨Z1479,(R (R Z5072 u20 20) u84 84),Z1479,Z1479⟩,⟨(R u44 Z2245 44),Z5580,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3328,Z6756,Z3328,Z3328⟩⟩,⟨⟨Z651,Z4419,Z651,Z651⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R Z5772 u106 106),Z2454,Z2454⟩,⟨Z3521,Z6921,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7255 u28 28),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R (R (R (R Z4762 u12 12) u20 20) u84 84) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1863,(R Z5333 u90 90),Z1863,Z1863⟩,⟨(R u119 (R u117 Z2862 117) 119),Z6178,(R u119 (R u117 Z2862 117) 119),(R u119 (R u117 Z2862 117) 119)⟩⟩,⟨⟨Z285,(R (R Z4052 u20 20) u84 84),(R Z7594 u28 28),Z285⟩,⟨Z1182,(R Z4954 u91 91),Z1182,Z1182⟩,⟨(R u71 Z2021 71),(R Z5459 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3119,Z6509,Z3119,Z3119⟩⟩,⟨⟨(R Z464 u12 12),(R Z4192 u90 90),Z7788,(R Z464 u12 12)⟩,⟨Z1553,(R (R (R Z5090 u20 20) u84 84) u91 91),Z1553,Z1553⟩,⟨(R Z2318 u46 46),(R Z5626 u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3380,(R Z6829 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z702 u80 80),(R Z4519 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1734,(R (R (R Z5172 u20 20) u84 84) u114 114),Z1734,Z1734⟩,⟨(R u57 Z2521 57),(R Z5817 u114 114),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3566,(R Z6982 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,Z7334,(R u65 Z62 65)⟩,⟨Z1076,(R (R (R Z4804 u12 12) u91 91) u107 107),Z1076,Z1076⟩,⟨(R u117 Z1911 117),(R Z5371 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2938 57),Z6271,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4096,(R Z7650 u28 28),(R u7 Z312 7)⟩,⟨(R u57 Z1248 57),Z4989,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2067,(R (R Z5494 u91 91) u114 114),Z2067,Z2067⟩,⟨(R u126 Z3207 126),Z6570,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4255 u90 90) u91 91),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1595,(R (R Z5108 u20 20) u84 84),Z1595,Z1595⟩,⟨(R u126 Z2384 126),(R (R Z5674 u107 107) u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3428,Z6858,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4567 u106 106) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R (R Z5202 u90 90) u114 114),Z1773,Z1773⟩,⟨(R Z2635 u55 55),Z5947,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3610,Z7037,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,Z7377,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1110,(R (R Z4867 u12 12) u106 106),Z1110,Z1110⟩,⟨Z1954,(R Z5392 u90 90),Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z6390,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4137 u20 20) u84 84),Z7705,(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R Z5045 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2100 57),(R (R Z5542 u106 106) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3291 126),Z6655,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z615,(R (R Z4332 u91 91) u106 106),Z615,Z615⟩,⟨Z1650,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1650,Z1650⟩,⟨Z2425,(R (R Z5719 u107 107) u114 114),Z2425,Z2425⟩,⟨Z3471,Z6890,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R Z4627 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u107 107),(R Z5248 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2671 56),Z6010,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3645,Z7122,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z7209,(R u1 Z18 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4750 u12 12),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z1836 44),(R (R Z5314 u90 90) u91 91),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u117 Z2764 117),Z6114,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3923,Z7547,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4922 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R (R Z5433 u91 91) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z6466,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4167 u20 20) u84 84) u114 114),(R Z7756 u28 28),(R u65 Z424 65)⟩,⟨Z1490,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1490,Z1490⟩,⟨(R u44 Z2253 44),Z5606,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3341,Z6771,Z3341,Z3341⟩⟩,⟨⟨Z657,(R Z4434 u107 107),Z657,Z657⟩,⟨(R u65 Z1703 65),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u44 (R u16 Z2472 16) 44),(R (R Z5778 u106 106) u114 114),(R u44 (R u16 Z2472 16) 44),(R u44 (R u16 Z2472 16) 44)⟩,⟨Z3528,Z6925,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,Z7265,(R u65 Z34 65)⟩,⟨Z1028,(R (R Z4774 u12 12) u106 106),Z1028,Z1028⟩,⟨(R Z1868 u108 108),(R (R Z5342 u90 90) u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u119 (R u117 Z2866 117) 119),Z6198,(R u119 (R u117 Z2866 117) 119),(R u119 (R u117 Z2866 117) 119)⟩⟩,⟨⟨Z290,(R Z4063 u91 91),Z7606,Z290⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z4959 u91 91),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2031,(R (R Z5468 u91 91) u106 106),Z2031,Z2031⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6522,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z488 u106 106),Z4211,Z7801,(R Z488 u106 106)⟩,⟨Z1560,(R (R (R Z5094 u20 20) u84 84) u91 91),Z1560,Z1560⟩,⟨Z2323,Z5637,Z2323,Z2323⟩,⟨Z3386,Z6836,Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4528,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1739,(R (R (R Z5178 u20 20) u84 84) u114 114),Z1739,Z1739⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5827 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3572,(R Z6994 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,Z7340,(R u65 Z66 65)⟩,⟨Z1082,(R Z4813 u12 12),Z1082,Z1082⟩,⟨Z1925,(R (R Z5375 u90 90) u106 106),Z1925,Z1925⟩,⟨(R u57 Z2942 57),Z6354,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4119,Z7661,(R (R u7 Z317 7) u8 8)⟩,⟨Z1296,(R (R Z5012 u106 106) u107 107),Z1296,Z1296⟩,⟨(R Z2077 u120 120),(R Z5508 u91 91),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3211,Z6579,Z3211,Z3211⟩⟩,⟨⟨Z575,(R (R Z4275 u90 90) u106 106),Z575,Z575⟩,⟨Z1603,(R (R Z5114 u20 20) u84 84),Z1603,Z1603⟩,⟨Z2401,Z5686,Z2401,Z2401⟩,⟨Z3445,Z6864,Z3445,Z3445⟩⟩,⟨⟨(R u16 Z774 16),(R Z4587 u106 106),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1782,(R Z5209 u91 91),Z1782,Z1782⟩,⟨(R u119 Z2646 119),Z5966,(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3615,Z7055,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R Z7491 u28 28),Z141⟩,⟨Z1115,(R Z4887 u12 12),Z1115,Z1115⟩,⟨Z1961,(R Z5402 u90 90),Z1961,Z1961⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6409 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4142 u20 20) u84 84),Z7720,(R u71 Z361 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5058 u20 20) u84 84) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2138 44),(R Z5549 u106 106),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u126 Z3303 126),Z6678,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,(R Z4340 u91 91),Z625,Z625⟩,⟨(R Z1656 u80 80),(R (R (R Z5132 u20 20) u84 84) u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2430,(R Z5738 u114 114),Z2430,Z2430⟩,⟨Z3489,Z6894,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),Z4648,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1820 44),Z5261,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2680,Z6029,Z2680,Z2680⟩,⟨Z3661,(R Z7132 u28 28),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,Z7145,(R u1 Z5 1)⟩,⟨Z869,Z4672,Z869,Z869⟩,⟨Z1825,(R Z5270 u106 106),Z1825,Z1825⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6058,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z178,Z3877,Z7516,Z178⟩,⟨Z1123,(R (R Z4908 u20 20) u84 84),Z1123,Z1123⟩,⟨Z1968,(R Z5417 u90 90),Z1968,Z1968⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6422,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7738 u28 28),(R u71 Z370 71)⟩,⟨Z1461,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1461,Z1461⟩,⟨(R u44 Z2196 44),(R Z5558 u107 107),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3319,Z6725,Z3319,Z3319⟩⟩,⟨⟨Z635,Z4371,Z635,Z635⟩,⟨(R u1 Z1666 1),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2443,(R (R Z5759 u106 106) u107 107),Z2443,Z2443⟩,⟨Z3500,Z6901,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3729,Z7241,(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4755 u12 12) u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1848,(R (R Z5320 u90 90) u91 91),Z1848,Z1848⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6138,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3999 u12 12),(R Z7578 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z4936,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u71 Z2007 71),(R Z5438 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z6486,Z3071,Z3071⟩⟩,⟨⟨Z440,(R (R Z4182 u20 20) u84 84),Z7769,Z440⟩,⟨(R Z1499 u125 125),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5611 u106 106) u114 114),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3357,Z6800,Z3357,Z3357⟩⟩,⟨⟨Z686,Z4467,Z686,Z686⟩,⟨Z1717,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1717,Z1717⟩,⟨(R (R Z2503 u80 80) u108 108),(R (R Z5796 u107 107) u114 114),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3545,(R Z6961 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,Z7281,(R u1 Z39 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z4793 u12 12) u90 90) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1893,(R Z5351 u90 90),Z1893,Z1893⟩,⟨(R u56 Z2894 56),Z6222,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z295,(R Z4083 u106 106),Z7621,Z295⟩,⟨(R (R Z1231 u84 84) u120 120),Z4966,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u56 Z2042 56),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3200 126),(R Z6545 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z493,(R Z4220 u107 107),Z7821,Z493⟩,⟨Z1578,(R (R (R Z5101 u20 20) u84 84) u91 91),Z1578,Z1578⟩,⟨(R Z2342 u125 125),(R (R Z5663 u106 106) u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3415,(R Z6843 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4554 u106 106) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5192 u20 20) u84 84),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2582,(R Z5855 u114 114),Z2582,Z2582⟩,⟨Z3591,Z7003,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R Z7357 u28 28),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R (R Z4840 u12 12) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1940,(R (R Z5382 u90 90) u107 107),Z1940,Z1940⟩,⟨(R u57 Z2948 57),Z6366,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7688 u28 28),(R u71 Z322 71)⟩,⟨Z1353,(R Z5022 u107 107),Z1353,Z1353⟩,⟨(R Z2082 u120 120),Z5514,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u119 Z3245 119),Z6622,(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4291 u90 90) u114 114),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5119 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2409,Z5700,Z2409,Z2409⟩,⟨Z3452,Z6875,Z3452,Z3452⟩⟩,⟨⟨Z811,(R Z4596 u107 107),Z811,Z811⟩,⟨Z1791,(R Z5221 u91 91),Z1791,Z1791⟩,⟨(R u119 Z2657 119),Z5994,(R u119 Z2657 119),(R u119 Z2657 119)⟩,⟨Z3632,Z7061,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3682,Z7160,(R u1 Z11 1)⟩,⟨(R Z885 u20 20),Z4704,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u44 Z1829 44),(R Z5278 u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6078,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z189,Z3881,(R Z7526 u28 28),Z189⟩,⟨Z1127,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1127,Z1127⟩,⟨Z1973,(R (R Z5422 u91 91) u107 107),Z1973,Z1973⟩,⟨(R u57 Z3020 57),Z6430,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4158 u20 20) u84 84),(R Z7745 u28 28),(R u1 Z392 1)⟩,⟨(R Z1471 u30 30),(R (R (R Z5067 u20 20) u84 84) u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2207,(R Z5566 u114 114),Z2207,Z2207⟩,⟨Z3325,Z6742,Z3325,Z3325⟩⟩,⟨⟨Z646,(R Z4387 u107 107),Z646,Z646⟩,⟨(R u65 Z1689 65),(R (R Z5143 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2451,(R Z5766 u106 106),Z2451,Z2451⟩,⟨Z3506,Z6918,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R Z7251 u28 28),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R (R (R Z4759 u12 12) u20 20) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1856,(R (R Z5330 u90 90) u106 106),Z1856,Z1856⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6149,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4022 u12 12),(R Z7590 u28 28),(R Z269 u8 8)⟩,⟨(R u71 Z1172 71),(R (R Z4946 u90 90) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),(R Z5447 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3106,Z6498,Z3106,Z3106⟩⟩,⟨⟨Z460,(R (R Z4187 u20 20) u84 84),Z7782,Z460⟩,⟨(R u126 Z1541 126),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,(R Z5618 u107 107),Z2310,Z2310⟩,⟨Z3375,Z6812,Z3375,Z3375⟩⟩,⟨⟨(R Z699 u80 80),Z4486,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1724,(R (R Z5167 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2507,(R (R Z5805 u107 107) u114 114),Z2507,Z2507⟩,⟨Z3550,Z6975,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R Z7322 u28 28),(R u1 Z43 1)⟩,⟨(R u117 Z1064 117),(R (R Z4800 u12 12) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1902,(R Z5366 u90 90),Z1902,Z1902⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),Z6247,(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 Z307 7),Z4091,(R Z7646 u28 28),(R u7 Z307 7)⟩,⟨(R u57 Z1239 57),(R Z4973 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2057,(R Z5489 u91 91),Z2057,Z2057⟩,⟨(R u126 Z3204 126),(R Z6551 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z519,(R Z4231 u114 114),Z519,Z519⟩,⟨Z1588,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1588,Z1588⟩,⟨(R Z2347 u125 125),(R Z5671 u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,Z6850,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),(R Z4560 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1766,(R (R Z5198 u90 90) u106 106),Z1766,Z1766⟩,⟨Z2617,Z5903,Z2617,Z2617⟩,⟨Z3596,Z7022,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,Z7365,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z4861 u12 12) u106 106),Z1103,Z1103⟩,⟨Z1951,(R (R Z5389 u90 90) u107 107),Z1951,Z1951⟩,⟨(R u121 Z2953 121),Z6378,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z7692 u28 28),(R u71 Z327 71)⟩,⟨Z1360,Z5035,Z1360,Z1360⟩,⟨(R u57 Z2091 57),Z5534,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u119 Z3255 119),Z6646,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z599,(R Z4315 u91 91),Z599,Z599⟩,⟨Z1639,(R (R Z5125 u20 20) u84 84),Z1639,Z1639⟩,⟨Z2418,(R (R Z5711 u106 106) u114 114),Z2418,Z2418⟩,⟨Z3458,Z6887,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z828 1),(R Z4620 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1813 u107 107),Z5234,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2667 56),Z6005,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3641,(R Z7097 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,Z7182,(R u1 Z15 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4742 u12 12) u107 107),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u44 Z1833 44),(R Z5301 u114 114),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u119 (R u117 Z2757 117) 119),Z6083,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩⟩,⟨⟨Z194,Z3885,Z7540,Z194⟩,⟨(R u7 Z1135 7),(R (R Z4916 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z5429 u91 91),Z1977,Z1977⟩,⟨(R u57 Z3030 57),(R Z6454 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4163 u20 20) u84 84),(R Z7751 u28 28),(R u65 Z418 65)⟩,⟨Z1484,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1484,Z1484⟩,⟨(R u44 Z2247 44),Z5586,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3333,Z6757,Z3333,Z3333⟩⟩,⟨⟨Z652,Z4423,Z652,Z652⟩,⟨(R u65 Z1698 65),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u44 Z2459 44),(R Z5773 u106 106),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3522,(R Z6922 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,Z7258,(R u65 Z31 65)⟩,⟨Z1023,(R (R (R Z4763 u12 12) u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z1865 u108 108),(R (R Z5334 u90 90) u114 114),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u119 (R u117 Z2863 117) 119),Z6182,(R u119 (R u117 Z2863 117) 119),(R u119 (R u117 Z2863 117) 119)⟩⟩,⟨⟨Z287,Z4055,(R Z7595 u28 28),Z287⟩,⟨Z1184,(R Z4955 u91 91),Z1184,Z1184⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5462 u91 91),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R Z3120 u108 108),Z6510,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z467,(R Z4195 u91 91),Z7797,Z467⟩,⟨Z1554,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1554,Z1554⟩,⟨(R Z2319 u46 46),Z5627,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3382,Z6831,Z3382,Z3382⟩⟩,⟨⟨Z703,Z4523,Z703,Z703⟩,⟨Z1735,(R (R Z5173 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u57 Z2522 57),Z5821,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3568,Z6986,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,Z7335,(R u65 Z63 65)⟩,⟨Z1077,(R (R Z4806 u12 12) u91 91),Z1077,Z1077⟩,⟨(R u117 Z1914 117),(R Z5372 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2939 57),Z6273,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4099 u114 114),Z7654,(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),Z4990,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,(R (R Z5497 u91 91) u114 114),Z2069,Z2069⟩,⟨(R u126 Z3208 126),Z6574,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4259 u90 90),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1600 u91 91),(R (R (R Z5109 u20 20) u84 84) u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2388 126),(R Z5678 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,Z6860,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4568 u106 106) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1776,(R Z5206 u90 90),Z1776,Z1776⟩,⟨(R u119 Z2640 119),Z5954,(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3611,Z7046,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,Z7383,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R (R Z4869 u12 12) u107 107),Z1112,Z1112⟩,⟨Z1955,(R Z5396 u90 90),Z1955,Z1955⟩,⟨(R u121 Z2961 121),Z6394,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4138 u20 20) u84 84),Z7706,(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R Z5046 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2126 121),(R Z5543 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3293 126),Z6665,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z620,(R (R Z4335 u91 91) u107 107),Z620,Z620⟩,⟨(R Z1653 u80 80),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2426,(R Z5723 u107 107),Z2426,Z2426⟩,⟨Z3472,(R Z6891 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R Z4628 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),(R Z5249 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2672 56),Z6017,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3647,(R Z7128 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,Z7210,(R u65 Z19 65)⟩,⟨Z917,(R (R (R Z4751 u12 12) u20 20) u84 84),Z917,Z917⟩,⟨Z1837,(R (R Z5316 u90 90) u91 91),Z1837,Z1837⟩,⟨(R (R u117 Z2770 117) u125 125),Z6118,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z3978 u12 12) u20 20) u84 84),Z7552,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z4929,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R (R Z5434 u91 91) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z6469,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4168 u20 20) u84 84) u114 114),(R Z7757 u28 28),(R u65 Z427 65)⟩,⟨(R Z1495 u125 125),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2254 44),Z5607,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3351,Z6772,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z663 16),(R Z4435 u107 107),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u65 Z1704 65),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2482,(R Z5781 u106 106),Z2482,Z2482⟩,⟨Z3530,Z6926,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7266,Z35⟩,⟨Z1044,(R (R Z4775 u12 12) u107 107),Z1044,Z1044⟩,⟨(R Z1869 u108 108),(R (R Z5343 u90 90) u107 107),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u119 Z2868 119),Z6202,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨Z291,Z4067,Z7612,Z291⟩,⟨Z1210,(R (R Z4960 u91 91) u114 114),Z1210,Z1210⟩,⟨Z2032,(R (R Z5471 u91 91) u106 106),Z2032,Z2032⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6526,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4215 u106 106),Z7806,(R (R Z489 u90 90) u106 106)⟩,⟨Z1566,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1566,Z1566⟩,⟨Z2330,(R Z5641 u114 114),Z2330,Z2330⟩,⟨Z3388,(R Z6839 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4531 u114 114),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1751,(R (R (R Z5181 u20 20) u84 84) u114 114),Z1751,Z1751⟩,⟨Z2570,Z5837,Z2570,Z2570⟩,⟨Z3574,(R Z6995 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,Z7347,(R u65 Z67 65)⟩,⟨Z1083,(R Z4819 u12 12),Z1083,Z1083⟩,⟨Z1928,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1928,Z1928⟩,⟨(R u57 Z2943 57),Z6358,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4120,Z7667,(R u71 Z318 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5013 u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2078,Z5510,Z2078,Z2078⟩,⟨(R (R Z3232 u55 55) u64 64),Z6594,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨Z580,(R (R Z4276 u90 90) u106 106),Z580,Z580⟩,⟨(R Z1604 u91 91),(R (R Z5115 u20 20) u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2402,Z5691,Z2402,Z2402⟩,⟨Z3446,Z6866,Z3446,Z3446⟩⟩,⟨⟨(R u16 (R (R Z779 u8 8) u12 12) 16),(R Z4588 u106 106),(R u16 (R (R Z779 u8 8) u12 12) 16),(R u16 (R (R Z779 u8 8) u12 12) 16)⟩,⟨Z1787,(R (R Z5212 u91 91) u106 106),Z1787,Z1787⟩,⟨Z2649,Z5974,Z2649,Z2649⟩,⟨Z3616,Z7056,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3873,Z7495,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1116,(R (R Z4904 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1962,(R (R Z5403 u90 90) u114 114),Z1962,Z1962⟩,⟨Z2965,(R Z6410 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4144 u20 20) u84 84),(R Z7733 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5059 u20 20) u84 84),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u44 Z2151 44),(R Z5550 u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3306 126),Z6682,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z628,(R Z4343 u91 91),Z628,Z628⟩,⟨(R Z1657 u80 80),(R (R Z5133 u20 20) u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2431,(R Z5741 u114 114),Z2431,Z2431⟩,⟨Z3491,Z6895,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z854 65),(R Z4651 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R Z5262 u114 114),Z1821,Z1821⟩,⟨(R u56 Z2683 56),Z6030,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3663,(R Z7134 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,Z7146,(R u1 Z6 1)⟩,⟨Z873,(R Z4685 u114 114),Z873,Z873⟩,⟨(R u44 Z1826 44),(R (R Z5271 u106 106) u114 114),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6070,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z182,Z3878,Z7517,Z182⟩,⟨Z1124,(R (R Z4909 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1969,(R Z5418 u91 91),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6425,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7741 u28 28),(R Z386 u80 80)⟩,⟨Z1464,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1464,Z1464⟩,⟨(R u44 Z2197 44),Z5559,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3321,Z6732,Z3321,Z3321⟩⟩,⟨⟨Z638,Z4375,Z638,Z638⟩,⟨(R u1 Z1672 1),(R (R Z5140 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2448 u107 107),(R (R Z5760 u106 106) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3501,Z6905,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3732,Z7242,(R u65 Z24 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4756 u12 12) u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1850,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1850,Z1850⟩,⟨(R u62 Z2789 62),Z6142,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z247,(R Z4002 u12 12),Z7582,Z247⟩,⟨(R u71 Z1167 71),(R (R Z4937 u90 90) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),(R Z5441 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6493 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z446,(R (R Z4183 u20 20) u84 84),Z7770,Z446⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z5612 u106 106),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3359,(R Z6808 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z687,Z4469,Z687,Z687⟩,⟨Z1718,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1718,Z1718⟩,⟨(R Z2504 u80 80),(R Z5800 u107 107),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3546,Z6965,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,Z7308,(R u1 Z40 1)⟩,⟨Z1054,(R (R Z4797 u12 12) u90 90),Z1054,Z1054⟩,⟨(R Z1894 u53 53),(R (R Z5353 u90 90) u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2897 56),Z6226,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z296,(R Z4084 u106 106),Z7637,Z296⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4970 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2044 56),(R (R Z5479 u91 91) u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3201 126),(R Z6546 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4223,Z7824,(R Z514 u12 12)⟩,⟨Z1581,(R (R Z5102 u20 20) u84 84),Z1581,Z1581⟩,⟨(R Z2344 u125 125),(R Z5665 u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3417,(R Z6845 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4555 u106 106) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5193 u90 90) u91 91),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2585,(R Z5856 u114 114),Z2585,Z2585⟩,⟨Z3593,Z7009,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z87,Z3837,(R Z7359 u28 28),Z87⟩,⟨(R Z1100 u30 30),(R Z4842 u12 12),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1948 u46 46),(R (R Z5383 u90 90) u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2949 121),Z6370,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7689 u28 28),(R u71 Z324 71)⟩,⟨Z1355,(R (R Z5023 u107 107) u114 114),Z1355,Z1355⟩,⟨Z2083,(R Z5515 u114 114),Z2083,Z2083⟩,⟨(R u119 Z3246 119),Z6629,(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4296 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1633,(R (R Z5120 u20 20) u84 84),Z1633,Z1633⟩,⟨Z2412,(R (R Z5708 u106 106) u107 107),Z2412,Z2412⟩,⟨Z3454,Z6876,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4599 u107 107) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1792,Z5222,Z1792,Z1792⟩,⟨(R u119 Z2658 119),Z5998,(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3633,Z7062,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,Z7161,(R u1 Z12 1)⟩,⟨(R Z887 u20 20),Z4732,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1830,(R (R Z5279 u107 107) u114 114),Z1830,Z1830⟩,⟨(R u119 (R u117 Z2748 117) 119),Z6079,(R u119 (R u117 Z2748 117) 119),(R u119 (R u117 Z2748 117) 119)⟩⟩,⟨⟨(R Z190 u84 84),Z3882,(R Z7529 u28 28),(R Z190 u84 84)⟩,⟨Z1128,(R (R Z4913 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1974,(R Z5424 u91 91),Z1974,Z1974⟩,⟨(R u57 Z3021 57),Z6438,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4159 u20 20) u84 84),(R Z7746 u28 28),(R u1 Z398 1)⟩,⟨(R Z1472 u30 30),(R (R Z5068 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2243 44),Z5571,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3326,Z6748,Z3326,Z3326⟩⟩,⟨⟨Z647,Z4391,Z647,Z647⟩,⟨(R u65 Z1692 65),(R (R Z5146 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u107 107),(R Z5767 u106 106),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3517,Z6919,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R Z7252 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4760 u12 12) u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1857,(R (R Z5331 u90 90) u107 107),Z1857,Z1857⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6150,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4042 u12 12),(R Z7591 u28 28),(R Z270 u8 8)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z4952 u91 91),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u71 Z2018 71),(R Z5457 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3115,Z6502,Z3115,Z3115⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4188 u20 20) u84 84),Z7784,(R Z461 u12 12)⟩,⟨(R u126 Z1542 126),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2313,(R (R Z5619 u107 107) u114 114),Z2313,Z2313⟩,⟨Z3376,Z6821,Z3376,Z3376⟩⟩,⟨⟨(R Z700 u80 80),(R Z4515 u106 106),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1726,(R (R Z5170 u20 20) u84 84),Z1726,Z1726⟩,⟨(R u57 Z2509 57),(R (R Z5806 u107 107) u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z6976,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,Z7326,(R u1 Z44 1)⟩,⟨(R u117 Z1067 117),(R (R Z4802 u12 12) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R (R Z5367 u90 90) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6269,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4092,(R Z7647 u28 28),(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),Z4977,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,(R Z5492 u91 91),Z2058,Z2058⟩,⟨(R u126 Z3205 126),(R Z6558 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z540 u91 91),Z4248,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1589,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1589,Z1589⟩,⟨(R u126 Z2377 126),(R Z5672 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z6856,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),(R Z4563 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,(R Z5200 u90 90),Z1770,Z1770⟩,⟨Z2623,Z5911,Z2623,Z2623⟩,⟨Z3608,Z7024,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,Z7370,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R (R Z4862 u12 12) u106 106) u114 114),Z1105,Z1105⟩,⟨Z1952,(R Z5390 u90 90),Z1952,Z1952⟩,⟨(R u121 Z2955 121),Z6379,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4135 u20 20) u84 84),(R Z7695 u28 28),(R u71 Z328 71)⟩,⟨Z1361,Z5040,Z1361,Z1361⟩,⟨(R u57 Z2095 57),Z5540,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u119 Z3257 119),Z6653,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z602,(R Z4319 u91 91),Z602,Z602⟩,⟨Z1641,(R (R Z5126 u20 20) u84 84),Z1641,Z1641⟩,⟨Z2422,(R Z5715 u106 106),Z2422,Z2422⟩,⟨Z3469,Z6888,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z830 1),Z4623,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1814,(R Z5241 u114 114),Z1814,Z1814⟩,⟨Z2668,Z6006,Z2668,Z2668⟩,⟨Z3642,Z7101,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,Z7207,(R u1 Z16 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4745 u12 12) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1834,Z5312,Z1834,Z1834⟩,⟨(R u119 (R u117 Z2758 117) 119),Z6094,(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,Z7541,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4919 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R Z5430 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),Z6458,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4164 u20 20) u84 84),(R Z7752 u28 28),(R u65 Z421 65)⟩,⟨Z1485,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1485,Z1485⟩,⟨(R u44 Z2248 44),Z5600,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3335,Z6758,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z653 16),Z4427,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u65 Z1700 65),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u44 (R u16 Z2461 16) 44),(R (R Z5774 u106 106) u114 114),(R u44 (R u16 Z2461 16) 44),(R u44 (R u16 Z2461 16) 44)⟩,⟨Z3524,Z6923,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,Z7259,(R u65 Z32 65)⟩,⟨Z1024,(R (R (R Z4766 u12 12) u20 20) u84 84),Z1024,Z1024⟩,⟨(R Z1866 u108 108),(R Z5339 u90 90),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u119 (R u117 Z2864 117) 119),Z6186,(R u119 (R u117 Z2864 117) 119),(R u119 (R u117 Z2864 117) 119)⟩⟩,⟨⟨Z288,Z4056,Z7599,Z288⟩,⟨(R u56 Z1191 56),(R (R Z4957 u91 91) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5463 u91 91),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R Z3121 u108 108),Z6511,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z477,Z4199,Z7798,Z477⟩,⟨Z1555,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z1555,Z1555⟩,⟨(R Z2320 u46 46),(R Z5632 u114 114),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3384,Z6832,Z3384,Z3384⟩⟩,⟨⟨(R Z704 u80 80),Z4524,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1736,(R (R Z5176 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5823 u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3569,(R Z6992 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,Z7337,(R u65 Z64 65)⟩,⟨Z1079,(R (R Z4808 u12 12) u91 91),Z1079,Z1079⟩,⟨Z1919,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z6286,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4100 u114 114),Z7657,(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R Z4992 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,(R (R Z5498 u91 91) u114 114),Z2071,Z2071⟩,⟨(R u126 Z3209 126),Z6577,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4263 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1601 u91 91),(R (R Z5110 u20 20) u84 84),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u126 Z2390 126),(R Z5679 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,Z6861,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z749 71),(R Z4581 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1777,(R Z5207 u90 90),Z1777,Z1777⟩,⟨(R u119 Z2644 119),Z5958,(R u119 Z2644 119),(R u119 Z2644 119)⟩,⟨Z3613,Z7047,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,Z7385,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R (R (R Z4870 u12 12) u107 107) u114 114),Z1113,Z1113⟩,⟨Z1957,(R (R Z5397 u90 90) u114 114),Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z6402,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4139 u20 20) u84 84),Z7712,(R u71 Z332 71)⟩,⟨Z1439,Z5056,Z1439,Z1439⟩,⟨(R u121 Z2128 121),(R Z5544 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3294 126),Z6666,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z621,(R (R Z4336 u91 91) u107 107),Z621,Z621⟩,⟨Z1654,(R (R Z5130 u20 20) u84 84),Z1654,Z1654⟩,⟨Z2427,(R Z5732 u114 114),Z2427,Z2427⟩,⟨Z3475,Z6892,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z847 65),Z4644,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R Z5258 u106 106),Z1818,Z1818⟩,⟨(R u56 Z2677 56),Z6018,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3649,(R Z7130 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R Z7217 u28 28),(R u65 Z20 65)⟩,⟨Z935,(R (R (R (R Z4752 u12 12) u20 20) u84 84) u90 90),Z935,Z935⟩,⟨(R u44 Z1838 44),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2772,Z6122,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z3980 u12 12) u20 20) u84 84),Z7554,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4931 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z5435 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),Z6470,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4171 u20 20) u84 84),(R Z7760 u28 28),(R u65 Z428 65)⟩,⟨(R Z1496 u125 125),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2256 44),(R (R Z5608 u106 106) u107 107),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3352,Z6773,Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4439,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1706,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1706,Z1706⟩,⟨Z2488,(R Z5788 u106 106),Z2488,Z2488⟩,⟨Z3531,Z6927,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,Z7272,(R u1 Z36 1)⟩,⟨(R Z1046 u53 53),(R Z4779 u12 12),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1870 u108 108),(R Z5344 u90 90),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u119 Z2869 119),Z6206,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z292,Z4071,Z7613,Z292⟩,⟨Z1222,(R Z4961 u91 91),Z1222,Z1222⟩,⟨Z2035,(R (R Z5472 u91 91) u106 106),Z2035,Z2035⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6534 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4216 u106 106),Z7810,(R (R Z490 u90 90) u106 106)⟩,⟨Z1571,(R (R (R (R Z5096 u20 20) u84 84) u91 91) u114 114),Z1571,Z1571⟩,⟨Z2334,(R Z5642 u114 114),Z2334,Z2334⟩,⟨Z3390,(R Z6840 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4532 u114 114),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R (R Z5182 u20 20) u84 84) u114 114),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2573,(R Z5841 u114 114),Z2573,Z2573⟩,⟨Z3575,(R Z6996 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R Z7353 u28 28),(R u65 Z68 65)⟩,⟨Z1086,(R Z4825 u12 12),Z1086,Z1086⟩,⟨Z1931,(R (R Z5377 u90 90) u106 106),Z1931,Z1931⟩,⟨(R u57 Z2944 57),Z6359,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4122 u20 20) u84 84),Z7673,(R u71 Z319 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5014 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2079 u120 120),(R Z5511 u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3233 u55 55) u64 64),Z6602,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z586,(R (R Z4279 u90 90) u107 107),Z586,Z586⟩,⟨(R Z1605 u91 91),(R (R Z5116 u20 20) u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2403,Z5692,Z2403,Z2403⟩,⟨Z3447,Z6867,Z3447,Z3447⟩⟩,⟨⟨(R u16 (R (R Z780 u8 8) u12 12) 16),(R Z4592 u107 107),(R u16 (R (R Z780 u8 8) u12 12) 16),(R u16 (R (R Z780 u8 8) u12 12) 16)⟩,⟨Z1788,(R (R Z5213 u91 91) u107 107),Z1788,Z1788⟩,⟨(R u119 Z2651 119),Z5978,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3619,(R Z7058 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3874,Z7506,(R (R Z163 u8 8) u12 12)⟩,⟨Z1118,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1118,Z1118⟩,⟨Z1963,(R (R Z5406 u90 90) u114 114),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6411 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4146 u20 20) u84 84),(R Z7734 u28 28),(R u71 Z364 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5060 u20 20) u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2161 u46 46),(R Z5552 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3315 u120 120),Z6702,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z629,(R Z4344 u91 91),Z629,Z629⟩,⟨(R Z1658 u80 80),(R (R Z5136 u20 20) u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2435,Z5752,Z2435,Z2435⟩,⟨Z3493,Z6896,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z856 65),(R Z4652 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z5266,Z1822,Z1822⟩,⟨(R Z2690 u20 20),Z6031,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3665,(R Z7135 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39930 ok39930)
