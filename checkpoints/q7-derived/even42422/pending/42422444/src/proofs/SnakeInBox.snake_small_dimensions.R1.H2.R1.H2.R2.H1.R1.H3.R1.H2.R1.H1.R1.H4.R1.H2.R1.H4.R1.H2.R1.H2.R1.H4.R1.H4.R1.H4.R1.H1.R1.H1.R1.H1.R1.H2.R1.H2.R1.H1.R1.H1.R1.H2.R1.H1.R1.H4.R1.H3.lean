import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s19761 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486511180285328752694) (lf 57349) (lf 57349)) (node (lf 4228243495) (lf 792716002487304214) (lf 4228243495) (lf 4228243495)) (lf 123709622493385) (lf 3539285)) (node (node (lf 80999653353768227677749252) (lf 1053958868151599188) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 136352328261814) (lf 936859785516154954) (lf 136352328261814) (lf 136352328261814)) (lf 131407277777063) (lf 1116994971229945914)) (node (node (lf 116558702747794) (lf 6125057697579801018376) (lf 116558702747794) (lf 116558702747794)) (lf 48933166964745) (lf 1657385143260479568) (lf 136349911810076)) (node (node (lf 12013838499) (lf 7674539165976971395084) (lf 12013838499) (lf 12013838499)) (lf 1712209) (lf 3260685) (lf 1116987273641361452))) (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (node (lf 4362477615) (lf 6494001601647080685604) (lf 4362477615) (lf 4362477615)) (lf 1794261) (lf 3285391)) (node (node (lf 1302673) (lf 136354475212896) (lf 1302673) (lf 1302673)) (node (lf 860289795624386718) (lf 999913472794427462) (lf 860289795624386718) (lf 860289795624386718)) (lf 7047258185) (lf 774704900767809564)) (node (node (lf 729109) (lf 882806691161735176) (lf 729109) (lf 729109)) (lf 119310502109321) (lf 2023635) (lf 981884780365135912)) (node (node (lf 11074289796) (lf 7231817312605183361044) (lf 11074289796) (lf 11074289796)) (lf 6107586579) (lf 3178785) (lf 11543543852))) (node (node (node (lf 9463472261) (lf 9150503904843137646664) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 828759099599880230) (lf 12282388643) (lf 12282388643)) (lf 1008928926708908190) (lf 3416479)) (node (node (lf 401425) (lf 936856482887630916) (lf 401425) (lf 401425)) (lf 14161633475) (lf 1925227) (lf 819740897712701468)) (node (node (lf 1946329101) (lf 7674755336560062316552) (lf 1946329101) (lf 1946329101)) (lf 1053955576194228418) (lf 16712130743) (lf 954875276826345512)) (node (node (lf 8486322024707295297670) (lf 7010510426915794632724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14564368533) (lf 3506485) (lf 13422362676))) (node (node (node (lf 1122439) (lf 9150539935839179931724) (lf 1122439) (lf 1122439)) (node (lf 105015777091751) (lf 8560226090190170095654) (lf 105015777091751) (lf 105015777091751)) (lf 15772442819) (lf 116553870016519)) (node (node (lf 14161191059) (lf 666607516339306504) (lf 14161191059) (lf 14161191059)) (lf 954873085387358340) (lf 1957999) (lf 8486421093999130017820)) (node (node (lf 6375858207) (lf 7453151215494289850380) (lf 6375858207) (lf 6375858207)) (lf 1695823) (lf 1007675) (lf 1035947767908483112)) (node (node (lf 15772115119) (lf 7969876226739257507860) (lf 15772115119) (lf 15772115119)) (lf 53332287332425) (lf 3342663) (lf 136347495727156)))) (node (node (node (node (lf 548869) (lf 1053942375477182518) (lf 548869) (lf 548869)) (node (lf 11879702695) (lf 936849887629803542) (lf 11879702695) (lf 11879702695)) (lf 1794139) (lf 3277151)) (node (node (lf 95117487743109) (lf 126458065109076) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015911276699) (lf 1044953873154637912) (lf 105015911276699) (lf 105015911276699)) (lf 1108016365787996386) (lf 109960223293512)) (node (node (lf 1237015) (lf 7969732104954111623176) (lf 1237015) (lf 1237015)) (lf 44535120437257) (lf 1007735) (lf 1008900880973791272)) (node (node (lf 15235080355) (lf 936849886958714892) (lf 15235080355) (lf 15235080355)) (lf 6510223433) (lf 3260687) (lf 864785693166534700))) (node (node (node (lf 1597587) (lf 9150503900445091135552) (lf 1597587) (lf 1597587)) (node (lf 4362477609) (lf 8191102056431446442020) (lf 4362477609) (lf 4362477609)) (lf 1843405) (lf 3482023)) (node (node (lf 1433735) (lf 15704342628) (lf 1433735) (lf 1433735)) (node (lf 12953567416) (lf 8560226109981379395658) (lf 12953567416) (lf 12953567416)) (lf 57731139051561) (lf 918820090991149084)) (node (node (lf 50031738724379) (lf 972878683709308936) (lf 50031738724379) (lf 50031738724379)) (lf 128107132035209) (lf 1728691) (lf 1053942375476805672)) (node (node (lf 56628540153895) (lf 6125057704176870785044) (lf 56628540153895) (lf 56628540153895)) (lf 1794259) (lf 3260711) (lf 136350985551916))) (node (node (node (lf 10000375941) (lf 119860189937736) (lf 10000375941) (lf 10000375941)) (node (lf 837769598262853778) (lf 882806693175001126) (lf 837769598262853778) (lf 837769598262853778)) (lf 6510288977) (lf 3539325)) (node (node (lf 11879456909) (lf 7231754255613330292744) (lf 11879456909) (lf 11879456909)) (lf 46734412161093) (lf 15772442827) (lf 1035913683047710748)) (node (node (lf 10537312397) (lf 8781587002582412951560) (lf 10537312397) (lf 10537312397)) (lf 44535388921925) (lf 2039929) (lf 1035940071326973992)) (node (node (lf 26940786663433) (lf 7969741118750436147220) (lf 26940786663433) (lf 26940786663433)) (lf 14967054547) (lf 3277119) (lf 1117004865827602484))) (node (node (node (lf 2751602697) (lf 9150593979034708475980) (lf 2751602697) (lf 2751602697)) (node (lf 105015642841239) (lf 972878686393663536) (lf 105015642841239) (lf 105015642841239)) (lf 107598678076773038304280644) (lf 126452897726504)) (node (node (lf 12013756563) (lf 8559955857719852957704) (lf 12013756563) (lf 12013756563)) (lf 12027736542807803314182) (lf 131407411994831) (lf 9150539909450900865052)) (node (node (lf 12819095703) (lf 8559955859918876213260) (lf 12819095703) (lf 12819095703)) (lf 5302214727) (lf 3187075) (lf 1053965465221333032)) (node (node (lf 1417261) (lf 7674755343157132083220) (lf 1417261) (lf 1417261)) (lf 5973385289) (lf 3244363) (lf 15704342580)))) (node (node (node (node (lf 286739) (lf 7527172404258653405242) (lf 286739) (lf 286739)) (node (lf 1564847) (lf 7674728322658879438870) (lf 1564847) (lf 1564847)) (lf 14967070923) (lf 3514795)) (node (node (lf 918828892453707908) (lf 8634085152666482901082) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1564735) (lf 972885277557702724) (lf 1564735) (lf 1564735)) (lf 1108016365720846502) (lf 14228185172)) (node (node (lf 819742003734659206) (lf 828753600028393480) (lf 819742003734659206) (lf 819742003734659206)) (lf 57730333810761) (lf 1007715) (lf 116553870114856)) (node (node (lf 29140078370853) (lf 828744804740546580) (lf 29140078370853) (lf 29140078370853)) (lf 8265082710607389065360) (lf 3277079) (lf 954857685714108460))) (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (node (lf 105564995961004) (lf 8560081973902582349860) (lf 105564995961004) (lf 105564995961004)) (lf 1679517) (lf 3375481)) (node (node (lf 1695919) (lf 666607519493423112) (lf 1695919) (lf 1695919)) (lf 4765294659) (lf 66527500509225) (lf 85768618180636)) (node (node (lf 120409073868947) (lf 882780298453483528) (lf 120409073868947) (lf 120409073868947)) (lf 1044953874296242312) (lf 958549) (lf 105559827677224)) (node (node (lf 88859811120682653817520134) (lf 7231862348601457147924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 46734814781461) (lf 3457321) (lf 1035930175722176564))) (node (node (node (lf 13221666949) (lf 1117002666804543560) (lf 13221666949) (lf 13221666949)) (node (lf 1387172460461588500) (lf 972878685722574886) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15101272273) (lf 85770967089180)) (node (node (lf 14027202705) (lf 5534689829625983565832) (lf 14027202705) (lf 14027202705)) (lf 97926090784102505085681668) (lf 7315742797) (lf 864776897073512476)) (node (node (lf 253975) (lf 5682263784414951669772) (lf 253975) (lf 253975)) (lf 12249124497688531386436) (lf 1693419988130267224) (lf 1008922871206674472)) (node (node (lf 57727649128485) (lf 7969786154746709934100) (lf 57727649128485) (lf 57727649128485)) (lf 16577667223) (lf 3195205) (lf 1035944469373550644))) (node (node (node (lf 900799099506311300) (lf 9150621000632472748108) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135802505322647) (lf 936856486981271620) (lf 135802505322647) (lf 135802505322647)) (lf 1892455) (lf 116557292929076)) (node (node (lf 3557007381) (lf 6493929528659879837704) (lf 3557007381) (lf 3557007381)) (lf 44535120453701) (lf 1076488969238724782) (lf 8634085118581622439964)) (node (node (lf 532509) (lf 7453160222693544607756) (lf 532509) (lf 532509)) (lf 7449731143) (lf 3350935) (lf 819240)) (node (node (lf 11879686309) (lf 8191327227616722354196) (lf 11879686309) (lf 11879686309)) (lf 8120967257) (lf 3178833) (lf 918834386253217846)))) (node (node (node (node (lf 1106053) (lf 9150566947541339553850) (lf 1106053) (lf 1106053)) (node (lf 16040583343) (lf 8560226081394077073430) (lf 16040583343) (lf 16040583343)) (lf 122610245066907) (lf 3457381)) (node (node (lf 647199) (lf 136354072559706) (lf 647199) (lf 647199)) (node (lf 106115691405471) (lf 8560226106682844512324) (lf 106115691405471) (lf 106115691405471)) (lf 8121032807) (lf 15033491552)) (node (node (lf 188425) (lf 8560036922513145774088) (lf 188425) (lf 188425)) (lf 99135754527527676485861384) (lf 811059) (lf 426024)) (node (node (lf 55528894275589) (lf 8559964871516177481748) (lf 55528894275589) (lf 55528894275589)) (lf 1008921229187940496) (lf 3244315) (lf 8634085127377715462188))) (node (node (node (lf 2483134469) (lf 136352327729216) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 7969876235535350530084) (lf 1466419) (lf 1466419)) (lf 12913153249393756454942) (lf 3539321)) (node (node (lf 3288473613) (lf 792723702625468452) (lf 3288473613) (lf 3288473613)) (lf 6644359235) (lf 15638249672) (lf 774704901304713244)) (node (node (lf 981886983952621714) (lf 8560172030501967134728) (lf 981886983952621714) (lf 981886983952621714)) (lf 99740291179273090748661770) (lf 8121147447) (lf 109957874253864)) (node (node (lf 819750800901554310) (lf 8560027921910960783380) (lf 819750800901554310) (lf 819750800901554310)) (lf 12544308434414017740820) (lf 3375413) (lf 12885426228))) (node (node (node (lf 73735) (lf 128656283091016) (lf 73735) (lf 73735)) (node (lf 65424633159703) (lf 7969876236634862157862) (lf 65424633159703) (lf 65424633159703)) (lf 7181475939) (lf 1116978478555529244)) (node (node (lf 1812127763) (lf 6493920521460625080328) (lf 1812127763) (lf 1812127763)) (lf 117111478853765) (lf 892973) (lf 9150485866255372320796)) (node (node (lf 4228112411) (lf 828743704692031500) (lf 4228112411) (lf 4228112411)) (lf 112713566560397) (lf 136905708208312) (lf 1117009263874179112)) (node (node (lf 10920940892388331913224) (lf 1044936278552674324) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 135254427451542) (lf 3211591) (lf 123152013983796))) (node (node (node (lf 106507) (lf 119860995244116) (lf 106507) (lf 106507)) (node (lf 9076653868811560468630) (lf 114361557975110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61029808136231) (lf 954863185621057590)) (node (node (lf 117108525670547) (lf 7674521149379438624776) (lf 117108525670547) (lf 117108525670547)) (lf 48933703852103) (lf 7449944145) (lf 1116978477548732444)) (node (node (lf 10625756967207314882576) (lf 828747003226963980) (lf 10625756967207314882576) (lf 10625756967207314882576)) (lf 16040730831) (lf 3326217) (lf 16643981352)) (node (node (lf 1433647) (lf 6494001593950499291158) (lf 1433647) (lf 1433647)) (lf 16711885013) (lf 3342673) (lf 8486457137089800208438))))) (node (node (node (node (node (lf 90117) (lf 8634085132875273601078) (lf 90117) (lf 90117)) (node (lf 7449468967) (lf 7674638250666331865110) (lf 7449468967) (lf 7449468967)) (lf 136903762026697) (lf 3391835)) (node (node (lf 81000833945388945089052676) (lf 1117009263874310228) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16644571321) (lf 972891881070067792) (lf 16644571321) (lf 16644571321)) (lf 135805324288167) (lf 900825487650652224)) (node (node (lf 116558232961156) (lf 6493992579054663139336) (lf 116558232961156) (lf 116558232961156)) (lf 57729259986953) (lf 1657385143260479536) (lf 94561490010152)) (node (node (lf 15235063971) (lf 7969687071156861091852) (lf 15235063971) (lf 15235063971)) (lf 53331750395977) (lf 3326221) (lf 11543150636))) (node (node (node (lf 1335431) (lf 136351925076026) (lf 1335431) (lf 1335431)) (node (lf 35737416605737) (lf 828753601907441700) (lf 35737416605737) (lf 35737416605737)) (lf 1794253) (lf 3408241)) (node (node (lf 1433745) (lf 1117019159478976612) (lf 1433745) (lf 1433745)) (node (lf 4362592305) (lf 1044949469739221062) (lf 4362592305) (lf 4362592305)) (lf 7047258153) (lf 85765396955164)) (node (node (lf 5972860937) (lf 101164197134344) (lf 5972860937) (lf 5972860937)) (lf 128106595131529) (lf 2023603) (lf 1008906378532012072)) (node (node (lf 94569074278532) (lf 693635711173345300) (lf 94569074278532) (lf 94569074278532)) (lf 1745107) (lf 3277089) (lf 9150620983040286703660))) (node (node (node (lf 10000343173) (lf 112163608428616) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 7969786164642314584102) (lf 12282388627) (lf 12282388627)) (lf 1843297) (lf 3441021)) (node (node (lf 663569) (lf 972891876976427088) (lf 663569) (lf 663569)) (lf 15235375299) (lf 13355992209000642732130) (lf 900805692213329948)) (node (node (lf 1279038238836817932) (lf 7969903241739952013320) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1053962173263995074) (lf 2023655) (lf 981896874993221672)) (node (node (lf 26940786663461) (lf 7231871355800711905300) (lf 26940786663461) (lf 26940786663461)) (lf 119311307415701) (lf 3522869) (lf 954875276826345524))) (node (node (node (lf 1237127) (lf 116561923440716) (lf 1237127) (lf 1237127)) (node (lf 105015777091735) (lf 8560289140584953397286) (lf 105015777091735) (lf 105015777091735)) (lf 15772442787) (lf 116557292929064)) (node (node (lf 10403111059) (lf 7674512142180183867400) (lf 10403111059) (lf 10403111059)) (lf 954875284611965060) (lf 7449960551) (lf 9150503880653881835548)) (node (node (lf 10671579287) (lf 7674512144379207122956) (lf 10671579287) (lf 10671579287)) (lf 5436465227) (lf 1007725) (lf 1117012562409111592)) (node (node (lf 102266259734690) (lf 8191237155624174780436) (lf 102266259734690) (lf 102266259734690)) (lf 66526963769429) (lf 3408201) (lf 819252)))) (node (node (node (node (lf 155659) (lf 12214632502) (lf 155659) (lf 155659)) (node (lf 12819243183) (lf 972878684648833046) (lf 12819243183) (lf 12819243183)) (lf 52232909840411) (lf 3318163)) (node (node (lf 95118293082253) (lf 128657088397396) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819325083) (lf 1071975470918910040) (lf 12819325083) (lf 12819325083)) (lf 1071984270166999206) (lf 13422878792)) (node (node (lf 10256632915856606773254) (lf 8191093033839028895752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 57730333745221) (lf 974947) (lf 1116987273641295912)) (node (node (lf 1466531) (lf 1044936278015803404) (lf 1466531) (lf 1466531)) (lf 101553310987325458780586000) (lf 3293455) (lf 105564659515436))) (node (node (node (lf 1597603) (lf 116561118134336) (lf 1597603) (lf 1597603)) (node (lf 106114751783085) (lf 8560036937906308562980) (lf 106114751783085) (lf 106114751783085)) (lf 1843357) (lf 3359091)) (node (node (lf 1695879) (lf 16643981412) (lf 1695879) (lf 1695879)) (node (lf 12953567408) (lf 8560262142076933308496) (lf 12953567408) (lf 12953567408)) (lf 8121032777) (lf 954848888546983964)) (node (node (lf 85232590831888008332066826) (lf 999900281473581064) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 128107668906121) (lf 135255098540210) (lf 12214255656)) (node (node (lf 56628540137507) (lf 6493992585651732906004) (lf 56628540137507) (lf 56628540137507)) (lf 1728707) (lf 3309863) (lf 837769590141796404))) (node (node (node (lf 11074117765) (lf 1008916274405441608) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461703204) (lf 101166210400294) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1585320401457315920) (lf 3383707)) (node (node (lf 14026940557) (lf 7453115184498247565320) (lf 14026940557) (lf 14026940557)) (lf 55530505183301) (lf 130857656139978) (lf 1116978477548339228)) (node (node (lf 86321998758028) (lf 8560262102494514708488) (lf 86321998758028) (lf 86321998758028)) (lf 44535388921869) (lf 13872496543863466164312) (lf 1117004865827602472)) (node (node (lf 57727649128487) (lf 828759098391920660) (lf 57727649128487) (lf 57727649128487)) (lf 14564352151) (lf 3350935) (lf 13690830900))) (node (node (node (lf 4899282953) (lf 1053954470105088076) (lf 4899282953) (lf 4899282953)) (node (lf 100617327796375) (lf 1044936280431722544) (lf 100617327796375) (lf 100617327796375)) (lf 107598678076773038304280612) (lf 136348502523944)) (node (node (lf 14161240211) (lf 8781316786604770230280) (lf 14161240211) (lf 14161240211)) (lf 12027736546106405347334) (lf 131407411994799) (lf 116558702215196)) (node (node (lf 14966579351) (lf 8781316788803793485836) (lf 14966579351) (lf 14966579351)) (lf 6375989323) (lf 3227907) (lf 15033172008)) (node (node (lf 26941055082509) (lf 7969930269934786052116) (lf 26941055082509) (lf 26941055082509)) (lf 8120901717) (lf 3342667) (lf 16643981364)))) (node (node (node (node (lf 548883) (lf 109963645616186) (lf 548883) (lf 548883)) (node (lf 1958063) (lf 936831191234428950) (lf 1958063) (lf 1958063)) (lf 14967070875) (lf 3375461)) (node (node (lf 385035) (lf 1053962166686482522) (lf 385035) (lf 385035)) (node (lf 96111964126363120197550110) (lf 999906875724578884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1908841) (lf 1117012563415990362)) (node (node (lf 188437) (lf 7674593206973476683784) (lf 188437) (lf 188437)) (lf 48933703852041) (lf 1007699) (lf 123151745187880)) (node (node (lf 55528357437477) (lf 7231799298206673846292) (lf 55528357437477) (lf 55528357437477)) (lf 941365585509941392) (lf 3326231) (lf 116559775957036))) (node (node (node (lf 2483101701) (lf 12885721152) (lf 2483101701) (lf 2483101701)) (node (lf 97318457409680) (lf 909828290805055524) (lf 97318457409680) (lf 97318457409680)) (lf 1826911) (lf 3408249)) (node (node (lf 927837191354318982) (lf 666607519896076296) (lf 927837191354318982) (lf 927837191354318982)) (lf 5033730115) (lf 136904835915977) (lf 1035913683047612444)) (node (node (lf 837756402579759250) (lf 7453367386077380771848) (lf 837756402579759250) (lf 837756402579759250)) (lf 1044953874766045320) (lf 958517) (lf 12885426216)) (node (node (lf 88859811120685952419553286) (lf 738671707447132180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 48933972254741) (lf 3522857) (lf 1116994970222805044))) (node (node (node (lf 13221798021) (lf 13422592072) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 999900283486847014) (lf 1499191) (lf 1499191)) (lf 123709958062288) (lf 819740903148535836)) (node (node (lf 936845489248239752) (lf 5682263782215928414216) (lf 936845489248239752) (lf 936845489248239752)) (lf 97926681079912863791333380) (lf 7315742765) (lf 8486367050803601473564)) (node (node (lf 516127) (lf 6051198665889813790732) (lf 516127) (lf 516127)) (lf 12249124497688531337228) (lf 136904835801273) (lf 116554944118824)) (node (node (lf 57727112224777) (lf 882806691967041556) (lf 57727112224777) (lf 57727112224777)) (lf 16577716375) (lf 3227973) (lf 1117009263874179124))) (node (node (node (lf 900799099506311300) (lf 126457528238156) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651925158) (lf 1044942878038360132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 61029942616135) (lf 126452897726516)) (node (node (lf 5704491029) (lf 828744803935240200) (lf 5704491029) (lf 5704491029)) (lf 48933166964805) (lf 131407344681134) (lf 9150593952646429409308)) (node (node (lf 794653) (lf 7674521151578461880332) (lf 794653) (lf 794653)) (lf 7449862223) (lf 3482023) (lf 1117019159478976552)) (node (node (lf 11879686285) (lf 8560262109091584475156) (lf 11879686285) (lf 11879686285)) (lf 8120901705) (lf 3211601) (lf 8486421108292781178934)))) (node (node (node (node (lf 1204357) (lf 119859250413626) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 828753601236353050) (lf 1450033) (lf 1450033)) (lf 122610245001371) (lf 3506533)) (node (node (lf 647215) (lf 1117015860944076896) (lf 647215) (lf 647215)) (node (lf 7084410014100092207262) (lf 8191327254005001420868) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7047274569) (lf 126452897726564)) (node (node (lf 729111) (lf 828759097586614280) (lf 729111) (lf 729111)) (lf 128107132035269) (lf 679987) (lf 837769590141796392)) (node (node (lf 94569074278532) (lf 6051225691885624573972) (lf 94569074278532) (lf 94569074278532)) (lf 1728595) (lf 3277083) (lf 9150593961442522431532))) (node (node (node (lf 4630618117) (lf 7822338331533634011208) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 7969930278730879074340) (lf 3691421747) (lf 3691421747)) (lf 1576312652513787934) (lf 3187075)) (node (node (lf 5435957261) (lf 1044925281758674980) (lf 5435957261) (lf 5435957261)) (lf 13624713411) (lf 136355080093896) (lf 774704904525938716)) (node (node (lf 1286173) (lf 936823494653034504) (lf 1286173) (lf 1286173)) (lf 99740291233317385788735498) (lf 7986798647) (lf 1035937872303685672)) (node (node (lf 1035923583015338118) (lf 8781388850795878055956) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12544308436063486509076) (lf 3391797) (lf 918844280247222324))) (node (node (node (lf 188423) (lf 136352864600136) (lf 188423) (lf 188423)) (node (lf 11437512780695877238806) (lf 972868784883286054) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15772475619) (lf 9060122664)) (node (node (lf 10134659219) (lf 828743704423596040) (lf 10134659219) (lf 10134659219)) (lf 954875284611965122) (lf 7315693645) (lf 109961632350236)) (node (node (lf 6375596059) (lf 7010429357724455305228) (lf 6375596059) (lf 6375596059)) (lf 14027432133) (lf 1121531562716496056) (lf 14227767336)) (node (node (lf 15772016813) (lf 882786895523250196) (lf 15772016813) (lf 15772016813)) (lf 135254830153878) (lf 3227975) (lf 1053965465221333044))) (node (node (node (lf 221195) (lf 1008922871475208276) (lf 221195) (lf 221195)) (node (lf 136902151184567) (lf 118759604551750) (lf 136902151184567) (lf 136902151184567)) (lf 131407277777123) (lf 100064618643510)) (node (node (lf 117108525670533) (lf 7969669054559328321544) (lf 117108525670533) (lf 117108525670533)) (lf 57729796874311) (lf 7449944113) (lf 10469802012)) (node (node (lf 2617548835) (lf 7231817308207136849932) (lf 2617548835) (lf 2617548835)) (lf 14966972619) (lf 3178765) (lf 819749693805723692)) (node (node (lf 3288719399) (lf 828753600967917590) (lf 3288719399) (lf 3288719399)) (lf 15101272265) (lf 3391829) (lf 8634031089679745056822))))) (node (node (node (node (node (lf 155653) (lf 123157516910646) (lf 155653) (lf 155653)) (node (lf 7449600047) (lf 7969786155846221561878) (lf 7449600047) (lf 7449600047)) (lf 136904298930377) (lf 3162463)) (node (node (lf 81000834017446539126980612) (lf 14227898452) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1531963) (lf 999913478834339920) (lf 1531963) (lf 1531963)) (lf 131407143526567) (lf 954873081225707592)) (node (node (lf 954848892909928580) (lf 828752500516749320) (lf 954848892909928580) (lf 954848892909928580)) (lf 48933703852101) (lf 1657385142991847472) (lf 819749693805658152)) (node (node (lf 1368227) (lf 828753600296828940) (lf 1368227) (lf 1368227)) (lf 5436448841) (lf 3162383) (lf 819749696892747820))) (node (node (node (lf 1597575) (lf 8265060184905422045248) (lf 1597575) (lf 1597575)) (node (lf 3288703017) (lf 7674593222366639472676) (lf 3288703017) (lf 3288703017)) (lf 1794205) (lf 3441009)) (node (node (lf 1695889) (lf 15435874404) (lf 1695889) (lf 1695889)) (node (lf 106115691389105) (lf 999917870841004102) (lf 106115691389105) (lf 106115691389105)) (lf 66527500738633) (lf 819740897712603164)) (node (node (lf 729097) (lf 909828288926007304) (lf 729097) (lf 729097)) (lf 128107668971721) (lf 1859795) (lf 100062269456424)) (node (node (lf 11544076420) (lf 7674539170375017906196) (lf 11544076420) (lf 11544076420)) (lf 14295916739) (lf 3162407) (lf 9150638997438796218412))) (node (node (node (lf 11074084997) (lf 9150539933640156676168) (lf 11074084997) (lf 11074084997)) (node (lf 12550824099) (lf 8560081975002093977638) (lf 12550824099) (lf 12550824099)) (lf 6510338137) (lf 3473789)) (node (node (lf 5436219409) (lf 5460866824533992112136) (lf 5436219409) (lf 5436219409)) (lf 1017928978064244931) (lf 16040943843) (lf 954848888547082268)) (node (node (lf 86322065875085) (lf 7969930263337716285448) (lf 86322065875085) (lf 86322065875085)) (lf 1053962173398212802) (lf 16577781943) (lf 1008918473160097832)) (node (node (lf 22542605918217) (lf 747678906701889556) (lf 22542605918217) (lf 22542605918217)) (lf 14295802005) (lf 3359031) (lf 112156897542196))) (node (node (node (lf 1368199) (lf 1008918473428697164) (lf 1368199) (lf 1368199)) (node (lf 101717107859607) (lf 101166881488944) (lf 101717107859607) (lf 101717107859607)) (lf 1053968771877191842) (lf 116553870016523)) (node (node (lf 12013723795) (lf 7969660047360073564168) (lf 12013723795) (lf 12013723795)) (lf 12027628456416746422278) (lf 7449927727) (lf 112160655638556)) (node (node (lf 12819095707) (lf 7969660049559096819724) (lf 12819095707) (lf 12819095707)) (lf 5436465223) (lf 208915397509228) (lf 14630469672)) (node (node (lf 128654538801314) (lf 936830091722801172) (lf 128654538801314) (lf 128654538801314)) (lf 6510288981) (lf 3162443) (lf 1117019159478976564)))) (node (node (node (node (lf 286731) (lf 126456051843126) (lf 286731) (lf 286731)) (node (lf 16040468655) (lf 882787995034877974) (lf 16040468655) (lf 16040468655)) (lf 12765696389844703002650) (lf 3342687)) (node (node (lf 112711552868493) (lf 136353669906516) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824091) (lf 1071984267011932264) (lf 12550824091) (lf 12550824091)) (lf 1108013067185963174) (lf 1035944471588290644)) (node (node (lf 12282159251) (lf 8560027915313891016712) (lf 12282159251) (lf 12282159251)) (lf 48933166948361) (lf 974931) (lf 11543085096)) (node (node (lf 1859747) (lf 6051207677487115059220) (lf 1859747) (lf 1859747)) (lf 123709085556937) (lf 3326223) (lf 918828888695078956))) (node (node (node (lf 873787397950718084) (lf 1008911876358930496) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106114751766673) (lf 828759099465662500) (lf 106114751766673) (lf 106114751766673)) (lf 1745101) (lf 3506547)) (node (node (lf 1433759) (lf 136354877866086) (lf 1433759) (lf 1433759)) (lf 12953518256) (lf 8121032745) (lf 981870486713860124)) (node (node (lf 85232590957989897410068490) (lf 1044936277747367944) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 972891882211803272) (lf 991349) (lf 12482723880)) (node (node (lf 88858040197222780681601030) (lf 828752501322055700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1728659) (lf 3326247) (lf 100062269456436))) (node (node (node (lf 13221601413) (lf 9150593976835685220424) (lf 13221601413) (lf 13221601413)) (node (lf 1387172460461703188) (lf 909828290939273254) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15101321425) (lf 9060024331)) (node (node (lf 11879456905) (lf 7674476113383164837896) (lf 11879456905) (lf 11879456905)) (lf 55531042054213) (lf 893035) (lf 10469408796)) (node (node (lf 1302559) (lf 8560289124092278980616) (lf 1302559) (lf 1302559)) (lf 42336231399437) (lf 1693419988264583272) (lf 13690830888)) (node (node (lf 57727112241161) (lf 7231916391796985692180) (lf 57727112241161) (lf 57727112241161)) (lf 16577716441) (lf 3547567) (lf 1008922871206674484))) (node (node (node (lf 79791760605864921497911300) (lf 1117004865827799116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015642742935) (lf 1071957878195994672) (lf 105015642742935) (lf 105015642742935)) (lf 107598678076771388835266596) (lf 1105960)) (node (node (lf 7748434236364146507923) (lf 6051207670890045292552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12027736546106338197510) (lf 131407344877774) (lf 9150566931048665137180)) (node (node (lf 14966841503) (lf 6493929530858903093260) (lf 14966841503) (lf 14966841503)) (lf 7449731147) (lf 3252619) (lf 126450683117608)) (node (node (lf 1351139265060642852) (lf 8191291198819703324692) (lf 1351139265060642852) (lf 1351139265060642852)) (lf 66526963769417) (lf 3457357) (lf 837769592960401462)))) (node (node (node (node (lf 548899) (lf 9150503897146556252218) (lf 548899) (lf 548899)) (node (lf 12819226791) (lf 1044917583901933590) (lf 12819226791) (lf 12819226791)) (lf 14698569883) (lf 3391845)) (node (node (lf 385031) (lf 14630551642) (lf 385031) (lf 385031)) (node (lf 106115691405495) (lf 1044942872669372484) (lf 106115691405495) (lf 106115691405495)) (lf 7047274597) (lf 1035951068658057312)) (node (node (lf 1543675913) (lf 7969741112153366380552) (lf 1543675913) (lf 1543675913)) (lf 57729796874249) (lf 1007667) (lf 6711312424)) (node (node (lf 55528894308389) (lf 675621312663830548) (lf 55528894308389) (lf 55528894308389)) (lf 1008921229322190992) (lf 3162395) (lf 119858310889516))) (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (node (lf 105564995960976) (lf 936849888569327652) (lf 105564995960976) (lf 105564995960976)) (lf 53332690034767) (lf 3424633)) (node (node (lf 1187857) (lf 972858891627593748) (lf 1187857) (lf 1187857)) (lf 5033746499) (lf 136355080093896) (lf 1116978477548240924)) (node (node (lf 981871590655615122) (lf 7674728314962298044424) (lf 981871590655615122) (lf 981871590655615122)) (lf 58829979623499) (lf 2023543) (lf 918844280247222312)) (node (node (lf 88859811120685952352403462) (lf 7674584206371291693076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12544308436063486623812) (lf 3457325) (lf 12482723892))) (node (node (node (lf 7231862348606289805445) (lf 9150620998433449492552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239992635415) (lf 1044936279760633894) (lf 30239992635415) (lf 30239992635415)) (lf 1859683) (lf 837755301658050588)) (node (node (lf 1204243) (lf 6051198663690790535176) (lf 1204243) (lf 1204243)) (lf 117111478853827) (lf 893029) (lf 105563585773596)) (node (node (lf 778271) (lf 6124985642184786214924) (lf 778271) (lf 778271)) (lf 114912724082885) (lf 136905708339416) (lf 1035944469373550632)) (node (node (lf 57727649128457) (lf 101165002440724) (lf 57727649128457) (lf 57727649128457)) (lf 135254830153938) (lf 3342661) (lf 14227767348))) (node (node (node (lf 109960357789828) (lf 128656551526476) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925142) (lf 1071964475802632260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 61029942616103) (lf 1105972)) (node (node (lf 5704687637) (lf 7231799291609604079624) (lf 5704687637) (lf 5704687637)) (lf 57729259987013) (lf 131407076245678) (lf 123155772080156)) (node (node (lf 6510092317) (lf 6051225687487578062860) (lf 6510092317) (lf 6510092317)) (lf 14027448523) (lf 3178761) (lf 1117021358502264872)) (node (node (lf 11611185293) (lf 6493992586751244533782) (lf 11611185293) (lf 11611185293)) (lf 15101272277) (lf 3244369) (lf 8633995060882726027318)))) (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (node (lf 35737416622125) (lf 101165405093914) (lf 35737416622125) (lf 35737416622125)) (lf 999919527894007962) (lf 3539301)) (node (node (lf 81605370723245044590002182) (lf 15033204832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864796144299262110) (lf 8560262135479863541828) (lf 864796144299262110) (lf 864796144299262110)) (lf 7047274537) (lf 1117019160485757030)) (node (node (lf 5972877321) (lf 7969786148149640167432) (lf 5972877321) (lf 5972877321)) (lf 114912455598217) (lf 111830139851395718072385586) (lf 918834384642424872)) (node (node (lf 11544076450) (lf 6125012668180596998164) (lf 11544076450) (lf 11544076450)) (lf 6107603027) (lf 3326235) (lf 123156845821996))) (node (node (node (lf 2483200005) (lf 8265060189303468556360) (lf 2483200005) (lf 2483200005)) (node (lf 3959857203) (lf 8560226089090658467876) (lf 3959857203) (lf 3959857203)) (lf 1576312102422429726) (lf 3219847)) (node (node (lf 139273) (lf 101166881923120) (lf 139273) (lf 139273)) (lf 14161584323) (lf 136355080093896) (lf 9150359765465805717532)) (node (node (lf 1946378261) (lf 972852292208869384) (lf 1946378261) (lf 1946378261)) (lf 129206509478091) (lf 16712130791) (lf 1117002666804314152)) (node (node (lf 1035927981061849222) (lf 6494001592850987663380) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 119311307530389) (lf 3424565) (lf 954873077803057204))) (node (node (node (lf 319495) (lf 954875277900152908) (lf 319495) (lf 319495)) (node (lf 105015777091763) (lf 7969903258232626429990) (lf 105015777091763) (lf 105015777091763)) (lf 15504007363) (lf 109960223064104)) (node (node (lf 10403094675) (lf 7010429355525432049672) (lf 10403094675) (lf 10403094675)) (lf 7822338331541218279556) (lf 7315693613) (lf 8265060165114212745244)) (node (node (lf 4228112407) (lf 7231790286609372577804) (lf 4228112407) (lf 4228112407)) (lf 114912724033677) (lf 1007723) (lf 1008926169741606952)) (node (node (lf 12550774947) (lf 7453367392674450538516) (lf 12550774947) (lf 12550774947)) (lf 135254830104726) (lf 3260743) (lf 15033172020))) (node (node (node (lf 614411) (lf 123159530176596) (lf 614411) (lf 614411)) (node (lf 12886417590) (lf 122058139484230) (lf 12886417590) (lf 12886417590)) (lf 128108608643239) (lf 1116992772206690358)) (node (node (lf 85771907383428) (lf 8559964864919107715080) (lf 85771907383428) (lf 85771907383428)) (lf 44535120453641) (lf 7449747505) (lf 126454307012636)) (node (node (lf 11208532131) (lf 693631313126834188) (lf 11208532131) (lf 11208532131)) (lf 16040714443) (lf 3195149) (lf 864785690750517292)) (node (node (lf 4228259887) (lf 7969741119849947774998) (lf 4228259887) (lf 4228259887)) (lf 16711950553) (lf 3424597) (lf 116560447045686))))) (node (node (node (node (node (lf 286725) (lf 1035927976699265078) (lf 286725) (lf 286725)) (node (lf 1450159) (lf 882806692101259286) (lf 1450159) (lf 1450159)) (lf 1117015867454554312) (lf 3244383)) (node (node (lf 81000834017453136398098442) (lf 9150621005030519259220) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819325107) (lf 1044949475108126800) (lf 12819325107) (lf 12819325107)) (lf 135805726941351) (lf 1008916276754251848)) (node (node (lf 116558702747780) (lf 7674584199774221926408) (lf 116558702747780) (lf 116558702747780)) (lf 57729796874309) (lf 1657384043480219696) (lf 864785690750451752)) (node (node (lf 12013854883) (lf 7969741114352389636108) (lf 12013854883) (lf 12013854883)) (lf 6510223437) (lf 3244303) (lf 100067101294636))) (node (node (node (lf 1335443) (lf 8486421113790339317824) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 7969741127546529169444) (lf 4362477613) (lf 4362477613)) (lf 1843413) (lf 3457393)) (node (node (lf 1302663) (lf 1117021358502264932) (lf 1302663) (lf 1302663)) (node (lf 106115624272048) (lf 1044953867785797702) (lf 106115624272048) (lf 106115624272048)) (lf 66527500738601) (lf 864776894657396764)) (node (node (lf 1269787) (lf 936849886690279432) (lf 1269787) (lf 1269787)) (lf 119311039013001) (lf 1859763) (lf 1035927976698888232)) (node (node (lf 30239724216359) (lf 7969687075554907602964) (lf 30239724216359) (lf 30239724216359)) (lf 14295916691) (lf 3227943) (lf 128654404042796))) (node (node (node (lf 13221568645) (lf 116561655005256) (lf 13221568645) (lf 13221568645)) (node (lf 12550824083) (lf 855785095410728998) (lf 12550824083) (lf 12550824083)) (lf 6510338129) (lf 3506557)) (node (node (lf 9731940489) (lf 5682227753418909384712) (lf 9731940489) (lf 9731940489)) (lf 1613893) (lf 16040943819) (lf 85768618278940)) (node (node (lf 10537361557) (lf 8560226073697495678984) (lf 10537361557) (lf 10537361557)) (lf 1679437) (lf 2023607) (lf 112156897542184)) (node (node (lf 57727112241189) (lf 7674593213570546450452) (lf 57727112241189) (lf 57727112241189)) (lf 972894631594852500) (lf 3244351) (lf 1035940071326974004))) (node (node (node (lf 1122313) (lf 8486511192379956658252) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 936849889374634032) (lf 135802102669479) (lf 135802102669479)) (lf 57731139018789) (lf 123154362794024)) (node (node (lf 14161207443) (lf 8191020976244990836744) (lf 14161207443) (lf 14161207443)) (lf 98531217785703672605851654) (lf 61030076833839) (lf 954848889621086236)) (node (node (lf 14966579355) (lf 8191020978444014092300) (lf 14966579355) (lf 14966579355)) (lf 6376005711) (lf 3162371) (lf 123152013983784)) (node (node (lf 128655344124066) (lf 972858889278636052) (lf 128655344124066) (lf 128655344124066)) (lf 66526426865737) (lf 3195211) (lf 15435874356)))) (node (node (node (node (lf 548875) (lf 128655075131446) (lf 548875) (lf 548875)) (node (lf 1433767) (lf 7453367393773962166294) (lf 1433767) (lf 1433767)) (lf 12765696388194831515674) (lf 3440993)) (node (node (lf 918820095555379332) (lf 1008926170010091610) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 104466155454618) (lf 936856480001867844) (lf 104466155454618) (lf 104466155454618)) (lf 1108016365787996326) (lf 1117009264881107028)) (node (node (lf 12282224791) (lf 6494001586253917896712) (lf 12282224791) (lf 12282224791)) (lf 57729259970569) (lf 974899) (lf 105557411659816)) (node (node (lf 1351717) (lf 6124994653782087483412) (lf 1351717) (lf 1351717)) (lf 1008921229322191048) (lf 3227927) (lf 9150503889449974857772))) (node (node (node (lf 1089541) (lf 8634085138372831739968) (lf 1089541) (lf 1089541)) (node (lf 864788446912544912) (lf 7969786163542802956324) (lf 864788446912544912) (lf 864788446912544912)) (lf 1745053) (lf 3252619)) (node (node (lf 1695903) (lf 136355146301546) (lf 1695903) (lf 1695903)) (lf 1597507) (lf 7047028777) (lf 1008892084880736284)) (node (node (lf 120409073885339) (lf 1071957875511640072) (lf 120409073885339) (lf 120409073885339)) (lf 1044949476249731208) (lf 958565) (lf 1008911876090232872)) (node (node (lf 88859811084653856798556166) (lf 7010501419716539875348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1744981) (lf 3408169) (lf 12214255668))) (node (node (node (lf 11074183301) (lf 123158724870216) (lf 11074183301) (lf 11074183301)) (node (lf 11363716796102272647188) (lf 936849888703545382) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 123710025179345) (lf 123154362793995)) (node (node (lf 14026940553) (lf 7969624018563054534664) (lf 14026940553) (lf 14026940553)) (lf 55531042086981) (lf 7315742821) (lf 819740900799725596)) (node (node (lf 253979) (lf 5534689831825006821388) (lf 253979) (lf 253979)) (lf 44535388872717) (lf 1693419988264583256) (lf 981901273039798312)) (node (node (lf 26940786647049) (lf 7674638249566820237332) (lf 26940786647049) (lf 26940786647049)) (lf 14967054487) (lf 3178821) (lf 116554944118836))) (node (node (node (lf 79174032212100) (lf 13691027532) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802505322663) (lf 107764488126532) (lf 135802505322663) (lf 135802505322663)) (lf 107598678076773038304034852) (lf 109960223064116)) (node (node (lf 1220629) (lf 6124994647185017716744) (lf 1220629) (lf 1220629)) (lf 1646665) (lf 131407344877742) (lf 1008892085149630492)) (node (node (lf 794655) (lf 7231799293808627335180) (lf 794655) (lf 794655)) (lf 6375989319) (lf 3318163) (lf 136347495727144)) (node (node (lf 1351139264859242508) (lf 8560226080294565445652) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 6510288969) (lf 3490125) (lf 105565330604086)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150539925943575281722) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 7674755344256643710998) (lf 16040452263) (lf 16040452263)) (lf 122610245066955) (lf 3424613)) (node (node (lf 385055) (lf 128657491050586) (lf 385055) (lf 385055)) (node (lf 106115691405487) (lf 7969930296323065118788) (lf 106115691405487) (lf 106115691405487)) (lf 57731273498697) (lf 1117015861950873696)) (node (node (lf 5972877333) (lf 8191102041038283653128) (lf 5972877333) (lf 5972877333)) (lf 57730333745161) (lf 811091) (lf 136347495333928)) (node (node (lf 55528894341157) (lf 7969669061156398088212) (lf 55528894341157) (lf 55528894341157)) (lf 1008921229322158224) (lf 3195163) (lf 1008900881242652716))) (node (node (node (lf 1409392645) (lf 128655746220096) (lf 1409392645) (lf 1409392645)) (node (lf 105564995944592) (lf 1044936279626416164) (lf 105564995944592) (lf 105564995944592)) (lf 12913153249393756454942) (lf 3449251)) (node (node (lf 139277) (lf 1044916485665652756) (lf 139277) (lf 139277)) (lf 5570617411) (lf 16644907238) (lf 10469310492)) (node (node (lf 981886983952629915) (lf 7969876220142187741192) (lf 981886983952629915) (lf 981886983952629915)) (lf 99739700883462732043010058) (lf 8121147495) (lf 954873077803057192)) (node (node (lf 127005875364007) (lf 7969732111551181389844) (lf 127005875364007) (lf 127005875364007)) (lf 12544308436063486623764) (lf 3522861) (lf 105559827677236))) (node (node (node (lf 1105927) (lf 126457259802696) (lf 1105927) (lf 1105927)) (node (lf 34638307581975) (lf 1071957877524906022) (lf 34638307581975) (lf 34638307581975)) (lf 6913040483) (lf 954848891969896476)) (node (node (lf 1812111379) (lf 6124985639985762959368) (lf 1812111379) (lf 1812111379)) (lf 117111747289283) (lf 893005) (lf 8265042150715703230492)) (node (node (lf 2080595991) (lf 6493920523659648335884) (lf 2080595991) (lf 2080595991)) (lf 13758980293) (lf 136905708339384) (lf 1053958868151468072)) (node (node (lf 10920940888539839889416) (lf 936849887495585812) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 122060287918230) (lf 3162439) (lf 14630469684))) (node (node (node (lf 109960827576454) (lf 136353133035596) (lf 109960827576454) (lf 109960827576454)) (node (lf 9076626847213796245654) (lf 111063023042630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 57731273252903) (lf 918834388602028086)) (node (node (lf 46732801187861) (lf 675614715594063880) (lf 46732801187861) (lf 46732801187861)) (lf 40136939708425) (lf 1076488969238724782) (lf 1035913683048103964)) (node (node (lf 794689) (lf 6125012663782550487052) (lf 794689) (lf 794689)) (lf 14966989007) (lf 3227913) (lf 15704342568)) (node (node (lf 96768634421388) (lf 7969732112650693017622) (lf 96768634421388) (lf 96768634421388)) (lf 14564368585) (lf 3260753) (lf 954863183272247350)))) (node (node (node (node (lf 1597573) (lf 12483067962) (lf 1597573) (lf 1597573)) (node (lf 3288719401) (lf 936849887898239002) (lf 3288719401) (lf 3288719401)) (lf 1843419) (lf 3359083)) (node (node (lf 1187975) (lf 128657893703776) (lf 1187975) (lf 1187975)) (node (lf 864796144030826654) (lf 972891874627551302) (lf 864796144030826654) (lf 864796144030826654)) (lf 8121032805) (lf 16644104312)) (node (node (lf 172041) (lf 8560081958509419560968) (lf 172041) (lf 172041)) (lf 128107668906181) (lf 2023651) (lf 954863182198259752)) (node (node (lf 94569074278532) (lf 828747003763834900) (lf 94569074278532) (lf 94569074278532)) (lf 6107586627) (lf 3490077) (lf 1116987273641754668))) (node (node (node (lf 4630683653) (lf 918844281857867848) (lf 4630683653) (lf 4630683653)) (node (lf 12550856883) (lf 8560289139485441769508) (lf 12550856883) (lf 12550856883)) (lf 15101321423) (lf 3391869)) (node (node (lf 5435957257) (lf 118759604838488) (lf 5435957257) (lf 5435957257)) (lf 15235326147) (lf 16644907208) (lf 94568469331996)) (node (node (lf 1946378253) (lf 1044909887320539144) (lf 1946378253) (lf 1946378253)) (lf 981897982156300482) (lf 2040055) (lf 13422362664)) (node (node (lf 1035927981531652230) (lf 828753600833699860) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14564368581) (lf 3473717) (lf 1008916274136809524))) (node (node (node (lf 581639) (lf 8486457149184428113996) (lf 581639) (lf 581639)) (node (lf 101717107957911) (lf 7969930279830390702118) (lf 101717107957911) (lf 101717107957911)) (lf 15504007331) (lf 109955994943499)) (node (node (lf 12013707411) (lf 7231790284410349322248) (lf 12013707411) (lf 12013707411)) (lf 918844288368394372) (lf 7315497005) (lf 918820092602056732)) (node (node (lf 6375596055) (lf 666609715362562060) (lf 6375596055) (lf 6375596055)) (lf 936861435992506508) (lf 1007707) (lf 119853479051304)) (node (node (lf 15772115117) (lf 7674728321559367811092) (lf 15772115117) (lf 15772115117)) (lf 1777753) (lf 3293511) (lf 126450683117620))) (node (node (node (lf 42334217805837) (lf 1035944469373681748) (lf 42334217805837) (lf 42334217805837)) (node (lf 16644513974) (lf 127555697705030) (lf 16644513974) (lf 16644513974)) (lf 135805726957799) (lf 12214919222)) (node (node (lf 954848892909928580) (lf 828747002958528520) (lf 954848892909928580) (lf 954848892909928580)) (lf 57730333745223) (lf 7047094321) (lf 128653330300956)) (node (node (lf 1351843) (lf 7453178237092054122508) (lf 1351843) (lf 1351843)) (lf 16040845519) (lf 3244301) (lf 1008900880973856812)) (node (node (lf 7449485359) (lf 7231916392896497319958) (lf 7449485359) (lf 7449485359)) (lf 16711885001) (lf 3490133) (lf 1008906378800791606))))))
set_option maxRecDepth 524288 in
private def p19761 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c6610c84f4962b0a1414d4add87860b8a2bbc57700d9192e23b864985620b9a323c169160519162f8838a857f2b4c23642bd857e0af4295464180862b122f7c5ef0c8516a62d48591021518fe2a984bc8c7b151c139463b8c160b9a2d5c0d9021507d603c81f4834b01740d245a580ba16aa1d0c0b70b490e7e1cf83a08adf0da42b7456980be15a231bc0bf16bd10f61b9843c8bb708042ed462f86d62c62188c493062118a60278adc8c430d945ac406d80b201b2261c55d098511b6297846c835b01740d6408580f20212095c07b025504b603d812c85d3017c17442e780be0b9a040c07901010ce603e833885cb017c17242ed80be0bb2175c05f05d506c602e81b0836b01740da41af80ba06ba0d9c05d0365042e02d810a866f01f419b408380f2020a043c079010d0d461c38350849f14cc127424d8a660932128c53304a10eee29883ba877314c41dc43b78a620eda125c53304950cee03e833a8a9b14b42a6440f8abe103a206c55f081915462968550876b14c41da446f8a5e11ba234c52f08d111ae297846a8c3f018c58a46178c6e185a308c6410c7d005e31780168bcb18ec5a445cd8c7617922e1c5cd0b8516de2e685b68b6717342d945ff8c2217fa2f7c6110bdd167e308859e8bdb18a42f646198c5218622b5c64b0ad51836325861e8b97172c30645f98b9617e22eac5cb0ba9182631086088b4718842d145d18c7a17422b2c6490ac9190e32385648c7f18fc2b2462d8c8a1592315c6430ac91476316851c8ad718ac28e40178ad6005a599c06516652ca62998b2895e314fc5784ae1809e2b820dcc0650371070603281c0837b01940de41bb80ca06ea0dfc065037d0446031811080ef018403b407380c201ca55fc045157d2c5e0678b169563019455841a38302068a581c06316052dc6230802c959b16fc2dac6290b69171e1ff8acc8b1f163c2e345eb8b9617aa2cac63b0b292d1e0228ae48b1302bc5a3409d8b120272582c04100c22c125b7c0d116db0ddc059406f8046007403741f583ea02125b5c5d70ae915be02c807d0ade2d5a5b4c5970bb116ae2d5809c96cf03445b14b658bb2179e31e85e696c7081c059458580b202742c2863b0aea01b400381a496c3019410480b296bf0c241c545db82b201ec2ed4b5d814a2c6e058823289ef11c410984f68bb7036412b8b0e8b0f02742c3862f0bb62c6a5adc0a504692d5e1b18059056a2d5a5acc05916af0bf41734b55842613ca5a9c21303cd16362c6809c96a3111c21c4b4f8786101a5a6c0a1015a08ca2b6c0590ad92d2e11282270e652d262c2809c834b06940d74b47815a13ca2d5c5ab0365172631085c8968b02840568234968702c41cb45d38c5e174a5a0c0db15f92cfe18f82dc8bc3172c2f04571854a08d20fac5710139066e0fa817f03352bde0328af6967b081c0f34b3b809e068259cc55305052cde2fc85cb0b052cd60c2820f03cd2cce10481b896631534597c5650c66190431f45b18b7e18a42d84af784122bda596c02700360682301c6410c0518d631b86348b17162c04e45fb8c8217ea595c533047a0932594c23d04952c9e0b282a0964b0dfc2794b2386f202ca57ec06302d22bf2571c04515c5169e31785a68aef18bc2bb4b1184220a82587c05b161d2c3605782a08afb18f42be45ab9622169a2d2c14f027e027404185718b0a18ec2bd456f8bc202742b8858c8ad316942d585690ade15d42ef8b0c9643161c04e456d813a16142c385690ada15d42ed8b0d961a01b258fc09d05ce161c58ec62f0bb5182e2d5860b0bbd2c6e23c8b19856a0bb258bc04515852c56021806e96270dd4059458f8c5e163a588c62f0b0d2c3e04e85870ada163c0854b0d80120b9a2cdc6210b352c0658085a4961718ec2d245978c7a165a2ebc63b0bad2c2604e85870ada176c1724b078542082c1564b05818e01ba581c0db02212c0631d857495ff15bc2d54afd84c604420d2c5ab013a15bc2c5419d833a00740d24afb864201d257cc0e302712bde0be81b880eb018403a4af58786040a313c5030ae715cc3134071808e01c2579c0cd04652bc61fc8558830f061c0c4852a95df18cc2ddc6410b752bb62a0827b0ab12bae0c0802c8b8b192c2e24ad1849a16f62b28ad10b79153e296854e8bfb18dc2fe419f809e067a307c6370b79173e013802908c9159e10881e28897083c0f243a1873a0e8416880170b9e18ec2b34399889618d431b860e871f0e3c052839895d30a3c0bf8ae784220792572c061019a01ba571c061065601d2570c0df01f92b7e06d80fc90e3125424f887086230c444a282fb12790c46188894705fe24ea56ec0fd004e068256dc0a1014a110256cc53f0ab50c4618882f9127d2b5e2ee85918c42164256ac4d50a5e11bc569c5650c2e2b4631b8642830306040c1852a959f0dec1a24acd8a7e1552565c553080d2b261bf80b2958f14f42ad4ac580c201ba302c63b0c092b0e030832900e52b061bb8396957f01840668072957b0184191807295770e2c2eb863b0be10f6e10684f487af0f6c29083d695730ddc220407180c2033c18e8070956f0dd419f4ab58a5a153423586330c2b190430a4ab38aca16d43148644874f03ac09a43a5874a0e9c0164ab1830a083c0e0435189ae0d42557c22709b207b22a5c52d0a952ab61c2838910d1) (ReplayFast.packedGroup 6 0x231c46288d3827e234a463c141027a231a512ca6f1245281e03088e905f62382003c015000e2eaa346c06300c223f417d88f68cdf1374619465b9906289403180610042006432d85530d1a040c1ff866f131e324c5038c9505e2248a64ac0611241281e1848115140d324e64989db85fa0c244ed4c9380c2320647082f111bd1a160318061190119be01080190206018c03086850cde03d44c888da8d1b0fe464146638d1a198a537c2fd061229ba5d7c5750bae0b9250acbaf0105263e012801905c1196e64183ff0cb519762a0827b0aad196e6418a250cba018c32d82fd00c20bec47e82f11272009400c82e107861a2608988e88cb70184344893f095e018401080190cb60fe4081866301ea2382344c063062a046450a465d99061a240328063004200641fc86850cde040c07a865d131d1a260328061004200641fc86850cde040c07a865d0232235a32ec66f0cba018400c80230d1206840ca88d5039a26e2648c1c3038a2472647cbe1191b30941254c8b93ee04644844c898a7e321a4fec06500c6018448a811913f9045e032806300c2045c4778123131d045e0328061023a045c46b4c8780c632161d183d88d1b1a340d48678944b2894641cbdf0156029c03184410a7e0ea41ec48f39252046c4794c819322236c031806118ff044c47949918232047c4c84a2587fe28922d4c5a9036931f60108019020528961fc8021003231b45128c7d0206275a63ec06300c2249c08a8a08944b154c5128c7d18fe197248fc53f0aad1a1e0e1891e8d071a1c0bb868298ff196c01080190cc6040c07a89e5060627ba63ec65d00c2009400c893b128e0bd449a83f905c1289600c80230342289263dc0a9013e08d263cc60116552896032806118f231ec483ca25039a241a63dc06500c2071c0e9891298f30194030894714c2071451e4c77839207145164c75834a31ce00a82ec98e307144a34a6583922992637c01900460682636c0ab013e0e5a635c32b00ed31a6562801d0371319e26384c909110a4e0a982928ad315a40d74c6585620bcc1724c63840606ba630c10318a710bc07e4577871615dc2fa40418082314a57dc04715f5317e2e985e898bb0aec19f4c5b830e06e2096c40b025916ae0ab85aa98b30eac161852a98af007407e4107828a041a62ac15d0215314e063807298a3314407880f50dcd314636380f30f9d19c6338865101ea195a338c0f301e219c2627c065016531361d18c4b8a8e14aa624c04300e9311e2a082e2988b14641274c4388b211a2620c50d0a1e303261fc4d5032a093c2df85c10c3217fc2358517076d30f626a83e109420b345e143b18a2e0ec423645ed8c46141a1a9c62d0bda0d4a2f7c54707a90d462f783508b7b14cc2de4c3b922230e652482f71495189630b8624986f14f42ab4c358c1e092a580cb0100d930ce0c9846e92e70ffc600496f986625cc1a4896e98670d2c1a68a1098632f146084c2f87fa3002616c5ff076914762ff851c933f267c09f8958985718cc2dd8b2a985309342e186390a9d309e2358c258c3216fa611c23b01e20932610c23b0499307e2a183d8983b04fc4a945bd8b7a2ca260dc52d165e3066256854c982f157c2b24c15894611aa609c0f5049a1804608c3e5181f0e741db4c0d876e302e12686018b86180223dc47b0a55302631685730a01189e313862c980f18b4602c61908d12eb61b48bac97f3170c5fc4c03847a2b42600c53f0ab126060a0813d13012eee5dd862a97ff2f141da4bfd8abe18425fdc6150c2214442354bf98c7215325fbc20f030a06ea5f8c20917e11cde3a9874105961cda5fac18b17e706342954bf182fa06ea5f7c0d107290db61b682b508f20bb25f6c47905d52fae1a0842306892fa603e836b0bc92f9e100816116412f960b2828b02652f8e103823297c313545e5440d873a10325efc06307ad2f7622c846c97b70d2c1a4895c97532ea41754bd988160cda5ebc04f020516062cd858101052f5610a81b897a7014c0d04bd180a600b25e7c45d0a8a14aa5e6c0a5014613ca239c37108e60b9a11bc01d00e508c611b80a304611c5e5e6871709461f825e6c4ad093e1c525e5c45708d5041e06e81328203041c00d810085c712e42aa42db85b6007c1714bc98c5a15cc2834bc78476170c1254bc58bfe190a5e1c5fb0c2a11a428b83b49783151c1ee4bbf8a8e09d25dec3a3078d2eee2fe83b697731594284854e976f05fc0f24bb5965e153a207c39d081d2c9e108828b164d2ece02e85df163a2bfc590800d035d2ec6026808e975f15f42ec4bad856a0c0c5d5c2e717532dac0364ad780b618bc56b810a852707f41518292974f116c2654ba58082023a5d1c16301c604ca20cc419074d2e860668abd808e2af25cfc16302212e7605d803b069e02125cdc23301620e4a5ccc32700ed2dc62318b70972f11942954b01960206ba5cac20b054a2e4e068823497230a141504b8f86ce17925c6c06302d202ca5c5c02701f92e260b58110970f006c562422f841a08ba5c2c20d04652b260b68ac8970711241c54b8185620b9258cc37f16312dfe13882690a552b2610c8ac896fb0d3c0414ac3819e2b0a5bdc32300e92de61e182e096ef00ac0d04b758aa612fa5b9c47109792d7e01582de96b317942c685750bc201b4004c00905c92d262d685e105d1)) (q (ReplayFast.packedGroup 6 0x11a2003c00703612a4e293848c94770ac417444f186fa084c26384f08ad3001c2b449e386fe21ae0b6844090b3133426b84d510d512ae25089e28937128424d84ab1145215e17e825890ab215c27188588e77215424c84ad0e75215639e849d10a923f60f88ae88d131a2447e4a0793c62144256873893c712bc255876e8e6b0b3c1668734931f031c5d246c788be00b219bc2b306920cda35dc4c717d5112e0c2844a891f0dec24746b981c62bf2350c6a10d8e1ae40ca86ba8d8f06440c986c68d431a8435881970d45260e2a1848889df05a414f44ed89da02c427749498a3e14940c388f9841206ea470c305069e00ec05d8365056231942ec8b1d0ba217d416883e507151a361588365173a15fc58e82e48c9f033463543c989b611a212ac47918c5004e12a88e10026047c0318061024223ea12ac3c900c62384327825505de1a3417e830318da2dd450c468d80c2238403183c90c9e0bbc641868d11f10f360a083cc8793114403188e100c20f2447c82ef0c9e1a365ba868c8793095447080630c9e0bf41818a190aa6238412a830300c60bf41e48a1892830e741da48ed883604d2475c141027a260a473c06307ae02ac05384210881238608980128c9f004c0778684879b07ac040425984b20c241878aa284b32a3c18a8a9484ab004c08f80610026018c08988f680af050405b808280270bbc055809f11c20e5c12c805700c2004c491892105e2249a009c05704b2004c0308255126224ec183893e84ab1a5449c82f1128d004e009843300c6096402b83cd0c9e2384177855315960ef412a48e184b2015c327802100321144213842b01fe0f32458c2f111f11a5617d8948879b018464988e284b3193c12c8451190609661e6830f06120964327801308660bbc53c89e51546154c03180210032040c1de84bd0c63150c1ee408583d602121e6c0571162096617b805700c6096408c899284b3193c1e682fd05ee015c1778063147509561ee854704fd015e327802100322bd402b88e104b21a54177864f04aa0c0c31880ab013e326a12ac0610156027c12a48e184b20bf434a82fb00c223a432786318aa60f222e5c5cb086d06b60bd81ac84b3193c318825891bf170c12846958d0a31f434a82ef0156027c21383968d2b193c03086950786236c4ea82fd13ad1a5632786950c62275a34ac8df00c20bf434a48df8c9e18c44ea469598fa236a327c01308662f7a18bc54d15de0932185c2ff061624c2188c2fd15050ae61898a78856f0adc548831715290ade186830f154d009617b830306022a72009c2ef00260ae43278311056e0bf417b8301004a2a6c2268a968cd713740cb8251184a11ba15bc0130c9e0c4433582b705de1a52458c06302322832335c2b90026193c188844d05de2a941868313152619ac55043118c9e004c177806111620c4446f8695127d237e030831105de237c34a894a91bf018418882ef05f2251c34ac69518f900960128019078a10a416e48cd927e0bcc49c48b18572193c2268bde8d2f23b408d89088d2b327464484b48cd7009400c835b078a0b72333c941069a2332327c013079a0ae2318c3c318f90f361fa8c7c87930bbc25f43998a1e093215cc3990d310ade15b8313062a2a9a15bca9f062e2a8a009c01304b30184470806302322652009c01307320bbc12c8c6d05fa0adc63789b4856f01944e381c50ccd0966177801305ee0c0417e842704b2263c4f14259884e09644c789de84b3113c4c789e080270184009865b07fa2394179805711bd004e03088e70732004a12ac39711c5004e030801305e6237c02b83f30d2d015e1778427131d004e03082ef11ca0f241e68013084e113c471898f1925004e03082ef0d2e320c4718a0706ca0bec02b80c316e6193c009869480af018c030815111a1004e03088db04b222cc03288d700c62344458805704aa004c475823908f50966030806511ae02a404f820103f623742b888d880272c8458e82ed00260ae415b8b0f04b218c212ac47904062c8458e82ed00260ae415b8b0f04b20954318c54b0ad618c21ccc06108860e241cc866b1906238a335c44307320e2417780ab013e018433583971275252617a893492331164267846a8cd70e6417780ab013e0e5c335469d8a4a147c1ec46878d0e2462335c3890cb602ac054806500c2244c335894507da327c34e847909ea2522335c06107120bbc32d8b4f126a0bd425f8946891f106c220439987120bbc32d8063091e0e645a7866b05ee28ee636811914210e8603d83a08cd702ac04f8063072e046450943999556124c1c48c9706020e6464b8301091e0e24177865b0156027c0328023072e297c59d8a3b038a19aa64bc65b192e0fb434f4c9787120bbc64b4c9f87da0f843478c9d8a86321a64bc0ab013e327a555c48f07120bbc055809f1556325c18b830f193a327e1cb8a9e993b196c055809f169e0e5c5474c9785de02ac04f839715452aae1c482ef0156027c17b830315560e5c54c4aab86020c0c247838905de196c055809f169e0e5c555448f87120bbc055809f192e123c1818c9b872e27ba64cc5bb04a1123e1c482ef0156027c64c448b891e147c2454c99872e279264bc2ef0cb612fa1ccc3990aa1325617b8a7099070bbc636497d828204f44be4c33856a0cda615c5bb04952eae6158550918f) (q (ReplayFast.packedGroup 6 0x2faa65ec2f5127931de2a28b370a55216e42d890518ee288a657c191165109de13b80e70a5532860b683d6991b097c1ec4c3585f60c544914c118a8e323a59bc241166d2f1e12f852a92370f2c295485b90b6246a5a7c37907212cde121802c9567085c0dd485b839e070c48843ed8a8e0eb4121852a87cf216c1f383ec90b7216c44683e111410f9e1f383e3109d246e5208c7712352abe028810281c3037c070852a942314ac07283d8941b154c53848918706224247ac1cb03aa24423d5c1a90f552246164887987c22a5a41bca1111ea0bf4506482f87b22e241ea47db97ea11923d1c0a301420a7a3ccc7a3032e1f92384c2cf0e11101629e84050ed312cc2aa4709859a2102139c273113a09cc454879904e61c2426987a08e130fc429687e30f42143c0c8877084e710bc13946c7991a11aa22ec5430a56117436342738ed2227c13987db0ed2133c2ae852f10fa1e74315860f0c2e1c223edc7690fb91e962978ca08ed310bc3b44799885e09ca0d1c05303451da6139852d084a18e465e852d0f26222c3ea8cd919c109ce13988ab04e622843b482730f32109429788af0fd62abc44c479989ba133c3d2476984e62232384c52f09ba065c66a8b4f0a1d17f659b838a8b9b149c4c145b78b9a15ea2dac601077109ce13985fd113909ce2db82730bfa1c243ed8799100608ec0cb84dd049616fc2da81ed044a1da22dbc4250bfa1c2441787990fb622440cb84dd0b6d1c262fe88370efe1164267855d0a5e1c2241bc5fd106e065c67548378a5e331c251876a8e1318b430c88570e111e9e30b8af48bfb1e9c45487a70aba2acc21287e30a6618ac2fe8895182210bc442480f847632da3d3c4250c7214bc41b8273195e21e467987a7178e203a43cc42f099e14bc315860f0bfa21e4689823b186a30c60cb8c309a2730443fe48798f2a21e40cb8d00995f14bc3f487830fae133c21787d50e320f940c98caf198e0b3424985c70f812ace2188ab2987f128c61f4cdf984a215a652c4b30b8d30c666f8782906f20dc0bb883297e70f9407a862b15a217f465245038452140a557c0f51861156e1ff855a8a07128c28145b78a5e15942db8aae906f05dc297878b106e1ee467084a30e65130e22c84c295cf2fcc5734ce98aba33a264dc6250a0d224e2af855d112530f661e8c9a9a230ee46568c429a1f09f44b94d0d995a11ba685c0490205304e11d8c129a1302bc1c84d0787d21efa682c2c106850b161d582c49a070e2441d4d0181ea0942457c55d115d33fe1bd834099fb15743084c1181ea30425dac23b15a1225e1f58ca69123157c2ae88908c73157444b450f8c72170c12585150a1e2ed267dc51504950fb643e83ed108d203629c8537101933e61c383890f752ee62968b2e848b0914123802c95a314cc56846398c722ee267bc20703c933d6162802c99cb064412548978abe225a657c55f19c930a61d18cae97db2fb42848515185130ae55a86330a3230aa646c50f19192f1e0cb8bc699e71e9c26e88a899e314541264cef832e06543844caf87f232ba622c60f1889117e2a2845f0a551c2e0cb81950e152b9e573828e97db14b45f64cc983261c625f6ccc90c56143c5f64ced83221d9a675c1930e25309e6138250985b30b430d4707832e06543834ce995a6310a1dac3e1059a0ed2673c05305c133961ce8bfe99c70b3c5e14ca781ea329a4ddc9a9137611e44d94ce1832e331a666c1910ea5302e60583ba8897333430d4273847e0a542a0827b089609ca66fc1950e1933762a0827b04e515ae11d853b0ad5336e612825099b3129c3ad4bff8a622ffa025c04b0121335e11d824a969f0ecc5a748df91be1592668ccd1113933560cb82509567133c5594bc7978e1592669c23f052a0a3a559c4d309a21e320f7cab303dd33461f180f7194d093e612824e999f0f8c653cc41194d33362ff83ba999717042e185ff0aca144c1dc4cc98a662ed25e2cbc50775331e2ae8459099e3316569846a9987150c295484b82e61b421f9c3f107e6212a660c52d0a5e1f8265fc0130d1532f61f18ca189aa328265dc029003e040a65cc23b049d32de07a824c996b150c1ea4cb38a861242658c3fd195f14fc1ea4c038ac214cc6014cad8bfe186a655c5250a3e0f52654c16301c604d2653c54f17bf18cc2dd85fb17bd329628d83b699470f7c6064ca1893e2cba1ccc6110c5618cc30783990a99327e22b849509aa301a64ecbc50771326e3118500992f2b141964c93805a091c647c3ad0a55322629283dc99070434636c3ad01d9318e4e589bf038626b260ac01f03412fb6307824c97d714b429887d297cf08a45e44be18c66152a4f8c9eb088e27c25efc3b717bb146c12648a789aa229a597cb2f0aa12e9629c87ae973f12546474577817e15da35dc37d0d750f3606083cc95af01745f34aa782be2b5a2b7c0bf0add215e26a8aa68d2b0e0442b40858072021215bc3030d29009601282b6825b056c0964b9d86e22fb25bec0bb16f910f60b0843c8c5f017c317433786c60cda247c167091d2dce0b388ec91cf109c4734057806e015a5a7c4cf17b92bd624a8be095df038c5cf494988fa2522574c3f9191110660b38418959711e42b44aab842602ca553c19518292a963118502954308240df4a9d8c2a16ba54dc5e5152b003c17241b189aa) (ReplayFast.packedGroup 6 0xd0c4b3840916a135be5cc811b12c935b605f81d312a625641328af68b530d8c1598338836b13ec4ab401189fe258a006c15d00b6095c0058b21161e169c00881b48017002c00685a89ad705440a9826d929e09b44ad4d419a82258a6b4c0d112c60d944af4d67823223126b2c1191ac704444a74d61842a009c0748d610a5630442a181c09ac3009c10a848504c207026afc12512c9357626081e69ab717a44af4d5980c203340594d5785fa0c044b1844f12c935560a981fd0bc935464a8828502652d9e0fd8b6712ad2f464ac826512a92b2615e8bd088e70b9c239847108ee25ac4aa806f1565268e27f89688bd3353c06182b500be0d8c03e80611aa2255c69389a30bd22c840a9815502a2053c4ad8967129e2b244a84bcd879e2592564c36309fa25ac5648bcd09820cec2048ca91aa710ac4f14d5197422f6c06183630c9e25945c189a30be9349e0fc81fb03fe2554693896a9a9f0bc44ae804705de01d26a6c2e708ee25a26a5c4fd12ad3526152895896030dbc58089669a8f13f44b14d45865201da6a1c06116c5350627f8956817f02fc0364d3f84ca256269ec37105d50b061bd82c09a77346c130c26112b134e61e7894e99df2c5c27d896899db072c0e181c912d2254c46284fd162e258a5b9c47906e22c742d382e7002a0952062c0c5040607245b6c2fd14092c061b28b6d12c516161aa895c88eb11d42c28003001a2c02510c151029e253c4a8843116e50bfe0b48111079e006c4b282f906020bfc4b188c5158625a24f4c14f15de25424cfc1c7168e254a482c47905620dc4176447b88fe11ea481c903126e0bf454b490385e20bdc4a2487b87d60fc443d449d893a267a480cbdb13bd1cc639889e9069a258a398c34f06922582082c0490209161610181cd0b091cbe3978a3714aa0714496472f8e5e07340e389048e5f288c0e989108d4f059c20981368d0f1a1c0bb81730d4d1a1e39781710d5d074634381d11442240434381d11442240a387c70f0e0e1cc2487c53f07f215520e8c68703a2074c0e3890e9203072c480493985fa0bc449c4411819a01da1abc357082234a260ec01d00560b825f6c3a319852676475899c96d303c45f6425989260c0c12c499b983a266a510c1cd03aa074c51049a3963a31f24bec97d13452a4e2918a9288cf254c233895c93ef17844fb462f8c5e2da40964a45894e29125fcc0c9011d02e616780b88fb31f4c16787c88eff14e45fc8cd68e271c4c3ec81930efd2dde0298b7705c11e5e6778ced0f2d146628c824a825f04bc6694d37832a2b5626a846f0c3a170c67d8ad496d72dac63e46c789ba1b1a69ac015035d34ce05d8c7d06962852674c4cf19d11ba637480f50d9534c624a88869a5f03dc35742c18582105c1a246c7832e1b1a506ca0d152d326e5e18be096bf00745af4a45832a1b1a518c55f0c5528ae64d846e8d0f28ac343890c945728ac0e481c5146128ae51581cf148934b6223817898bf0f2c62d4c19883e10ac09a4acb85660ce462f82d2941714e460c449d828212724bbc141027a25da502c371159527de0a980c30b19269e16583c892f704f40a0897a9347228c4af49a18ee625524cec965027e269a4bcc13f1341228e09f89a28ee704fc4ce463b92ba25544af837102f60ac4179863a893b04f44bc4499893212743b784950ee51f860c881930fc11266256849f09321db23bdc77b0f5a06443c2477b832a064c3bd449d8946127445148f3941623ca478c8f1024a046450248f19a5a23c234bc697024a27da696c11b1239282e09281191415099e0df81bb04ce061a695c55f15a134a61bd8c5c9a4f061424081ba9a4b102409a4d2388fa14aa690c2010bc9347e05080af0725347600d802905bd175608989588b0717542c14b99819e2e6255cc16b1571346e0c2820f0371346665381bf01ce02b40884adf80862b7a5adc043020520c65d982e70deb003c00a81a48dab1bd441881730da91bd60bb81710de90f6e1068b5b07b52e0e17c8b8298570aec67f46c79856142c3634c2b985615322adc53f0ab5345e07983ba9a2b0dec19f4cbf875a0f62567cacf07a932de0a28134994f061c0de4c6586de31925b6c0cf00c205b45b64c7d86d20ad41724b7381c62dca085c15f02152d562638b54987b0e2426a8c3c93ef04644fb435189ae0d42473c1030d091a7e26383408d1f03dc610454f85ee2a6229ac535197e0fdc47345358d32153c29a806300c2008400c83f10206265a2a7c5350a7e1a6403180610d1e31f41f289968a6b14fc34f867507be151c29a8ca70cf114d611d86910a6a0f7c2a786330b7632da643c3f7190d344e48884791245342603280630a8a12342938278879b00dc1e64c438a7e3422261c4cf098502e62678c42810b02e40424cc18a663302305c47906da182c0d9463b88f218ec12a4bc58a622f125fdc52f17f508ae116822b016534261fe855485bb014416e4cbd808e01d24a5c025126e32f44a54cf3821a0f62290c5210a4603b2675c4870a5531fe1ce83b8891b1514246444199d611024c8c99118fe236a597c4b1165d206e2af85611035323e2a18c8e98970ea46254ceb81423422111c22303b12df601d8b7c99c3059409c4cd9857600b24cbc8fb11ca04644cb48fb8226047c47d4cc785820cfa534c92914d207245284beb8a66)))) (q (q (ReplayFast.packedGroup 6 0x352411a429186c202941738621053904b6071895100f6005c1b0817b12aa017404e859b0b1a17ac0d2896b16422c7405280d50036009c4b0829103ce0a14096896706ee257c4b18479056a2d5c173829d918a0bbc039429192c225ac1b0807b002e01742c685eb16422c7426082910816259c1bb895f12c611e415a82e7070a0ce2148c36106760ad44af41a586c20354013837f06fa257c4b38961081604b415a829c82b305ec4aa805d01c6254403d80e5002e009c1488159034a0db421e836106fe0df42c6895f12ce25842f5840b056a0fb419d443d834a038c14880e701ca009c242843c839700440e581cd12ae35644624485866e1314661443d89ea06921b6c021002202d406180b306f2258a0d2c0e312a205ec4aa8021002225ac0d280b5018602cc4b1837706ea257c4b3896108160db21f6c4c1066d0db61b68609087906964b580e312a205640bd895500ba01ec00b8d3b16422c744af8479120a2e74176895d05de00540d28cbd00d6231219bc28f03cd05ee69f817a853b0cec1428d5c8537024c4b5837108e201ec2a1852b08fa25a418189e90ad909de4b18271819e359a04ac0270375005e00b827104c2090c04a820512d613146084271802e07e40bdc0270371025600b81f9004e06e400b809512d60814130409b85fa353c4624097954e253a04ac1f9004e079c0fc8021002e00a400d8027048a0eb40dd8093890a33aa00bc1f912aa080c4b5801709e62554100895b01260a2c014802100360914101896b004e131404a8967075a324c1e980ec812b2554101896b098e2584100895b01260a2c4a882850042165c4b1809b012e0354223840b025a172c2ce409392aa07ec4ab801103f2005c100895b004202cc101896b004e079c2b384c5045a0fb414d401792aa07ec4ab820112b6080c4b581f9004e004400b82a1053a079c12182a5098a09dc13885d5129d005e101896b06fa25844af82b506fe259c010859712c607ec4ab820112b6026c04a809301aa00a400d8285048a0a2c4a8840b025a16642ce8b1d0bd60cec19b84c112ba23f44a9817b002e00cc4628ba11a9e35322cbc20312d600441bc8b6689df07e400886b904c62bf44a880d512be0bf4277896118fa17642cb86bb972204b2277cafd0052098c0fc86bb12ae0a9427746bb83fe1aec4b54a3b896e12644b4499f864a357a21dc44702aa257c1b284f912d20cac21d89648c9700441bd864b00c203345b1464b8702231419681191a7118fe061838112c21cc41b1838a8b5b102421b431d88e211dc4b4832b0c7d086610c80cd0ae106ce19480d100ed06261068b2282cb070c0e58953162e25a2037c0cf00ed00464af801112aa05944a7816912b608040a6816312a201ec0378963018601740c488c505fa0d945908b1d015e02b40d94189863a0622228c2f117010c76037896306ca05944a7816312a201ec0a6801112aa0174061816912b608045908b1d015e02b417781b385d62e7423884f512d505b6177832b064225a4325895c82cb01bc4b180c306ca00444aa805d029a028408c88c5063a256c0b2895100f606cc0b68b21163a0bac177807682db06cc0378963063a256c0b68967088e0d940618119118a046c4b2801112aa02bc10181fb12d6255c22882ef06420bac4ae8b1d0bea0e2c5aa873088a3046420888c483670464462811b12ca00444aa80a103650c76037896306ca030c08c88c50236259400889550142080400681b388ee31ac4b4406f8022255403788c508a225a40d98957133e16b44b2831d0236253a18ec1b312ae01bc462831d08a225a4008895502d22d1c4ad8953040205ec63481ae8b5b06cc4ab806f118a0c9c208431d8b5a1784632845112d201bc462801112aa0bbc18e895f12ba11dc51d41b388a225a403788c5002225540a681cb03f6030463282ef063a257c4ae8477056220c45a481b298d311dc4af4c6580de0624462445180de23141948189814201da037c06f12d2357c19280af014211441cb406f817a06240088955039a05344af8477060620c4100806f12b50d561aa8392831306244b38c5f86de257a0d9c09b0022255423b836f0366259c0b5816d129e095c4ad418982d63282037c16919410046008806f118a34fc634406f802202b40c48d5f12d6256413281bf090e317a008cd35129e02846328c6900de0042130c26112b501be050806e9a6b34d44b58189118934d64a780ad1a6a06ec0dc84811ace00464b4894f08ce255c08d89651732004269ac0a1003a2b144628ca18232253a634c0a1015a31a2632c11b00ee0cac4b2498382d2328221dcc650876182630485dc8313357c0c48969015a04644a789591306255413281bf0372120c1e58186930734ec08c894f12be02f40a6805902d2256c102816312a201ec59085a7163a11d45ce82ed00d634d223ac47912bd06264ac8d3b09261384056847512aa04644a78265037206fc0c489829a770dc44af4475839a080c0a680bd08ea0c0c4af4cff801e0bb42388bf698cf07c41194b5184a606e2239c4731a76256a2e8c1851a3634fc233447383fa08144ab896b01a20de45b040078606073423b800688cf033410481bb158a15144a78d6b12d2007c0178045008e119c6b7895d12d2258c18380cd12be0d9415884730bb217742e8860905a60d1c3988c6719fe) (ReplayFast.packedGroup 6 0x11c44b3895f18be0554093412d92d23514085c125118903ae1bc801101d625540e48165118903b64aa80eb842e313a073c96906f2034404981b3012b267c4624093872610a41cb401782aa2fa2006c0d10311002e01480e7129e257c076895100160d841b7836906ca259c4b0896308360cfc247838d00de359a005c00d012a25ac098800b12ce042c049895512be039c4a7805b002e006c0a881191642231408d8b1d02d90256073894f003602544ab811915ca231204ac95f0126255423c800b12ce003408580e7129e005c6768151024d0036049895512be039c4a78017012a084c4b58479001a084204ac0c102b1024e107800b12ce03b44a880eb01d2039c4a7801701aa009c085809512d6024c09881c104a62c3c0ae8d6112b50256096895f01ce253c06a802702ae231417e809508e20bac2ee85910372094c62a826082af03b44a880eb01ce00a400d8021004e06e40dd8c7708fa119c6a5412d8016259c073894f004200444b1837704e202ca085c021002202d406180b306ee258a005c027001625540ab821516a2002c4aa8157042a039c4a7815f12be03b44a880eb01d2005c06a80270216164c2f0812d161e01f4007896105da0a2c2388b3503821324137852a825b009c0964157801625540138157034a03044ab8209025b04b423881ba834b06944af80d501ce253c0ab810b0b261784005895502be03b44a880e9002e009c587800f05da083c2388bbf038106964af80d501ce253c0ab810b0b261784005895502be005c0d28cff161d0696076895101d603044ab820904ce11c409641578016255412980e7086603b44a880eb004e18c40de400b81ce253c005825703aa256a005c15712ae257c0d2896b08f2081c073894f02be005c06a812d00162c3a0eac15712ae081c0088253052225620d2c15712ae08340d2813181da2544014802700fa04c44b041a582ae255c106836d01ce253c0af801701aa2c3c08c85d504ae231410c895a82af039c4a7815f12be016c00b801b0182095446281a512d6055c2c6811b0bc205b64b2816d00e9055e013807d12c2055c0e5c4c716a5069606080e7129e057c4af801702f711e4676812682af03b44a880e7129e0354142828b12b6095c085858f052504c61be84c703ce04c41a2412797661bd417640ed81da256c0d280e712be253c0938b011acd049e076895b034a008400880e7024e00a400d815704a60a841228c6c82af01ec073894f02ae05ec4ab80c1053503b60bd80ed12ad05ee0bd896b01ce253c008820d06da07540bd896b01ce253c0ab807b12be016c00b836106fa0de42c6896112c6178415a809b05c903b60d280c101da2554073894f0bb6257c073894f0042004413b41a582b605ee076895501ce253c0bd81a512ae03040e58257042308444ad41a5840e05ee4af80ed12aa11e4073894f01aa008400881a502f602d406180c1025a02cc4b1895704ae0ddc1ba895b12b2259c4b082a5162a18ba0bdc95f06e203b44aa847901ce253c0ab807b00b6005c2c5858d15fe178417f895719da05ea17fc0e7129e03b44aa81cb12b2095c4ad81a500220a4214fcb5712c1072e17f895e834b257c1b880ed12aa11e4073894f02ae01ec00b80d504a62c3c096c95f01ce253c06a8021002202d406180b312c60ddc1ba8967154e2582076c02701da04b406088f912ad04b609380ed025a009c0d2829e825b257c073802706e225ac10b812d038103b607689690396030c060896312ae06cc14e41cb81da25a424081cb12be25ac17fc371053f039c4a7807b02ae0a6e06a8017161d072e1298d1a81db049c4af80e7129e0084008849301da085c0e5827786c20d9413b80b28397039c093849301da085c1b6894f02ae01ec02d8017013a16440e585aa81db14842e684890a4a03b2148c2a5053d09560738ca083ab35646b341cb804e2d420d2c253037904b61218c6c81cf04b4073815b842625aa073c12d01ce0566103895681cf257c0ac89550182056c462802701ca039c0d2895901c6254407280e7002e009c132829b037906960ea896912b209940de84831a45056e09680a3170d056667680c102b2259c1b9815b00ba038c4a8807b002e2c8458e858b15fe257c23c817b98e609520accd3b0182006c0ac88c509f613f44b48ac312c505660ad805d01c6254403d80171642257c0ac8b7282b7038c0a7895082b30c045e6412d92be05644b581a50042004409680b3016a05ec4aa80e312a201ec00b847906e2053c5d98c7482b304b427a815b098e2584238815912bd056e09684f282b306940108011025a02cc05a815912b605ec4aa80e312a2005c06a836902b6259c0a7807b0b4a20c412982fe82b7017403d815b0b4a0274129859b0d7506960108011025a02cc0ac895b02f625540d2896b19da255c4ac8263054a1e8a0d2c17b12aa04b40e5896901ce039423d84f4825b04b40ac895b02f6255407180e701860db44b1896b06ee0dd420e81a505220a7605e88c485232544061896306ea25841bb8967081625ac0608957052206cc245429192aa257c23c8760834b33b44ab8b9512b104b60ac895b025a256413189e8825b0d84052815912b605ec4aa805d01c6254403d8017003602742c58b210b1a166c57f8b1d0bd606944b5812d06ea257c4b184790522005412a8ced12ae)) (q (ReplayFast.packedGroup 6 0x7340e2896912a625646af8005001e03444b180b5014a016c462800b00220f2c1e883cf0aa603ac4af818112ce0bf41b28bd3088e0e2c4ae83470c7e28ec161845b0681000e002800f01a2258c02d88c5024a25941e7895f12ce0d940aa800304022564277895a801f003c4af401580b6042a007c95700e225540fd805b118a072404a85750bae2c2c0078099013606bc00a82e88133016c0698004801f02542ba895700e225540fd805b118a0bf4180896312ca026c1e7800f12cd025602d88c512ae01c44aa809512ce0f3c6af409583f6016c46281c906de0554001c005016a016c4628059024e026c4b182fd000501c600580111a7e0442001cb590006025a007c36f0bae001405a805b118a0164176800f02aa1792002c00512bd001e01a8309017d00160028099012900160058011000a094c6b1815101290016038896300b6231400280c1027225540fd81c90136001c073896b0ad20bdc4ae89690c1625841ba8156813711e40554095812a018c059836906de258404d8966816701c44b18005027225540fd805b118a0724060812702f602ae23b80e712d5026e038896306ee016c46280111626026c17782f71aae16141c8409b800a04e44aa81fb00b623140e480c1140a056a04ac94f00b6359a038c005027225540fd805b118a07240608011018a026c17e836512d615a423882130166018c4a780950c9a01c204ac15d12b6057c58c896680e301645ac400592ae00144b480ab00e2024c02d809482af0c6c1aa40718156257c038801112c6055c4b08b6316c225540ac8063129e016c46281510ade08040c2415782ae258a0acc01118f62d8a0abc0ab00222d844aa895f02ae2d544b5415780b623141018159038a0692055c95f016208d458d836100e2001402d88c50272255405e80ab12c605f44b5837f06fa055c4b38961163a01f456b81859a92256a0bec05b118a080c0ac81c503e2254a055c05b118a02f41b080b10156016400880e716de0dd42cb896b12ce25840aa807d0b0d056602d88c501862db20abc05b118a039c1be829f12c504e668d805b01da231204bc2fd017d01c6038895502722e1404b413992be055c177800500e2255409c8963018611c402d88c508f225ac27881f112c2254c0e2803316d601b20abc00508e212e44b4413981ce025e23a896a80e311c404b400580b62314002847100e204e204bc05b025a2312038cc69000b016c462800500ca25540e6866912b2001403880a90ae101c602d88c50926002c0088d091ac9001602d88c5000a07340e9895512a603b457b4005800a124c038848b00e20014249805b118a00445b0836112be17340ac896306ea0ddc239896112ce055c57b8953017a025a0abc05b118a01f41818157017a15b20acc05b118a0c0c00580c3012e254c57b817d0a8a2b244ae8161006a17842bc80be80e3016c4628071027304b44aa4131830e06ea04bc05b118a0c0c0198361175101c6002896b00b62314101829d12be0dc4003c3030ad1001602d88c50022003410689630166030c1b0837d12be25845ab85df15fe00140388bad0066254c5f8800712a901c602d88c5039a074c4aa8bf112a50016008800d12c6016c462837d12c2257c5ab85e10af2177c57f837f12ce0d8418a80c3000e255424380051ada3282002c05b118a002c0028035006625744a98af702fa2b24129826b012d001e02d88c50016004400382531ac9016e09884710272016c0c2895680b704e4038896b00c200440d9805b134504c602d89690262257c02d896902b2255423b807112d60184008818512ae13fc0d9c96306f22aaa0c2c95f00e225ac02d896900c20044006820d0312258c059896101860d9417d837f056a259c1738447163a17d41c58bdb008e2b120acc07112d60614559413980b625a4098c0cd019e3502038c05b12d204c44b180711732259409c895502b2254c0e3863a82b304c44b180cf19de05644ab41a592a605661038c6682732fdc270805b091625a42e881b4826304c402dc95f036625ac0d289571a4e05944b180c30272253c0a8805b06ca046c4b2832b0baa32f4571895d12a60bc40e08b21163a05640b0831d12a9070632f81c312aa12045fb41b3834a255c0b28d46834b06cc0d2896a836705944b18011031206ca0d2c411174225740b2896312be10ec2f489670c96258209cc13912c60596194806e8273002c008816502aa054c0a7896712b625441e9895f0bd225841bd8a2108360cfc09c828918b10596008816512ae03340d981a512ce0dec6a141b39ab625820d2c16512ae00440c4896b02ca255c5d0895d019a10ec03b418986fa08346ac416592be05944ae816d808e2dea0b2c3651a4e030c17882b102da0f3c4b3844702c905b615882f106ca349c0618965089205964ac805f001600440888afd04a6256c17282a30bba2c742d185c9164205e4149807b027635420b0c36505e219220acc36500ee2bec03a80a312ba007417882b1037611c4173409b92be25540fd805f01860d8427e896b06fa0dfc4b0896700fa0ad404d81551611055e0af816104d904c627c8968825b2a84076c95904ca3282075c11107960f445e340e792d225640738965064a2dd2073c0e7019e042a073c379002203b4073895703f625a4075895901820de40968965064a154c1cb84bd089e) (q (ReplayFast.packedGroup 6 0x1a2c33a808f0a6a100413f80a700ca321c34c869107ca03d4667868106e61a4a053cc87011e1094053406580460194031823f052a09e2200c08f0a6a008400c8c8711cd08d64958447124d029e34c80a702e61962053c671014e05cc32b40a782e6333c328408f846a023c01180a700423064213842b19a6196432886550cae19c425683eb175508d611a867d011e194c33d84ad00c6018413f88f307be100421885510cf219dc1738632813f0fac079844a811f31bc00c8021027603f40318061013e023c4c6811911a9027e09d84270ce1023e00c8021027603f409d80a7013e0194030802100323064214808f000626840e288d287eb26f446c81c5135508d611a825304fd08d61fd806300c223ca0d8ccad036102a603281171391008e1fa80a9167231bc011866d00c208d4484852118f6247211ac5670cda072463d82348acf27f4011c06300c2008c2b38b3b0721159e63d866d00ca018c030854f91e2049408d8697038623ba11ac66d00ca08d408e8a2f038a290a11ac06500c627d40e289f8815319b403280610152027c11a8c6f03a114860328061039e070c48a450f8c2a16ec28c8856887708ec21d4507847634aa280c4d5092a1402137c4db04dd140622b8c0487eb0fd403180610a020fdc479450180c601840108019020626421fac6850042006408180130d06018c03083f511e513ee1e18aae881f2b2c20744ef839e2452234c457092a11a2275c52f193d0b4616889470a9e2a8a168c69505a224fa26fc389070e2042269ca2d0aa628ba268c291049a145428d8c9c89931e5c38944bd897a266a262c13f027a000a25ec141027a25d2255c11313dd12960a0898a871b0e342558a0709461cf203ec07900fa25fa20bc41706f6331a00bc447002d0dc6158805f06e22c7a0d7c96f035e25c41a78a1689372e4c0588482892f1584411444f889e0e3a1bec37d0d3d005e1b180c3002e1912247c0a1015e0e5a245cc310e3212260c981950f051216242814a890f052c2128ce0890b109414f448381a20e5a240c2c316ca31f223dc2510b620762225c2cf0896042a23bc47710da137c3cf447789ba136c3c7447589460752239c457042d119e3008c0e88bf117c68387cc88bf0fbc1f287bc88a314bc674443d894230f221dc539062d10ce1c38506873314b41cc441d87c6303a1f6c3f702010eee2668bb887230494090811b11a10bce26b82f2871b127c503437f89aa07521bac4eb174d0dce63c8c0e867b0cf407980f10fa90cf619e86cc86db1ba407980f10fa50dae38088a102ea20e21b4ca450e590d560b987dc868b03c4069851b15a10cf607a86ea86771ee436681750fb90c9608f892c863b13543a3430d87d20f9441e42ff8972155a174c2e90fc50bee267887485e7135443742e9910a334437d42e789b6338a0abc42f02ad038e12180e285a30bec49c41ed89a607b2161c36918650a9e1a485a885430d94228429f82c62be214ec2f10d190a6e299850e8527133c68842918a62332a144c24108bd0a160bf81a084ef013c57542758426131c5db40bf817e240c18082f905e624d205fc0bf04ea0c34182893a84eb2a3c1898930817f02fc5484271944a29e210ac215037d09be16783e3193509b610d82aa84cf12cc61b41f588320f620dbc1b7164905be0b781f481a714c406942638a860e8c1ea42618a5e125c22b84db15a6269a05fc0bf153d060e0c18b3a84af18f408841b5878606d212ac05116f1092e1ec80db105d09160288adc8433170c5ee4217832a336c42b421193f60464488420d87f22bb2104c0f11769080e2988bba840314e40f8c52d166107560ca81d483df00ec168858301050756299862d0aca18642e1851908d5074e2998bf2839b03ec1e18cf4838f10946a941c1818a11942e78c56837724d41a58932835f25bc50741a5834a06bc3a341b580a232ec17041b3859e1ef20d7c737034a0b2439c41a58e6a1cda0c3cab7065906161b58bd882fb18ac288846882f70b3c688415f89b61344454415d81ba04d20acc049011d055e0ac8157084e0fe40b988a082b3055c213815902e6227a0adc195094e309a0acc15702b210b40ad83f707be13445b487c082b70fdc4214159884218e40ac84cd085a21bc25283df17710566210863907be05cc26884270a5a2cbc3b54157884218e437f815707ee1b6a0abc3f90e0214b421686e509a20f7c59786b682a3126c39d4139807602dc09f8581025504b60228074824f049c0968139088e241a09cca29039a242a096c1d3038e245c2238912824f049c51f84471479049e093812d038a111c531412d888e2532093cc7114c1038e669829501c62fdc13c410b859e0f22076c511156903ae3b2819519be092a073c06b1259034e0798bba818b00a400f80fc817f240c184893c8167150432e8aed19ba09d41538949123502ae26a849508ae1404312846881370344560409981ee31e41dd409589be01fc0f74071832a1daa02dc1011321005606e8cb68023030c5c7400f809a3362005c0c903e62f8a002c33d174d000e02d88c51942001405a805b118a01640058011001e03444b180030bae00546b280ed12b22554131895b12be054c10082fd153500560028d69001d000e007805b118a000c4aa812d0a8600544b283cb030e2ccc5e880038be215d402d88c50006) (ReplayFast.packedGroup 6 0x218c43a80f708b2133c0ad41f1884e152c03240a7852207c403284d5014e29143b583f10ad10da626d8a44852307c40328427014e13541b484890ac229143ad82cf0f4a04841484489948a1d32179ca450e561adc1dd875a847b0fc45dc41f180ca0bcc053881f0ac208f45dc812115a1029e0ef81f080cb1f8c38c87cb094e019424487dd014e196e21787d4891310ac032429b859e1f52032c6cd06aa1f2c36687e30e32129c03284270fa907c614d84890c9616043638a450e1903b6076865b03e1122614d85810e321224076864b0a5a2b4c076846b0a16306a14dc64b0fc61dc43d08191053610ac33c45a58b02152e44285a50a9519e63d087e30ee206443258679053722741f8829a8cf3109c37d87e30b0222142d286788d0b15343638ba48d070b3c16588468d0327dc172467f8d9a01fc3e5467d8abe1e522a5c0f50a9519ee0a581f3055519e607b854b98822f7c2a543bb8a720eea148c399052233c22dac0f70b6a1a3a219c4d7086519de06681f68ceb0e1467c87be8ad32ee42b0872c83cf056405181e6813f15a41474065813e0fac28580648ce7270446e81c5135d130e2618918830306045cb46718eb2128c441466d89ae219218ec4d7063919a626688a68caf1e9c31545db870a176a030c65700c10afe29782be8ccf190c31685ff0c3211b428b84570772221a331c389070a1b7232fc97b12f2000a04bc111061500ce01980968cb7142c32946598abe2262185c30b0d110ec63168bc517fe18641d846578cae220c16482cd10d9195e16582cd10c1180655686008cab135c26a886c8ca714bc66246518abe158440c464d8ac2207a325c4d909ae13543c64649901a1532241cb5d090519162768855151918c64178029159d0c4618888c68adb15b43ba43158a86092a185c11f02322662012c94b004a0c2c18a4309861218c4089863a8c7f276c4ef82f713c918ee64088e28c6b1cc448089dc8c63047c08c899305ee2652317c45b17d9189646a81c311ad183601482e08c170e241c287448c13121c155460190820e1c42645a988620b6a188c4bd038a16a2183c38f060d0ae615c83108bab17544884309906e0c2445888f68bd7014c16f45dd950e29cc1a7898a862329ec18889288bab292c17e8a4e8a6f2ccc5ea82aa89df13bc6488909039228ba277ca4309de289a168c2db04e1096612c82d086130c2417b8a12862b0094466430f81a22e6a183c30f0a6e0c5418389208a6f24b41848a7286070c0c2ea427184e214dc64a892685730ae449382f912450ae618082b88bab24b454382fd14fd15b63a583350ec514de53782f1124102c60588b0c861f2a1c493830f14e112562d781d88897125422b844a82fb153431986350c2a05f21ddc23b0ad908061dd82010a6e0fac1f887fb084e200a29bc20107760fac445853707760fc410084270a7216042a686330b761754378453787760fac100842f1115114626785dc840308041dd83eb0ffa0eec1f8820107be1604213855d0ffe133c22881f1058e14dc2d888008bbb15740f842018b021574266820087770eec2ee87e90bd6225c3fd45eb877617743948809148a136c21687f48bbb17ac1dd85810a72152c31985bb0bba1fa22f5c3bb0fd2160429c854b0c6616ec1dd880f085e22043ab819519ad17a629684cd19f9179659e81f6877716042ae83ba8bbf1c1c38781930ef9177661186fe8bb70e2443245d598461fa22e8c5d102e2212c416451f8a3e3222135c52304d5029e1f180a681db142407645638186176a234c0c30ba90ef626a846880fb01ec03e41cd877a0732059c27b016505f6297817c82f7136c0bd40ed8ac603b2060c0c11aa900460aa80108ad714cc2b545db86ca2e0a2eac1551a5916f62b085bc8ba31b440bb86ee8b9729cc53f82f1150d17262a183a307ee20ba2d8c5430746092c5de45ab84760ada2d4c977134116961f588848b3b00a41d5882e8b33260c155441988320f5a15bc0f71815096612c82b712620c1c49d4303986a249c1818a788b270eb42c945978aba1dda1cac0a301620e522c9c54719e5164669787508b1f0e8c2c7426387ee098a2c7c3f7078d09ae294826b07b916365048119124d162e08680fc8b03127c2c04587852a0aa22c2c4d71461160e2ae88a88b0312b43b8457184fe2a222b7c39d0b6a2caa2b6c0f7062d15a665482788acf14bc603453587be0b1c0778bbc8987184c30684c28a430e8c22e450d89ae135441f40198032199c1a4834f119509de0c08bd28027004c13b41cd8026073222ec01308b910160098b12801f004c007400d80260032200c01318ed0f260098c928457004c11543a580263362137c013166d06ee0098b6e805b004c016411780260e92054c4a306fd029e167826f0a16143461683c880cb0b9c5f0406389aa07c2010c55f10921084031855f1092108c4298847109e210c1c782db0041018e2af841f109100861c3802080c321143848850804714ac0098b7080430b3c460401983762322009c66d00261a2c08b80a90032008c032802115d2040c0538c2f04f60ff4637806300c2101433186730d3603d40ca88d5131a04744db4117815201940538023185e09ec0d4867e81530064032802115d2040c05383fd00c60184054811711f5029e32d806580ca19b2047ca7b14a211e454540658026))))) (q (q (q (ReplayFast.packedGroup 6 0x71c02180fe82c32bec097c333000d032e2fa8b1d0541023605a80a100ae020c16180ca810b001c0638332802f0f3c08c89fa800f004c5278a53088e294c5258007130a01e402f8013149e0d9c16f80b502aa005c0088b210be202341c58911068e0d2c1a780cd149a2924520804709fe2954191818c802f005c0098a4f06ce0b7c0938911019a29040fe8a47025e17d42f98b1d0afa021463e8a4c810b004c52780b50146131c0b08085144605fc5db81cb03d20a2c20a808682c30d1c1a7837d05762922097c2df0026293c05a838b09fe0d1c1a58a5503fe2932093c1550026293c1b382df016a029404685f50c0e0e2c1a3834b069e293452485ad18b902360338013149e2c740928211023e29444df80db054200ce27d8a48802f017c0098a4f06ce0b7c05a8a570066293415a834b0716005c2fa85f3011a179c097403394ae0bc452080cd00be00cc0aa8013149e0d9c16f80b5014a13940b08a49011a17d4303838b08720d1c2048c5c811b0b7c58e8d3c806724440aa8a5700f2004c527836705be02d40088b2109f217c458e8a55024a0e2c08f8a51068e26fc093805107860aec59f40079496294c0098a4f0192290400383bb149a0ad40648a41018e24440098a4f14a60b7c270808d00662922046c367006a0d8c1a485770bea17cc47a81cf0ba6179c16984c3054d00ce0268a4d0192031c0098a4f011a066c488885b0066288a046c2b50026293c1b382df175d001e0648a410026293c1b382df016a001c2ba85790bae17e4046838b09fa0abc1a3837d14ad001e0648a410026293c1b382df016a001c1c584ff09fa0d1c52a8a5703ff0df4278847f18b1023616f8013149e0d9c172400780be004c527836705be17d42f88b1d000e2a5400840078192290406389110026293c05281ff14ae131c0038341055e13dc3104007819229040ff8a57018e24440098a4f011a0d6413a8a4910b6001a20ac13f14350eee27e8a56819726fc0658a4c85e3004c27e8a4e85bf0bbc0098a4f0baa292c1788cbd1491063615d82de81bb02145718a22819704ec09f8a1b01ba23b2009c0cf122201640658985006201e40688a4101420494108811f05d629444df80db079e0f2c1e88a4b094e294c0aa8415002615d42eb80c117020b945238a49055e0eec0c68051005910560678911024a2944108811f137e036c19cc4fb1875004e02c80cf01a202d4036885b00260abc10f8b0886670f3c1084127824e292a197c12514a10bae4888211023e2c0c4df42b38d5603c4388421984de18f20f0c53109a1061620d8d1482b70acc1a681850b6e020a0a3c52f08a104d600e8b8a825f139c19c412797020bac53a84791491038e245863a80c3334c11f8061082a038c2a2845b0a55038e0ef8061025e108421180b3096e12640ce810100ca0db44dc88b7043218ea030c29519a6038c15581e103be08cc066842b16ba10c45f7821b085e02cc0a38beb047e192c0328061024e151422d852b0cb20e6c6638ba709c204d42498626826b02cc14a82a9091a0994199832f07be0b1c1858bff0ce1049e0ce8295055603340598bf7096e2b6c3bc81271141038e14a8cd303be18fc09a83a7003600a40ad854701c518fe5a682aa8c771dbc3f0879e8adb01942b641ed844a06440f68acd195d18e63e08b291025110622684408c6f148c294827104be0f720fdc67f0f0506b60fd81c3035918b634384a30ba1185e3928c130ebd177e2ef870f0f6e06443c4460d87b20f5c1d48ada8b2f0ffc03b80750142006c08845838f2233343e7456980a601342f24567924a24ac20588fe8a9f135432b454b8a66237a29acb5f17a505861a78abb02c10d8e1b183490c6d0e461c889968a17046c5008a0312da23844ff44f58a9e13ba267c8530d06210a262c01b0c190f1e582867700ed045e08b83c6895715042ac437986f213d2253ca4b06de294a17fc97305fd127e26289811349122633186d688db12ac50c44598486320a228c5310a661f3a039c4bb00e61cba200c4a30d690f9e5ff85170acd0c5e297831687770f2c5bf406187ce101c03082db0c020e3c54b42198a5e1354315861704321e641de870b0fb10ee631f863a876b0e3c4f5421989aa14bc10c86671a620b3c43843b1849e2bd2059c23f052a02ca1a1cc5906850e6621682df078d0da616682fa862f0ec42888513185a11b20d8c5110a2600841da84a103610bee1c4887885e721dc167888c843314bc316861917961f94297821885230b642c7423d8c72077c40d42198c56311432941f1960e0aa20f3c02b00250736031817d88620192015c02b1829018e24f8063027310b403240638272018c5d2845080c70194216806302731354179406382721fa40ef8062827305f40e684d502710736032852f0f061a1426c86330c22157c21187d682fb05f43c184dd199203b20bec6c70f0e1e4c1dd86be80c72e943da856100c505ee0f385e482bf0b3c1dc413988421b1c33e813882b7116c200413982b62ee429a813882b714b40be850b0a12301a09cc3990a12145418b40f981f2073205cc56109d5029e0a7813880cb160405c80a700ca057c3a6859702b61daa0afc17b148a057c17d417b90de160c44e815b82be08f205cc42b084e07c4053806502b61d3435b875b0eee03dc05c817b043218720adc3690dca) (ReplayFast.packedGroup 6 0x5b46248bbc81af159415f85c30a3103561678ad4819714f43b440c98b021532063c1910b79031601080a910a5030e1f783e910f9030615980f301ea1a8a05ec46718410016274800481770eac1ec40a787ee16c2052c2cf03c1027e1ce851d18fd027620882aa811b1354336408789aa128c0ca824f08dd020e10b8511015101ee4eb855313d501ce05d80a680db03c4379405981ee078202bc23f013d00ee24587710f4206443f1403781c628da01ac5430b920fdc65f4033806613543f1403389aa1692018c92f039229b200bcd13125d005609683c6802713540ca84750a2a2e7a008c195045213545fd84948013100437c400781b613ea000c001000e244400489fb022619044df4009800e2444000800914aa0044527801300022af4524832b15c6193c5258041144629044c281eb053900460048a55000e059448840098012001c488801500222e645274015800e2444000801394a2048430f89be8023030c0b18afb079e292c5248a53094e0bd41508447163a17d427f838b148213e41a48a5703122932004c007122200244df812114a22bec5248a1b137e04f41e78a5300220bbc1938a4f094e030c22380a7160a2612008c00100ed002600389110002187a003c00700ce0494528833314a6047c4df821101b602f45258013143600440048101075e0f0c2108a49187600d415880fd018a01244c2813f02b607bc1a78a4d068e2adc527400982d204ec0568a5302aa036c05e84fb00ce30ec52484a71496036c1e583d100122614024802317ea0cda008c01300ce04945288333094e292c003811f137e084406d80bd00020bac2a383cb00222614024845d1a1613ec1fb8c29149230ec01a8b810bc215e403681e700e5004650d84a71496294c0aa80bd027e00c406d807b00b2000427d801714922e040ad85d9163a0044526401380ce04945288333094e001c5298155023e26fc10880db017a00040b18257002a2614009813b17c900560a2801508460562009ca4b01b600c40098a4d09f6005c5248c7d069a2852009c07902c6036c02c800109f6005c5248b810bb22c74008c57d16422df40fc8405149d001e033812514a20ccc5298155023e26fc10880db017a0164003898500f2004c134823f09f6292400b8a4b094e00cc0088a1b053e10945d1401194a6055405e813f002100ce0fc8b21163a2e0200bc0db09f630e2009c007130a019c0928a510666294c0aa811f137e084406d80bd05d6191c57780ad1436292c253813f067200460198009948e00c403c805900022e042ec8b1d0afa2c8404081fd03d208cc520400780ce0494528833314a6055408f89bf0422036c05e8059000e05a40b18a1b094e292c03d8a47009200040c5802d055e00241728b1d164207f41028a4114ae07cc154822e80130bbc2ea8c3b06ba347a003c0490a4e0ccc10880db05d609a411f82410432291c08380fd02060abc52584a714360f0c07c807b18760b9458e8b21040a072c52b4001800e00044c280c71222062c01d80e50142028c08f82eb137e08fc02481e3011603f2000c00914a6004c527844706ce0b7c05a807900ae0e2c2f985f10bee15f42d1801708d2020c0008039006200445118911168e290410e8086802f00dc4df8017014204ec09f80c080af004c527834f00ae292201bc013149e0024529844706ce0b7c05a80370282029c52480570bfa020a02bc0170026293c05283470696317452640178812005c02b8a1b011a04fc4c2408d800e102402b84211436005c09d813d137e037c0824057800e005c09d80e901420a340994017813a26140098a4f0012294c1b3800705be02d40508447011a291c02b89fb014e292408989bf0422046c00b8a50814f0d3c2fe8b7c811b00245298013149e111c04e8985011a11a41518a41019a24440938a4a811b002452981550026293c2238367011902760098a4f0012294c1b3800701420324520844702aa00ec02b8a47054611a4046c5a10c0a10da02bc0e504d2044201dc0c70421005e1908c488013005c52580091492031c4c2803b0026293c1a782a10bb2179c2be8056802f00245248013149e292c10883cf14a2238400b89848013004c527800906ca292a004c00914a22bec199400980120f7c00385230a520f6400385230a5209a4042c0e5105d002652380091222011c0428afb14a102160048911019a29040fe8017130a01e400382df0026293c0508121023626fc4fd8b03149609bc02f82af0d01005e06389110013005c1974007800e2444042832e800f292c063898500f20334520808514a2001c0098a4f016a029c524804700120d1c1a58a4d0576105c6158d29030a102450d813f029e023409580d501b2008c1e989fa811b0d9402f84490b36165404e85a1044205e2004c013149e0d940428a51000e0b7c2b185f50be62c742f3857d0012015e063898500ae26fc05a80a10106023409d813f081203060ae8a1a814f031c4c2801311c2293a042c007149602144c2812f02c229240098a4f019a29041dd805f0026293c1b2834f0182291c16f80b5014e278c22180cb071503060668a4100f2004c52780c10af613fc06e8a54814f004c527834f05620d9402f82df0812029c50d841b09022932053c03b0026293c1a780cd14820b7c05a813f0742029c0f781fd01aa035c1d78a47137e)) (q (ReplayFast.packedGroup 6 0x4ec09e8821035211cc3f6413d8f561ec2034caed020214fc68c8aef028e01a409d87e7027a06a43d6413d8ac21f9c0d486c1118e07142a7413b827e235a034caed0a7e34642e38b2b00d215840544079855604ac57e406995de040403488d7118e1bdc0d486ce80d32bbc08085c10bfe16fc2b9800300f2124c1778069027e07140e4813b07020c6c09e81a90d9e25f423c8504827b2bbc37b880712fa12f432f8505034e2cb41b8814d022104ee09f832d058e04f437b813b10fd04fe09289c8827b06a436787f70277049468b4133803204041c88019020200f40aa85c7092614fc5768b0502da0ca40018107025e040e0ce8103027504be00181e91a3604fc0a4813303521b0423986ce8257009c59681bd01e5021600c803d02aa04ac080808515da300455885c70a7e16740838145054a05040ef80f3027a2c140b6832915fa20bc09782c107ad051629f8aed028904ce03386f70d92065464c85af03b2086c099414992fa197c14e849e810b2bb46008ab10202171c29f819d010a0a940798b0502da0ca40018149020e040a0a4c19d02771a8409d412f80060d7c31a86e1020725f44ce865f11c2127a042caed020202141478aef0c7e040c155408595da14fc042412b95da0064080803d02aa14fc095812f028b077c2ce813d105e14a41d4828f19521062097c01902aa171c01e8c01020204ac5768ab10a7e0a940978141965a2bf441783d7075205fc5e981a1008a0cb41bb844d10d504be0f480f303be2c140b6832909da167409f89bb027a070c57e850b13a104ae5768c011562171c29f819d02560a940798b0502da0ca40838003033a04bc09dc9b7136a26c447089b2825f1a843bd81a90ee504ae576853f010a0a3c083caef03ea0f5a081cb5d040e35641c840858a52091c417403d803203bc01e8bbd067900f600c833d15da14fc0aa85c706360c8c00c808505de0e8c21682d918520f641ab8aef194e040c090803d09de2fe44758107038a233c49e89431a662512083ca5f14b6297469989868207048408f8908810b2cb4042833c81d30eb4014801b073103861d68a108163046c4c6409d81be0402043c9c713920c144e14019825e04ac0438431003102161d1882e803314fc0588cbf0162021429f8ca5085e0b6c6008aed013a0a94070842b01d206741398425028a00640208c490c1103a6652809d016230042178aed002a03a4685839081d30a940a08bd703ed038604e8085194a10bc16d819510a610ac1c780bf0082312400a8273090d02760428ca50a7e1554155842b0436027421280e8813b040c652842f013a0aac10d853f0aaa329424980e08207329421780b1013a2f5c1c84019871e0e446458149003103a642c8195112603a2058c53f0aaa329421782db092630045768aef0162041c04e82ab0856086c081838f15ee02fc070819510a5041e0458afc82072bb457780b10a7e021404581110b121242074c5330926065442985db179103860708121024a11ea070c2db121228e403584ce816314fc2aa8ca5085e0b6c2498c0115da149422a852708fa0c54417842b02962cb41c78b05017e214c0ca88570c3a16cc2e18b290162086c15281d9051e047c092881d09be01ea058c4ef024203ca00cc0c300320c3441d408b81ca323a042cca50a7e10ac07080850722183403b40858a7e116c0458aed029e0214295408b8a7e32945768015084a16741c88aef03be121404580e9067e02c433d40e9974e0dd42748b8d0cf50386652853f0aaa10bc22d842b071e0b6c2498aed01de31240708bd71a16040c00e853701d207dc10d8107174e138405f88530a1a065464c8aa4820f116c263849081d314fc576845b01c232942178103003a0c5429b8bd7189210ac0a784f5040e18341194087825e04ac21888a515da14fc2aa842f092613540ca80e90ff21fcc07a82cf020e146c04340e9885e222407a823b0856021c167886701d230fa095c43102b6055421787d10fbe1f1c09583e502c504ae167853f0aaa10bc0ad812b09260b9c311815d027605840b1c42b0fb90586136843282bb05b4194842b141a0e1c3ee415b994a056c429806b086214fc2aa8ca510a610bc3e282db0f9e0e141f482c9126e0594506415b886205742158ca5085e0b6c1c7845f0cea056c0d98a9682bb14fc2aa8ca5086210bc16d87bb02ba01ac1f482cd126e059421582fb0fb9057621787c282b732941a382cb085e0e3c16d8a96825f04bc23881558a7e0b8a0a7c3ad15da04445a68598821308ec29d85c50ad6096c1cd810907b10506593814a827f271c00189c5053a270a097c5c7085e124c0978141027e109444a88850856304c44e41459a0a18c20a0caed101610ac576880508ae215c30d85ff0ffa03d41f283b70a3630fa09fc1a9047614ec22b819510ae184c30e85c50b66170c12d81d7022a32e209ec0270036173c1e4413b98020a942778b2d17ae2bf41c8413383ee0114142412f825e10c4238812b0a7e155457687af0f9606a421587dd070e297c1c7831b085e296414d87e2825f10ac3ee83e50cb504ae576821515420aaa093cb2d17ad04764d889b7060a26d2083c2cf1a1a057a082c6fd01ee222207fc4eb115903e621086ec81e70fd431281cf039226a200cc1af023a0062074c3e510bd037e1d1824a81bb10b429a8bbc81b3) (q (ReplayFast.packedGroup 6 0x10b435580c109aa10a403c86ae80d300e4576842d018201a4037807d0e3e30842dc842d15da1c7c11d87530eaa115c3328661068e14fc2aa84230e9e157c2b58109035612e4177839f03320ec203ec03915da108c03e87250ebe304c214876680fb00e42118aed00ba10b406084d5085201f411d80790ed501f6390855f073a1c8c1f280d280f30f9445a8ad080df01a401c8aed085a0304652873f00de0fa41668725017a108c3af406f80722bb421680c10a661c7c3a98c2109aa170c2118c170e9d01a6034803915da017421680c113c201bc652873f0852030a037caed0072017421680c100d2278403783e5084601f4214839d0b6a1c8a037c42d010901a601c8aed0a7e155421680c109260b1c034806f084601e4042c7550e3e1d4c61080818a0216fa03cc07900fb1c8411d82b707ca10a43ae4079873a15bc2da87250e3619ac149870503be1ca2037c5330d4a1aac35886b3047614ec22b84230d5a157c04f40698a7e15540b68aed00ba0e4457680390a7e155402e842d194a041c060859d05c20134001873f02da01a4469899d0602228a034caed007214fc2aa805d085a32942628111015a02bc41785250b3a0b8400e81b9196613cc27080c102da339c03483a90e7e0b1c35586b10d5a1a842b7843d00fa077c40e405d8a7e027201cc53f15da027402e803907de1cfc18e8ca507ca14fc2aa8aed00de01e41c3871d0e821084040407995da14fc2aa805d00720fbc39f8ca507ca1d6c29f83ef0e7e01bc5de832306360494471406f87de1cfc06080f102460e8c5de86b10d521acc163832306360e1c65380ab122611e449d403980ba110c29f855515da00e4652873f071e0e2403c80d9128a01bc08f89ea80df0e3c03c83a3062900e602e853f15da00e404e806e8103141c3a1406f863a0e1c354871d01e222d45da40398a7e2bb404e806f0072030416d81a513c101be576853f0aaa0174040809d088614cc249831b063a0e545de81bf0182272445a89e700de11e460440818a7e01e446183a3194e297c18e806f010203bc0b98bb50d4902065de89eb058e03c454f86b108f202aa01cc09d007101e608080c113d501be35982090e4d01760378aed00f221f440287450d5e03c4610860f0a66108402e4079884e1d6a037c74d0a7e15542498aed063a03d403780a50e4901be35b868f0b7e170430c85ff0ee2042c28b815e807b002c01e842b0ed501762c2875c807b0084005803d086210bc02e83e50eb501765768ca500de03d402e87270eda1d2411d82cf18150176576842501ea0174225861680bb017438e406f885e1d6a01ec00b007a10c439f83ef088614fc2aa842f05b606943a08383071e283201ec00b004210c401e80f5075e1cfc1f78aed0e3a08ec0d28c0a80bb304c3a1403d81ea0ebc39f83ef088614fc57683470706167401e82dd076900f639f834708860e3c448402180161c6200cc4290fb9002e5768019001614f42aa84b3004200f402e8411197a010403b8c4900ea036403780a1003a006c088869d00f21f7422f8081055614ac143824881030ea41d387c1133a0da436240798aaa036462480410852005419e81fb0005017603c8427067a0204035805d00f2109c47283e90fa9020629e855509661f0203ec53d0aaa12cc576808b02222e2405080af0126114a03cc05d0a7a155425987dd00f21f0403583ef11ca037419e40798fba0174576853d0aaa12cc03c852508fa32ac41780e9098a117c277809b017e05cc36140798fba0174576853d0aaa12cc3e0806b07de03841c48945091e04441c8405d95da14f404e403d95da14f404e8aed0a7a1554259803d10a601ac03c805d11c901e61f783e90fba109c3e7403d90a6104465e8077189201d409680d900de028c00e8c510f9e04740dc83e9010e070c4e84021801614f42aa84b300322bb4010885300ba00f42088cbd00ee312403a812d00de028c00e811d0372021c0e189d1139a0c144e7403d8a7a00f4642803d02020e4201ec05d0a7a1554576803d020201e42148aed0a7a155402e803d020201e4259810110a601f45c48b2d098a022c1dc847d013603ca03ec10110a6108c65a807d075a044424789f1088a11244f6407d90fa1ffc44780c3017901e6259885305b601e41c785db00d6238a03cc53d096601e45c4843f01c20ee4596839308fa0344079407988a6347c08883ad196100f629e855509662bb42ce80df085a0e8c5768aef177a0e6406e8b5f009a14dc01e405d8a7a15542598aed01de00e4628403d86221bea010caed001614f42aa84b3003200f419e801915da002c29e8555096600f40808195004201dc03a812d0142006c4db81110161008600c800b15da14f42aa84b3004200f408088b3015100f606f8039874610b45de8d1d105d008629e85550966124c035802106fd002e0aa801915da14fc01e800b01be10b41d185c70a7e30045768bbd06460b64653810707b230a4417816b06ae2cb409582a517f20c44339800300fa01a401c86a103d208ac1b08153016e020409d857b00ba3482034c8d5024a26da005c03d02aa171c00c8aed020204cc577800b160a05b4194806902aa171c005832902da2c14576813315de0064080803d092604ba034c1030005002e6008aed026600f400c8101010a055403c800b15da040429f8d1900d2) (ReplayFast.packedGroup 6 0x1b43ee4037833a00da039c5490ae101be0158648808f011c015406989b2031a02ac857184a015202fcad10a36080a016c02b0c6614b4308855f009d00ae02f842700be0034016802a80bf16042a883eb0faa2214064850901521d6a02ec75b01521f52015c89d00561e7202bcb4b0f1608a438640558152065467d405383be2c42028c19501a9013e44a87d70eca02a4288851501d500be03b80cd14d6033c54380b50082262c53f805f06ca01d40968c49197a00bc51b89d914e617742e581eb094a1cfc039821f02dd01360bb887c80931f24365807f0f01011e319852d17f9011643e80f50fb9010e1fe800a807b0ffc005402d8b020fc42a8402b805607a401d402b8b0213740764029852e0aaa013c6e3105205d4434402584fe2a1a011c023085a0034012842f04c6109c1fb83a3062a108456d8bb1006a3294577806504fe1274380402580460b1c0068025005207340134029885e109c012842d00ca226c0b986f8804f22b407f87eb0a2a157c01182c7004e0204126402781e210bc07c402587ee00340058d0e8047163c011842f0c51008e00680231a1e10b421784270052008e011800d014e163c1fb800b045a12dc3208330804710bc216858f001a0fdc0fb898f02b2028458188f30046002c13f88f28047343c140400d801a00240118025004e151c1d18276804f163c217804f189a07041fb83a30b16307a012c3a30a8e0024011800d004a00ac0c040258746008c5e7800d085a17ac006842f0c5200b200fc54717e90036217800d004a0fdc21680230012151c1d1842708420f14626804703ba009c232801f01760f5455c8adb192d009e1fb83a3183e098c55c8adf0659009601180090a8e0e8c02e858f189a10bc16c80270a421f6a006c025004600241d18045084e010c2168421189a019400685470686019400a8049071e0e34300803d155207442b640498a8e09941c686010a3e0f6422789ef128e045450c4045808a151c1d183c107b1011621780090a8e0e8c022842d008f2fd40bd4045885e109c0128045085a161c014400d871e0032022c10d0a8e099457e842100ad010e25f8025804a0fe401180090a8e0e8c2178421078a2bc42aa8c4d057a1f6c1448ca5008615a41cc40438a8e11f434e859315fa015a012c3f9004600242a3842f085a2ef42108af10aaa313409a818302f6070423e869d1682015a011c42d0046090c120823f0012011402183f70b1e10bc01280fc808b10b40118243048208fc00483f9004a31845de4043885a10bc0328045025a18a4011842700d2010c12f84bf071a0e3c300846c808b08fc0048023048205ec016c02d1779010e25f8306805b00240ab4023848609040048045008e00b416b82d50082109c021820d00ca0e3c25f80230c020e3412f894702322862021c079008a09041218047005a109c16a804105ae00241418023871e12fc18180430045011e0228241048600b4004823f00561792022c241047e00242b44043952617340db826a804b10bc2b48bbd15c205ea011c151096a1912006c38d0049002600680090486314c011400d885a002403c8023001201440278527009210840fb8043003e0e8c02283f7030e132c2a383d9065a043c00640458046014407d8065084e010c034838f078202fa011c00900de10bc216842700f2011c0298045177a163c1ef818f047e01340348581004501361c7827116ea0962023c0090a4e01bc00f842d084201e4217842700ca011c044898f009a163c03481f300aa132c5a7827104ba0aac1b540559a2a2adc31b404780de10b4004842f00ca01e421381db03ee011c2c7841100a9011e2a383a305b2011c1df80690bde0f64087825f03760ae2037c42f001201e4216842700ca01bc1b540798a8e0e8c1fc8c8d15e101be0048241048600b411f842100de149c1d284cb00ba10b4213820d00ca194466084e10caa18041c68c0880df00241208243005a017421684270a8e0e8c2108117085e0fe4032806f06d60f74134825f055101be0328069048609040168527079e01d4162837b08820c2202ec2d50b1d008e0118068804b180454340238aa218cc2dd86388013008c1fc8009084e10b42178028804700240128427189a1184231862f085e2ef42168023021a019401682d9188e0daa011c69d189900260128c4d08c601bc5de8bd3004a01bc5de83a3085e151c02e800905b2008a037c3f7041a109c62684630c5e01740c781a1025a014c216842102a212ec030845510360e3c12c88530a1a194a02ec20d004a109c317842d17ee12ec0a88065115a00f40fb804103a2108439f86590e9609843b7403d80ca1044300838f128e047c4f74025878200942a38c4d007a03bc22a83a30046109c07d86870ba2085c19d4025884e083401e85470c5e0e8c02e8c490976008c02880fb085a00940328069909a05cc36c405d8c5e0e8c01182d9008612dc198403d989a04341e0869c805301941b540278b260fec36a80098a8e0eb408683dd005200242098458801300f42a383ad021a0f742c9831f06420ffc1ef802908b2059c1218027026e0a540308279041e079411e830b0b021c5c3388669068a002201ec3f70b2500a60868547197e0fb408680290a8e095465f403980a60114196402181462d0a005c00b004200f457680690d4a08ec358803900ba)))) (q (q (ReplayFast.packedGroup 6 0x156001802f006e3144031851100a901960018c5080c7000c017803701523142011c137005e00dc0018590800b0024617838f06b600242478023055a07c432e8abf019e0e5c1c784830176001425c4023805e000c080833d0045018603588da809f0e1c681402f805e10c400182db085600bc0278431071e02aa027c04f005e0052027c2a9055a082c579802f08620ab41878003016901360da80aa8087010c004404b823a19ba014c4d5013a06c401440378012002c1fe803d0fba045c01b404991b6048c4ea40378e320024005803d00d600dc00183df0fc61f5404e84d5008f02045e185e2806f002401e8036807f01ac0868946806f03ec0868714806b01ac08688e8805f00f4004402d8012124c2ad810c80570134415400d813e2f9a004c0030056002400680848013002407e80d918050026004802d027200bc01a80fd00dd00d600480f5007d0026016842b027203f4601881d0012037c1f2805e805b003401680c700d20212017c0f500c900a6087809d01f60f9a013c1350ace048c53e8a1d081629da011c12b13a50036061800d0056031c04180ea801b0364001c00d00460e34213800d0006008c08b807c800710b40018023084e0e3a001c003001a008c25f402581f22a62001c00d00060092011c02707ee000c1d18315001a008c21680dd01ce03ac25b849908ae0034075852f01c6067423588bb15a5009e1fb80c107462ef4011842d001a000c01b80350a8617241318aef0346022c072835708b609fc071802f15ce28cc19a8062803f045c04f8864801b0fe4005800304fa2bc2001c00d0746109c21780c1085a000c1fc800b15e2243c249801f0c9603cc2af85470ca61154049401f884e000c1fc800b085e1742001c0030746007a001c42d001a0374075842f004e063c025819f085e0034060855f085a109c023800302e601b2013c00d085e109c1d1802701d200a43538ba3178100a6030810b00520792013c42d001a037466080eb085e009c048800d084e011c024817301890126023842f0182157c315860f085a109c03f804f009101fe06980f119a90126213804906a9011e217800d085a011a013c42d001a037421780eb004e011e02380950199009e00680e3004d013e2af86430b3e065c03f87dd009e03bc0708353052203b204ac0d1032e0126060855f0091013e0a1817502521ee466980c8804f10b400680dd085e03ac060855f084e009c02780d50093152c06b80ef01c1009e660855f009204cc6698095004d04ce0b9881c8093037409489750b7a0122070c2c70b1e03e2037c1330b79018e06a806301a607b40374037893212dc13f8036818710c409d842b01d601f406380c30326128c1c3822501c203fa09dc02d027310ac05f843100fa077c01780c3066a03ac2af80c30a5e0d44070c42f01c104d609a8a808257236c09589d4826f109c215804301b103c606980f101a1044e0898a08826b2a142058a1e8007000c2a5804881af14bc06b413381d60654015408186320202097c2f9010104ae17b808082470bf4040406b80d6020208ec4a9010104661f48080822f0e24040411586260202087c3e10101043625780808217018467b410989aa140a083c53f05fd040e297854e81ff135451540fd89aa03aa07dc4a1010103e6165808081e713242ef81750d4103b61c18080816b0b440404009801202d2075c009115500de004803680db0024036404980120122013c009004d03a6004836a81cf002445640e38012038a070c00905e5037e004849681bb002423b40d980120db206ac0090f1d034e00487c881a3002437140cd80121af2064c0090f65031e0048778818b00243cd40c3801221da042c009104501f600488a080df002440a40658012205a031c0090e95013e0048780808f0024365403f80121d62017c0090fd200bc45780a9115500be0048774805b00243d4402b8fd600260be804700c60194062802d0012160401580470a92040462884b713b200bc14183df00c201f2017c04718a204044f9842910f500b609c80c3095a00ac03786330b76011c3f18c5100760942015c047005600b406184ad010900b606281df008e00ac01782ef018a030c032842d0852207c405889d110a282c3198603005a108c0278431081a04a437d402d8c0617ec1f183470982011c211804f086a10c44a0841d0df600fc094840e80570194214802d047200ac31985bb0186031c032800d008e10c4174407d808e193403e40c7808e1e8467287e2805b031422d8c4b17da00b2062c201005618cc02385e91151030e02387708183108402740bf884a013a05dc04103ee17940668236808f019403981cd09aa011a05bc2c9010102d640b8c030fa502c620f804e806715740194093991a14aa039c423009d018e031880a805f00bc04981cd0a920fcc1c684bf00e610bc2034093885600be01781cd0b02202c04986fa805f073438a8549097e0204258854904fe00bc07340af8a82155a055c2710101029e26a809b8946026c11485ec814b13540e940118946004204fc3850101027616680808067133402f402d806600b204dc1950a1d024e078843a8113064c11140638b020224129853900c6153431985bb18461bea044c25300c61f8a043c2cf062d0216405803b0efe1f8a040c73f018a1f0203ec033177101e6305873e80db) (ReplayFast.packedGroup 6 0xf7c00784930006040404b80a5003e01ac26a8045022e008c002400f8012001c01e8096801300040468031007e00240038001000626441e7800f00910026003804d0001001e00b801b085e001c000809f0c9e2bec5cc8c49007e10c400e89d31396031c020807a800f001c03780088037000404680a500420e0400d806700020f7c07d84d50046135403e887d0086026c0174023813a011a010c03f0006045c3ee887d008a008c052401d808a0e3c00e803f01ea013a00bc09f0002023425c400f823e08d40224007802e00040128003011600d404683cf07962bbc01080ab000e2ddc2628c1d05b6044405680b518b601cc42d8027012e003c0a540218002009400b83cb011a00d4045848f00420e3c059811118b62cb442d8431012d009600b80bd000100761c78cf9007d005e000808d00a600e43ee80170e4608ec0128766802f014c01c801700b2104403b812d00ea3124051801d085e06e40228c6280b3016400b84310002264412280aa804b000c012405980a600c400b4041871e031201cc001011a005c0298117007e00c6218838e802f000c00b401b800202040208c4900ee01d45cc80c10142006c01f8d25093a10b40574017802e0234000402b80b2276200bc053002d008e04e84d503c1005e0008017008a045c01f8b9900b5005e0008101014a001404e89d315f6016a000c029002e024400080030126124c01187e7111222940ca808307662b52011c053000600c41f287d500262212000c0170002024404a88bf00522fdc04787e70152229200bc00100a6008c05980c4800300040428064800302ec24980010fce017401488a50452135445e81d4800300a45fb8001035200e40148bf70056084c00b402b97ee00a400081a9005600e603380b10f5e202c0088062805700a442d8a6901920de401f802b00720a12064c017005100c63ee80131139005e0008031002e11e4532409180de024203dc745045201ea063c0b701da21f2062c117007d02be08b8488805704540978922800b00140154009815e0022061c0cb001102f62cb800881772b6400440b5800a2d12059c005093502c62558008814b00142e8409f923e002204cc4d30011025e0028686812b00141ed40938ab60022048cac7001102361ff8008811714fc00440858a7a0022040c403001101fe00286d280fb0014415407b800a209203cc005104d01c600287b880df12cc004406d800a08c2034c553001101962ac800880c700143f74061800a20ca02ec00510690166002862c80af002c373405598860022021c00b0d8900fe021803f124e049408f858d1506275c00380aa8087002401f8927024a0ffc541403f807e2a0c08d81211412275c06d800316b500fe00483ff00122c144c48c49197a04b403b841113ae29c451a80a314ce048408983cd1506165c1e7857f04a6150453c8a8507962c742d382b106de0bb40d684710262000201ec06b005a24b201bc005033a00ec02b8231117100ce002819d0076015c1188a2e80530014014876b02ee1cca014c0330e9a1dc438c842b005100d61fe800880671dc4019871880531adc01484db059e0162019c0030eb610a4039876b0abe0292014c0030eb5009643e809d10fa1f7402281191815008e001887d0fba227404e80fb00e22b52006c10d09ae003200fc00900d600d446d855311c9002e442800b10fa02c42af805c801700140ba882a800b00240128023003e000c01e800b000a160c218810118a200a2005c009004600f401b8195000b0024011810d003e000c021887d022e0014005855300d600cc51e8b99121900ce0048023021a007c001804310fa045c002827b0016154c0938b2d025a00fc2478096804b0024011801f0006010c43e80050016154c01b802510ba0654251803d022e0e3c01f812d14790096004803d0012008c01984a3003e000c021887d070e002c0028553071e0b6c0124033803e0192011c009007a007c001804310fa1d4c0118431005f05cc355401f806e007c07a80090a2a144c01b8ca30015007e01b80f50012001413d802f09b2135400f87850012002c01b83df017a01cc325401f8012002c1ef8037099a135c26a8033017a01cc021800909aa0c7401e801e80670024002827b006e002c1ef803300e60dcc40481df0fd900ce004800504f61fc2017c00900160f7c02f803680530024002800b0aa6005401a402380120014005855300060e3c16d8079034a03ec54c401f871e007c00480050016154c086803f189227ba002c009020e002413380030066015400280290eb50016004802f00660184133800500460154001810113ae027c03480630d5e10a435440698012099c03080050066008c01780030202275c04f8741085221f2031c009006e002c1ef809d01321cb2030c00900aa00cc133802f006e002c1ef800301661adc3ad872b013a16aa02ac00900660154617876680ab00bc01981730d6100ce02a800900c200241338033000a00dc0ca806300ca01a408b8c2f0012193401b800b07be017c40e808d06e601ca034c009186e00bc00583df0006040403d406580062212031c037032a00bc0324033805e00dc031819500ca00dc03181950065014e61780088067002400180b3006e002c1ef82a9053200ec442803300a622a2031c00900aa0186133802f000604044d6812d00c1)) (q (ReplayFast.packedGroup 4 0xc009811900ad00660b8800e802710a400584930002003c01481950026000c43e8117014d00160028001032a002c2498013813a2b52007c029001e10c4001800b00c201f4009809d00de001c000807f01ee020a009c00300c21354005849300020654237861d0b86340403e400f80060184005849300fa003c04e80011a6e00a2007c0030016124c03e8007000201bc014805100f1001e0038061000e003c0b8800708561bea003c001002600a2000c0290fc6002c00c800100de00dc01d81030fcd000600e809d00e20064003800b0002124c019803b0f0603fc08a801a803b000c3ea40198032002c00e806f00e21f9c1de86150c46042427187e903be02e43da401980061f5416787cb003210c4366401980e205d400c401d8006007404e87d4803b000c26a87d500160004249806b0232007400a85a9126d007600187d502020cf445a83e6803704740258a9d0111005e037800a800b000c002400b8006005c00580f500fa01540bb8044802f015400b400b801601c4005817700aa1f7200bc7dd02ee01c2005c00b00aa00a4041800f82ee2272005c02901060182004c05f0a261454606400180d20002003c22704521c0a000c0530001001600586ea80030024003801700020014040806f0202025c015802d0649001600480070002) (q (ReplayFast.packedGroup 2 0x4003801111490016002800d0abe02fa006c01300520014000800f0a660034218886e8027000405480288007000c082400b80062222002c00b000a00a2005c0030016000402b8c5100321b7c05b84d703c1002e00180130052003c11480190036002c6288101002a007a005c00b00da067435080988037) (ReplayFast.packedGroup 1 0x1400b800700020034452800b001e000c26a8008801f000400688a50016135401481950862021c439400d824a00340468004801b003c00280290186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19761 : (runProg 6 (evenMask 217) (s19761,get4 s19761 0) p19761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h85 h90 h99 h107 h110 h114 h120 h127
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
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s19761 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5489,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1146 7),(R Z7241 u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2279,Z3715⟩,⟨⟨Z268,(R Z5775 u114 114),Z268,Z268⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7754 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2646,Z4414⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6793,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1827,(R (R u56 Z2899 56) u64 64),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z6927,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2030,Z3376,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5580 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u56 Z1191 56),Z7490,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u126 (R u110 Z2380 110) 126),Z3823⟩,⟨⟨(R u71 Z320 71),(R (R Z5852 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1605 u127 127),(R Z7824 u99 99),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u56 Z2678 56),(R Z4904 u84 84)⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R Z6840 u28 28),(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,Z1859,(R u121 Z2956 121),(R Z5094 u84 84)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z7060,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u57 Z2102 57),Z3469,(R (R (R Z5302 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5661,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),(R Z7578 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2451 u127 127),Z3875⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z6611,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,(R u65 Z1703 65),Z2719,(R Z4937 u90 90)⟩,⟨⟨(R u16 Z663 16),Z6869,(R u16 Z663 16),(R u16 Z663 16)⟩,(R Z1920 u69 69),(R u121 Z3048 121),(R Z5138 u84 84)⟩,⟨⟨Z969,Z7098,Z969,Z969⟩,(R u110 Z2175 110),Z3569,(R (R (R Z5362 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5715,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1372,Z7625,Z1372,Z1372⟩,(R u121 Z2550 121),(R Z4149 u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z6741 u99 99),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1762 u114 114),Z2825,Z5007⟩,⟨⟨(R u7 Z725 7),Z6895,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1977,(R u62 (R u57 Z3131 57) 62),(R Z5167 u84 84)⟩,⟨⟨(R u85 Z1064 85),Z7148,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z2253,Z3651,(R (R Z5406 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5495 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1161 71),(R Z7252 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2295,Z3754⟩,⟨⟨Z285,(R (R Z5782 u63 63) u127 127),Z285,Z285⟩,⟨Z1485,(R Z7764 u28 28),Z1485,Z1485⟩,(R Z2660 u99 99),(R Z4490 u114 114)⟩,⟨⟨Z493,Z6802,Z493,Z493⟩,Z1831,(R u57 Z2938 57),(R Z5066 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z6996 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u56 Z2047 56),Z3386,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5606,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 Z1200 56),Z7498,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u126 (R u110 Z2388 110) 126),Z3830⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z7835,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,Z2682,(R Z4910 u84 84)⟩,⟨⟨Z609,(R Z6844 u28 28),Z609,Z609⟩,Z1863,(R u121 Z2963 121),(R Z5098 u84 84)⟩,⟨⟨Z926,Z7082,Z926,Z926⟩,(R u121 (R u107 Z2121 107) 121),Z3503,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5686 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1282 u90 90),(R Z7589 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u16 Z2472 16),Z3879⟩,⟨⟨(R u71 Z363 71),Z6723,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1723,(R u85 Z2764 85),(R Z4947 u90 90)⟩,⟨⟨(R u110 Z696 110),Z6877,(R u110 Z696 110),(R u110 Z696 110)⟩,Z1925,Z3071,(R Z5143 u84 84)⟩,⟨⟨Z976,Z7103,Z976,Z976⟩,(R u107 Z2216 107),Z3610,(R Z5371 u90 90)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5736,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1379,(R Z7693 u28 28),Z1379,Z1379⟩,Z2581,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z430 65),Z6746,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1789 u43 43),Z2863,Z5019⟩,⟨⟨(R u71 Z748 71),Z6899,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1990 7),Z3318,(R Z5174 u84 84)⟩,⟨⟨Z1076,Z7158,Z1076,Z1076⟩,(R u12 Z2257 12),Z3665,(R (R (R Z5414 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z7267,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,(R u110 Z2323 110),Z3763⟩,⟨⟨(R Z298 u69 69),Z5819,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1553,(R Z7799 u99 99),Z1553,Z1553⟩,(R Z2665 u99 99),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R Z540 u76 76),(R Z6808 u28 28),(R Z540 u76 76),(R Z540 u76 76)⟩,Z1835,(R u57 Z2942 57),(R (R Z5078 u84 84) u90 90)⟩,⟨⟨Z875,(R Z7043 u28 28),Z875,Z875⟩,Z2078,Z3427,(R Z5271 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5637 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7520,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u126 (R u110 Z2394 110) 126),Z3858⟩,⟨⟨(R u71 Z332 71),Z5957,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u1 Z1663 1),Z2686,(R (R Z4915 u84 84) u114 114)⟩,⟨⟨Z644,(R Z6856 u99 99),Z644,Z644⟩,(R Z1868 u99 99),(R u62 (R u57 Z2971 57) 62),(R (R Z5121 u84 84) u114 114)⟩,⟨⟨Z941,Z7087,Z941,Z941⟩,Z2145,Z3512,(R Z5335 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5696 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7593 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u110 Z2491 110),(R Z4058 u90 90)⟩,⟨⟨(R u71 Z370 71),Z6731,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1734,(R u62 Z2780 62),(R Z4985 u114 114)⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z6885,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,(R Z1945 u46 46),(R (R Z3097 u28 28) u64 64),(R Z5150 u84 84)⟩,⟨⟨Z983,Z7124,Z983,Z983⟩,(R u107 Z2225 107),Z3633,(R Z5377 u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5745,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1386,(R Z7743 u28 28),Z1386,Z1386⟩,Z2613,(R Z4274 u90 90)⟩,⟨⟨(R u12 Z452 12),Z6753,(R u12 Z452 12),(R u12 Z452 12)⟩,Z1819,(R Z2874 u120 120),Z5038⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z6911,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,(R u7 Z1996 7),Z3328,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127)⟩,⟨⟨(R u85 Z1103 85),Z7167,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u12 Z2261 12),Z3689,(R Z5458 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1175 71),Z7285,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2334,Z3780⟩,⟨⟨(R u7 Z315 7),(R (R Z5837 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1582,Z7810,Z1582,Z1582⟩,(R u56 Z2671 56),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z6816,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,Z1844,(R u57 Z2946 57),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨Z884,Z7051,Z884,Z884⟩,(R Z2082 u120 120),Z3445,Z5294⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5652 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,Z7542,Z1235,Z1235⟩,(R Z2425 u63 63),Z3864⟩,⟨⟨(R u7 Z337 7),Z6359,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u1 Z1675 1),(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z4921 u90 90)⟩,⟨⟨(R Z651 u69 69),Z6861,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1894,(R u57 Z3022 57),(R (R Z5132 u84 84) u114 114)⟩,⟨⟨(R Z964 u84 84),Z7093,(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2161 u46 46),Z3563,(R (R (R Z5351 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5704 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1361,Z7608,Z1361,Z1361⟩,(R u57 Z2512 57),Z4114⟩,⟨⟨(R u1 Z398 1),Z6737,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1753,(R u62 (R u56 Z2787 56) 62),Z5000⟩,⟨⟨(R u7 Z719 7),(R Z6891 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1957,(R (R Z3120 u122 122) u128 128),(R Z5155 u84 84)⟩,⟨⟨(R Z996 u28 28),(R Z7135 u28 28),(R Z996 u28 28),(R Z996 u28 28)⟩,(R u107 (R Z2239 u99 99) 107),Z3644,(R (R Z5397 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5767 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1393,(R (R Z7749 u28 28) u99 99),Z1393,Z1393⟩,Z2632,Z4330⟩,⟨⟨Z473,Z6759,Z473,Z473⟩,Z1823,(R u56 Z2884 56),(R Z5045 u114 114)⟩,⟨⟨(R u16 Z782 16),(R Z6922 u28 28),(R u16 Z782 16),(R u16 Z782 16)⟩,(R u71 Z2013 71),Z3359,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨Z1129,Z7216,Z1129,Z1129⟩,(R u107 Z2271 107),Z3696,Z5468⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5490,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1148 7),Z7243,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2282,Z3735⟩,⟨⟨Z269,(R Z5777 u114 114),Z269,Z269⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7759 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2648,Z4422⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6795,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1828,(R (R u56 Z2900 56) u64 64),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u65 Z847 65),Z6928,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2041,Z3380,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5586 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,(R Z7491 u28 28),Z1193,Z1193⟩,(R u126 (R u110 Z2382 110) 126),Z3827⟩,⟨⟨(R u71 Z321 71),(R Z5855 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u16 Z1614 16),(R Z7825 u99 99),(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u56 Z2679 56),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u12 Z561 12),(R (R Z6841 u28 28) u99 99),(R u12 Z561 12),(R u12 Z561 12)⟩,Z1860,(R u121 Z2957 121),(R Z5095 u84 84)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z7061 u99 99),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R u121 (R u107 Z2112 107) 121),Z3472,Z5305⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5662 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1277 121),Z7584,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2454,Z3876⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z6675,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,(R u65 Z1704 65),(R Z2741 u21 21),(R Z4940 u90 90)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6870,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R Z1922 u69 69),(R u121 (R u107 Z3058 107) 121),(R Z5140 u84 84)⟩,⟨⟨Z971,Z7099,Z971,Z971⟩,Z2177,Z3570,(R Z5363 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5716 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1373,Z7630,Z1373,Z1373⟩,(R u121 Z2551 121),(R Z4150 u84 84)⟩,⟨⟨(R u65 Z424 65),Z6743,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1764 u114 114),(R u56 Z2826 56),Z5010⟩,⟨⟨(R u71 Z742 71),Z6896,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1981 7),(R u62 Z3181 62),(R Z5170 u84 84)⟩,⟨⟨(R u85 (R Z1070 u69 69) 85),Z7149,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,Z2254,Z3653,(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1163 71),(R Z7253 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2310,Z3756⟩,⟨⟨Z287,(R (R Z5785 u63 63) u127 127),Z287,Z287⟩,⟨(R u85 Z1487 85),(R Z7765 u28 28),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2662 u99 99),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R Z519 u43 43),Z6803,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1832,(R u57 Z2939 57),(R Z5071 u84 84)⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z6999 u28 28),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,Z2052,Z3388,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5616 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1210,Z7499,Z1210,Z1210⟩,(R u126 (R u110 Z2390 110) 126),Z3833⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z7844,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u56 Z2683 56),(R Z4911 u84 84)⟩,⟨⟨Z621,(R Z6845 u28 28),Z621,Z621⟩,Z1864,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨Z932,Z7084,Z932,Z932⟩,(R u121 (R u107 Z2123 107) 121),Z3505,(R Z5313 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5687 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z7590 u28 28) u99 99),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2475 u46 46) u64 64),Z3881⟩,⟨⟨(R u71 Z364 71),Z6725,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1724,(R (R Z2766 u118 118) u125 125),(R Z4950 u90 90)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6879,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1928,(R Z3092 u64 64),(R Z5146 u84 84)⟩,⟨⟨Z977,(R Z7118 u28 28),Z977,Z977⟩,(R u107 Z2219 107),Z3613,(R (R (R Z5372 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5739 u114 114),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1381,(R Z7695 u28 28),Z1381,Z1381⟩,Z2582,(R Z4182 u84 84)⟩,⟨⟨(R u65 Z431 65),Z6747,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1790 u43 43),Z2864,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u71 Z749 71),Z6900,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1992 7),Z3321,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨Z1088,Z7163,Z1088,Z1088⟩,(R u12 Z2258 12),Z3670,(R (R (R Z5417 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5531 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z7273 u99 99),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,(R u110 Z2325 110),Z3775⟩,⟨⟨(R u7 Z309 7),(R Z5824 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1574,(R Z7800 u99 99),Z1574,Z1574⟩,Z2666,Z4642⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z6813,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,Z1836,(R u57 Z2943 57),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨Z877,Z7045,Z877,Z877⟩,(R Z2079 u120 120),Z3430,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7525 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2401,Z3859⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5959,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u1 Z1666 1),Z2700,(R Z4916 u84 84)⟩,⟨⟨(R Z646 u69 69),Z6857,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1869 u99 99),(R u62 (R u57 Z2972 57) 62),(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨Z942,(R Z7088 u99 99),Z942,Z942⟩,Z2151,Z3515,(R Z5338 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,(R Z7594 u28 28),Z1341,Z1341⟩,(R (R Z2505 u80 80) u128 128),Z4062⟩,⟨⟨(R Z386 u80 80),Z6732,(R Z386 u80 80),(R Z386 u80 80)⟩,Z1735,(R u62 Z2781 62),Z4986⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z6887,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,(R Z1950 u46 46),Z3117,(R (R Z5151 u84 84) u114 114)⟩,⟨⟨Z986,(R Z7129 u28 28),Z986,Z986⟩,(R u107 Z2234 107),Z3635,(R Z5380 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5746 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1389,(R Z7746 u28 28),Z1389,Z1389⟩,Z2619,(R Z4294 u90 90)⟩,⟨⟨(R u12 Z453 12),(R Z6754 u28 28),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1820,(R (R Z2875 u120 120) u127 127),Z5040⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z6912,(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,(R u7 Z1997 7),Z3335,(R Z5185 u84 84)⟩,⟨⟨(R u85 Z1105 85),Z7168,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u12 Z2262 12),Z3690,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5565 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,(R Z7322 u28 28),Z1182,Z1182⟩,Z2336,Z3782⟩,⟨⟨(R u7 Z316 7),(R Z5841 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1600,Z7812,Z1600,Z1600⟩,(R u56 Z2672 56),(R Z4674 u114 114)⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R Z6829 u28 28),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,Z1856,(R u57 Z2947 57),(R Z5088 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7054,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2083,Z3446,Z5296⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5653,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1239 57),Z7557,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2426 u43 43) u63 63),Z3866⟩,⟨⟨(R u7 Z338 7),Z6395,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1692 65),(R (R Z2716 u84 84) u114 114),(R Z4931 u114 114)⟩,⟨⟨Z652,(R Z6864 u99 99),Z652,Z652⟩,Z1897,(R u57 Z3033 57),(R Z5133 u84 84)⟩,⟨⟨(R Z966 u84 84),Z7094,(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2162 u46 46),Z3564,(R Z5352 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5707 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1365 u28 28),(R Z7614 u99 99),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2544 121),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u65 Z415 65),(R Z6738 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1759 u114 114),(R u62 Z2789 62),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),Z6892,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u110 Z1961 110),(R Z3121 u122 122),(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨(R u85 Z1053 85),(R Z7145 u99 99),(R u85 Z1053 85),(R u85 Z1053 85)⟩,(R u107 (R Z2240 u99 99) 107),Z3645,(R Z5399 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5768 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1427,(R (R Z7750 u28 28) u99 99),Z1427,Z1427⟩,Z2640,(R Z4346 u114 114)⟩,⟨⟨Z484,Z6760,Z484,Z484⟩,Z1824,(R u56 Z2885 56),(R (R (R Z5046 u63 63) u114 114) u127 127)⟩,⟨⟨(R u1 Z814 1),Z6924,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2018 71),Z3372,(R Z5193 u90 90)⟩,⟨⟨(R u7 Z1135 7),(R Z7217 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2273 107),Z3708,Z5469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5493 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1149 7),Z7244,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2285,Z3750⟩,⟨⟨Z270,(R (R (R Z5778 u63 63) u114 114) u127 127),Z270,Z270⟩,⟨Z1447,(R Z7760 u28 28),Z1447,Z1447⟩,Z2652,Z4474⟩,⟨⟨(R Z491 u90 90),(R Z6796 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1829,(R (R u56 Z2903 56) u64 64),(R Z5058 u84 84)⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z6961 u28 28),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,(R u56 Z2042 56),Z3382,(R Z5216 u114 114)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5601,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 Z1195 56),Z7496,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u126 (R u110 Z2384 110) 126),Z3828⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1637,(R Z7827 u99 99),Z1637,Z1637⟩,Z2680,(R Z4906 u84 84)⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z6842 u28 28),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,Z1861,(R u121 Z2961 121),(R (R Z5096 u84 84) u114 114)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z7063,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u121 Z2117 121),Z3498,Z5308⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1279 121),Z7586,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u16 Z2461 16),Z3877⟩,⟨⟨(R u7 Z344 7),Z6713,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1706 u99 99),(R u85 Z2758 85),(R Z4942 u90 90)⟩,⟨⟨Z683,Z6874,Z683,Z683⟩,(R Z1923 u69 69),(R u121 Z3059 121),(R Z5141 u84 84)⟩,⟨⟨Z973,(R Z7100 u99 99),Z973,Z973⟩,(R u110 Z2180 110),Z3572,(R (R Z5367 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5732 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1375,(R (R Z7690 u28 28) u99 99),Z1375,Z1375⟩,(R Z2556 u114 114),(R Z4151 u84 84)⟩,⟨⟨(R u65 Z427 65),Z6744,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1787 u43 43),(R u56 Z2832 56),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u71 Z745 71),Z6897,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1984 7),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨(R u85 (R Z1072 u69 69) 85),(R Z7153 u99 99),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,(R u12 Z2255 12),Z3661,(R Z5410 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5502 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1165 71),(R Z7265 u99 99),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2318 u46 46),Z3757⟩,⟨⟨Z289,(R (R Z5788 u63 63) u127 127),Z289,Z289⟩,⟨(R u85 Z1490 85),(R Z7768 u28 28),(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R Z2663 u99 99),Z4570⟩,⟨⟨(R u107 Z535 107),Z6804,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1833,(R u57 Z2940 57),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z7039,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,Z2067,Z3390,(R Z5262 u114 114)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5632 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1222,(R Z7512 u28 28),Z1222,Z1222⟩,(R u126 (R u110 Z2391 110) 126),Z3840⟩,⟨⟨(R u71 Z330 71),(R (R Z5868 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R u56 Z2684 56),(R Z4913 u84 84)⟩,⟨⟨Z625,(R Z6846 u28 28),Z625,Z625⟩,(R Z1866 u99 99),(R u62 (R u57 Z2966 57) 62),(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨Z938,(R Z7085 u28 28),Z938,Z938⟩,(R u121 (R u107 Z2125 107) 121),Z3506,(R (R Z5321 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7591 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u110 Z2482 110),(R Z3903 u84 84)⟩,⟨⟨(R u71 Z366 71),Z6726,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1726,(R u62 (R u56 Z2774 56) 62),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨Z705,Z6881,Z705,Z705⟩,Z1931,(R (R Z3093 u28 28) u64 64),(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨Z980,Z7120,Z980,Z980⟩,(R u107 Z2221 107),Z3620,(R Z5375 u90 90)⟩⟩,⟨⟨⟨Z164,(R Z5741 u114 114),Z164,Z164⟩,⟨Z1384,(R Z7696 u28 28),Z1384,Z1384⟩,Z2585,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨Z436,Z6750,Z436,Z436⟩,(R Z1791 u43 43),(R (R Z2872 u120 120) u127 127),Z5034⟩,⟨⟨(R u71 Z751 71),Z6906,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1993 7),Z3322,(R (R Z5178 u84 84) u114 114)⟩,⟨⟨(R (R Z1098 u21 21) u30 30),Z7164,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,Z2259,Z3675,(R Z5425 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5540,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1172 71),(R Z7276 u99 99),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u110 Z2328 110),Z3776⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1580,(R Z7801 u99 99),Z1580,Z1580⟩,(R u56 Z2667 56),Z4654⟩,⟨⟨(R u12 Z548 12),Z6814,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1837,(R u57 Z2944 57),(R (R (R Z5082 u84 84) u90 90) u114 114)⟩,⟨⟨Z879,(R Z7046 u99 99),Z879,Z879⟩,(R Z2080 u120 120),Z3441,(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5646 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7526 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2403,Z3860⟩,⟨⟨Z334,Z6155,Z334,Z334⟩,(R u1 Z1672 1),(R (R Z2713 u114 114) u120 120),(R Z4919 u84 84)⟩,⟨⟨(R Z647 u69 69),Z6858,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1879,Z3018,(R Z5127 u84 84)⟩,⟨⟨Z943,Z7090,Z943,Z943⟩,(R Z2157 u46 46),Z3531,(R (R (R Z5339 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨Z87,Z5700,Z87,Z87⟩,⟨Z1355,(R Z7595 u28 28),Z1355,Z1355⟩,Z2507,Z4066⟩,⟨⟨Z387,Z6734,Z387,Z387⟩,Z1740,(R u62 (R u56 Z2783 56) 62),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z6888,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,Z1951,(R (R Z3118 u122 122) u128 128),(R Z5152 u84 84)⟩,⟨⟨Z989,(R (R Z7130 u28 28) u99 99),Z989,Z989⟩,(R u107 (R Z2236 u99 99) 107),Z3641,(R (R (R Z5381 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5749 u63 63) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1390,(R Z7747 u28 28),Z1390,Z1390⟩,Z2620,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨(R u12 Z456 12),Z6756,(R u12 Z456 12),(R u12 Z456 12)⟩,Z1821,(R (R Z2876 u120 120) u127 127),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u16 Z774 16),Z6918,(R u16 Z774 16),(R u16 Z774 16)⟩,(R u71 Z2007 71),Z3351,(R Z5188 u84 84)⟩,⟨⟨(R u85 Z1108 85),Z7204,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u107 Z2269 107),Z3691,Z5460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5571 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1184,(R (R Z7355 u28 28) u99 99),Z1184,Z1184⟩,(R Z2347 u125 125),Z3783⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1603 u127 127),Z7813,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u56 Z2673 56),Z4702⟩,⟨⟨(R u12 Z555 12),Z6835,(R u12 Z555 12),(R u12 Z555 12)⟩,Z1857,(R u57 Z2948 57),(R Z5091 u84 84)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z7055,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R u57 Z2089 57),Z3449,(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1242 57),Z7559,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2427 u43 43) u63 63),Z3868⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z6495 u28 28),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,(R u65 Z1694 65),(R (R Z2717 u84 84) u120 120),Z4935⟩,⟨⟨(R u16 Z653 16),(R Z6865 u99 99),(R u16 Z653 16),(R u16 Z653 16)⟩,Z1900,(R u121 Z3046 121),(R Z5136 u84 84)⟩,⟨⟨(R Z967 u84 84),Z7096,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2166,Z3566,(R Z5353 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5711 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1368,Z7619,Z1368,Z1368⟩,(R u121 Z2547 121),(R Z4142 u84 84)⟩,⟨⟨(R u65 Z418 65),Z6739,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1760,(R u62 Z2790 62),Z5005⟩,⟨⟨(R u7 Z722 7),Z6893,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1963,(R u62 (R u57 Z3129 57) 62),(R Z5165 u84 84)⟩,⟨⟨(R u85 Z1054 85),Z7146,(R u85 Z1054 85),(R u85 Z1054 85)⟩,(R u107 (R Z2241 u99 99) 107),Z3647,(R (R (R Z5402 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5773 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z7751 u28 28) u99 99),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2643,Z4362⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6762,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1825,(R u56 Z2888 56),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z6925 u99 99),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2019 71),Z3373,(R Z5195 u90 90)⟩,⟨⟨(R u7 Z1137 7),Z7223,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2274 107),Z3710,(R (R Z5472 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5494 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z7249 u28 28),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,(R Z2294 u76 76),Z3753⟩,⟨⟨Z271,Z5781,Z271,Z271⟩,⟨(R u85 Z1484 85),(R Z7761 u28 28),(R u85 Z1484 85),(R u85 Z1484 85)⟩,Z2657,Z4486⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6801,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1830,(R (R u56 Z2904 56) u64 64),(R Z5060 u84 84)⟩,⟨⟨(R u65 Z851 65),Z6967,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u56 Z2044 56),Z3385,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 Z1197 56),Z7497,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u126 (R u110 Z2386 110) 126),Z3829⟩,⟨⟨(R u71 Z327 71),(R Z5858 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7828 u99 99),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2681,(R Z4908 u84 84)⟩,⟨⟨Z599,(R Z6843 u28 28),Z599,Z599⟩,Z1862,(R u121 Z2962 121),(R Z5097 u84 84)⟩,⟨⟨Z922,Z7064,Z922,Z922⟩,(R u121 Z2119 121),Z3501,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5671 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1280 121),(R Z7588 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u16 Z2463 16),Z3878⟩,⟨⟨(R u71 Z361 71),Z6715,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1712,(R u85 Z2761 85),(R (R Z4946 u90 90) u114 114)⟩,⟨⟨(R u110 Z685 110),Z6876,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1924,(R u121 (R u107 Z3060 107) 121),(R (R Z5142 u84 84) u114 114)⟩,⟨⟨Z974,Z7102,Z974,Z974⟩,(R Z2186 u122 122),Z3609,(R Z5368 u90 90)⟩⟩,⟨⟨⟨Z141,Z5733,Z141,Z141⟩,⟨Z1376,(R Z7692 u28 28),Z1376,Z1376⟩,Z2576,(R Z4162 u84 84)⟩,⟨⟨(R u65 Z428 65),Z6745,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1788,Z2838,(R Z5015 u114 114)⟩,⟨⟨(R u71 Z746 71),Z6898,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1986 7),Z3317,(R (R Z5172 u84 84) u114 114)⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),(R Z7154 u99 99),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z2256,Z3663,(R (R (R Z5411 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5505 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z7266,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,(R Z2320 u46 46),Z3760⟩,⟨⟨(R Z295 u69 69),(R Z5817 u114 114),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7798 u99 99),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2664 u99 99),Z4582⟩,⟨⟨(R u107 Z538 107),Z6807,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1834,(R u57 Z2941 57),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z864,Z7040,Z864,Z864⟩,(R Z2077 u120 120),Z3425,Z5266⟩⟩,⟨⟨⟨Z35,Z5634,Z35,Z35⟩,⟨(R Z1229 u84 84),Z7518,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u126 (R u110 Z2393 110) 126),Z3854⟩,⟨⟨(R u71 Z331 71),(R (R Z5871 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1659,(R u56 Z2685 56),(R Z4914 u84 84)⟩,⟨⟨Z635,(R Z6847 u28 28),Z635,Z635⟩,(R Z1867 u99 99),(R u62 (R u57 Z2970 57) 62),(R Z5120 u84 84)⟩,⟨⟨Z940,Z7086,Z940,Z940⟩,Z2136,Z3509,(R (R (R Z5326 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5692 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1312 u28 28),(R Z7592 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2485,Z3947⟩,⟨⟨(R u71 Z367 71),Z6727,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1729,(R u62 Z2777 62),(R Z4960 u114 114)⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z6884,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,Z1937,(R (R Z3094 u28 28) u64 64),(R Z5149 u84 84)⟩,⟨⟨Z982,Z7123,Z982,Z982⟩,(R u107 Z2222 107),Z3632,(R (R Z5376 u90 90) u114 114)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5742 u63 63) u114 114) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1385,(R (R Z7741 u28 28) u99 99),Z1385,Z1385⟩,Z2586,(R Z4266 u90 90)⟩,⟨⟨Z440,Z6751,Z440,Z440⟩,Z1818,(R (R Z2873 u120 120) u127 127),(R Z5036 u114 114)⟩,⟨⟨(R u16 (R u12 Z765 12) 16),Z6909,(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,(R u7 Z1995 7),Z3326,(R (R Z5181 u84 84) u114 114)⟩,⟨⟨(R (R Z1101 u21 21) u30 30),Z7165,(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,(R u12 Z2260 12),Z3677,(R (R Z5442 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5549,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1174 71),Z7278,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2332,Z3778⟩,⟨⟨(R u7 Z314 7),(R (R Z5834 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1581,Z7808,Z1581,Z1581⟩,Z2669,Z4666⟩,⟨⟨(R u12 Z550 12),Z6815,(R u12 Z550 12),(R u12 Z550 12)⟩,Z1838,(R u57 Z2945 57),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z882,Z7049,Z882,Z882⟩,(R Z2081 u120 120),Z3443,(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5649 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7529 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R Z2423 u43 43),Z3861⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z6163,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,(R u1 Z1674 1),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z649 u69 69),Z6859,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1893,(R u57 Z3020 57),(R Z5128 u84 84)⟩,⟨⟨Z961,Z7091,Z961,Z961⟩,(R Z2159 u46 46),Z3534,(R (R Z5346 u90 90) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R Z5701 u63 63) u127 127),Z88,Z88⟩,⟨Z1358,(R Z7596 u28 28),Z1358,Z1358⟩,(R u57 Z2509 57),Z4082⟩,⟨⟨(R u1 Z392 1),Z6735,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1743,(R u62 (R u56 Z2786 56) 62),Z4995⟩,⟨⟨(R u7 Z716 7),Z6890,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u110 Z1955 110),(R (R Z3119 u122 122) u128 128),(R Z5153 u84 84)⟩,⟨⟨(R Z994 u28 28),(R Z7132 u28 28),(R Z994 u28 28),(R Z994 u28 28)⟩,(R u107 (R Z2237 u99 99) 107),Z3642,(R (R (R Z5396 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5752 u63 63) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1391,(R (R Z7748 u28 28) u99 99),Z1391,Z1391⟩,Z2623,Z4326⟩,⟨⟨Z459,(R Z6757 u99 99),Z459,Z459⟩,Z1822,(R Z2877 u127 127),(R Z5042 u114 114)⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z6919,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,(R u71 Z2012 71),Z3353,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7211,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u107 Z2270 107),Z3692,(R Z5467 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 Z1189 56),(R Z7357 u28 28),(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R u126 (R u110 Z2377 110) 126),Z3801⟩,⟨⟨(R u71 Z319 71),(R (R Z5849 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1604 u127 127),(R Z7823 u99 99),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u56 Z2677 56),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z6837,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,Z1858,(R u121 Z2955 121),(R Z5092 u84 84)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z7058 u28 28),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u57 Z2100 57),Z3456,(R Z5301 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5657 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1274 121),Z7564,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u107 Z2432 107),Z3874⟩,⟨⟨(R u7 Z341 7),(R Z6555 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1695 65),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u16 Z654 16),(R Z6867 u99 99),(R u16 Z654 16),(R u16 Z654 16)⟩,(R Z1919 u69 69),(R u121 (R u107 Z3047 107) 121),(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z968 u84 84),(R Z7097 u28 28),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u110 Z2173 110),Z3568,(R Z5356 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5712,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1370,Z7623,Z1370,Z1370⟩,(R u121 Z2548 121),(R Z4143 u84 84)⟩,⟨⟨(R u65 Z421 65),Z6740,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1761 u114 114),(R u62 Z2792 62),(R Z5006 u114 114)⟩,⟨⟨(R u7 Z723 7),(R Z6894 u99 99),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1973 u118 118),(R u62 (R u57 Z3130 57) 62),(R (R Z5166 u84 84) u114 114)⟩,⟨⟨(R u85 Z1058 85),Z7147,(R u85 Z1058 85),(R u85 Z1058 85)⟩,Z2242,Z3649,(R (R Z5403 u90 90) u114 114)⟩⟩,⟨⟨⟨Z267,(R Z5774 u114 114),Z267,Z267⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z7752 u28 28) u99 99),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2644,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R Z488 u76 76),(R Z6769 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1826,(R u56 Z2897 56),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z6926,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,(R u71 Z2023 71),Z3375,(R Z5201 u90 90)⟩,⟨⟨(R u7 Z1139 7),Z7240,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2276 107),Z3713,(R Z5488 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19761 ok19761)
