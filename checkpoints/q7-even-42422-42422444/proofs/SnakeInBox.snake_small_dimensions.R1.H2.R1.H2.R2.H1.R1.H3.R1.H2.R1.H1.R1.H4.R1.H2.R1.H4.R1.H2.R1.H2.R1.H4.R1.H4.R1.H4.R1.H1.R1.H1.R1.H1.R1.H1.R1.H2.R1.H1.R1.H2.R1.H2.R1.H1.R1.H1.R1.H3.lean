import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 747685501624123400) (lf 57349)) (node (lf 2617548835) (lf 918844280247222283) (lf 882796791127900198) (lf 2617548835)) (node (lf 15235326147) (lf 136347495776308) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 134704670638088) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42334217805837) (lf 3359079) (lf 999917870841004040) (lf 42334217805837)) (node (lf 58827831894059) (lf 1117015861950873696) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 102261695610938) (lf 58829979639883) (lf 58829979639883)) (node (lf 893029) (lf 1130493676758532122) (lf 893029) (lf 893029))) (node (node (lf 7748434236364146507923) (lf 1008892087498440732) (lf 7010483405318030360596) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 981870487788011548) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1035940071327055948) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 1130514568285077542) (lf 2023543) (lf 2023543))) (node (node (lf 1279039888305635340) (lf 136347495333895) (lf 6272631663363885400096) (lf 1279039888305635340)) (node (lf 9224218816401005428890) (lf 1008900881645305900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101304989) (lf 1117012562409242714) (lf 15101304989) (lf 15101304989)) (node (lf 3416479) (lf 138003608223814) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597573) (lf 3227973) (lf 1071946878649925640) (lf 1597573)) (node (lf 8338730055520019054755) (lf 112155958018059) (lf 7969849220534656024624) (lf 8338730055520019054755)) (node (lf 125907571875973) (lf 1035937872303685686) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726957799) (lf 1130494775330652172) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7527046286980976582794) (lf 3391859) (lf 7969660049559096819724) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 15435874315) (lf 26941055131661) (lf 26941055131661)) (node (lf 7315497029) (lf 8486421113790339317824) (lf 7315497029) (lf 7315497029)) (node (lf 13503516619794991923246) (lf 1130494776672829472) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256777031044682629126) (lf 837764092583575563) (lf 5903651740395191353366) (lf 10256777031044682629126)) (node (lf 864788446912544912) (lf 94565113954348) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65426915254343) (lf 13691076684) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775456441) (lf 1130531061228175402) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117288054694580748428) (lf 9060401206) (lf 8781397866791225835556) (lf 8117288054694580748428)) (node (lf 96111964126363120197550110) (lf 123151745204276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269373598) (lf 15301689444) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211535) (lf 693631310173929480) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3260753) (lf 93463186325512) (lf 4630585349)) (node (lf 94569074278532) (lf 123154631229524) (lf 118759604551750) (lf 94569074278532)) (node (lf 1646665) (lf 688182) (lf 1646665) (lf 1646665)) (node (lf 7047258185) (lf 1130491477332590612) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433735) (lf 3416479) (lf 7010483400919983849484) (lf 1433735)) (node (lf 103915728511141) (lf 8412490002516081475612) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472097415308) (lf 918844282260521032) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974931) (lf 1130496975964553252) (lf 974931) (lf 974931))) (node (node (lf 972878685320429716) (lf 94567328989228) (lf 828759098526138390) (lf 972878685320429716)) (node (lf 11363716796102272647188) (lf 864785693569187884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769431) (lf 125351439925332) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007725) (lf 1130531061630828592) (lf 1007725) (lf 1007725))) (node (node (lf 10805829787) (lf 1138742) (lf 1044936279626416164) (lf 10805829787)) (node (lf 1441187619047604256) (lf 109958276907060) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005191840) (lf 134700106678280) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195163) (lf 747678904554258440) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3490139) (lf 130854232637448) (lf 581639)) (node (lf 1035923583015338118) (lf 136348502523990) (lf 1071964470836248644) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 125351439925302) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030211084363) (lf 1130491477466808342) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 401425) (lf 85765396856843) (lf 8560081960708442816524) (lf 401425)) (node (lf 4228259887) (lf 85769020948508) (lf 4228259887) (lf 4228259887)) (node (lf 647245) (lf 1008916274808094792) (lf 647245) (lf 647245)) (node (lf 2023635) (lf 1103509463061299236) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 112159246352436) (lf 6493992588950267789338) (lf 120407194837147)) (node (lf 34638576115739) (lf 94563772039212) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 15033172054) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445858999802391134396) (lf 134702925660222) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 87046201075363972919820304) (lf 900825483422728203) (lf 7969786164642314584102) (lf 87046201075363972919820304)) (node (lf 141300197630113) (lf 123151745466420) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 138000118136840) (lf 15504007331) (lf 15504007331)) (node (lf 3457321) (lf 792716001010696200) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548869) (lf 3162431) (lf 882793492458504200) (lf 548869)) (node (lf 6644097059) (lf 109960491614280) (lf 8191327237512327004198) (lf 6644097059)) (node (lf 46734143692867) (lf 981886979388424246) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003074083391570215076) (lf 134705744510984) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136398098442) (lf 3441003) (lf 5534689831825006821388) (lf 81000834017453136398098442)) (node (lf 90068884532267570048622602) (lf 1035953267681312868) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 8265123232001670463546) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693613) (lf 1130500273828397082) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801187861) (lf 85769020735499) (lf 8191093040436098662420) (lf 46732801187861)) (node (lf 4362477615) (lf 9150593952646429409308) (lf 4362477615) (lf 4362477615)) (node (lf 119860928987282) (lf 8486484170782192386124) (lf 119860928987282) (lf 119860928987282)) (node (lf 7986798679) (lf 1130525563401519142) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397517) (lf 425991) (lf 747685503771656224) (lf 88521223397517)) (node (lf 12685107357) (lf 1026915280154820652) (lf 12685107357) (lf 12685107357)) (node (lf 53332690001999) (lf 1026943867457142880) (lf 53332690001999) (lf 53332690001999)) (node (lf 3383707) (lf 138004682096710) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3227975) (lf 855775192826560520) (lf 1597575)) (node (lf 55528894275619) (lf 1008918473160097803) (lf 909823886718713904) (lf 55528894275619)) (node (lf 1026930679425286276) (lf 981896874993221686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 134702523580428) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385031) (lf 3252619) (lf 5682272791614206427148) (lf 385031)) (node (lf 59926403915789) (lf 868359) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 12885606464) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040706222) (lf 138001058627616) (lf 16040706222) (lf 16040706222))) (node (node (lf 10805764245) (lf 900814492802809900) (lf 6125057705276382412822) (lf 10805764245)) (node (lf 3691421747) (lf 900814488306368556) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 7114244180) (lf 47834326425623) (lf 47834326425623)) (node (lf 136904835801273) (lf 1130507971886301232) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8117414157133615890572) (lf 123154362794038) (lf 828759099465662500) (lf 8117414157133615890572)) (node (lf 106115691405487) (lf 442420) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 16643981418) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 765688905285599240) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 96761721257992) (lf 2483200005)) (node (lf 1026915284114751620) (lf 1106004) (lf 1044946176573243466) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 126450683002934) (lf 40136939708425) (lf 40136939708425)) (node (lf 991337) (lf 1130496974890811412) (lf 991337) (lf 991337))) (node (node (lf 1695919) (lf 3539325) (lf 7010501415318493364236) (lf 1695919)) (node (lf 130304007577741) (lf 85767544537116) (lf 130304007577741) (lf 130304007577741)) (node (lf 778319) (lf 1008916274136907848) (lf 778319) (lf 778319)) (node (lf 1007667) (lf 134702523777060) (lf 1007667) (lf 1007667))) (node (node (lf 1269787) (lf 11543085063) (lf 999900282413105174) (lf 1269787)) (node (lf 30239992635415) (lf 900814489246040108) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 15435874388) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056413) (lf 134703329247300) (lf 2056413) (lf 2056413))) (node (node (lf 10671579287) (lf 102260353220619) (lf 972867685371658276) (lf 10671579287)) (node (lf 106115691421857) (lf 1008918473160097844) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859683) (lf 82471626653704) (lf 1859683) (lf 1859683)) (node (lf 3440925) (lf 882786895388639240) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138699) (lf 3277151) (lf 107756837699592) (lf 1138699)) (node (lf 3288653833) (lf 1138774) (lf 8560289168072744091736) (lf 3288653833)) (node (lf 57730333745161) (lf 16643981366) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076801067) (lf 1130500273559961622) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 96767761850508) (lf 837755301926486044) (lf 882782497476739084) (lf 96767761850508)) (node (lf 7449468971) (lf 8486367050803601473564) (lf 7449468971) (lf 7449468971)) (node (lf 6510190665) (lf 125357748158536) (lf 6510190665) (lf 6510190665)) (node (lf 2056371) (lf 1103478676869480486) (lf 2056371) (lf 2056371))) (node (node (lf 120409073868947) (lf 9328820276) (lf 747682205236772890) (lf 120409073868947)) (node (lf 11585104751532957909018) (lf 94565114216492) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350171) (lf 15301640278) (lf 122610379350171) (lf 122610379350171)) (node (lf 141303889002688) (lf 1130525565012131902) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 106113677910173) (lf 105558888153099) (lf 101166210400294) (lf 106113677910173)) (node (lf 9445602264933595480224) (lf 1008926169741606964) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 55531981545509) (lf 12349038600) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457325) (lf 82468069883912) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 1044923081459761160) (lf 286739)) (node (lf 11476967587) (lf 1026930675263766600) (lf 909828291207708714) (lf 11476967587)) (node (lf 55531042054213) (lf 900825483422728246) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 1103463281961631756) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552868493) (lf 3285391) (lf 6124985642184786214924) (lf 112711552868493)) (node (lf 102816082649251) (lf 1117018061242564708) (lf 102816082649251) (lf 102816082649251)) (node (lf 8043708269824413548682) (lf 1026922976736215098) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 1130511268944838682) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981059645083369476) (lf 10470088732) (lf 828759098391920660) (lf 10182981059645083369476)) (node (lf 401453) (lf 1035913683316555804) (lf 401453) (lf 401453)) (node (lf 12544308436063486623764) (lf 1008918473831350348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16645021926) (lf 1130534359494672422) (lf 16645021926) (lf 16645021926))) (node (node (lf 121506572230805) (lf 105562176487478) (lf 882793492593016864) (lf 121506572230805)) (node (lf 864795044787617948) (lf 126455380754476) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 105784551419033653416149022) (lf 126458870415456) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260681) (lf 1130534362850115672) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3195211) (lf 972868784883023880) (lf 1335443)) (node (lf 3557072901) (lf 112157300195339) (lf 8560262124484747264048) (lf 3557072901)) (node (lf 47834058006599) (lf 1117004865827602486) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720846502) (lf 134699570216972) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187975) (lf 3449251) (lf 6051225687487578062860) (lf 1187975)) (node (lf 11068532857727317475340) (lf 16644104312) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886871693) (lf 8486529200181396406336) (lf 130305886871693) (lf 130305886871693)) (node (lf 909417) (lf 137999447277600) (lf 909417) (lf 909417))) (node (node (lf 14563942551) (lf 94567328809004) (lf 6494001593950499291158) (lf 14563942551)) (node (lf 3691405347) (lf 11543167020) (lf 3691405347) (lf 3691405347)) (node (lf 65426780905495) (lf 119853881704532) (lf 65426780905495) (lf 65426780905495)) (node (lf 9187586568371679461560) (lf 138000521019440) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228128799) (lf 126452897726518) (lf 7969786163542802956324) (lf 4228128799)) (node (lf 105565935583390) (lf 1026926274868150324) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510288929) (lf 137999850315814) (lf 6510288929) (lf 6510288929)) (node (lf 3277077) (lf 882782497342062600) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 1071953475719790600) (lf 13221601413)) (node (lf 3691372583) (lf 119856096297046) (lf 1044957171689521246) (lf 3691372583)) (node (lf 57730333745223) (lf 1117012562409111606) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608659657) (lf 138001058529300) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214731789) (lf 112159246352395) (lf 828753600296828940) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 864776894657511452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 13422461000) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 1103489671851704356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738740763) (lf 9328574516) (lf 972859988790263830) (lf 50031738740763)) (node (lf 65424633159703) (lf 918828887621337132) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 1008926169741606998) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105565) (lf 134704671424600) (lf 2105565) (lf 2105565))) (node (node (lf 14966579351) (lf 1026922976333217803) (lf 828755801064947750) (lf 14966579351)) (node (lf 106115691323553) (lf 5772050484) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024035) (lf 134700912082952) (lf 6913024035) (lf 6913024035)) (node (lf 3211553) (lf 999880487445102600) (lf 3211553) (lf 3211553)))) (node (node (node (lf 614411) (lf 3490145) (lf 1071964470836232200) (lf 614411)) (node (lf 7046733833) (lf 14630838362) (lf 7046733833) (lf 7046733833)) (node (lf 15570903236) (lf 8486367067296275890234) (lf 15570903236) (lf 15570903236)) (node (lf 109412288176133265261609002) (lf 1130511268676403222) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1812127763) (lf 900805696709787676) (lf 5682272796012252938260) (lf 1812127763)) (node (lf 11879702699) (lf 109961632350236) (lf 11879702699) (lf 11879702699)) (node (lf 630801) (lf 136352864600136) (lf 630801) (lf 630801)) (node (lf 9224480056518695862450) (lf 101166210834470) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618171440365453450) (lf 119856096297012) (lf 6494019610548032061466) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 1026915279752052780) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 16643981398) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 138001863196740) (lf 3219847) (lf 3219847))) (node (node (lf 12953329821) (lf 1008911876090232843) (lf 1044936279760633894) (lf 12953329821)) (node (lf 4765294659) (lf 1026943867054456884) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 134703328296968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 1044917583901540360) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 882795691481792520) (lf 1106053)) (node (lf 12013854883) (lf 1117002667811340360) (lf 972878686393663536) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 105560230330422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 1130491476795719692) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 3441009) (lf 7010429357724455305228) (lf 112711552966797)) (node (lf 837764100167843978) (lf 15301959780) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982089117834) (lf 12483117114) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960527) (lf 999883787524096026) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 94567328546860) (lf 1044936278552674324) (lf 1237015)) (node (lf 106114751766673) (lf 864785690750517292) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106587207) (lf 9150611993433217990732) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693419988264583256) (lf 1130511270018580522) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 103914654638221) (lf 112155286749195) (lf 6494001601647080685604) (lf 103914654638221)) (node (lf 35738356211759) (lf 105557411676212) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 1035953265735155812) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244301) (lf 1103512766159634536) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3490125) (lf 792726996127137800) (lf 1089541)) (node (lf 55528894341157) (lf 9060401236) (lf 1044939579503476798) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 125351037141046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274569) (lf 1103512759985618956) (lf 7047274569) (lf 7047274569))) (node (node (lf 1302667) (lf 3187075) (lf 828747003226963980) (lf 1302667)) (node (lf 97318390292621) (lf 774704901438930972) (lf 97318390292621) (lf 97318390292621)) (node (lf 990904631520952460) (lf 12885770304) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 860209) (lf 1130525562998865952) (lf 860209) (lf 860209))) (node (node (lf 14564139157) (lf 1008900883591462956) (lf 7969741119849947774998) (lf 14564139157)) (node (lf 102266595197074) (lf 837764095804915756) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332287348821) (lf 123152416637012) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007707) (lf 1130522265537675312) (lf 1007707) (lf 1007707))) (node (node (lf 6375596059) (lf 136348502523958) (lf 882806693040783396) (lf 6375596059)) (node (lf 1581121) (lf 109956800512052) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 138001460928574) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277079) (lf 1044912086343319560) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3277145) (lf 111063023042568) (lf 1105927)) (node (lf 95668720124038) (lf 125353386082390) (lf 1044939574134489150) (lf 95668720124038)) (node (lf 7047028805) (lf 123152416636982) (lf 7047028805) (lf 7047028805)) (node (lf 128108541542600) (lf 1130514567077117972) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288473609) (lf 136348502523915) (lf 7231889365801174908940) (lf 3288473609)) (node (lf 8707709976289488437388) (lf 981870486713974812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 1117002666804428872) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 1130514568150859812) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897477251082) (lf 105557411659787) (lf 828750302701420570) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 8486421102795223040044) (lf 16711688377) (lf 16711688377)) (node (lf 136354476007624) (lf 1026943867054456918) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007229) (lf 134705745166440) (lf 2007229) (lf 2007229))) (node (node (lf 53330676293661) (lf 12483354682) (lf 8560054953404329705510) (lf 53330676293661)) (node (lf 106115557105825) (lf 7114227764) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023779) (lf 91267317153800) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 720658405899026440) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1663115) (lf 3424613) (lf 127550328717320) (lf 1663115)) (node (lf 1333122667527831560) (lf 1035951068658057312) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 50033081294923) (lf 8486403096093294919738) (lf 50033081294923) (lf 50033081294923)) (node (lf 893035) (lf 1130525562327777302) (lf 893035) (lf 893035))) (node (node (lf 10403111059) (lf 85771235786780) (lf 828747003763834900) (lf 10403111059)) (node (lf 11745452199) (lf 10469670940) (lf 11745452199) (lf 11745452199)) (node (lf 12396644405983100600336) (lf 1117004865827668044) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 958549) (lf 1130511269750145062) (lf 958549) (lf 958549))) (node (node (lf 18143888236557) (lf 125353654517812) (lf 999900282681540634) (lf 18143888236557)) (node (lf 102816351084699) (lf 9150566939844758159404) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 1026940568922259546) (lf 15101305051) (lf 15101305051)) (node (lf 3285391) (lf 1130534361507938372) (lf 3285391) (lf 3285391))) (node (node (lf 123708011454621) (lf 1116998270033264704) (lf 7969849215037097885734) (lf 123708011454621)) (node (lf 5570617411) (lf 125351439925300) (lf 5570617411) (lf 5570617411)) (node (lf 128108474425541) (lf 8254963720) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359031) (lf 84667093172232) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3473723) (lf 765699900402040840) (lf 90117)) (node (lf 2885984291) (lf 109960223162440) (lf 972868784883286054) (lf 2885984291)) (node (lf 14161633475) (lf 868404) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 138003205521416) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 80999653353768227677749252) (lf 3457383) (lf 1044953867785797640) (lf 80999653353768227677749252)) (node (lf 58827831861283) (lf 15033491552) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979607107) (lf 12482936890) (lf 58829979607107) (lf 58829979607107)) (node (lf 893005) (lf 1130494776270176282) (lf 893005) (lf 893005))) (node (node (lf 1220629) (lf 1008892084880637963) (lf 7453205263087864905748) (lf 1220629)) (node (lf 16040583343) (lf 119857237147676) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 112157300277324) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 1103500667102363686) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279038238836817932) (lf 136348502523956) (lf 6493992592248802672672) (lf 1279038238836817932)) (node (lf 9224227823600260169882) (lf 9150593961442522431532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832738461) (lf 14630600794) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 134705744511046) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138823) (lf 3342661) (lf 765703198936973320) (lf 1138823)) (node (lf 1351717) (lf 112159514869836) (lf 882802288686039088) (lf 1351717)) (node (lf 125907840311429) (lf 109958276907062) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 1130496974353940492) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046286980775231620) (lf 3424627) (lf 8191020978444014092300) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 15436177510) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167947789) (lf 9150503900445091135552) (lf 5167947789) (lf 5167947789)) (node (lf 16040902862) (lf 1130496975696117792) (lf 16040902862) (lf 16040902862))) (node (node (lf 10256777044239291965446) (lf 837764098019508268) (lf 6125012669280108625942) (lf 10256777044239291965446)) (node (lf 105564995960976) (lf 1116987273641361452) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106488855) (lf 136353133035596) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 1130534359763107882) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8117414157133615939732) (lf 5771804683) (lf 6494019616045590200356) (lf 8117414157133615939732)) (node (lf 11732417495893935505438) (lf 125351036895284) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008928926708908190) (lf 136354743648356) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244303) (lf 720652908340805640) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 101166881308680) (lf 1409392645)) (node (lf 125355869642914) (lf 9329000532) (lf 122058139484230) (lf 125355869642914)) (node (lf 4899528773) (lf 119852807929910) (lf 4899528773) (lf 4899528773)) (node (lf 860261) (lf 1130493676355878932) (lf 860261) (lf 860261))) (node (node (lf 1695879) (lf 3441021) (lf 720652910891106316) (lf 1695879)) (node (lf 97318390243469) (lf 774704904928591900) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 9150503904843137646664) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 1103478676735262756) (lf 974899) (lf 974899))) (node (node (lf 118759605059732) (lf 1116987274648551468) (lf 792716002487304214) (lf 118759605059732)) (node (lf 1387172460461588500) (lf 9150449846254446313516) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426882121) (lf 1117018059967332436) (lf 66526426882121) (lf 66526426882121)) (node (lf 208915397509228) (lf 1130534360165761072) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10805829783) (lf 864793392096739386) (lf 1071957877390688292) (lf 10805829783)) (node (lf 175926222913568) (lf 1117002666804314164) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564941984) (lf 137998641561608) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244315) (lf 792714901499052040) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3539291) (lf 104458302767112) (lf 1237127)) (node (lf 3288653861) (lf 136347495612427) (lf 8560262135479863541828) (lf 3288653861)) (node (lf 7047159881) (lf 15301640246) (lf 7047159881) (lf 7047159881)) (node (lf 61030211084331) (lf 1130493676490096662) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 10805715085) (lf 85771235524636) (lf 882806691430170636) (lf 10805715085)) (node (lf 7449485359) (lf 10469425180) (lf 7449485359) (lf 7449485359)) (node (lf 6510207049) (lf 9150593976835685220424) (lf 6510207049) (lf 6510207049)) (node (lf 2023603) (lf 1103512761596231716) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558611) (lf 112159514787892) (lf 6272640667264605274138) (lf 102814874558611)) (node (lf 34638576050203) (lf 981879282807242796) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002698) (lf 1035953265466703958) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249018081) (lf 138001460543550) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625756967207516225552) (lf 105562176651328) (lf 8781442903887011250214) (lf 10625756967207516225552)) (node (lf 7121298999747529801888) (lf 125351037157428) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876069) (lf 134701985955848) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 101165136265224) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548871) (lf 3244351) (lf 87965628104712) (lf 548871)) (node (lf 3422904355) (lf 1008916276754251848) (lf 8560262118987189125158) (lf 3422904355)) (node (lf 55531042021443) (lf 1035930175722176566) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041038983332) (lf 138004279394312) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017453136196747268) (lf 3457387) (lf 5682263784414951669772) (lf 81000834017453136196747268)) (node (lf 90068884532267569981440010) (lf 125351439925259) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 119859250413626) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 134702523695130) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801122309) (lf 85771235967004) (lf 828753600833699860) (lf 46732801122309)) (node (lf 401455) (lf 123155772080156) (lf 401455) (lf 401455)) (node (lf 46734814781461) (lf 981896876067078220) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 1103509463195516966) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914654638235) (lf 1105972) (lf 828755800662294560) (lf 103914654638235)) (node (lf 12953559213) (lf 9150611975841031946284) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001951) (lf 9150612004428334268512) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178761) (lf 1130525565817438282) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3260743) (lf 882796790993436680) (lf 1204363)) (node (lf 3557138469) (lf 1008918476045942860) (lf 972874282441424944) (lf 3557138469)) (node (lf 1026932878448541828) (lf 1008918473160097846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071984270166999206) (lf 138001058463756) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 647215) (lf 3375481) (lf 5903633720499123699724) (lf 647215)) (node (lf 11068262641749675245580) (lf 1106026) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886871749) (lf 119859653066816) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407076245678) (lf 1130507970812559392) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12416376981) (lf 918828891312324652) (lf 6272631657866327261206) (lf 12416376981)) (node (lf 3959857203) (lf 918828887084285996) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 136347495612500) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812360920) (lf 1103489672657010736) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302559) (lf 123154631229494) (lf 7010555471708161441828) (lf 1302559)) (node (lf 106115691405471) (lf 12482723892) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338137) (lf 137999045009434) (lf 6510338137) (lf 6510338137)) (node (lf 3178773) (lf 792710503452475400) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 909823886718533640) (lf 4630683653)) (node (lf 125355869642884) (lf 688139) (lf 999917876880851032) (lf 125355869642884)) (node (lf 5973286983) (lf 7114244150) (lf 5973286983) (lf 5973286983)) (node (lf 860233) (lf 1103478675661520916) (lf 860233) (lf 860233))) (node (node (lf 7600842271574581133446) (lf 3383707) (lf 738667309400621068) (lf 7600842271574581133446)) (node (lf 103915460010125) (lf 85767678754844) (lf 103915460010125) (lf 103915460010125)) (node (lf 909391) (lf 1026930672914825288) (lf 909391) (lf 909391)) (node (lf 811091) (lf 101166076616740) (lf 811091) (lf 811091))) (node (node (lf 32437539397651) (lf 11543085067) (lf 1044936278686892054) (lf 32437539397651)) (node (lf 34638307581975) (lf 8486403088396713525292) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 136347495776340) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056381) (lf 16443179078) (lf 2056381) (lf 2056381))) (node (node (lf 12819095707) (lf 102263910219834) (lf 8191327236412815376420) (lf 12819095707)) (node (lf 106115691389105) (lf 112157300195380) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 137998775795720) (lf 6913040483) (lf 6913040483)) (node (lf 3490077) (lf 81368558239752) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106507) (lf 3318163) (lf 909834881834975240) (lf 106507)) (node (lf 7046832167) (lf 119856096428122) (lf 7046832167) (lf 7046832167)) (node (lf 128107668906181) (lf 7379562422871689527354) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030076604459) (lf 134702523662358) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 864776899422322716) (lf 8560172032700990390284) (lf 1204243)) (node (lf 4228243495) (lf 105563585773596) (lf 4228243495) (lf 4228243495)) (node (lf 630857) (lf 1035937872572366920) (lf 630857) (lf 630857)) (node (lf 1859795) (lf 1130500274633703462) (lf 1859795) (lf 1859795))) (node (node (lf 6862900449933387776138) (lf 9060401204) (lf 7453232287984164061210) (lf 6862900449933387776138)) (node (lf 11585104749883086422042) (lf 1116987273641623596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 126450951569494) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 1130531062570352702) (lf 3162371) (lf 3162371))) (node (node (lf 123705863954589) (lf 981890280943468608) (lf 909828290939273254) (lf 123705863954589)) (node (lf 9445602264933327044768) (lf 119853881704500) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731139018789) (lf 16845832200) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 909809593067159560) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 765702099425329160) (lf 548883)) (node (lf 12013838499) (lf 1035937874518523976) (lf 1044936280029069354) (lf 12013838499)) (node (lf 55531042086981) (lf 918839882200645686) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1130484879725854732) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95118293049477) (lf 3309935) (lf 6272559594774731063308) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 15301640199) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 125356808634426) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 130307430383788) (lf 134700509741082) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10537312403) (lf 10469212171) (lf 882806691967041556) (lf 10537312403)) (node (lf 4362477613) (lf 126454307012636) (lf 4362477613) (lf 4362477613)) (node (lf 102762974708232082422267924) (lf 123158993305676) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 1130500274902138922) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 105557411676171) (lf 8560172043696106668064) (lf 103914386186381)) (node (lf 1564735) (lf 1116987273641803820) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 1117015860944126048) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326217) (lf 1103509466953613406) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3244363) (lf 999890383049900040) (lf 1597587)) (node (lf 6778429477) (lf 112159515033676) (lf 8781623053369664536624) (lf 6778429477)) (node (lf 56630687899719) (lf 13690830902) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 137998105100300) (lf 1908841) (lf 1908841))) (node (node (lf 1302673) (lf 3473785) (lf 6125012663782550487052) (lf 1302673)) (node (lf 11068532859376786243596) (lf 16643981323) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793800333) (lf 125357211287616) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944113) (lf 1130514567882424352) (lf 7449944113) (lf 7449944113))) (node (node (lf 14564139159) (lf 94567328825388) (lf 828753600967917590) (lf 14564139159)) (node (lf 3691405331) (lf 7084387488397454164012) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 1117012562409111636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854496202495295672) (lf 1103492971191943216) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6375612447) (lf 126453166161974) (lf 8560081973902582349860) (lf 6375612447)) (node (lf 864796144299262110) (lf 1035933474257109044) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457315872) (lf 138000118751274) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162391) (lf 76970511663112) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 104465953177608) (lf 11074183301)) (node (lf 6912663591) (lf 123154362794070) (lf 1071984267011932264) (lf 6912663591)) (node (lf 48933166964745) (lf 14630469686) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835915977) (lf 1130507970007253012) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473613) (lf 9060401163) (lf 747674508655378444) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 900805692213346332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 1008916274136924232) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 1130511269615927332) (lf 2023669) (lf 2023669))) (node (node (lf 50031738707987) (lf 102263641554996) (lf 1044917583901933590) (lf 50031738707987)) (node (lf 11437512784544503578662) (lf 8043699245025388494892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272265) (lf 119853881704534) (lf 15101272265) (lf 15101272265)) (node (lf 2105533) (lf 118759604838488) (lf 2105533) (lf 2105533))) (node (node (lf 14966841503) (lf 1026922978950807610) (lf 7010528451209908797478) (lf 14966841503)) (node (lf 141300197744801) (lf 119852807913524) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181459523) (lf 137999446966280) (lf 7181459523) (lf 7181459523)) (node (lf 3244321) (lf 1044916484389896200) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155211) (lf 3514795) (lf 111055641034760) (lf 1155211)) (node (lf 7046832137) (lf 14630469643) (lf 7046832137) (lf 7046832137)) (node (lf 127557845983428) (lf 864793390150582330) (lf 127557845983428) (lf 127557845983428)) (node (lf 109412288176133265261412394) (lf 134700241305622) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10134659219) (lf 918820090991050763) (lf 5903633724897170210836) (lf 10134659219)) (node (lf 11879702695) (lf 918820093004709916) (lf 11879702695) (lf 11879702695)) (node (lf 794697) (lf 1008918473160163404) (lf 794697) (lf 794697)) (node (lf 2007157) (lf 138001058676774) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539877081226) (lf 123154362794036) (lf 828755800259641370) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 1035922479141011500) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029609626) (lf 8486511200076538052698) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 1130525565414785092) (lf 3227907) (lf 3227907))) (node (node (lf 15100813469) (lf 1026926277217255488) (lf 1071957877524906022) (lf 15100813469)) (node (lf 5033730115) (lf 123152416636980) (lf 5033730115) (lf 5033730115)) (node (lf 107598678058756990325784612) (lf 138001863180296) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473717) (lf 720660604922314760) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 90164651393032) (lf 1138821)) (node (lf 15235080355) (lf 13422878792) (lf 1044936280431722544) (lf 15235080355)) (node (lf 125907571876035) (lf 12885426230) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 1103472078054785036) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 7231790286609372577804) (lf 6346382602072256233604)) (node (lf 837765199679471754) (lf 126453166194790) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679437) (lf 136351925076026) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 1130525562596212762) (lf 7449960495) (lf 7449960495))) (node (node (lf 47830836371475) (lf 94567060127788) (lf 882786895523250196) (lf 47830836371475)) (node (lf 864788446912544912) (lf 918828887084269612) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106587159) (lf 125358016593996) (lf 48934106587159) (lf 48934106587159)) (node (lf 1693419988130267224) (lf 138000118366250) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 121506840682637) (lf 112159514787894) (lf 828753601907441700) (lf 121506840682637)) (node (lf 35738356211743) (lf 109955995058228) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025195679) (lf 9150621013826612281444) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260685) (lf 1130534363923857512) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3178833) (lf 101166478606344) (lf 872488965)) (node (lf 55528357404677) (lf 5772050443) (lf 107764488126532) (lf 55528357404677)) (node (lf 98531217821732469624815622) (lf 126450682986550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 860263) (lf 1130534357749841932) (lf 860263) (lf 860263))) (node (node (lf 1433739) (lf 3219847) (lf 7010456379322219577356) (lf 1433739)) (node (lf 130304007577771) (lf 7084324429206577840156) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062962225558880396) (lf 136352327729216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657385143260479536) (lf 1130534359092019232) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 14564139169) (lf 1008900883859898412) (lf 828755799991205910) (lf 14564139169)) (node (lf 29140480991253) (lf 102266124582956) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106603593) (lf 1117015860944044116) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007675) (lf 1130525564072607792) (lf 1007675) (lf 1007675))) (node (node (lf 4228112407) (lf 136347495350283) (lf 101166076182564) (lf 4228112407)) (node (lf 35738356162593) (lf 109956934729780) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490593) (lf 138002266234954) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293463) (lf 675621309442588680) (lf 3293463) (lf 3293463)))) (node (node (node (lf 73735) (lf 3359067) (lf 118759604551688) (lf 73735)) (node (lf 1035923583015338118) (lf 126452897726550) (lf 909834881834991684) (lf 1035923583015338118)) (node (lf 4899512329) (lf 1117015860944044086) (lf 4899512329) (lf 4899512329)) (node (lf 1117020816129425608) (lf 1130525562193559572) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 139273) (lf 774704900767711243) (lf 8560054939110678544396) (lf 139273)) (node (lf 1433647) (lf 1008892084880850972) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 13422477384) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 972867687720615972) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 109960223064116) (lf 7010483408616565243930) (lf 85232590957989897410068490)) (node (lf 16644571321) (lf 918828889097732140) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 1035951066443415638) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 138004682702958) (lf 1941725) (lf 1941725))) (node (node (lf 10625612834976808796176) (lf 12482723851) (lf 8781415882289246978086) (lf 10625612834976808796176)) (node (lf 106115288670369) (lf 136347495596084) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 134701314785288) (lf 15369789635) (lf 15369789635)) (node (lf 3260711) (lf 738672804676943880) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155085) (lf 3457381) (lf 130849266253832) (lf 1155085)) (node (lf 1400875) (lf 1035951068926492768) (lf 1400875) (lf 1400875)) (node (lf 50032947060803) (lf 109963645616186) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742821) (lf 1130531059885998102) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013723795) (lf 85770967367708) (lf 7010456383720266088468) (lf 12013723795)) (node (lf 12819226795) (lf 1026906483659030556) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 13690896460) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 134701315047462) (lf 958517) (lf 958517))) (node (node (lf 15944730714125) (lf 126452897726516) (lf 8191210137324945391642) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 119858310889516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 125358956118106) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 138002265882694) (lf 3293443) (lf 3293443))) (node (node (lf 15101075617) (lf 12886007872) (lf 8191210143922015158310) (lf 15101075617)) (node (lf 6644359235) (lf 1117018059967332404) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425509) (lf 16844898312) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408183) (lf 909811792090447880) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 792721498568917000) (lf 155653)) (node (lf 6644080675) (lf 109960491597896) (lf 999890383050162214) (lf 6644080675)) (node (lf 15235375299) (lf 16643981364) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229092) (lf 134705073340424) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000833945388945089052676) (lf 3359083) (lf 1071975465952673800) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 15033171979) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 102261695627322) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 892973) (lf 765696606900404250) (lf 892973) (lf 892973))) (node (node (lf 46732801122323) (lf 1008892087766876188) (lf 828752501322055700) (lf 46732801122323)) (node (lf 1450033) (lf 8412724189696705167388) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 13690912844) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 1130522264866586662) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279039888305586188) (lf 136347495333899) (lf 738678304516898848) (lf 1279039888305586188)) (node (lf 12953559227) (lf 123156845821996) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 136354072559706) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 138004279394374) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 3162439) (lf 792724797103849480) (lf 1204359)) (node (lf 3557072931) (lf 981896878281670732) (lf 7969876242132420296752) (lf 3557072931)) (node (lf 1026932878649893058) (lf 13422362678) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805324288167) (lf 1103478675124649996) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 253969) (lf 3473779) (lf 8559955859918876213260) (lf 253969)) (node (lf 59926403964965) (lf 136348502524010) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315496973) (lf 112163071557696) (lf 7315496973) (lf 7315496973)) (node (lf 16040902830) (lf 1130500274231050272) (lf 16040902830) (lf 16040902830))) (node (node (lf 84023517546408279781031942) (lf 864785690750451723) (lf 7010456384819777716246) (lf 84023517546408279781031942)) (node (lf 105564995944592) (lf 11543150636) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232641470535) (lf 123151745466452) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303956185305) (lf 101166881923120) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8117414157133615939724) (lf 9328836662) (lf 7010528450110397169700) (lf 8117414157133615939724)) (node (lf 11732417495893667069982) (lf 7113982004) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269275294) (lf 15435907174) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260687) (lf 738667307118723080) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 855780690384781320) (lf 2483134469)) (node (lf 1026915284114751620) (lf 136348502523988) (lf 127555697705030) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 123151745466422) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738633) (lf 1103473178103300116) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433759) (lf 3473789) (lf 7453205258689818394636) (lf 1433759)) (node (lf 130304007577765) (lf 94568469331996) (lf 130304007577765) (lf 130304007577765)) (node (lf 647243) (lf 112163608428616) (lf 647243) (lf 647243)) (node (lf 1007715) (lf 792723702625468452) (lf 1007715) (lf 1007715))) (node (node (lf 118759605141654) (lf 1116987273641295883) (lf 7969786155846221561878) (lf 118759605141654)) (node (lf 34638307680295) (lf 105564659515436) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332425) (lf 15301640276) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105595) (lf 134702926594110) (lf 2105595) (lf 2105595))) (node (node (lf 12819112095) (lf 900822184887795723) (lf 855774093852000292) (lf 12819112095)) (node (lf 106115691421881) (lf 13422362676) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564909216) (lf 82471224000520) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277083) (lf 101165002031112) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3162463) (lf 909831583300042760) (lf 1368199)) (node (lf 2617548809) (lf 1106006) (lf 1044953867785797702) (lf 2617548809)) (node (lf 5973286921) (lf 15435874358) (lf 5973286921) (lf 5973286921)) (node (lf 59930565173323) (lf 1130494776001740822) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 11879456909) (lf 85770967105564) (lf 101164465569804) (lf 11879456909)) (node (lf 3154468903) (lf 837755298235498524) (lf 3154468903) (lf 3154468903)) (node (lf 647241) (lf 123158724870216) (lf 647241) (lf 647241)) (node (lf 2056419) (lf 1130534359360454692) (lf 2056419) (lf 2056419))) (node (node (lf 120407060603027) (lf 9060384820) (lf 828753601236353050) (lf 120407060603027)) (node (lf 32439015923739) (lf 1026915279752036396) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002650) (lf 125351439925334) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249018049) (lf 1130514569895690302) (lf 17249018049) (lf 17249018049))) (node (node (lf 10625756967207516209168) (lf 105558753935371) (lf 855785095410728998) (lf 10625756967207516209168)) (node (lf 9445602264933595545776) (lf 136347495612468) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731139264581) (lf 138000520839176) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309867) (lf 855766396733407240) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3277119) (lf 972865486348091400) (lf 155659)) (node (lf 6644129827) (lf 1008916274136809483) (lf 792726997603581994) (lf 6644129827)) (node (lf 46734412161093) (lf 102261695397942) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 134706147213320) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 3539307) (lf 5903624713299868942348) (lf 95118293082253)) (node (lf 102816082665643) (lf 125353654567012) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 1008908578226700346) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 138001058578458) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182836931262867980292) (lf 1116978478555529244) (lf 747678906701889556) (lf 10182836931262867980292)) (node (lf 4362477615) (lf 1026906484061798428) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 9150566957436944203852) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 1044926381270302758) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682651) (lf 425995) (lf 828759099197227040) (lf 121506840682651)) (node (lf 12953559197) (lf 125355869110316) (lf 12953559197) (lf 12953559197)) (node (lf 52232909938767) (lf 125359358771296) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211529) (lf 1130534361910591562) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3342663) (lf 91264163037192) (lf 1335435)) (node (lf 3020201989) (lf 1026932871938015243) (lf 1044931877553094704) (lf 3020201989)) (node (lf 1026932878649892996) (lf 1035940071326974006) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1108013067185963174) (lf 1130507969470382092) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 81605370723245044590002182) (lf 3408249) (lf 6272568601973985820684) (lf 81605370723245044590002182)) (node (lf 11068532859376786292772) (lf 868363) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 112713566560397) (lf 9150593972437638709312) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 1103489671583268896) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14563860629) (lf 94567060373548) (lf 6493992586751244533782) (lf 14563860629)) (node (lf 3557187619) (lf 1035922479140749356) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 704596) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812360888) (lf 1130511270421233712) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214846491) (lf 125353386082358) (lf 7231916400593078714404) (lf 2214846491)) (node (lf 864796144299262110) (lf 918839882200645684) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018337) (lf 137999447662624) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 101164465094664) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 972874282441244680) (lf 10000375941)) (node (lf 1368103) (lf 1138772) (lf 1044953873154637912) (lf 1368103)) (node (lf 7047028807) (lf 704566) (lf 7047028807) (lf 7047028807)) (node (lf 8121032777) (lf 1130500273425743892) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187857) (lf 9060122635) (lf 8560027917512914272268) (lf 1187857)) (node (lf 130303739076749) (lf 1026906483658752028) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 109958277005384) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 138001058660388) (lf 811059) (lf 811059))) (node (node (lf 50029725442067) (lf 11543863340) (lf 8191210135125922136086) (lf 50029725442067)) (node (lf 65425170161703) (lf 900814490588217388) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900403601495457864) (lf 868436) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2105589) (lf 16845832262) (lf 2105589) (lf 2105589))) (node (node (lf 14966579355) (lf 981886982677020730) (lf 8781695104366632828964) (lf 14966579355)) (node (lf 106115691389089) (lf 1117004865827602484) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 134700509380616) (lf 7181475939) (lf 7181475939)) (node (lf 3522845) (lf 909808493555515400) (lf 3522845) (lf 3522845)))) (node (node (node (lf 221195) (lf 3342687) (lf 972885277557686280) (lf 221195)) (node (lf 7046750217) (lf 1117012562409111563) (lf 7046750217) (lf 7046750217)) (node (lf 127557845983428) (lf 8043645209526441345082) (lf 127557845983428) (lf 127557845983428)) (node (lf 58830516477995) (lf 138001058545686) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1543675923) (lf 900805696441352220) (lf 972854491232124940) (lf 1543675923)) (node (lf 7449468967) (lf 8486403079600620503068) (lf 7449468967) (lf 7449468967)) (node (lf 5167980561) (lf 126457259802696) (lf 5167980561) (lf 5167980561)) (node (lf 1859763) (lf 101166210785318) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 5771788299) (lf 8191102050933888303130) (lf 8043492070650799079562)) (node (lf 105016045559979) (lf 11543412780) (lf 105016045559979) (lf 105016045559979)) (node (lf 120410684874907) (lf 15435874390) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 1130534361105285182) (lf 3187075) (lf 3187075))) (node (node (lf 12953329823) (lf 981890281211904064) (lf 972878685722574886) (lf 12953329823)) (node (lf 9445602263833815416992) (lf 1117012562409111604) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 59930162274341) (lf 134702925594632) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375413) (lf 972859988789870600) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 792723697592205320) (lf 548899)) (node (lf 15235063971) (lf 1035937874786959432) (lf 855785096081817648) (lf 15235063971)) (node (lf 55531042021381) (lf 1008911876090232886) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808365639) (lf 1130485979237498892) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112710479093893) (lf 3375473) (lf 6493920523659648335884) (lf 112710479093893)) (node (lf 783720904639398026) (lf 15301927012) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982156300426) (lf 1035930175990972474) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1957999) (lf 137999044624410) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 10470121500) (lf 101165002440724) (lf 10537312389)) (node (lf 532529) (lf 10469851164) (lf 532529) (lf 532529)) (node (lf 12544308434414017740820) (lf 8486529206778466173004) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496543863466164312) (lf 138001058709546) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 121506572230797) (lf 109960223064118) (lf 1044923081460072480) (lf 121506572230797)) (node (lf 35738356244535) (lf 11543593004) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393488019486) (lf 15033253984) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178765) (lf 1130531064717836382) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3260747) (lf 1044926379994693640) (lf 1597603)) (node (lf 6778298373) (lf 1117004865827602443) (lf 972881985465417790) (lf 6778298373)) (node (lf 56630687883331) (lf 5772050486) (lf 56630687883331) (lf 56630687883331)) (node (lf 7047274597) (lf 1130514566540247052) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433745) (lf 3506553) (lf 6272586616372495335436) (lf 1433745)) (node (lf 97318390292645) (lf 16644137080) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1035933474525855808) (lf 130305886822541) (lf 130305886822541)) (node (lf 909361) (lf 1103500666699710496) (lf 909361) (lf 909361))) (node (node (lf 12416458901) (lf 981879282806915083) (lf 7010510428015306260502) (lf 12416458901)) (node (lf 12550824099) (lf 7527109346167288709164) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 14630469716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 1130514568956166192) (lf 2056315) (lf 2056315))) (node (node (lf 2080595991) (lf 9060565046) (lf 8781442902787499622436) (lf 2080595991)) (node (lf 105565935485086) (lf 12885426228) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025212121) (lf 138000521404464) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 972854491231649800) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 107764488110088) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 123151745466379) (lf 882809985267433534) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 1026943867054456886) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 134700107087892) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 139277) (lf 123154362793995) (lf 828755799320117260) (lf 139277)) (node (lf 8707709976289488486540) (lf 918820090991263772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 1026930672914841672) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 134701180829732) (lf 2056437) (lf 2056437))) (node (node (lf 85231410240267290920763402) (lf 102263909990452) (lf 6125039693076896153626) (lf 85231410240267290920763402)) (node (lf 11437512784544503578646) (lf 8265060173910305767468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 1117012562409111638) (lf 16711950553) (lf 16711950553)) (node (lf 2007277) (lf 134705074077790) (lf 2007277) (lf 2007277))) (node (node (lf 8191210140627843104918) (lf 102263910383674) (lf 7453250308979743342630) (lf 8191210140627843104918)) (node (lf 106115557171377) (lf 123151745450036) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181459491) (lf 134701180551176) (lf 7181459491) (lf 7181459491)) (node (lf 3277089) (lf 1071938082556772360) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1269899) (lf 3309923) (lf 118753161953288) (lf 1269899)) (node (lf 1333122667527847972) (lf 14630871130) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 15571026121) (lf 105565599039546) (lf 15571026121) (lf 15571026121)) (node (lf 109412288167125515646877738) (lf 137998776188950) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10403094675) (lf 918820095219302428) (lf 6125012668180596998164) (lf 10403094675)) (node (lf 12819243183) (lf 112160655638556) (lf 12819243183) (lf 12819243183)) (node (lf 6510157841) (lf 1035940071327039564) (lf 6510157841) (lf 6510157841)) (node (lf 991349) (lf 1130507971215212582) (lf 991349) (lf 991349))) (node (node (lf 1286173) (lf 123154631229492) (lf 792718201510559770) (lf 1286173)) (node (lf 105015911276699) (lf 11543429164) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 1008926170412744794) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 1130531062973005892) (lf 3252619) (lf 3252619))) (node (node (lf 106113677893777) (lf 1026926274868150283) (lf 855775193363628070) (lf 106113677893777)) (node (lf 6644342851) (lf 1117015860944044084) (lf 6644342851) (lf 6644342851)) (node (lf 107598678076771388835266596) (lf 7852310536) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506485) (lf 747682203089190920) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 909817289648668680) (lf 1204357)) (node (lf 12013887651) (lf 13422362635) (lf 1071957878195994672) (lf 12013887651)) (node (lf 125907840311491) (lf 109956800512054) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777123) (lf 1130493675819008012) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 666609715362562060) (lf 7526974222789667537028)) (node (lf 1417261) (lf 1117019160754192486) (lf 1417261) (lf 1417261)) (node (lf 5167996997) (lf 109964048269376) (lf 5167996997) (lf 5167996997)) (node (lf 7449927727) (lf 1130534358689366042) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832447049751) (lf 94561624227851) (lf 972858889278636052) (lf 47832447049751)) (node (lf 105564995961004) (lf 1008900880973856812) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232775721031) (lf 126457528238156) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956300009) (lf 1130514568553513002) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 121506572181645) (lf 9060384822) (lf 747687702794911780) (lf 121506572181645)) (node (lf 34638576148527) (lf 112155286749236) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269373646) (lf 126459138850916) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326221) (lf 666609712007053320) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 855777391849848840) (lf 1409359877)) (node (lf 125905692565667) (lf 9328836692) (lf 972885284000301124) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 7114227766) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274569) (lf 1130485979774369812) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695883) (lf 3375485) (lf 693631313126834188) (lf 1695883)) (node (lf 95119232770189) (lf 774704903452196892) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464460) (lf 918844280784126024) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007735) (lf 1103473179177041956) (lf 1007735) (lf 1007735))) (node (node (lf 101165808402580) (lf 1026915279751708679) (lf 765694404723032086) (lf 101165808402580)) (node (lf 1387172460461703204) (lf 7379562415175108132908) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426882133) (lf 15033172052) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056411) (lf 1103509463866605616) (lf 2056411) (lf 2056411))) (node (node (lf 6375596055) (lf 136348770959414) (lf 972878685588357156) (lf 6375596055)) (node (lf 175926223028272) (lf 1008916274136809524) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564942040) (lf 134699569741832) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326231) (lf 720657306387382280) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3391835) (lf 122058139484168) (lf 188423)) (node (lf 126455045701766) (lf 126450683002891) (lf 972885277557702724) (lf 126455045701766)) (node (lf 57730333745221) (lf 15033172022) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355080093896) (lf 1130534358286712852) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288604689) (lf 774704907143184412) (lf 7010555458514021908492) (lf 3288604689)) (node (lf 3288719403) (lf 1026906483658768412) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 119860189937736) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 1103503965503078436) (lf 2056439) (lf 2056439))) (node (node (lf 87421711769747) (lf 109955995041803) (lf 720660607472500762) (lf 87421711769747)) (node (lf 1531963) (lf 9150503889449974857772) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 123152416637014) (lf 52232909905947) (lf 52232909905947)) (node (lf 1941693) (lf 1103489673596534846) (lf 1941693) (lf 1941693))) (node (node (lf 10625756950164884652048) (lf 12483387450) (lf 828759099599880230) (lf 10625756950164884652048)) (node (lf 141300197695665) (lf 688180) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 137999849668616) (lf 15369789603) (lf 15369789603)) (node (lf 3309863) (lf 747680004065902600) (lf 3309863) (lf 3309863)))) (node (node (node (lf 24740957921293) (lf 3506533) (lf 972888576092618760) (lf 24740957921293)) (node (lf 58827026571307) (lf 123152416636939) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829040083011) (lf 918836585679126586) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315742797) (lf 1130534358420930582) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161207443) (lf 85767678558219) (lf 6272613642368306118676) (lf 14161207443)) (node (lf 16040452267) (lf 1116978477548617756) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 981896874993303628) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 137999849930790) (lf 2040053) (lf 2040053))) (node (node (lf 18143888187405) (lf 126453166161972) (lf 882790194058133530) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 8412724198492798189612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 1035947768177016922) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 134704670638150) (lf 3318163) (lf 3318163))) (node (node (lf 8265006124671624773776) (lf 12885426187) (lf 8560145025396877279270) (lf 8265006124671624773776)) (node (lf 13624713411) (lf 15301640244) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 134703730999304) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 972862187813158920) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 101165807435784) (lf 286725)) (node (lf 2886000675) (lf 109960223178824) (lf 1044926379994955814) (lf 2886000675)) (node (lf 1613893) (lf 900822184887795766) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 138003608223752) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81000834017446539126980612) (lf 3391851) (lf 1044957166320730120) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 15033524320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 12482953274) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 1130496975293464602) (lf 7315693645) (lf 7315693645))) (node (node (lf 46731190509573) (lf 1026906483658555403) (lf 738671707447132180) (lf 46731190509573)) (node (lf 3288719405) (lf 1008892085552283676) (lf 3288719405) (lf 3288719405)) (node (lf 14698569875) (lf 8265123241897275113548) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 1103503965637296166) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397525) (lf 136348770959412) (lf 828753601639006240) (lf 88521223397525)) (node (lf 12685107373) (lf 8486529189186280128556) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 8486529217773582450784) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 134706147213382) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3211591) (lf 101166210138120) (lf 1335431)) (node (lf 29140078338083) (lf 1008918475777507404) (lf 8560172052492199690288) (lf 29140078338083)) (node (lf 918844288368394372) (lf 112155958018102) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1108016365787996386) (lf 1130500272888872972) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 385035) (lf 3506547) (lf 8781316788803793485836) (lf 385035)) (node (lf 26941055082509) (lf 136348770959466) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 12885590080) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407076245678) (lf 134702523744288) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 86871553228934) (lf 900814492534374444) (lf 8191048005539336503318) (lf 86871553228934)) (node (lf 1466419) (lf 864785690750533676) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 125351037157460) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303956185273) (lf 138001058758704) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117414155484147122316) (lf 119856096297014) (lf 8560054952304818077732) (lf 8117414155484147122316)) (node (lf 11732412989545260630046) (lf 136347495350324) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610177917086) (lf 136354877866086) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293455) (lf 747674506507681800) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 882802288551657480) (lf 4630618117)) (node (lf 125355399856260) (lf 136347495596043) (lf 130854232637510) (lf 125355399856260)) (node (lf 57729259987013) (lf 125351037157430) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032805) (lf 1130494775867523092) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695903) (lf 3506557) (lf 6272631652368769122316) (lf 1695903)) (node (lf 103915728511117) (lf 85765531271196) (lf 103915728511117) (lf 103915728511117)) (node (lf 647239) (lf 109956934828104) (lf 647239) (lf 647239)) (node (lf 1007699) (lf 1130500274499485732) (lf 1007699) (lf 1007699))) (node (node (lf 118759605141652) (lf 1116987274916986924) (lf 101165136658454) (lf 118759605141652)) (node (lf 34638307680279) (lf 7527172396562072010796) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769429) (lf 126450951569492) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 138001461477438) (lf 2056429) (lf 2056429))) (node (node (lf 14966595743) (lf 102260219002891) (lf 8560172045895129923620) (lf 14966595743)) (node (lf 106115691421873) (lf 112155823800372) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214430691488) (lf 134700240912392) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3391773) (lf 855765297221763080) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205138888510980100) (lf 3244383) (lf 972881979022753800) (lf 9740205138888510980100)) (node (lf 7046750245) (lf 704523) (lf 1044957166320730182) (lf 7046750245)) (node (lf 7047028745) (lf 868406) (lf 7047028745) (lf 7047028745)) (node (lf 59930565173291) (lf 1130496975025029142) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 11879587985) (lf 85771235541020) (lf 909828289194442764) (lf 11879587985)) (node (lf 4228243499) (lf 102265050841116) (lf 4228243499) (lf 4228243499)) (node (lf 794703) (lf 9150611991234194735176) (lf 794703) (lf 794703)) (node (lf 2056403) (lf 1130496976098770982) (lf 2056403) (lf 2056403))) (node (node (lf 120409073885339) (lf 5637570571) (lf 7010510430214329516058) (lf 120409073885339)) (node (lf 11585104751532957909034) (lf 1035922479140995116) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696388194831515674) (lf 1117018059967332438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17248821441) (lf 1103500668712976446) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805829789) (lf 105562176667712) (lf 882806693175001126) (lf 10805829789)) (node (lf 9445602264933595545760) (lf 704564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930162520133) (lf 16443179016) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391789) (lf 882787994900283400) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286731) (lf 3309887) (lf 999887084514967560) (lf 286731)) (node (lf 11208532131) (lf 1008916277022687304) (lf 8560081977201117233194) (lf 11208532131)) (node (lf 55530505183301) (lf 12482723894) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 138004682096648) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479126669) (lf 3211631) (lf 6051198665889813790732) (lf 112710479126669)) (node (lf 102815948431523) (lf 1117018060974129252) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 123157785346106) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 1130507970409906202) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981046450943836164) (lf 1116978477548142603) (lf 8191102047635353419796) (lf 10182981046450943836164)) (node (lf 4362477613) (lf 125354795368476) (lf 4362477613) (lf 4362477613)) (node (lf 12544308436063486623812) (lf 119860458373196) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130791) (lf 1071947978631921702) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 102263909990454) (lf 1044936279357980704) (lf 86322065875085)) (node (lf 12684992669) (lf 1035922479409578028) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756520526) (lf 1035951066711900256) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227913) (lf 1130525566756962392) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3162443) (lf 909818389160312840) (lf 1597579)) (node (lf 6778363941) (lf 112157300195335) (lf 8191327243009885143088) (lf 6778363941)) (node (lf 47833655337027) (lf 112157300195382) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108016365787996326) (lf 1130511268005314572) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1187979) (lf 3424633) (lf 675616914617319436) (lf 1187979)) (node (lf 11068532859376786292748) (lf 1138794) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793849485) (lf 123158187999296) (lf 121509793849485) (lf 121509793849485)) (node (lf 909421) (lf 134700912394272) (lf 909421) (lf 909421))) (node (node (lf 12416458903) (lf 94563637493771) (lf 828752501456273430) (lf 12416458903)) (node (lf 3959873587) (lf 94565113970732) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 1008926169741606996) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812229816) (lf 134701986136112) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214846487) (lf 125353654517814) (lf 792723699068698660) (lf 2214846487)) (node (lf 105565935583406) (lf 105558888153140) (lf 105565935583406) (lf 105565935583406)) (node (lf 6510338081) (lf 134701181263908) (lf 6510338081) (lf 6510338081)) (node (lf 3227925) (lf 855760899175186440) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 1044931877552914440) (lf 11074117765)) (node (lf 3691307043) (lf 119855827861590) (lf 1071975470918910040) (lf 3691307043)) (node (lf 4899528713) (lf 119853881704502) (lf 4899528713) (lf 4899528713)) (node (lf 136904835916005) (lf 134702523645972) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140957193) (lf 9060139019) (lf 6272640659568023879692) (lf 1140957193)) (node (lf 6936768500368374268044) (lf 10469408796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 1117002666804412488) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 1130507971080994852) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 9060139060) (lf 882787995034877974) (lf 50031738724379)) (node (lf 65425170161687) (lf 109962706092076) (lf 65425170161687) (lf 65425170161687)) (node (lf 12691900407449987498056) (lf 16643981396) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2105581) (lf 138002266783818) (lf 2105581) (lf 2105581))) (node (node (lf 12819095703) (lf 1008908580441292858) (lf 6494019617145101828134) (lf 12819095703)) (node (lf 141300197744825) (lf 13690830900) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181492323) (lf 137999044263944) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 972858889278226440) (lf 3178785) (lf 3178785)))) (node (node (node (lf 352267) (lf 3440993) (lf 1044942872669356040) (lf 352267)) (node (lf 3288637449) (lf 14630469639) (lf 3288637449) (lf 3288637449)) (node (lf 14497161412) (lf 8265006138411358617658) (lf 14497161412) (lf 14497161412)) (node (lf 109412288176133265261609034) (lf 1130507970141470742) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1812111379) (lf 900805692213133323) (lf 1044912086343794700) (lf 1812111379)) (node (lf 7449600047) (lf 900805694495195164) (lf 7449600047) (lf 7449600047)) (node (lf 794701) (lf 13422641224) (lf 794701) (lf 794701)) (node (lf 1728691) (lf 134702523793446) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539944263818) (lf 119855827861556) (lf 8560036932408750424090) (lf 8043618172539944263818)) (node (lf 105016045559963) (lf 1008900880974135340) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029675210) (lf 868438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 134703328313412) (lf 3195139) (lf 3195139))) (node (node (lf 10805813393) (lf 1008911878707740736) (lf 999900283486847014) (lf 10805813393)) (node (lf 1597507) (lf 14630469684) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 138001460477960) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391797) (lf 999881586956746760) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 101166075904008) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 109960491778120) (lf 101166881488944) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 1026926274868150326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780423) (lf 1130488178260787212) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112711552835717) (lf 3408241) (lf 828743704692031500) (lf 112711552835717)) (node (lf 837765199746654346) (lf 15301640203) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981896882577490058) (lf 126456320278586) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449960551) (lf 1130514567479771162) (lf 7449960551) (lf 7449960551))) (node (node (lf 85771907383428) (lf 94561490010123) (lf 999900282278887444) (lf 85771907383428)) (node (lf 106114751783085) (lf 136349911810076) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308436063486509076) (lf 1026932872340865100) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1693419988264583272) (lf 1130507971483648042) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88521223348365) (lf 112155286749191) (lf 6272640672762163413028) (lf 88521223348365)) (node (lf 35738356244527) (lf 136350985551916) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913148743045081579550) (lf 136354475212896) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195149) (lf 1130534363252768862) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 1071947978161569800) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 13690830859) (lf 999903583229689918) (lf 29140078338053)) (node (lf 98530627489893313900199942) (lf 119852807913526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274597) (lf 1130525561656688652) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695889) (lf 3539321) (lf 6493947545257412608012) (lf 1695889)) (node (lf 103915728511147) (lf 774704901304713244) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062970472097464516) (lf 126456722931776) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 892977) (lf 1103503965234642976) (lf 892977) (lf 892977))) (node (node (lf 14563942549) (lf 981879286095626284) (lf 747680006213517334) (lf 14563942549)) (node (lf 12550824083) (lf 8043618180232095678508) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1026943867054456916) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 972874284790382640) (lf 1007723) (lf 1007723))) (node (node (lf 4228112411) (lf 9329000502) (lf 855785095276511268) (lf 4228112411)) (node (lf 105015844126878) (lf 918844280247222324) (lf 105015844126878) (lf 105015844126878)) (node (lf 141302345490649) (lf 16443179131) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227927) (lf 999876089398525960) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 12348604424) (lf 13221798021)) (node (lf 127005338427555) (lf 123154631229526) (lf 972881979022819390) (lf 127005338427555)) (node (lf 5973286981) (lf 1035951066443415606) (lf 5973286981) (lf 5973286981)) (node (lf 136355080093924) (lf 137998641971220) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2214731785) (lf 136348770959367) (lf 7010528436916257636364) (lf 2214731785)) (node (lf 8707709974640019669132) (lf 85767678771228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 109958277021768) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 137999715713060) (lf 2007267) (lf 2007267))) (node (node (lf 85232590831888008332066826) (lf 105562176487476) (lf 6272613645666841002010) (lf 85232590831888008332066826)) (node (lf 11437512780695877238806) (lf 8412634126500250615852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 14630469718) (lf 16711885001) (lf 16711885001)) (node (lf 2007261) (lf 138003608961118) (lf 2007261) (lf 2007261))) (node (node (lf 1318945) (lf 1116994971498381370) (lf 8191120071929467584550) (lf 1318945)) (node (lf 106115557171361) (lf 125351037141044) (lf 106115557171361) (lf 106115557171361)) (node (lf 106993846205060452603936802) (lf 137999715434504) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3326241) (lf 693636807732150280) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1400971) (lf 3391845) (lf 122052099489800) (lf 1400971)) (node (lf 1333122667527847944) (lf 1026943869403299936) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1663051) (lf 8043681238323460374586) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1130514567211335702) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 85770967351324) (lf 6272586620770541846548) (lf 12013707411)) (node (lf 16040468655) (lf 1026906483659014172) (lf 16040468655) (lf 16040468655)) (node (lf 598033) (lf 112157300260940) (lf 598033) (lf 598033)) (node (lf 958565) (lf 1103489671985922086) (lf 958565) (lf 958565))) (node (node (lf 18143888236565) (lf 125351036878859) (lf 101165405093914) (lf 18143888236565)) (node (lf 105015911211163) (lf 981879283881033772) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 123159932829786) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 1103512763743715396) (lf 3260675) (lf 3260675))) (node (node (lf 123705863938193) (lf 1035933476472012864) (lf 7453340380972290916390) (lf 123705863938193)) (node (lf 5033746499) (lf 15033172020) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304034852) (lf 16442245128) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522869) (lf 855768595756695560) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 972867685371379720) (lf 1335429)) (node (lf 15235113123) (lf 112159514853452) (lf 855780690921766960) (lf 15235113123)) (node (lf 125907840344261) (lf 981894675969933366) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608643239) (lf 1103473177566429196) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 7453151215494289850380) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 15436144742) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996941) (lf 8265060184905422045248) (lf 5167996941) (lf 5167996941)) (node (lf 61030076833871) (lf 1130493677161185312) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10256632915856606773254) (lf 94567328563244) (lf 1044916484390305812) (lf 10256632915856606773254)) (node (lf 97318457409680) (lf 1026915279751774252) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775720983) (lf 1117004865827848268) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456473) (lf 1130525563669954602) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6936696433977169445004) (lf 9328820278) (lf 7969741127546529169444) (lf 6936696433977169445004)) (node (lf 34638576148511) (lf 5771804724) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926708908190) (lf 1117018059967381604) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162383) (lf 675616911396012040) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 882798990016725000) (lf 2483101701)) (node (lf 125905692565637) (lf 123154362794068) (lf 1044942878038360132) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 136347495596086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032805) (lf 1130488178797658132) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302663) (lf 3391869) (lf 6272613637970259607564) (lf 1302663)) (node (lf 103915460059277) (lf 8043555121041219354652) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 8486421118188385828936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 1130494776941264932) (lf 974947) (lf 974947))) (node (node (lf 118757994446996) (lf 1026915279751708683) (lf 8191120063133374562326) (lf 118757994446996)) (node (lf 1387172460461703188) (lf 8412580083304722071596) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287348809) (lf 1035953265466703956) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056379) (lf 1044931878828441648) (lf 2056379) (lf 2056379))) (node (node (lf 6375858207) (lf 1105974) (lf 999900283352629284) (lf 6375858207)) (node (lf 175926223028256) (lf 1035937872303685684) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714764448) (lf 137998104625160) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162395) (lf 738671705165299720) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3440987) (lf 127555697704968) (lf 319495)) (node (lf 126455515504774) (lf 9329000534) (lf 1044942872669372484) (lf 126455515504774)) (node (lf 48933166948361) (lf 1035953265466703926) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080077512) (lf 1130488178931875862) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 270353) (lf 85770967089180) (lf 792710504929165324) (lf 270353)) (node (lf 3288719399) (lf 1035913683047727132) (lf 3288719399) (lf 3288719399)) (node (lf 130856783569098) (lf 8486511190180933402696) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023651) (lf 1130525563267301412) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 109960491499572) (lf 6272631660065350516762) (lf 102815008792731)) (node (lf 34638576115755) (lf 112161729380396) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909840411) (lf 1117015860944044118) (lf 52232909840411) (lf 52232909840411)) (node (lf 1810621) (lf 1130511271360757822) (lf 1810621) (lf 1810621))) (node (node (lf 10625756967207516225564) (lf 900825487650652224) (lf 792724798580326438) (lf 10625756967207516225564)) (node (lf 141300197695649) (lf 119852807929908) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007363) (lf 134701583253512) (lf 15504007363) (lf 15504007363)) (node (lf 3408169) (lf 765694402843820040) (lf 3408169) (lf 3408169)))) (node (node (node (lf 42333143932933) (lf 3539301) (lf 999910174259494920) (lf 42333143932933)) (node (lf 58827831877675) (lf 123154631311456) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 112162668904506) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 1130491477735243802) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013756563) (lf 85771235803164) (lf 828750302298767380) (lf 12013756563)) (node (lf 12819226791) (lf 10469687324) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1008918473160179788) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 1103492970520854566) (lf 2007269) (lf 2007269))) (node (node (lf 1279039888305635348) (lf 9329000500) (lf 972862187813519386) (lf 1279039888305635348)) (node (lf 9224227824150619963546) (lf 8486511174787770613804) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305037) (lf 126458467762266) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 134705073340486) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 918844284206678088) (lf 8781505954281794551846) (lf 1335331)) (node (lf 14161584323) (lf 15435874356) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 138002265882632) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391803) (lf 738678302235164680) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p39836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x360a9c5c04f01354e2645d87e2a70f07e41f65385835a05e4056808527071e7c45c8794a7031cfc64b537f89a213547bd477f905a02b43bf87a88eeb1dd49bec7a301594dee05684390f464de64548828a6ef017c0308efca6eb0fdc21fc52d087d4dce39e85a6a6e3186421c535f80620a6a9a2d3491d494cae26a8f30a65319ac1fb855f09154c5603a93148ee31edc08f400b9eb6002c3b89370957f1cfc0e283b68ee34d1412582ff00ca1d2c3a4873f0e7a4cac1db82590172031c0d581d3039600d40ff820f034a12649af87711d4a3a247138ec71e263cec79a81790abe0a8c55f477180ba4d949b993290ee20a7c1508e1ca6530b8c7598e351d2e3e2c06e817909ae4ca29b9c74b0e92069439e8e231d823a1c7518f1d1e3e0a9c0bc855f157d4d7e0e780b904964d7c733400b85fe0194987800aa6e31d2c3a2873f26c607141f683aea6df4dac0565369a6d202b29b6c8a90f6d4dae3db88a90f454da63d292c7023d4d9e3358e76a6cb01b40378e86846b01cc0cb9318846322e43d9422d845a08d41188b1ea65301749945361815a4c7698e878a8017002c9aec2ff2673019412c400b8e961d1c17f807326b60b447ad873d003e00c401a932326c602cc06381ab03a6071404f809b0932126c0ba800b039e4d72005c031264607fc3a5874705fe4d6c168806f05d24d8402e800b26ca3a2479d8f3501e2135c2af866b09124ce40ab47c591221f129b2c26f053e37fc3b8c2e900de1cf4268866b16ee0a1c3f187710f4202b406e8e7f0abe3ae2005cec71d023a7c76f8ed901e20374005536385fe4c929b0c74b0e8e0bfc9ad82d10e7e0edc9afc031264600d439e80c703a6073c24c8e691cc6397c73b8e79053e19ac2af8b76a6bb4d747334ed39da6375c2248ed6a6bb3a8c7898e871e3e3c7406e82e300da03c4005c4d70abe002a9adc73f042e0a6a9acc60d087d4d5e1dc81daa6ab20943e753538e7e0f2c1d7535185ea4c929a7c3b9075d4d3617f83b6a69706d408f534983124cc29a3c8bb0f814d163a587470e7e0b5416c807705f64d029a1c2d92683084414d533f89361cf42568f891ef20fc4221876d1f2e4cf626c85a6904b22e4412476d898e01840dc80ad0f3e1e8c3b68775107620a427c8587086d20d63e0877991761e82005c1570f821f143b887790f4220d4056800b09094cee0e2873f05ea0f441d953398f8a224441a53378f9e0772993c0f100ba4c9a99ac0ad26674c743e753318e7e1cf4997c07502dd4c6e98d817900e638ea996c3b705ea0fb2995c73f038a0f341d9532981e202b4993c79f0f421e8c3b687710eea1f3c3e087b703ba055c2c38120a64b1cfc1db532383961e22990c7b911221f6a98fc7b311721e2a95cc8bb0f59092e39f80770495221e03c92b88fbb2304443477d8fba02b43be87a6a62b1cfc39e931e84970bec14b42438486007c1254f5ba62a3d6a98fc0f902e54c7645c879ea63705d40bb81791cba38ec98cc04d01354c5e2698f88a62b1cfc05f80c1076d3d6e7ad82ff05ea3c447a182691c1d3d6e39f83af1c1e3d6c1e58f4304d209bc7889313a61e3b92988c06505fe4c3e1078258a61b09a47a1489b8d761e163c2889aa61700d412048bd917a1d0a3c4c73f0e7a0ec603a8172875f0ec406283ae8f030da43fe87ff0f121e043f688ab0ff60cf438b826706a54bee97d87fc8437086410d86f0a5cb0e342c192e4a273094c89c47878f0e22d2984c8ad0fdf23043f74783915e1e0c40b83bca60f1c242198532a60b03242d25303842a00da437c5b30df213f443788490a214c06108804f04894bfe40987f991961fe297ec1d9077d4bee46587eca57b0cfc3f8c743257a1fc238cc6f50e31228e45186d0a5f31f24424c8b110914bde422885b9196216a97ac85b119622aa979c1f90b8d4bc6368885f1162228a428c8cb10a14bbe39f837d06fe0cd414a52ed8f924bae45887f0a5d3160c04781f703494b9e10f82fd05294b960fa808f03494b8e1c68760a5c30bec14952df85f20a5296ec8af116221ba96dc6f90a7613f428752d9803a00cc21352d78426084496852d586fa4b4403b821105f60a52969d2cb089a41d2399c7630e650e0639f838707014b4639f8380a59f02cc05b859e901322e440452cd87161d82965c463089641e2000c009000a0004263844b0a4610dc09092c990564b1e44887b8a58b074409352c3817a030c01b52c18d021bdc2fb92bf8e8621e495ec8b11185085610982150de14aee03c8e072573136424c52b789ba032a95ac57f09794ace0e3859ea5631d9439952af8e1e1cc2956c033022d219645c8864a55715fc26052a9816202fc0fe52a78dfa1cca952c323254703140fe52a18e7e326294fc0e7253b0f6c191529b89f2209445c883aa5330bdc35545a19bfe157c703459d8b42031c2ce52978e860ef445f88c110294a562c1838f0ec14a4e2c18760a5231ce423f867d251f158c946c74310b64a2e46588bca5130bf414b52878dea1c5c2f89285915a21de4608876a5070ab4940c7430fd22274462527f8e7211fc2b3527d8dd61b84316862724f70c0412c52798dea19342a5871aa4ef1bd43838718a4eb1bd438c86c3067949ce39d832f072a0d9a938c21705f20982937c7390b0e14042b1526d86261a14156526b84a609d238ac6f50e29) (ReplayFast.packedGroup 6 0x3c8aa21c4991e6920864548820a883084416a543f902220b2a1ec2db01ca50e477382e71dea50ee1e58322a87301cc39f82b9052d50de26193a11e2250d617b86a8a7074e0c0565433809e0af4a18c211048150be3d080ac906b0d8c056883502a950b601e805b01ae05dc03387ad021950ae06b80cf1d424f5c710542981de03b474193151cc9509e78983631e51509603b858c8f031e041e1542382ea05e47938e2aa8431cfc03b82b50531507e9d481daa83b0d8c0aa541b80b6033ca0d4e43807600f47218e131e4e3932a0dc08300ce50669d38798a82f03c408f541586c60a12a09c5010b0e1592a08c5871b19503e03293eea8030314a00540d80de0a12a05c78901ea06a2a04c30f0785501e03a874b0e921cf439f801d00a6013c0b88173038206a22c6c73f0b1950163548eba8fff23043ff540380b6035c0d781db023e4db43e9540181660c8a9ffc0e527f54ff60738322a7e7210c9c5c8110f394d6e74092a181ca0b0c18d4f8f85e60c8a793c07301ca0b0c9c54e3f83e2068a447c1fb0b8d1e0645788168b1b085c17c829a88f31124748415d8e9611e40eb87491f1e05740d18b1527e638fa0b7c5a90b3905763c092a11f1e11e4633931500ea1d143a593dd27be0e4c0eb83e915561cf41ce8aad02de3c9c06280c7039a39e40ae8e6504be4d6c9f782590c1a399c731803503fe300c1158499050e39dc3f184cf0d5222ec4478e7c82bb4c540b78f270166031403a87450e964f749ef839303ae0fa43a4873d0e7e05740b881a90b1a1d143a593dd27be0e4c0eb83e927f70b0c18f415d81664c5471e8075003a05742c68b1502fa3854161809a9e4f4c540b787450e964f749ef839303ae0fa4555878900624fd47328f270b1b398c1328dca82df1d143a593dd27be0e4c0eb83e907ce2aac1a5834f0b1a1e24018816f27eb0bcc12c416f83ae1d2c3a480750e7a1cfc0b781a90daa1b9439a87471b620d646018f271b523afc1158233172a368404c86051a4218cc3418aa98e2e1f863a188ad118222fa2c6c34b00ea075c555874b0e921cf439f80c50b1a06a458a817100620964723817d1c4116360e680c5069601d4555873d0e7e163458a8171006209649f98e468b1b0d2c5548aad27ba06c40ba87e11c8e3c240768ddd01ae076c2c687d326da04823f0c34b065e1d143a593dd27be0e4c0eb83e9060a0f9c55586d50dca1d1c12f93ef18061bec9fa8b9504560cf43f983591b5222743f082750c66191c3028da0a7eb1bec55593ef06960cbc182809927ea36841198643067a09d49fcc7f327ef22743f053f59a421b5437287470c0a19442758cee88f33e3c3c092a115564f749ef83930e961d2439e87450e7e319c1ce8d83155e2ab49fa83e91cfe4c54730834b1d420bcc12f935b27de09643068ea31d3e00c401a81ff180608ac0b88173172a0a1c0d480c701321f8c24c86a91a4222ec7598ebb08f2223e44786a0a7eb3e3c3c08aab27ba4f7c3a5874727ea38fc98a81c10f124d2471e80311c260d2c7288e4707b6096417c8e4d1c920b541508b94a7eb1e049ee93df03e22c549f9cc03276f04246a65335889e4c76056931d00cd3e3e3c0873d0e7e4edc03a80f502e21e240c381cd1f1d163639e839d1b06161c2c6933503c13e3e3a593dd27be1d141c983e70e921cf41ac81390b82360c6a68da91ade365429e85871f1d4ede3c093dd27be0e4c3a58745276e0f9409a83e8a76f1e041c993dd27be373c9f98e5f02062aac746835918ce36ac9508781065e0d3c1a58c031b523a0c19f93ef0fee3a0440d8271276d4fce3a58745025604a41f353f18d5239f23c3c78710994fbe179930ea5bb4b742d953ed84de3a023c0c781254121763a58749018a02cc0e0885d06351e063c08c669e4f01d439e873f02e605bc3a587490062007407a824110bb0b0c0d44813a74a3baa3fec8c110b91e0619787350ffa36a437a87070f02300a3fec32f18061bec4098cb90e6a1cfc1b487fd11961fb41ac8f471d1a072c1db82ff05ea300c7798f2704c60cf2409c73527da0cbc40953ed8e6a2e94195881386d21ff4465881327d70c541de48af916222ba9f4c7a701594f9e74793151cdd211e4608846a7cb1bec195833ea7c712647b253e185363c5a9eec3b927ba4a829efc73f18e64f76633839519714f6e195833ca7b301d439f8299052e00c40628788a7af07049a4531583924c529e9c0750e7a1cfc9e953d580ea1cf439f803b007a38b472993d381ea063c0b8423581c608d23d6c7ad11761e329e8ce870cd63a5a9e7c4ff251516862d08dcea79b137435453cb85ba0b7c77353c989a63bf29e3c1cb076d4f161378ebea7870c0c35453c181ea4c8a9ded3bd27494c6605980b926314bee37d92faa77f1cfc1ac83aea77b0c0c39f93bb876e0c0c06386a8a5f70cac97d53b983563a8c0d681af1d0e4c5473353b7916e1c5a9dac0c701920eda9d9c2070c3209529d8c8a90fb14ebe08f8e66a75b03640698dbea757098c1348dd6a7531f4c9d3c8a90f1d4e9635a8f5aa74719ac78053a189aa3bf29cfc05d015a4dac092539d8e7a14b42d38f08a737038405652fb867a4bec1b4539991961ff29cbc0dd01b2374a9cac6fb067a4c2438b53939e0218647bd539191761e5a9c7ce830c323a52945c6d10e864a2c44f538d8d2e)) (q (ReplayFast.packedGroup 6 0x2244a39880d054209fc1d38f28a89f0b9c16e8f2884fb3e540e581ab018e031402d827d01b6390405682e705d21aa47b64e419e4210fc0e081ab00b61cf43d187a5115222443db811f01da390494c8c529c8338649e98e4084fb05d4a12814902ba07040d5805b00f6033ca39829d04fa0a8c056879f11721f3ca27820f280e0902a39c0cf1f2a3c8421f81cb0356016c04187990f2e22a445d87b70f42048c056852d28ab0b9c7b14f95a84a3c8421f81c1039a072c0d580b3018a02e402d873d0e7e3da475c8f1f01ae01bc1738f95015a1e7c3d188b911521e543e787b728ae047c1dc83bb01d600140768f3b02e2396c18d817527a60a740418e369f2b073406380c51f0213543548f969e433c840e683a51e1251ac76f94251e3e05240ae80c7018a02fc05c873d04e209647ca803508fa12647cb866b1f153c861d281c1039606ac06380c50172016c39e873f1e4250ac77a8ea1279250147c28ee727b20a6c14e8031006a08440b884991d7e05d4780807128aa22ec3cb80831c4250e4a37c26f1dd551563d087d1015a0e640ed4f85874a4f240e58ef5285605240ae81ab018e031402d806f05ce02b43d188a910523e14780866b0d523c42a02c03b007a38849e98e469f0b0e949e4843f018e02e402d873d09323bf41f783fd0a5a10dc2248ef89e43031c0628f211ed7135c35493169e43509421f81cb1f0a20a441588a911221e8c3dc94731e423c5ca2a82e91eda09c423e8f6a9e4351cc7c2882911521e8ca1281c10356016ca028ea301ae09c4a378f2100e211f4056947585de3c8aa02cf85105222a43d1814902ba07040d580c7018a016c03782e7015a035ca37866b280951ce7c2882911521e8c0e081cb0356016ca3593591d9e3a7c03782e701ae02b2a38c0c70172016c39e8ed909323b5c1f783fd0a5a3b4c21b5359a84a51ac7604f859f0a51ba130c0c7018a02fc05c873d1eca12647b1803507de14b49ac8260a8df509421f81c1039606ac06380c5017e02e402d873d0e7e0964018803502e212640ba8eb31eca3c7406b806f05ce02b43cf88b90f9e076c7bd839528db14b46434f85a84a10fc0a4815d018a02fc02d8f850cd6097c30693751e3551ae06280bf261d3e167c2843ea627031405f93129f0b031405f805b04b2097c107860d26ea3e2473dc47d1dae09c47c2443f874a05240ae81c1039a072c98a81ab00b639947308e6f1cf2509406b94591cce01bc17380ad0f4622a441494691cee19ac73e847d1cf610fc1398e68a8d3031c06280bf0172016c39e84991cea00d41f783fd04c239c4306945b889210e242ec60d04b51a7e1dc832288fb031c06286230d5910fe98a83a51cca5094733814902ba031c06280bf01721cf49f793f504be398c01a8271093239ec73b86230cd639f21d2c14902ba07040e681cb262a06ac06280b900b61cf439f843f074a39847378e7901ae0baca2c869f28b621740568e150f3e1e8401d88b911761e543b782651cc65084733820708fa05c40ba808304fe303a34fd315074a09a473443a583820e9434f946581ae4e5c752469f874a10fc0a4815d038207340d580c7018a016c13482651e763a94763869f11224a64a2f546389ae4c5aa2fc73d18a54a663ea87b9035602e402d873d0e7e047c09180eb0b0e05c40ba81dc874b0314059832303820994a32843f039a06ac06380c50172016c39f83b928be0baca3183a51d823b7ca1c829b1c3a07fc0359298874b0734a108f1f284206ac06380b3018a0c7c35482c31e46388c26b806b015a0e943d288911019519e75194211d3d519605980c501ae033c74f93fb1c31518e175843f029205740e681ab018e031402d869f112220341d25457835602e402d873d0e7e515aa2fc43f029205740e081cd039606ac06380c50172016c39e873f1d563b3c06b94211e2e1a7c44887b90faa515e08f81db01d6515a21fc14902ba07040e681cb0356031c06280b900b61cf4a2f834b1d563da4134826504a2094c06b8f291d9e508478b806f0d523db426b866b015a3d943d1849911523d8c1f78829087d4cce056933303c5517e0e5931528be51861349356a8bf4c5442e8e150076073473c9459039639bc17581c11cc2035c0d5805b018a516c05687a111761dbc3cf88b90f9e1e540a4815d016602e439e873f049e11f40b8817503b6020c1dc945d853a0c6a23ed3150382398406380b90e7a00cc07580f50932005c71e8e7708fa05f4042485da62a073473c9459039639bc17581c11cc2035c0d5805b018a516c056879f11721f3c9e982651cc62174793545b80de01ac73394391c2951662698e74a8af05d40b85455839607347b481ab00b6515472980ed024214b47b154558396070475580d7039a3da40d5805b27a638b40359453899202b29abcf29069639a242ec17503824c540d58e631cc24d5c42e544f835602cc062874b0e8e0b5c74f935706351a7e172820700de1e943ed80ad04aa183434f86ad289d514606680d7019e39fc70b83db05860c92a27d3171f2d513639f82f5278d512e07881b500de0d8c1a58155282e4d069b687c28ef3005c05687790edd1f9643587e49d8f1cfc7638f1300ee4d02a24c20725330e94405880f115221ac3ec87a704aa02b430684d725324c5aa22d4451d3950861089420a88f126476c544586c6) (q (ReplayFast.packedGroup 6 0x10fc34c93531de51a661d083a5087e031c0628eeb0d524e9221fc1d301ae09f40d580c70172016c39e843f0d321ecc3e987d5115222443b987a5101609a4128824f1d123cec03680f1015a005c26783ef2885202e06b81ab00b6000c134825128a63cea3d9c1ab01ae076c0f187450e7e0ebc3a581d70d320fb40e9827d04d23a2479d81770b5a393409c8f388f1f0a7498c469983a64d4c7ab869904ca3b3234cc27d1d1a01b406b81ab00b65084a118f15264e0b94a29443f84fa09a421f8e891d1a0f2c7c2443f835609a406b805b00da03c4a0b94030f7205d40bc88911f0a1e943ed8265087e0f2c7158f271d990e861d280d704fa06ac02d878f1f2a09a41d08e8f1e5203c4a0b94030f6605d40bc88b926ea38b43c580671e4e00fc76743a19f2a1e3c36e83a504fa031c06286e507421aa474e938f0c6231921d0c1ab01ae0bac13281d7018e031402d874b0e7a1d1403680f1282e500c3dc87b7112222a47c287a510160fa405683a10d520d8c0a78e410d32313a7cac78f03ae046413e81d5074a06ac062805b1d063bd4078941726b6500c3db8e2102ea05dc4548e4710164c649d08ee705ce0d8c1d0478f83ae046413e81d5074a035c062805b0f1e3a0c77a935b1c424f240ba81771c8e4c649d08f9504fa3a0c77a8ee706c61d2c3a2873f07d231d29f0c0c7018a1aa29d0d439057a4e829e4d35b1c4209f474180d70356031405c873f1da60d8c773829b287208449d0d3c51dd54d6e13e8e8300da0e9406b81ab018a02e439f817903b63b4c3ea836311223b9c3cd8297053a00ec0414f9580da06ac06380c528723c9c7738ebf05ce0d8c1018ed302ee391c98c829d050a1aa43f18f1111764e84a174ed381e201b498581548f1f075c13e80d70356031402d874b0e921d141a58e8f00da03c47ca8175034a3b4c0ed83e90fa61f54a1c88a911223c5c3c787b70f4a0b9409080ad26b6019c2188f62a6b702cc062803f27f63b3a7cac34b26b604649ba93c8874b046439f83b9074a0ebc7ca834b1da64dd49ad93c9a79200ec01f8e2d1d9e3c9ca3053c984fa3a3c078806d01ae031c05c805b0e7a019c3c588b90ed6005c1f784991eca0fdc7b1535b818a02e439f81ff040e4f82769c73f075e0d2c06b81ab02ea4d6c0ee87d311521e3c7699375889e3d8a9adc1d704fa1cfc1d7811903aa1cf40b74ed38e961d240eb827d034a05d439f83af06963a3c08c81d50b0a035c02d8067007e09a47699356a6171cf43e088bb0fa24a860b781dc9f2b0ee439f83a5075e035c0eb827d0356016c3a587491d063bd403680f1072a3bcc7ca81750346055409c87c30f82320c78288a911761edc3e881210a7207727cac27d1d06075c3a487450e7e2b9c0bb81d91c8e323c790c1390b8d0e961dc80d704fa06ac05980c500b60e947c28e8300da505c3d987b9117222443ca87a51f2a02b49508ebf007e09bc7758ef3063650f414e8f211c414a8613e8e8300da0ee406b80b3018a0c247758f270636388414e929980763c827cad3c91e12074c77a83bb286e3baa7c2c27d016603141348f8506463a227c2c1ab04d2035c02d806d282e1ee444887a50fb65004132843e9ed718343564f2182f2020a720cf2328423b9221fc1ab018e0314763820705ca02b412a932b0c1a1ab47a143a58772075c13e874b0e9206941d28e4100da1d2c3a481d704fa069402d81ab1c82505c13282690f6e22a43e180f102ea031421f815702aa157c7698ec71e7609ec0e994269da70314a1c92a11dbe3b040e9944b1d9d390613e80c504d20994769443f82ea035c13e81ab00b61cf421f88910f721f54a0b812303ba16a42ce8e950a5a3a6a21fc1d701ae1e44720843e9da74d6c7444e418f4a1d2c3a481d704fa069406b81ab018e031405c805b0e7a1cfc0208e41092a12b404c8f71052e131c78c82e50159390601f80c51db209a4720443f8e961d2413e81a50346031402d806704d2099421f8ed91c834a8479a443f809a031c05c873d092a12642568ed301324c2a1d2c74b0e92075c13e81a502ea035c0d580c70172016c39e8e8300da03c4a0b87b30f721edc45c889111521e2c3d287c302aa055c1d28f01092a12b477e8ef9089e010403343a580da06ac2af8f0903a63bd49ee8397090202b213ec1ab018e031405c873d0e7e072c0e681c1074a10fc790827d28563bd47848ea1280a3e1477393d905360a74018803502e212640ba8f0100e239041dd945f1dd64a64a1c88911c421e6c0414e41a80a50ac0ed94030faa50a44488e470f364f4c0418e2084fb10fc0e081cd018e0314a128f950ee23dac13e47718e921d140378ea31e3614b42e185af14a909f6a128f21087e07040e581ab00b609f478b8ea301ae4dd405687a31c8222a40028770a6eb509406380c505de1aa47914e41887e0704a128ea301ae072c78b8f951e4206ac05980c50172016c39e873f0f3e1e8c45c88a90f2a1f3c3db811f28ae03ac1dc83bb02e23c4c0ba831b1c820a74041427d81b63c8421f81cb0356016c13e800527aa047c173936e84fb036c7ca8f21087e072c0d580c7018a02fc05c805b0e7a1cfc13e8171006200cc0758499023e1ee444887a5105602b4173825b1eca18349ba8f6284fb070413e9465039609f4a2781751f2a3c840a4815d0356016c05687a51c82) (ReplayFast.packedGroup 6 0x19a41a780ad0f4622a441483471cfe38ac74b81c30932397c74a83ef07fa14b423c8436869f3a3426b93c8868f0d8c39f873d19164a6413e83a1284a4d940d5805b0e6a02b43d187a511522244414880d074e4f8c9f881c3069e0d1c2808c86a7e350943a587470e7e51ac74f82d1053e2cea1a7c3a128d239da1a3c34f068e4a2a9f1c0c701721b5439e86e50e8e1cfc37b8dbb192651ac24a8499083a18229efd36503561cfc7518e870996070c0e380ad1cce3c7c3d180f111521edc78d852d024a0e5464353c989aa071c7c0480ba84a4d9439e83a59d7e3aac7478f6d1e2e3da40e18e6f101609860d583a5015a1e8c454882904c14dfe296939ea6370e84a128f1704fa4d9406380b900b61cf401f8203002e0a1c1f7866b27c54a6618a83a1018e0314354800b0e8a1d2c0eb83e90622509413e87470e7e4a649bf8e9d1e464c6c168820f07424e8606280bf04b14dfe1d080c7018a02fc05c873d04de09649ac93df006a083c3359446a5330e841379298a6eb4dfc7c484cd1f194dc67b481d11cdd4d6e3cf80aca6370eec1b18b32a53351ac7674f73a89e0b8478b43a1818e031435483a098df0d8c2d78c6e9ce30d8c64443a589a63d8a1d0c3a1039e0e943d9c7b305da0bbc77a47b39e220bac7b643a581b60e840e181cf0f66031405c873f074a3c4475d8f6d1f2e39c4791829b042209947724e7184fa3a7403681ab00b64c5c05687a111761f8c3e080c7016602e439e8363040e0a1414e931b02aa0564009855f1f1a125424c8f8909360ff47bc84490ed90e9606d83a1039e1ecc13e83a51e123da474d8e711e3e0d8c7b984d51f013dce7388f1f040e09f474d806d0356031c05c805b0e7a02b43d087a3117622a43f18829051619ac7c584991f020fbc1fe861928b63dca738c0c501721cfc14d86618422099476f43a581b60e840e181cf0356016c3a5873d0e8a135c33083e9074a4a6403680ad0f4622a44148e7126e23a8477a8f0126b63baa9b8c0c504d23b1e1328ec6a6b70eec2af8caaa53309f476643a58cc209f41d28ecd9d0609a4744466189ae036c13e81ab018e02e402d873d0cc205747418ecd26ca4f4405684990f464e3c74a83ef07fa22a4748882928b53b3613e8e81a842099474046618742070c1d286611d420994a33466189ae036c0d5805b00da02b43d188a910520e94738879f11721e541d081c304fa031405c873f0cc23b349ad855f1e3a0a5ca1c829d253238d29adc3a103863c6c13e80c50e961d2439e9439284206945818179264f099470e4ecd8e961d2439e8f011dce157ca1c81a51c4205e4581466189ae036c0d5805b00da02b43d188a910520e9473887a5112221a43d088bb10620e840e7873d0dca1b7439a873f0c623b346d88ef51e02157c1fb848b1916165c6bf85cf0cc20d8479cc52b0a4a4a2a766c4d70356016c03680ad0f3e22e43ca80c501721cfc30c8ecd052e50e4a10829d04ca4a6470e4ecd8e7a3c742af8d7e9ce3031c06280b900b61cf439f8499006a0fbc1fe829b1e323b9c55f8f1a874b036c1d24abf8c32516a1d2c0b9018e1cf41d081cf0386135c0d5805b00da02b43d28891101a0e9424c83ef0f4622a44148abf1d423ac42279370957f1ecc1d081c30e8a1d242e180b90e7a031c0e784d70356016c03680ad0f4a224440683a5092a126c3cf88b910761cfc55f83631cc316bc6474abf9ec616bc22784f8874b06ac39e834d10163d921a6c73d0e6a1cfc1b18c8b074e32642af855d0cd2198c7808dbb068b0d341a2928a87430e8406280b90e7e39941d28e67053608441328e62874b0e8406380c527e20e8473282e50f6639e4a2c827d1cbe1cf41d28e771017157c3358d82874b0e9413e8e5f00da06ac06380b900b61cf424c8e7507de0ff430c8e710082112421c8827105222ec454876f0f46005c05680ef01ae38f473081351cd91ece1d0827d0e7e074c0e88e6f1cbe399413482651cd2398ca108e6706c61ecc1298c0e8f670e840e88e6504d239a49f0827d1cbe074c73782651cc6508473383630e7e325c37286dd0c610e9606280b90e7e07fc103829b1ccd0e861d083a510161ecc55f4e8d89aa3ac23d9c34b05d609f40d580c700b609a413287b31cfe38ac7468e891d020f6ca1094511326512474347b384ca09a41a5873f0f663a94a338363181d1ece1328269069603143d983631d8e3b341ed8c1a9d9b3c54a108ecc957f0e941d08abf1d5609a47a38f2907b63ce255fc0c507420e9455f80b3018a09a4754943b1d493afe0e381d31d55202e40583b9074a0e8405980c504d23ce455f8ebe9e7302cc06283231e51228646088a10da1202e1dc83a50742202c79c80b3018a09a41918f3a9f2b081c1b18f85853a0a1279cc1c7016603141348ebf86463a92715ce9b038e39fa405c34b101609f4626852d1d29202e1c9811904fa16140ea945f0f66053c57181eb18ba161c62647b38e7e303a1d2c3a104fa031c06280b90e7a1cfc7418ea1157e071c77a8f09074a1a642af8f0109323bf401a852d05363b9c1b18c868d331cf439f945f072a322a21fc73d19550e961d08ea1018a2afc77a827d1d061cfc1d28ee706c607b463a43a587423a840e38f09018a09f474180c701721cf439f829b006a084424c8ebf1e02157c6558ef307b651ba1d0c3a50742)))) (q (q (ReplayFast.packedGroup 6 0x3b0400393e10742509439e81d7038a38ac78b8f6d1d3e39bc2968f650cd6157c6a9414b82963b0400384c727c209f41d0942526ca06ac02d815308fa02b494c873d03aa39b47ad447d9d82001c1a3827d074250949b281ab0f4222ec3e0815701e211f4737415382963b0400384c727c209f41d0942526ca06ac02d81531d9e02b476f929983a63c6678b82e91ed93b7e1d0942504fa06ac06380b900b61cf40ea8f5b05d2399c78f852d0abe510c78e87b9093222441f783fd105610dc2248f189d9f001c0d5873d0f3e22e43e78ea925423afa754c79f11721f3c760834704fa06ac39f81d526a63aa49a781da9d83001c26393e104fa0e84a1293650356016c08c81cf26e23c5c7b682e9015a1e8445d88311d3e4ca47b24e9f84fa0e84a129365098e06ac02d800727c23db478b82e9015a031c06280bf01721cf4130c49925320ff47af414b800e4f8413e83a1284a4d9402d873d029e052c74f81d7038607147158e6f1e2e3db429682e91aa619ac1304e9f9c2a074c9f08e151eb6073c1d094250e7a38bc736c2e91ca7399c78f8e3d8a5a355a717ce15039e0d1c1d09353098e09f4a1293650356016c05687a311521edc73694430a5a3d5a70ac175000e131c9f0834704fa0e84a1293650356016c78b8f6d1d560ba40bb8179015a394c71687a11e4e4c6445d8ecf053a1dbc3f1931a800f131c9f0834704fa0e84a129365035602fc02d92c9015a1e843d187a5117622a444887c10fc620a44348e43000e070c0e38e5b1c5e3b040aa8e9f002203bc07882851c7a0a749f782351cc60a8c70a4ec1838e070c1d09425018e02e402d873d06c64c4c7338f1f1e3a113c296849907de10da72dc73d0e7e322c1b18e671e3e14b42cb4e2f82ea09f41d0942526ca131c0d5805b27c24b240568e43000e071c0e187a3115220a43d088bb0fc61f041a380bf029e3a7c7178ec127de396c9ac829d050a3b7c1018e62a6b3031c05980b90e921cf43a3809b014200840288499096d396e39f8e5b28da3852760c73f00f605ec72d946d1c7938be05f80c503560e8413e942526ca0d1c26393e12592016c0568e43000e070c0e38e9f282e1e8c45488290f4222ec3f180c701721d2439e874727de3b04a1b9445287a3b7c14e93191c5e50ac25e4edf84fa0e84a129365050a0a241018ee51dbe19aca384ec18076512274fc73f1cce51b478f4e43898e4f841d0827d018e031405f80b90e7a4f7c24c929907fa3a42003c27d074250949b284c70356016c9f092c9015a1e9444888690f4622a43db879f11721f3c0038e9f1d46390c9ac8f1f0b5e164a74fc00704fa0e84a129365098e06ac02d93e1259202b43d088bb0fc61f041a380b3018a0d8c0aa8011050a0a7418f4e43800e09f41d0942526ca131c0d5805b27c24b2405687a311521edc3cf88b910761f3c06380b90e7a3a8c22793591e3e157c2d78f1d09f2126c24a478f9d4605dc7244007800e09f41d0942526ca131c0d5805b27c24b2405687a111761f043c7836302b6004c22793fa8f1f05d413e83a1284a4d9426381ab00b64f8496480ad0f3e22e43c583471d46113c0bc8e231e4e3b0401f8066800f05d413e83a1284a4d9426381ab00b64f8496480ad0f4222ec3f18347060a053ca148e9f2892001c01f8e431d8238743c78284a897126c27c544984fa0e84a129365098e06ac02d93e125924cd2a23c44f00cd51167338e151cc64c647c2c2031f09510e02d81209d3f05e47518e9f04060a8c142543d818e02cc05c873d092a027471a855f1c6d50de1d0942527c24b24263827d26ca06ac06280bf00aa0134a0b8e2ea8570ff424c5429a8d60e82295c52b2515508e05980c5063d4fee13e83a1284a4d9426381ab00b64f8496480ad0f4622a441480c5017e4feaa0bc05b015a1e8c454882908920fc49fdc43927e3183412f53ed87720c6a9f1c01f04b5396e73c8e5b1c6e03c40bd8154a7bf0e84a12827d27bb05749e88e9ca79319ac245535984fa0e84a128e870356016c0e88e67282e3b4c1ca81daa62f1cf42af8b02a62706ac0e181c71cce3c7c296855f0b2d4b261739474a5331e8c454882907de00d402d844910ba10e2746c4991e3938ae75f8f69038a3ae263ad3531ead11f69a98e6c869f4e9c41f4347874209f40d580c7018a016c1a38e89069e3ca40e781d3001639a479d86ad08fa03c43068f411e621154269852d02424b2421e434f868e0d3c798480b8cd6326223cc2e706c6004c00a815b09060a2a1a7c27d068e3a241d094251e260d8c0d580c7018a02fc05c874b0e8e0d3c75284791e7607447348ed302ea05dc0bc8e4d1c4e51ac168931888f3509478983630e7a1cfc645855f1e6a0e9624c803504b10d3e39f81c3038e39a4a368f3a868f031c06286a9253209f41d0942526ca016c39e800b1ee60e9494c8479069e0d1a26bc36318e90d1e13e83a1284a4d940058f730356016c05687a5112220341a383a309ae09bc9ac44d784fa0e841b1946b27d911e61d0826f26250d1e1d0942500163dcc94c827d26ca06ac06380b900b61cf440583471d3a3aeca2281c3038e39f47cb80f1262e02b43d087a3117622a43e0882902b6157c7c684991f120fbc1fe852d086e11247bc434780b609f41d09299001650947b9880b26ca06ac06380b90e7a4f749ef86630cd6) (q (ReplayFast.packedGroup 6 0x36ec064849907de125424d82db1c5f38bc78d4dbb868a028406d8dbb284a3c6ca1292c900f2157439e8361016e3e121b0d42528c601b40dc805b259202b43d28891101a3c8c1b08ee51b675094964869f07450d86a12946300da06e402d92c9015a1e9c43588930f4622a44148f231b661cd41b0852b0c1a097a772c6b51e25097e032825e8a5714ac3504dbb81420e4c3d986dd0e7a0d14372863100f2518c0dc806d00b61cfc056879f11721e546dd8ee5052e0a6c01a8211092e4cfc9f6c14f27bf326434b8c96a6e300ec043533f89360a7402d80ad0f3e22e43ca86dd0dca18c4044931301324c9e58a869716254c4e9938e209dcb0284a31806d03720e4c3d9805b015a1e8c45488290dba1b94318855d0e6a1cfc78d8db31dce18646d28c9706c214ae33c83fb80b6113c9a7843d07f614aa6ddc07900da001c39e873f1e460a5c14d829d006a084424b8ee509364cfc01f80871c750e860978f4e869b02dc19143458142157ca3181b900da016c06d834505b602b43d28891101a0e8478e834d1eca0bfc17a8e9e869b157c7c6834d05e64d621a6c55f069a3e321d0cf8d05e24d621a2c55f01b602847c6855d28c606e4036800700b61cfc98983a11e3a0ba405687a10f4a22ec44887e3101a0d140328e151f1a1cfc1b189dd019636ec07393598d6a3cd26ddc7490e8a1cfc2e18e611d650d16003873f1c2a3c0410382e91b7606e4036873506c60a1414583a70cfe19a41a243a18e7e0e82989c0a109bd0d360dc82e906990286050931326b23b4a989c0a126264d6617b83011e7609a47845313a6261aa2994c4c500b60fdc994534f80b64ca62278438a62702847c5931326323da298dc3cb1ead4c660039324a62702847c0844f07ee02f426280db00da016c0db86611e3e0b9c05687a3115220a421c8ef98c1a1a92330c73f0b1a19823bac05b09a61dd477c530b81b2033c7134ef980b620a421c84491df209a479652a19e264a661348ee69f0b125424c849b07de38ba050c0a106020bdc16d80c90176157c39e8e9f092a126424d83ef1c5e3c6677e82691e613a7e79a8e2b84d23c02050c6a90142157c003873f09b638561db8f6481433b4c70a82e71f0a157c0dc8e2b00da016c74f80f101b6132405687a10f4622ec45487c10fc620a40aa86a9099202f406180b71ef6113c00a80a1050938562af873d1e32385403c84db005212627c2c0631c5638541738ed30d5201b42af80db0372016c26480ad0f4622a441487a111761f8c3e0879f11721e2c03180bd016e3dec2278015050a02840aa885d800a019a00ac05b03fe0054103843910ba3c02050c1750e921d1c14e8f850136028402884b69f0b1d243a3873f097a38d40408c7e9c2b157c78c8edf1c2a3c6a78cc73f1e3a0e8603b858d074138ae7158f8506063c647b44f85800e1cfc78c83b71ed139b601480ca9c5739b4036873d1f0a01e426d84950932126c1f7929905b60c0c7158f62a5333b4c7c2ce6d0abe001c39f8f651d1b0c0c1db4e6d8abe1cf439f83631cda009c01180290182030c14d8e8c9e331cfc1b18f1f00ee163417e8661853619847844ed389b61aa2736c55f0e7e0d8c7368f1b00ee163417e829b04223b4c76fc73f00ee0bf414d80350e7a136c24c4ed3868e3c02736c3631c29394e17e86a89c2b157c00387490e7a1d1c1d2807909b6125424c849b006a0fbc1fe84c11c2a38be0368e2b81b6113c3b64e158e7e0b6c17080cb0536039478943a58e7e3c7403b858d05fa0e8614d8f0104220d1e1328ed8800f036c003427d9f2e14b473e41538e7a394a0a5c73f28d9001e13e80071d2a001c13e83a1284a4d940d5805b074a052c0e181c5038e39ec0a980ad0f4222ec3e08e751e363d8c078836302b5052e0a58e6d27c2001c7178e150742001c0a581d31cf60d1c13e942526ca06ac02d80ad0f4222ec3f18e2a9d9f00240334e2b9ec60d8c7154ec1a6a63c5275fc73d0e7e1ea61b18c8a88fb1ea405643a5800e0e8406380c5017e02e423e81c707493aa61b1880b8e7e202a74fce790abe39da1d2c73d1f02157c1d28f7a88fb052c23e8e6d83a2074c003827d074250949b281ab1d624c2c7364e7ba8aa509478d4e6d9cea3c6c7b180f1283911f623e93e1000e38be2658f8888fb052c0e983a1284a11f47178e43a5923c62717c14f000e0d1c13e83a1284a4d940d5805b015a1e8445d87e31c2a38ae0ba8eb102ee05e472b8e331e4e4c647c28ed69c2b0e84a1280071e3511f60ba8007068e0e8475881791c663c9c73d414b82960d1c13e81d526a6001c7a6414b8742001c0a994251e3609f49b281ab00b6073c7b1836305ce02b40a587a111761f043f1815500220a1414e827d074250949b281ab00b602b43d28891101a0d1c05980c527da0e8a0a9c0c7018a1aa4a318f8082970e84a1280071e36073c7b182e704fa4d940d5805b015a1e94448880d1ec60b9c1b183a31d621d243a2873f02ee076464785c1026604b4728400784fa0e84a1293650356016c9f084c7000e3a747438e4305d202b2003c73d02a6052c39f8c8b02a6052c7608007035611f470a81d31d7e3b4c7374e1582a63b0426393e104fa0e84a1293650356016c0ea8f5b1c2a02b41748edf01e2399a70ac47d02a63aa223ec1531d82131c9f0814d1c2a074c76f8e2e82a7) (ReplayFast.packedGroup 6 0x4e02105c6950dba1b94318836305ce06dc03687350e7e158423c866b090e0a2c64a82890d16081c106820b0c2e36c49454e1d814238747588f8d261b13747c2c3010d513ac605080070e7a3ac49864e1d9f0a387474f4f8581423e14179930d279a3e32986c0650f4e0b9c03681b700b602b43d188a910521e8445d87e30f3e22e441d83630142001c39e873f265205bc306849b08fe127c9f189d50512169c14e80b709ba027c71d4f85814238747c68e3789ba50d270ec7a705ce01b40db805b015a1e8445d87e30f3e22e441d83630142001c39e816f08fe0a2c2d3820709ba3c420b7c73d089e05bc27c47a781421e9c39e800726791e9e05087a726ea38dc17781b700da016c05687a3115220a470e94251e3a3c6c76cd4251db23b927afc00726e53b66179806527e24ca270ece3705de06dc0508e61029a3c6417781b707473a7c03680070e7a0e8c7758e1d1d6303242d34e1d80ee1cfc14d821127890e8e02d80ad0f4622a44148e40829b01dc036805b015a1cfc178942111260a5c14d829d03fe05347bd87a111761dbc3cf88b90f2a01b402d8ed71c6600fc1d1414d80da016c05687a111761dbc3cf88b90f2a387401f82651e0238841fb814c9c3b1e8445d876f0f3e22e43ca806d00b63b6470e83f7007605360a680829cc30bbc03681b700b602b43d188a910523c747738f1b1c8318649944e3781421e9c79180770b1a3c449868e2f9e4601dc2c68f1104ca39026dcc4c7098a3dea55fc2e105d63baa3d3c73d000e14ae26e85a687f703c41a2c34b273d0286050834507f614ac3ba8f690f4e2afa3bac0db00da06dc1b18f970eea36b635a8f3a8eeb36b47cb8f8109aa0ba402d80ad0f3e22e43c587a3115220a43ba80650f4a224440682f31b7236ee9f8934e9b730bcc03c873d07de126405b8db28eeb3e5c7c084d500b63c2430c8ecf087114ae1a283fb1e3e01e42c68f090eea14aa6d6c44f1f011dd603c82f10cc10fee05083451f2e3e2c1fd80d701b2033c75c8f3b1c6e4cec7b488930ee931d630c8c9491270bc4a1c43fb81420d147c583fb1ed2224c55fcf0918ea002a449c3450f4f14ac003873f05ea4c6c1d943fb81420d147cb83fb284a1dd67548f1e87f702841a28f9709a201b40db805b05de02b43d088bb0fc63c241fd8f1f0cd60d8c103828a87f70d1478480a11f2e134403681b700b60bbc05683fb0a5709a479d447b8e1a4a2a1fdc0770f4222ec3b7879f11721e541a2806d00b61cfc1789439052e0a6c71b829d03fe00ec1d1d371010611ec0a6c14d002d0d1606d8dbb01420d141fd83a31eda14ac357c00b0d6a3ca2295c0a128c601b40dc8dbb068a0fec1d18f6d05d2016c05687a3115220a43cf88b9107614ac3a487450e7e326473086a18d2e1576227807900b61cf455f452b80da06e4174855d029e0d94179805b015a1e7c45c87cf000e4fec179852b0c2b185c30a87350d2e1abc94586f91a9914ae227805b015a1e7c45c87cf0f4622a441487a710d6224c39a86a10a5610f41dc8db90b0e078499d8dac874706e4036836301b61dd417982e728c6016c05683a30f3e1e8c45c88a9107620a4717477581b60b9c13d946300b602b43cf87a3117222a441d88290eea0e8c717c73f19321cf403c946300b61a5c35a8f31089e2afe9a7843d07de161ca2584968747518c173805b015a1e94448880d1e860c541d14775a8c6016c05687a5112220341d183b900ca1d2c3a3832301ca4fbc16b831c8d43016c05687a3115220a403c873d269e0fbc1a6849887f7036c05083451b760fec3508f6d00f21cf4064849907fa0fbc16d9463037201b402d80ad0f4622a44148abf05ea3c643ba861910252afe0508f6d00b63d8c77a8abf1ebd1a8616d9463037201b402d83630d4236d606d80ac8d430b6c36e86e50c6206e439f93df0f4a224440686dd0dca18c47178f1087f7036c6dd80a11f0a1b7437286311d623c64a31806d03723db4174805b015a1e9c43588930f4622a4414855d0e6a1cfc9898619192e1a84134867906ca36d41fd531390263bd2758c0a128c636ec7c28f6d0dba1b94318873f26264f7a730cf6326763ac42e18e60a62701b40dc82e900b602b42ae814f06ca505c9894f4d9ec60ecc1e58f4ca82f1e7c45c87cf000e505c9fdcf6327f64cec2d78eb0a627001c39f8ef526260ecaa0bc7a710d6224c3d188a910520ba400387350e7e186429583b71b714fee39f8f6307664cec1dc81e11d613e1605086dd0dca18c46dd81b900da1cfc1b193df1f094fb61fe80e509813e1606d8f1105ce1b74372863128c6016c05687a5112220347174e6d9cda1262717c73f192e094c1d34dbb800e1cfc6dd8e2f284a4d3478b4e2f9b7638bc7c282fb05e24c9e77a931984d23ca27c2ce2f014236ec7b68345000e1cfc06d8f850f660b8c17683b31dd64c4e1e58ef29f0b1cf403c873f053600d424b849b04220a5c14e86dd0dca18c4a3181b900da016c056879f11721e549b89313095a4c9a7b6cf5b1ed938be6dd8f17263236ec78b82f5254136ee1a280790e7a36ec06482db092a126424d83ef1f0a50947174f85868a01e439e8dbb0192126401a873f1f0a0bc414c80a10dba1cf41a286e50c6201e424c83fd092a4cfc993c7490e8e1cfc260809927da4c9a99fd30d1e213e161a280790e7a))) (q (ReplayFast.packedGroup 6 0x2b47198e4105ce3d1a720c16f284a38cc78a4e1589b63852719c4db09ba02dc0b782f3284a01b402d8e331c2a02b494e8eab05ce3a8a719c16f284a0054036805b0e921d140eb85c31c2a02b471985af1ed20b9c78f4e338e7a35da70ac16f05e6341e77c86af8f4622a441487a111761f04994934f0d5e3d920b7c16f18ef001c9a843a582f24c5a0b7c3a502de130c7af416f82de3bd41d280070e7a169c00a806d09ba13647b18f6d1eca18641fb93291c32209c3c7c8bb106105be0b784c3098e132ca1a8f8882df0e94003873d02de169a244c07705e2032a23cc07909290d1e02d844f0f1d05be0db83a5002a01b402d84dd09b21ecc056879f0f4222e445d883b10620d1c77e8f011e220fdc70a816e868f01b40db805b015a1e8445d88310fc61e7c45c879509b2032405e80150e7e0d1c227820b1ef631dc24484850cd60024683434780da06dc02d80ad0f4222ec41887e30f82137426c8015068e3dec63b847909090d1e03681b700b602b43d088bb0f821e7c45c878b002a217403681b700b602b43d188a9105238bc730861928424ca41a34e2d89923e0242ec363086b21740ad43a5874a10d47b14e19a792121478b849f112638b221ac3a5002a1cf439f8efd19160d8c21a4d079e36224c14b8e33053a021a63bc2eb016e02f4036849b093a127c7b88e331126014478d8f95013d11e60db806d08f210d678d826528423b5a1d2c0150e7a1b9436e83a5286a18c421a8ef5105a3db221ac3a5286a1ecc22784c7002a01b4003805b0e7a06dc05687a30f4a22a4448882910d21e3c68380e7086a01e424c80290066032c17881271cb510d63d188a910521e8445d88310dba1b9431884c7002a01b421a934f18ee4e4c30c84851c2b4f2424f8ee71126388263bc7a3115220a426380150dba1b943188435269e1e8445d8831089e01b439e873f1f2e3e347888e2f0a3a121430983631f2212747cd8c7708d63de221ac73d086a35fa683c4c7286a1e8c45488290f4222ec418879f11721e2c00a873d1a0e385403c849907de4e349a74e15889e131c00a806d18fe4d3c9c986970915341e3a287490b86005439e873f1f2e3aec71785af1ce131fe02d8ece8f1f10dc21e83ef07ee0d949c98f8c874b005439e86e50dba0e947b48ef503721e3c7b68631105b18646bf478f8192131c00a806d00b6136c7b283f70f1e3be4994478f904e20a445d88a910621e8c24280ad093e0b94330ce2d11263c5a1d2c44f098e01b402d81b7074a1ecc056879f0f421e8c45c88bb11521e2c3e08829105a19843c7812900ce002401e934f1cba1864723478f81860054003878e8cc301b40db805b015a1e944488869019202f400a8e5b0cc250842968e6304ca3992416c7a3115220a43cf88b90f16113c263861580b618521d2c1b7098e01b402d8d07074a31fc05682eb1e1214b428e8e6502623c121d2c4db036e032405e844f098e01b402d873f1c2a02b417382eb074a3b9c1fb8893052e10dc710829d105a127c9c593709c2b016c3d087a3117622a43e088290d5e10da683c4db036e131c00a806d00b61d2439e87450e8e170c63f80ad05ce0bac1d28f091dce3a8444985af097a388424f8d0698ff136c06484c70f421e8c45d88a90f8220a43578ef9269d202e061878f824e06dc06480bd00da1cfc01880eb01e60a6c0ad815706c61e3a357c1b7002a01b400983f702b60d8c1d2401581b60052050c0ad26d6048200ac0a10e7a001c00a85a68c2b019c00484368ac31cfc0d683b71d550d9639e814d80f2126200ac015014213747b6814d06ca0e8e35a8f3086cb001c064873f002a3d340a6c015014213747b683650d5e028426e8365002a3db40a682e909b2130c036805b0e7e3a7c33583a3015a054464c43a38f4622a44148c7f26510d9600a80a109b20d947b293531e9d0d961b28015014213747b6880b02990d9605084d901920054003873f1c2a130c0368015014213747b6814d05d2016c0a880ad0f4622a441483650ac21854994414d8142137400a814d074650940058f168747028426e814d002a3db426c84c30dca1b743188ee5074605449c08c7f8c321ad477543a38746083617182ed1dd5053600a814d284a3b0478b414d802a028426e8f6d09b2130c036805b0dca1b7431893df041a31fc0a688931e2e3b9c99d82ed1c824ee43bf414d802a38b40a6933b035a386263fc7490e8e01ec24f84bd0e7e31fa9efc0150142130c064806d000e1cfc0a8814f27be4dcc0a688931e2e0ecc1e58f14829b005405084dd1eda13642618e23029a38829efc015014213747b684d909863c74780814d85da05329b9c03b093e02143cb88bb107a05ba00ac0db00294d661a5866b18194c6e03282f30195005639e80a1000e4cf400a531388b613e2955c0790e7a12641fe8029092a1d1c17980cb01ca4aaa00ac0a1000e1cf400a84c30b4d31ce1dd8c728f4f4ea40f140158f4e00549898ea91ef54c4e00a80a11d63001c39e820b0b4d387617986a887f706dc03683fa841713747c440158142001c39e85a70f4e0b9c03681b700b602b43d088bb0fc63874754820b00ca1e8c454882906c603242278015050a0a749ac8db1816e0a26064831e8417387434a87a705ce01b40db805b015a1e8445d88310fc61f041b186e50dba18c4105820da726) (q (ReplayFast.packedGroup 6 0x4f5402d84c309b613747b28f691ec60fdc716448385ee1aa4241801509ba302426180c3017a036c17b800700b61cf439f8dbb1d2a01bc173931502e602b473a80eb0f4622a43db811f1cb60d2c77e4483802a137426d84830e7a35f474b8f8b262a38f473b4d7d9afa509400a84dd1812130c06180bd01b60bdc003805b0e7a1cfc70a931502e600c4075825b0c1a4ca4416882b05ce224478f8e670f72390270acd7d284a005426e8c090986036c17b8e8705ce21726bec01509ba302426d84c3017a036c17b80070e7a1cfc70a8f011a0e3a5c7c582eb00de35f270ac01509ba302426180bd05ee001c39e873f1c5e05cc018829b1c2a0b9c723c2eb1dcd385606d8e149c5f005426e8c090986036c17b8e8305d62172241c0db05ee0054003874b0e921cf439f84831d1e01d49988173004a03d42b0801527ce3a3c9ea815d00b6130c26d84dd1eca3da47178f629c8701d49988173004a03d42b0ce430195120e17b80db0d52005426e8c0909b6130c06180bd0ac20b9c03782f700b602b43d188a90f6e120c7238e5b802a001c39e873f1d2a395e0b9803127e9391e00a800700b61cf439f885d1d2e3e2c98a81731cee03ac720c52d0241120e2b0806f05ce005426e8c090986016c05687a111761dbc26d80bd05ee3904037801502ba001c02d873d0e7e3a5477e8f7b02e6081c24180eb01ea005c01e8e569c83005426e8c0909b6130c05e80070e7a1cfc42e8e971f163c046bed31502e639dc075834b26fd158617b8015000e1d2c3a4873d0e7e036c6be94251d0e158403a933102e603d4720931b1c87039407381a89c83005474393151cce1cf439f8075000e05cc07a8e49007a057402d84db09ba341c78f8dbb1c5f120c716c44f0a5a019c21b8e1d904a1e2a645c015000e1cf439f8e8f1e2e01d46454d7da86a036c17b8015017a136c26e8d7d1b76341c60482eb0986385617b885c9b770054003873d0e7e3a546458f1a9afb0054003873d0e7e3a0c6458ee69a0f0054003873d0e7e3a5c78e8c8ba6be05ca604c1bb037e39e498a8e9a90bb3be4416c05b00e21dfc994401581b600523bacef51eda1cf437286dd0c623d8c30c8d7c8d5f1cf46bf4699877631b221fc699087d163679180770b1a387221ad32b1e8509869d18f10802b005426384cb1d6238b20b7c3630696302200ac26102de10d400a83a31eb510d6003873f1d1a005613080150e7a1cfc21a94251c8d10d6130843504d23bf221ac16f1e6109860b780150e7a1b9436e843504c2002c7ad86310d6a20b4775426184c2001c39e8775086a1abca12801502de36ea357c16f086a005435786b51c391abe36e86e50c621cf4775882d1e8510d613093c304c23e14003873d0eea113c0b7806d00b61abca2780ad0f4222ec3e087e3086a38541b182691de910d6036805b02de513c05687a111761f043cf88b90f1609ec00a942708691abe0b7885d0d5e2afc16f8ef48d5f2174130806d00b602b494c8edf05fa3dac357485d82de3ca47898edf05fa2172130c16f002a341ca1282610016322c71781b71c3138be00a816f1a0e5094130800b1b77322c721806d00b602b43d088bb0f821f8c6dd8e1506c6386635a8f6c9c2b0054036815b00220c441424c8b8e7a1cfca138c8a9b773c4c35a8f2284c30324003873f09ba36ec06480070e7e0edc13048319e7614b4734426189b603240b7806d00b620c426d8d07284a03240b7806d00b63c5c78982e104c1341e06480070e7e0edc683816f002a38541348ebf1de9385675f8f28841b1ecc1068f5a9a0f05bc0648d071c32385270ec2691e21386635a933e9c2b3b1c7754d078192001c39f84dd1a0e36ee1db8e329a0f0324003873f076e136c064816f264e21760b7806d00b62afc1304831a89e098668380ac82df001c0b782610ac3130c39e84c7098a38b42d192ab1ef50d86056878f0f4109860b782f3000e1cf41b08261036e158499d87758b4e38ca130c26102de001c179932484c30d841308775000e1cf42d38f808eeb01b402d816f04c239ec0568e191ec509861b0816f284a0054036800700b61cf41308dbb1c8602b43d088bb10621dd478b8f6d1ed221742d192ab1ec91dd63d088bb106205bca1280070e7a169c00a806d1f2e3c7c3ba885d1f1509861b0816f05e65094032801500da016c39e8e151c8602b43d088bb1062386478b8f6d10ba3d9403c82609c330d840b782f300ca0054003873d1c32039c53a80ca9c331e94448886902de509400a873d0e7e322c2c983630b5e3a8a70ac3611b7738740b7436182de0bcc003873f076e0d8242ec3f72791149639e873f19150d861b08f6302de50941b080150e7a1cfc720436182de001c1b081b7036a396c737436182de509470a8e43002a01b402d80ad06c21e8445d88310a4a3da47b684d91eca0fdc70c452582de509470a8e4300da016c05687a3115220a43d088bb0f820d841798065002a14941b1815b002636ea292d4251e3e13643d188a9105250947178ed91e390d8670a816f002a001c1b08e5b0e7a38f4737436180da016c05687a111761f043cf88b90f16113c05b801510ba1e94448886902de0bcc00a85970a4a0d8272dc06527ea00c40934e1582de509400a873d0e7e13747198e151c8f3d8c720c7a91e3538ce0db81b91ed13856036805b1c2a) (ReplayFast.packedGroup 6 0x3c6a1a2c27d04160d1c98a8345037639d21a2c20b04fa0d147158f30868b09843d9820b068e01d498a885d0e7a1cfc0038173006203ac1af834504f6157421a84d10b1915769ec829d00e21cf439f8075000e05cc075933102ea217498a805b015a1e7c3d188b911521e543db855d04d250140418e21057a4f122aec05b1cd21584775434590523d7c2ae427d84c2082c00a815d0f7250946be931510ba1f6c3578d7d0e7a1cfc03a800702e603d4964937500b609f41a28f1d1cb2120e037803d26690d16964805b00e202b43cf88b90f9e1e2c00a815d0e7a1cfc03a800702e603d4998817509064dcc33586a10776076a13ecd7d0e7a1cfc03a800702e603ac98a9375002a057402d886900e202b43d188a90f6e0d1452e866b04fa048252ec05b1c823c7a1a2c3451cf921a602d8f1d1cee3e2c037852d01411f6e79a8f130cd63d0a3dcc26104160d1c3dc815319151ee610582610f660d1c39e873f00ea001c0b980eb00624c5442e835f0b4e09843d9820b068e01d498a885d0e7a1cfc0038173006203ac1af937500b621a405687a311521edc3ed826104161ecc1a393150e7a1cfc03a800702e603ac42e937504d21ee2434c6dd0dca18c40388f8d1cee3e2c9c9852d14b91ee679a93571cd220c4038939e86bf1cfc064829b10d109861308f8506be3bf41af826904163cc21afc2611f0a09841af8c8b0416217435482fd0f723a7a645c015000e1cf42d38c0890bb001c06b80d9268a4c2a3dcc3f7099a01c455f873d0e7e01d4003817301d64c5402d80ad0f421e8c45d88a90ede1edc95087b90fb739949ce81208f731cf439f8075000e05cc07a80eb00b6081c00b803d04d239321afc2611f0a082c1a3c0151d99098610580070e7a1cfc05e80c3019209840b98031068e3cc413482591df90d1e105873f019202f439e800704c205cc018829b092a03d400a84dd1812030c1a3825b0c1a0d7a24ad44f1ee63c4a241c0db00b6392401e9446868f082c74f84c304162afc00a84dd1812036c064885c84c3005426e8c0901b6130c0648e891d2e3a54170885c841700540ae800700b61cf439f848304163a3c9f38f6d00ea05cc9ea803304c201bc174866b1eca12647b184c309b2036c7b4844f037a4c72130c20b19160bc478b420b8906001c3a4873d0e8e082c130942505e636ac6be8079092a12649f6931a84c3082c00a80070e7a1cfc1a3826100f2126474a803302e509861a384830f66082c003873d04c236ac2d382f10e7a1cfc03a800702e603ac98a801502ba016c604855d10523c6c7808e77040e0d2c08f87b911221f6c34b825490531cf439f8075000e05cc0759315002a057402d807109a219ac7738e670696047c3dc88910f4a02b406b80cf1d464d24711455d802a302439e873f00ea001c0b980eb262a016c7918f971a0e01bca3187b911221e942ae80ac868f082c003873d0b4e1b7424186e50c621ecc1058015000e016c39e8c09068e01e424c803307de0ff43c48e911d3a4e3c22484d508722a8441488a90b2f1e8c6da455d81ae033c350434789064dd400a8c090f66082c0ae800700b61cf439f80db1b6601d498a81731b5603ac17885970aba01bc05687a3115220a43db83471a0e14b49b34db381b64dd400a8e9d1d063a5c30c882c9b571d2c3a4873d0e7e390a6bec01527b92036037939e8b2f1b7437286310cc6165a130c01502ba3a747418e8127a1082e06180bd000e1cf439f82610416395c406420b802a09841058c0909061ecc6be420b819202f400a815d041613646dd866b1ef535f606d84c3019202f4003805b0e7a1cfc406931502e600c4075829b1e363bf473a806f06964da2434c4c3002a057402d886900de02b43d188a90f6e341c3358f010ac239da683c05b1cfa158478848698986032405e805b1a0e3b9c7338071069602b49b593ae901b005474a435f889e036c26180c9017a016c4168d071cb201bc01e931c84c3120c1af815301861cf439f80bd000e395a0a9c73f019202f439e800702e600c414d80eb262a00540ae815309b20984357c1bb1cfa39dc1a2c66b1ccd098696480db098600540ae805b068a198c03780ad0f4622a43db826100b6186473e85618696047a1a2c6dd0dca18c406d84c3105a3c042b08e7682a74c5436e86e50c621cfc06480bd0e7a001c0b9803105364b240758033266205d422780db098600540ae805b1812137c24b849b0aba0d140a9806f015a1e7c45c8795107613e42d7852504fe022435786970d433aec9a48e3a8abb1b7437286311f2e3c2473c86190ac10d16964844f01b600540ae805b0aba198c03780ad0f3e1e8c45c88a9107620a427c86a10b0e39f41a28f108cc73c8c30c8ee68abb1b7437286312592036c02d859700de15722cbcee71cce15861a58c6486bf036c26180b7019200540ae805b0e6a36ac74e82ef0ac250949b28e8727a219a433184d918123a6c056879f0f461e9445c88a9112220ec414880d10d21a846d9859706be3ce22b0c0151d3a057439e86e50dba18c474186191afa4f4426c85611afd35f600a8e808ac3005474e8e830c321b74372863105de036c261805b1812137c74d8aa10abb02b43cf87a3117222a441d88290ab9120e00a80070e961d2439e873f05ee036c2418e8f00ea4cc40b9802501ea158400a93e71d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x3db43c480c71f091ece16b87a981ca0c8a0b9c14b0292057414294250296001c6ff8de102e619ac70743a5806610aa0b9c0071ba606c403882f3284a019403a873d0e7e135c3d4860d0d5a096c063803102e50a160a58285000e37bc0e093490292057498a83a50933001c6f543a587b610fc00387490e8e37746ff8dcb069611fc25e8c32850b120c142814a861f017402f8e64850b05240ae931500ea001c39e8ddd1bfe374c6e5805f05d601c40d8834b050a383c268866b1bc24f64a108893053a375c6df80d1008a054423f8c52850b01c402f80070e7e0bdc1af84c5015a1e8c45487d9050a09540ff820705363782142c2f71df107a6032930e82971abc241849906c61ecc1d2814b284a001c3a5873d0e8e1cfc6f286a103d20a14636830f166e0b443e0c20f0f810a16003930d0b4107a60a587c1003e509414280e300e6001c6f280650e961cf43a3873f06021f041078dd705a20a7c04d8b3703d24adc2d047c186024ce2142c0071bca37fc3a587490e7a1d1c39f82d51b7e0a8459c8b37097a0a123d9c3a50296039c17987b306451ee601a842a8f67001c1ed8dea89af0bcc31186a48933052c00394251bc10e960038def0e8a1d2c1d283e90296509439f84991e6a3acc78e83bb09ad12660a583a50e8a1d2c1f484988f63083c123458d816602dc2d34499a84a001c6f28499261a16321d2c0071bde001c6ff83a5029650940038e0f1d5237821d2c3a502960bcc9e647a9800e37841af8dfb1c160b9c262806107ee11349bd43a5800e37bc1d286628eeb01dc944414b82961abe0038dce8297052c241423585fa1ab20a5c14b046a1a8610586998d6a1582331c0071bfd19863e781da852f01dc3a587470e7e4d0c14b458d800e1cfc7078de11ba619ac1b18c72846b052c11a807705fa1cfc14d82110ac2001c9d58ddc846b4f8400382351bfd15860038de48a571e940564499800e1cf439f8de11bca374c2d083630d3108d60a58234874313149cd428588fe2cd211acabf036e01b40038ddd1bc2379402f80e1098a0d8c10380ad0f4222ec3e087e3050a0a74150829f1b7e375c039804f074208d40718dc3013603bc0ba815487430d8c39e852b0931052e0038dcf000e37bc0038dff0ac21ecc0a5874b0e92163433081c70742508444981a500da001c39e8ddd1b96383c6e98dd71b7e017c1a584d1008a05e40688ae1270a11fc56c43a18b1a15841d046618b1a001c39e8ddd1b9616841a58c528b1b052c0e181d1074b001c3a587490b42381c6e98ebf1bc2224c0d283a51b7d15869f0814a8abb154c2e344998e8a1d242e180070e7a1cfc2d08e071ba616bc6444483800e37ba21ac0070696372a1d0c00707423782105c0071c1d052e0038dcf000e052c6f7416f8d2e319a0a5c73f029601dc178942111260a5c14e816f00da06dc9ba9377041505be39f814b00ee0bc414d88930e921d1c25e843509ba05bc74d8e951d1e3a5c7418e170746127c72f834b0a5a309a0b7c14b086a13743a38749112612f439f807705e20a6c13d873d02de3d943308f691ec60e8c24f855f1cde14b467e443585e21aa20b7c06d02de052c03b82f10e7e0a5c14e889328424ddc6dc820b800e082c6ff43a38062009c093420b800e37746eb8dbf05d6011424f80d502a34e0c043414b8dca1b7439f814b02de4f740db8f651dea3c5c7b6866b0c623d8c3ba861902a232520b7c16f1d1e38dc604416f9c6e38ca0a5c0071bde1b740b786e50c62082c9ee814b0e7e0d8c1d18f011cee3e349c9834b18150e8e105816f27ba052c1d0c363000e1cfc6ee8dcb26b2383a105c16f02963c5c7738e6706961b9436e8f1b0c62198c632416f800e373c0a583471c6e001c39e873f1bba372c6f785a102dd052e1a3814b27ba001c37286dd0e7e37746f78dff1c1e0d8c335863118ea37ea0a5d435000e373c26e814b000e0e8470383470abe001c39e873f0f5237ba0a5c20b074639fc06f814b28690e8ea1a8347041613740a583a3090610d406f8eb88907037c759443586c6157c29243a381be3aaa1afc00701be374a1a3c0071bc1082e10582e705ca3bd2105ce471e2d052e9bb84dd09864d94056820b029509f62af8f5684c30bdc191420b89ba001c6e780071bde001c1b185a10a49052e3d088bb0f823c5c78e8e871e3e157c405401591221ec2003c14b002a001c9b14015802a01e4003873d0e7e09840b980330932032413e40158296001c39f934d002a0574105814b04fa0bec18187db1eb64a843358e2a84fb1cfc00383b7029509861a3820b98ee052a0a9c2f5076d052e00a80070e7a1cfc105814b1d1e3ca403a81730066054c7b2849909b638620a9c01502963a3c39e873f00ea001c0b98025006205740a98ef5284a3c5c335927b1ed9054e10593190297082c00a80070e7a09840a99425092a0d1413e814b07463e220a5c73d00f2001c39f843506be4cc40b9885d006603d424c8497098613640a586b500b63c8c2418e5c829705d400a815d1e7639a44188e4d1e26052c01e806f089e09fca0d8b750132389a21ad31506bf005474e86b51d110d1626d8f8484fb4cf4604415384163c64105826104fa1cf403c80070e7e0d1c0b9803302a6126213ec015000e136c1b280330f123b32130c27d1ef609841a2827d002a0574a128f890cd6) (q (ReplayFast.packedGroup 6 0x38be0738e2e9c9313244174e4780c6073c0654e438c02197a1eac3d50ec1390601d845b0946019c71ed419010938ee97f83bc9c670bd49fe4e2f87a20c8a716c1d3075938ae9a387d103b5389e17a83229c430eac0654e0383a6380a70cc5b109f1385e1f884369c2b03cc0934e0f83ba0214705d3910fa1381e26e8dd69c070c0c95b4dff86560d9a6fdc4a3010937ce01a82469bdf0cf43f78815077937ae30087290cbd0b3616682cb0ec137969cc88bc9bc314b40924ddd905e4cda6ebc3030d55374e286810e9b9f4b5c1204dcb82ea045a6e1c1d30b3d005600a87769b7f009c1204dbb86ba055210ac215049136e63bd87ec85a70fc421c42cf85a61d741674db58d0221ca6d9c83b09f136ae02780e30596066404d4d7d8c0210a2683c74310320efa64ac57f03f9322e20083ff0de1322602782cd096a027a63bc1b9105d31d618183b48edb01b43b64c7380424ab20a8c06b02a131b60689384905b13344164c2780de5052465c0db26251dc62c2877087f70bac1fd48c980c24eca463c0ef28592316035941a918718cc96948c18e7e4b5245dc0e725490a160d78284917306bca2148b1898e4d3a454c06b26e1229e39d92fa8b43001c2d048a380a60902409c00b1025227623292ca9123018c962488b8e7a4aea033c05b00cd19ce39b86728ceb1cdc33a46718e6e19c2337c7370cdd158e39c85628be71bdc2f945f58dee17d20aac06d02a9021e0358086811701ac045428780de0a1a0abc06d02ad056e036815a8877018421d443980c210e2041c06b0105121e0388486886f018421b443d80c210f20acc06d02b1095602f8254824b0174092412180ba0482091c05d0245047e02e811e890b01c4242408580d60212044c06b01110d0637d8340867f1bec19f43438df60d0a289c6f90a25145e37c85168a2b1be428a45118df2144219ec6fb06790a2e037828a891701c424547178dea1c5a1b3c73b06cd159e39c85668acb1ce42b2436b8e760daa1b4c73b06d11c6e37a871a8a1f1be428745f78dee17da2f7c6f70bdd17c637b85f0910b22c445148559162215243cc8b110f121ce46088a68fcf23043f347c791821f1a3b9c8a90ee51ebe45487ae905f22e49ad476b91721daa40dc8b9105d206640d8818900f206c40347f790361fda3f5c81b0fd51f3640d87cc90e321cc438486190e6218242bc87310ad2136439884c907321cc41c47cb90e61f2a441c89d1115220644e888290f7227443d477b91961dea436c8cb110921ae46588809023204443648439022210a411c8111045175e43585d690b3224442c47d591221f523b7c8bb0edd207e45d881e8e8723243a148bf918e1d0a453c8bf0e8522964628742913f230c3a146d1914e1b4243ac8a50da11dee44f86d08baf21d42eb40178ef6005a3bbc777002d1dce3b980168edf1dbc00b476b8ed6005a605c0f100ba4d2a3d0c1ad0f41302603293f4966f1bec9ed4b358e72504a55fc07725cd297603b92de912701dc97047338dfa1cca434c6fd255d217637e92b0892301e424840a380e6028a04fc073013d181637f8604892701e4249449780f2125a12ec06504b9096e032825a853701dc14d429380ee0a4a14ac07705290a6603b829886fb1cfc1be472b8dfa1caa2b8c73d0ae115ce39e85728aeb1cf42ba456f8e7a15ba093c063024d0276039809c813701cc04d46038dfe180a305c6ff0c15181e37f86068c131bfc304472d8dfa1cb2398c6fd0e611cbe37e872e87071cfc1c1437f8e7e0dfa1bdc73f06f505b603a816c82d701d40b5417180ea05c22bbc73d0aed057623b815c906f01949384831800e381a414c0071c05203e0038dfa9017001c6f947e9800e37723f1c0071bad1f6e0038dd28fb3001c6e547bf800e370a3dbc0071b7d1e960038e0a8f471a343b047a180da03bc0bb81548f3f1fcc0d0c89d0fd1067e0d0875f033d1e5e34882d08efb1df40bc8177213d1df6862817b22050fae34884b687c716e41d0c1c70b4909f6435880e84970fac3a983e282bb02b4a2680ad05ea1cfc1db815d049601c499d81ab039e074ca108893053a001c1d08dca82bb1df40ae80ad05ea4d4c39e8d83015a1cfc1db81d304f91df6056935305ea1cfc1db80c71e2a19ac3548f5a887f204441b43a1800e373c6e985a11bae36fc078804502f203440418157061f1e540b9c8b90f7d052e3be8254815b05cc0a58007015a37fc6f7807103824cc40c3817526924c540038de51b964eb46df8dc305c201740dd8043061e020c3cb88bb0f420e82187c007053a0a849ec8de0815b001c6f780071bfe05cc1879425092a1d143a583e9015a052a12cc06500620962056c071262a001c6f293971b96374c02e81bb07761f646e180ed0f4a073470384cf015a1e7c3d188b911521f3c3db81e30242161c21f47a5800e4c546e5805d00e21cf4998817503b61f5444887a5015a130c26785a71c0d1f660038de11bca1d2c3a393d31b7e0b541508b44861f001c6f780071bfe052c3a2874b02e60fa421f814902ba12040388abf262a0c3c03a80070e7a1cfc6ee8de5272e372c6e9834b03760eec056879f0f4622e445487cf0f6e0a146e180f502e205d40ed428581da047a0b9c28500ca052c03a873d0e7e05cc0e08e5682e70a140a581731eca052403294251e2e05749fa866b0062) (ReplayFast.packedGroup 6 0x25fc1f48393216226dc383832f26b20da2858c97104fe42c2864c7070e0626ca858c73b0dea26dc53587070af215ec9a18a330d163a8a4bfc29d00e6006c01683cd21620d8c4bf8241219142c614e801b005a42c24bcd15506b22ad499890fd12e207ec4bc50ad84ca098c81c497f85460a7c86e497987ae0f7c1e683db017600b499c91ab215a25fc4bc50ad8e761bd49a6895104561fc63f88b3692f30a7400d802d048201cc03b912b12f21bfc3b0868d26c6020486790ad0696435a8d1c0770622468a863d12b218e239a4bfc27f26d608ac4bf536b936e1c1c9a1871912fe42de45687ef166d42c685b8241216145c6153831f22e142de039807505460a7c85b51ab853a006c016824101764ce4039807711ce238c11590b122560d8c864d0c9054246aa87ec359156a25c487e88e726cf238c383822b166e4d963fb88b7232d43f61ac8ab512e24d2c87e4979845608bc4bc53638456258a9afc70723494d664009345915e465a8c0c5cd0be143f685f90f784fe2aba85fc07721ee42fc0bc817b21f942fe87b807300ee424c0bb90bea18f01cc03b90c702f24602998c0bb017201e41db80aca34b1bd43f091978c921c5a535ca6b12153be62c081f90349289637a8547117e227c4268ef892eb19fc5194971871a02f405d80b9004601cc03a81f1267a067c0d28e81020615f44b493e50fea1fdc4268971268a287c9a88a2492e31cec37a935892d31cec37a897512c625a44b8868b266144ae8d2912b0696465a9adc6430be14d663458742a6af11fc2b1535189fe1442879c51109fe269a878d0f1211205e4879534f8a22458619f91218fee213a858c07300ee01d4858915f05424582854c38d00e601dc03a82cf05ae0f6c3ad81a49d0b3a141a590f1224205f48545155817200ac09350f58b0a159230ec61d0de13a16039807522aa43d40be90b286d71cec03b807506d63a146f2531d9cea0b5a44dc89b1149455e452887b0bdd43de039807700ea42d48ab817d21ed456e16a91598176456285dc5cd217545660578322a203006c0168246a18319e43418a3294d7053c53550bb8c7e17c21b3c73b06cd175e0398075218242ea00bc5d7002d430698e910102f6430285dd0bb22b543ee3fb90faa17301cc03a9159217205f487c534d8cfe26da9a5c02b0036045a9a4c03b00ce506445453459456151c50f53439486151c53f534183e20f9a99fc99f0a8e26aa99ec07300ea160499dc1f303494cde3c38510a66b02ec057831ea663151c27f8f059e0a227a995cf430a1d4c9e43b88730d8a17c287dc8b70e2d42ee87d817d21754c760bb817921314bfe17992fea633014404f53178d7e1b2c29943678cfe09fc45e939906cd4c4e10e821f0de14c3e378821f25a14c2e03782dd27d14bfe107825aa5f7039c1ed831aa5cf186421e52e181e2028296fc071099e20ba96ac27323e14b4e17581bf26f94b2e07282b9013d4b260e5837702d54b1607392bb838a032a95bc0e72563071c06552af85e20c7a956c3bf102a205c3f788af24e93dce3408f72a55713fc2b252a58c7e17dc9428716a54317342fa529d8fc249da94cc313252d4a2635d87851165387670e8436a4f700ec938c49f010948962af8484a2f706d40788154a29b2064431512590e222fa6e9c04b1ba5440e03b82fb01951eb622f850d0f5a019a862c0ed01e2422a3d6c7ad021d3e6e07f83b0814301740504f9781da05ec7cac1b502aa4d040904f9180ae3e3630082469f1702dc05a86a881471824346868f01453e260e480f9024d048e0d7936f02453c060e583771e013e16164832581ca027a18ec325016a0c727c0d2eb102d3dee2c1809903513de62aa87329ee7172c2f84f7189fa14e42884f6d8aaa16042e04f698eca1d827b2c2fb07693d8e3b28f5f86b21cba216c6fb11491096212802108593d5e02884ad1e9f0ff42134f4d8e561b7c3024f4786521fdc19e4f43909a22fa79dc84710ee17bc365850e9e7313f479ac8470a1d3ca60b381a68ce719fc45e886d0ce53c8e424850e8ceb229444186749e371bac302860300ae0ffc2134f198a7a3c442884f178afa3c560b385709e27177401b4f11909a3c2645a87189e0b21242884f0185f60eca77ec8ad0e313be645785110d821c6277ac5dd0bb600da773c5470a1e101c2604ee580d601bc18882ae9db30e1c3b04ed783ee07ac0654ecf86260aba0c1c10903053b3629e87189d8f14f47514ec19106229275fc13903453aee3a186bd0e313ae645e832b27320daa759c7e10e293ac6195836a9d57084414a4ea980e201bc74f4ea38fc21c62750c06d00d606060ec81809d3f173433a4e9b89fe159a748c2fb06ee4f1a747c07301c6032a746c01d04813a062c192e5071a032c03981a49cff15ec2ba48758c36220443a4e7d83b6382c0414e7b80a2027273cc053048d39de73c81b51ced39e673c9125037a45ea73cc1bb036e06fc8934e77837206dc8a64e758dfe091a738c581035139be02084490872387670e80669ccb3994915845f2445399622484532449398e2bc857f02da007404e4e618d2212fa2e2c5530b7f17143a885be9cbf0bd418f4e5d8106382c0ee4e5b83760d2c08f4e5981aa011c25180869caf02cc18f483580de0b9c41a43e19916109a1ecc3e107b21d82726c88510be158a1e3c3c70641))) (q (ReplayFast.packedGroup 6 0x45ca332c5d70ece29d42bc807900ea199203ec07d15690dae03e836b1569199e3288602873f1c2c2e7928a86d7199c1b588ff11e20dac2eb88e7017a02e403a8a510b3e0e7a473c5d70eca01cc017801b11c624cc51e872d0e5e239c50488f514460204206842721c523d62bd88f491e30dac2eb807900ea161447888e30ae6295c2bd88e7144613a450448f186d6175c4788a5f14a224cc03b807504fe23fc0a7917291e30e343b285d7017602e405783b7063e0f9246ec07900ea15f42b9436b86d6199e1c685d70eca02ec05c83b726810e7e0a7917886d7175c1b5839f0cce237405e80b90b3e23c447c8a86920b101c79148f98b0e29d2478d15511f223c48f748f980ee01d4893913f04fe29aa478c0bb01720d2c1db923691bb02ec3bec02d2671199e05e80b90b3e01d449d88dd126e053c2c39178873f1d941b585d700f201d4471872d0e5e1df42b985750b0a13ec47a839f127613bc495439f8eca1cb439788f511ce0e7c5208a1f09d228121cfc8f5073e1cec33388f091eb01e403988f508d612e247ac07900e600bc00d88f500f201cc34684bc91e31be429b870d065e1cec2ab8a0f11e223e453d930710a622842e78a7e91f301e4039802f0036193c47ac429097123c650786f90e760e7c515840d26551df62eb88e300e600bc00d80770af6239c213877d141e24ec4828a411456103404090d904fe29fa473c7650aae1cba3bec57b0bae1d94471872f0a6e1cec3be893112561be427e8955117e2134287840d0aae24a23bec57b0bae1d94471872f0e7601cc03b839f0efa199c47c8a43010209fc86a46678df23d0c333477d8af60e7c39d8a1f0df222fc426877d1ee1238e05e80b900f201d437085a50aed1df62bd88f50212258a333c4fd0a723dc428785570cce042447a840d11e1199e4b1840d12bd0dae39d85d700f201d448f934d06d626ac33389a7133e1be445f884d134a1df47b885850ae615f4473810912a11df639d934d0df222fc426807300ea14e427e86d103ae1444081819f11ce05dc85c46d1a24a16ca333c66711ce0e344d5891f269a1cec0398075133e1be44d286d1034e040c7a18f708da326ac4d28587133e13fc37c858313364a444db4667829e26ac2ad891f269a1cec05e80b900ea167c4d28b350b0e218474c88be86d701f44de85d70cce3be4473814f06d6247a333c7650bae01e403a89a70af219962ba86e10aaa1cba03ec07d13810dae03b807522e609fc4db407d8cca01f42eb866726ce2abc526827f0cfe0cbc039807706d61b4486a817903f6462a368c67f0dea1cec43988ad0e0e3b3452b46679df2199c4d543678da20a96426850e80fb199403e8367054a16a433342a98b0612f2152c5d706ce1c1c37a873b00e601dc47c854711c61c6445687ef10e62cdc15482a521a9199e19786f50e7602f405d80b9004601cc03a838d03e206940cf8e810afa040c4b4833f0fee1d0c1cfc68b12e90d9e2d486f50e7601cc03a934d11ce0e3499f899f117e21340f881a5033e15f408190f280fb199c4cf86650bae455438386f50e7601e4039806900ee01d43428873115a1c642a08a5f065e09fc1b3917322764354908839f073a01f426292e08ccf199437a873b0a8e27043838719115a1a1443946658bae247c498877d11ba0cbc383873b00e600ac00d80750cca24ec48c8117021207ec87f90f902f2425a332c6f500f201dc2a38719115a21cc4aa892b12e222844a086650cce48424b8c07900ea13ec27f8e7f126d1df6383838d1df224ec3be84ff13a615f449b477d8a8e01e403980750e3222b442385110a1e040c0d385831256128c24e90e68baf45541ac8ab512e21df42eb891f12fe273a4e9c07900ea13ec27f8575126d273e1978707126223744e7853d1265273e48c8109131f0cfc3fb88b70e3125fe48f8707071a3be449d89310a8e1c64456884703e201cc03a81a5033e15f40819351126d255633e89409217040c51245d793821c1c4aa80bb005a4ce41ed83cb00e601d44bf819f0bae242a4bfc97f2695242e39d890b0cf246924bfc7070e7602f405d80b9004601d474090c12349175e85f85d706c625fa4aac38b00e601dc16a82cf0d1e4402491c5f111d321ec3f9477d86b22ad44c787070efa22b48cb477d92e2248c4e7915506b22ad44c7895511d20e2c38380bb00e601dc016807510ee4ce4324919711664fdc3c2877d0446274c16a830507960f6c13a85d712fe0d2c878817702f642aa4e9c6770d1e275485d89d28efb2554474838b00f201cc03b82cf05ae0c141e583db0cee42fc4bf89d50efa192433586ba939f0d6455a898f12e2248c4aa934a93970ca419f49559df242a44e782231d0a040c4aa832906821fdc45b89ca9d0b0e2c039807700ea067c0d383db0eb60b524b8c359156a25c4742898e9df30e3403980751df13ea608181a6939749dc2a089ca9d0b1c1c4aa897984560ca49b2833c92e30d6455a915512e225e4016829d00360904742829d234601d403b915f017600b499c83cb25f6431a742c0bb005a4ce414e80af00ee3a147d4902304de0c7c8e74fa9817601cc03b8265215a3f7c7d483cb25f640f4801834b02f2239a742c29d017602bc039807700ea45c485a497981760a74057831f12f125fe03980751d0a175a4bcc27f12f21d7c3a88359156a) (q (ReplayFast.packedGroup 6 0x18c7f8844d1fd12966808844d201526a650f8a7514b518f653c89a90c79287e50d85570a99284e1c48a4290df0d643b2854d10de1cb43878a7514b6284c92180651bde47ba509c5571425282e02080670832207c3c6486f90de030c05f806514b216948f7497b89fa4c1a437c0290032153443785570852040c319853712f6282c51f8a7708221a0452984fd0a26212c422887b10a217bc98b844f20a925ee2ab81030c6613cc5018a110df21a045038f711096212443d897b0be21b1444f497b8466256a437c54d0aae25ec014801910de3f24214864f09e6294c53c8433222921be4bd854d0a6e018c5058a03027a281c0eb886e92f725ec031813d03e215342ab80290032287c3278429215629a250fc54d12f642b42ab80290032296421490ab143d42b6031813d03e215342ab806523d2113c534ca69140525ee2a6855700c625ec501813d03e229a24bdc06500520064856902712f64152856c44320ad3f267e4844f08b6446a7e4cfcb08863f22855c44f08b648ea843c029003217f42144def8c264942544c64b20f1296e52d926708ce41da52dc44f089a421a4fbc68f0ec125ee52c84288a9b29d42a6489d89fa143a2a6c54d00ca006401390812412099413691cb24d22964123454d80ca018c2a6876506b229d48f7872f248645243878a5a8a9b0064013854d113a11d432a8653048e25ec54489f7046602c4060832300c646bc8968a5b8a46296a4efc3291bdd22762a680c101620064013889d048e277c22584652036098c7f7c3232091277e44e89df12b6282c4ca8a110b620ca4119833d0fde3c8e40a8a7f862a0f0a44eca59113a26541298a130e1e285a52cc64f1e4613cc4d4454d80ca15347f78a5914ea481252ccf4f08ea195452c89730a7225aa52cc019004e091c05880c1064601940318a7f226246642918a5894ff0194031826f14fe148c8944e6f87e239ba7f7c06514ea40ca2a6c713018202c403280630032009c7f784750caa091c19190a90a9a3f74812852314fd153685484c71ef6019403180db215644a4291854d10b21852855c06500c609bc01f913100ce148c3c888590a9942a6032902d2007467413791de9fdf280c7bdc065089611948164f4f9e9e282c29d8a529e9f14e42a28a0694b308cc52c4f238c9e195450f49f79e46094c18a89f69e470c544c84a89935a094c544497b929e094c4bd4f0f84c609948264ecd9ee63a66474833c9d0b40c48cf826f23c126a64d4825314f12abe03190811fde148c83b4a7f862a279a53dc655048d296e52d8253134129d606180bf0b49049612a9321024929ae354862e94d323b4084895a94af0ee451e4a4d871e3dea521c57d02ce068a520c583084d28f606080b1064528ae2be8760944b405c1319042944709a413291a8943f26541298a128c7b019431e8433240d285e0328a158bb218b2507d05704ca46ea504d057140b09a490b49d58032009c12349d38eb24c7230ac7911056113c30a49cf8dd61bbc11049af870e0df2187c0d5037205ec2af8dfb061e26ba4e0c3f1088a10da4dbc4ad13670ff424849af81de05ec0ab49ab8136027c4d2c3892525267e2af815a9337038c0c4809a92ff1014378497d85ca09524bac055085525c607e812692d3136c202849292c73b5c499495f82920da22f2c6f70fda1fdc3bd88b70bca1c524aac06303f604fa4a8c73f070a1d824a6c76725992506208893b8b9a17ba49bc6c10d864d3a499c5810b8524c631f893110f617c435f86cd0e2e4c241a049318fe622cc1a086c30e2d24ae0e29102923f3d6c18186a48a171b2c28585f4922b1d743ad81a50346013404f46678bb2199a47fc6050c06015c7a7466f8d2e173c33748f9871e1a4404c82d491eb106c2108036874b00741d245fb91ea17ec4d98915135e23e47b9823312a123e647a88f90bf624544d78681136623fc3b28877112e01f41c585d7017602e41db83e5060a1aea48ac07d136623fc4ee873b071601cc03b868f136e0b544a88679060a1bec44d47f18df61fc22fdcaa313ba0cbc2eb807d11ea23e437e80bb005a4ce439d838b266202f4039802b00ee1c2c12989150d1e1a9c48f82d70672239c30086550bf61bc427d892b0d2e173c78788749257285c494d02723ce11248f4491584a6175c47c8915123f02f405d86a70bae277447a88f9005a4ce48aa80b900ee0edc48f871f12562abc494869723b524ae89a91ff23ea47e434b852314bd24a603a836323da29a4891852322d1247e03b807523b245bc1b191fc922b1d94473872f0aae196247cc8f50176277403e838b0bae02f4039807711f2195c34786a705aa0b5c1828223122924668e891eb0cd647ca48ac0bb005a4ce448a8a9d137a2a9c129869723e524568648717115a22cc3f793f7166e2544935897c91f323d42eb80bd017601e403b88f9242649243538a9b0cd6494a47cc8f50176175c05e86a7017600b499c88f911fe494a44cc879113123fe34b89b691f3094c8f848f58c9223d431985d70c9618ec54e8a150aae217247ac8f50e1e192455a48f58c92175c31988e713ba1cec03e838b00e601dc4de832f0c862a443478aa705ae261c33c82230df61992478c70f11cf1d943964665913e4bac19e436ba28247741a5921480fb27741b5807d129a3be448a85d70cca053c87b807700ea) (ReplayFast.packedGroup 6 0x18c7f485550a6e16dc83b852f0c7a1d9c6fc8df5018202c47f786b71d462ac21a4c14b20ae18f42d4900b01be40246fb880f088202c400c85c30ec2161454490dd0c6641a41a4817502fa3ecc04e869101350d260a5804b01be018c7f481af0c7a16a40768065205a37e46fa805903ba1f4c3d7936d021e0a1427e840906920d44299885310ae228445a82090e3623643b9500980c63fa40d780ed00ca40b406080bf201207743e987d126da4d1c72d9063078a0eb41ae836f0f423fe2804c17d1f6602fc0588025003205d40bb90f30135383e0be8e0e8e47006401382cd048118f682b80631fd2402483a813b201611040148019207216bc82387290e463ec42148a170c79411e0318fe92012436483a503980c63fa480490b920e9402628f853f0a8615345404fcda012110c8054fb19f6241a422c90789f631134221906e941f110c7d847bf8886411a0a5ca0f02961efc82b8fcb888641527dfc2df1f7d3f2603184431fcd1efe0a587bf02723f22527c585018602fc0318029004a1cf43ec83650f1214b42d08a4e9f7f0b9481c4a0f88b6283a7dec5d90c05283e0a5844f0f7e48ec09c911a829711040148019084e283c3df813902953eee03280df200129de848859584d2425227bd0c707bb28f41eac3dd07a9052e0a58fbf09a6283c3df8063089e3eec29684f70b5e04ec7de44f794ee13dc2ca4a7780d601c47ce84ad1f99165653b80631f7606f402c859508f93efe8928fcb08ce447c2208fcb00ca3efc8865125941e04e43df47878f0e1c6a88ec0bf004a0ec41c4816ca01b1fdc1a14a0f8296283c031844f08ba3f8a7e1c7bd0b2b20442ca4a0f941e415a7e0cfc120ae117c91d4fc188a6111482a48c38e0a1c623dfc14b0b0a009c81d87bf223a04d480688c31ef63f04232845b1f864972806c585223a04d4806511d826a16fa87ec269228543de38b9309067d11762968a6488a3114422e90688f7f1efc227846522391efe3df8fcaa07743dc227903a8c5f113c225862e88c3118492e846924bd118622f846124c94066224845508a6498a7b7c45b1edd4036227844b00c640347f685af0a5a294a461c063201641d42d88fe90a3e294a317c8c32105052e317844f02953f1e344823906860ade47485f68297052c7e382b70c5e406423284412482116c87e925ca22b09a49005107860a09a485450ff84ca46ba80cc44f203240ee2329240a0331d8c3b3835a8c5f0adc7e3814b0882009c46190f7207641d47bd907908ae41a4317901b21fa1d9c51e9018a07743dc461844101820194013844b2062420c221906d21f218bc80f90ff0b8e4a7c81d50ff80ca40c43b38a3d207543f687c81350b8d43e601480190afe109a87bd0570896416a879cff921cf0e1c0b550e3a0f21114837503b84c6413280cc2632091401e03282df05ba408a1e3c02900321bfc21442b7a1c6052c15b813920b90ade0a58fc721c6439c22684f30882030405880650b7216d42db8443027212648138de720aa401c86e876120320b9417582df2076414c82182b7078d40662219055088200a400c842709362344032902720be35f480b80df00c63f8c0d784c7018202c402c882f0f9e078c1dc82630646410a2ffc4c700b243cc81f806f05ca20bc3ca865f018602c401480190d1a1a3c2ff809f092640647d8906b0546127c04350f38182009c14a868f0cbd43c606080b1063d05760ae8662a1cf438c0a5813920ad438e0a581392156283e2208065089e283a86ec029003210a434684269f8f42e47e350d9888215627e3cfc709e615345408a3f0a92436486e844320d94376279854d150228fc2a490d900c63fb47e3840711861c6c45688470a2614a452950d9889e3f1e279854d15023f1c51f85492172435e83a845b24b9421e1c789389f8f13cc0a5854d1502009c51f8549210e3f1c7bd50878882019409c9057141f47a423392451afa283a7eac6c3067d3f3e45687ef13953f1e83a8fc11f8718bc1328fc29ef701947bd92029f8711948e44fc188ca119c932414b82963f2c233911f1f92019488684411f7f35f413291069f4300a400c84268297113c0a54a7780ca3f0406080b105d60b7c7e3943b1f85052e7e2814b1f7a04ec3dfc44b1f9d052e0328fc11fa2018c7dd8dc11f8a1efc220805903ae06bc09f90b90b6a16dc7e48a77098e037c6be90871f7e1d8410090d71faa18641768fa11f8e0d2c467814aa1af030c06086a8a1ab173433d85f0a19f176430250c98cbe19742ec8608a18f0304058865f0d1e0c7a636c06d18d918be3008e788c5718bc36f862a9afb00a400c8d7c93ab18044ea50c38c020b0c12250c180d600ec04287990f2a4db44178251023d42f685e915d02f6430a85ec17d02ee42f285fc2c70635048e1a582eb024542ee3488099098142e622090b58a9a1562858c3f7090942b60da92e0a02302fc012816d134a0ec27d0c0c1017e0f141da4a25915a287e3f7833c941328247d1817b1fe528260be81771f4126a611c86890bed2346035807111a23eb4256905890df234c050454d8a9a21bc4d48729143e03040588065144a47a41918a08944b110406080b100ca00a400c844f0886409c82a84290c020c8c5124fd38e5227bc06080b106460c54821844f242d37be855905694f3415c226905e94ef3f4c2268fca94b7)))) (q (q (ReplayFast.packedGroup 6 0x1948f48019004e09947c691ba89c7233c9b443518206050a0cfc4e30116067c18784e513aa0d42272c30f00ca119c90382692459138e045819f061e019409d8e6509c609a490144e380ca117c88a434988b6119c92f430f87b628f213ec0bf0162160c64a419f8116067c0329189088209941369185232a35f422d9190833f067c045844100ca116c233835104fa09a49008d7d240d09f69118d7d2459067e1eb84f30116119c232845b04fa052c0818441018202c40148019033e0f2c18d8a4d084e0d6c92e925f0aaa3f4a0cfc4410296022c0cf845b08ce09f41a4846509c603b452b830e8693203c2208065005200647bd8efb24020d2490344e3901e018c01480191ce6453c8a8915306931ca452084f6861f500c1a5826524aa49646be91c484fb067c0a5810300c604fc29b808b08b6119c204855511ee23ec48684fd0e0a1c5479a88ac833f052c0be81750116203c22080b100ca018c00c845b08ca119c0cf8e73228e44dc857914f22a2454c04e84b30e5213dc87e419f804a05d405f814b0116116c233827d02da05f40cf880f088202c40328019061e3dec77d91e921a64804903872906de027404d84f7096a138c1a4835089c70194407836f1df61ca427b8e4305a10c3e0a580bf02ea0094045845b08ce09f40b6846502fa203c220830f21ca43a48778e3121da1ca41b784f709c50dbe01480190af6109a187c0bf004a05b4045814b020602c40318019013a026c348830f027a15ec407844106de0f1c1ee436f901e3dbc1ee430f861e02c400c809d08b612b41349222861f0dbc05f802502d60d7429784e5061d14be038826924510dbe01282df05d60b9490f92c924190c3e058801901360a740d780ed01ae0164a179369271209a41a8824f06925034906427d82ee05d440780b100ca006474990bd22d245dc8be809d096612d41ee826922e9067e045814b101e110405880190eba1d4c3ac875f04fa170c0cf830f02ea05dc22d852f217a026c165917707ba0d42187c08b04fa1d7c3a985c70b8616141b7838d071e0304058830e8a5f1d740148019223a0e442b587af21d1067e3af875304fa170c2c285c70eba022c0a58103088202fc0148025003201ec0be836f0712067c1d8856b256a116c213817d01ae019403180592402453c92d80ed035e127c26290c086df14dc2aa88f711f6243427e87050a66215c784427d87ae09f40a5810306de067c85e840989e624021b7c75f0eb21d4c3ae808b101e1c8c1a883d506dd09f60458065072209f4869840909c709a486f440980ca434c3af87590eba203c06080b107aa0c6c13282c121950f5e0a5810300c604f213ec14b02fa0e4413e808b007a13cc0d780d7018202c472e8901053a0e34187c31b061e0d4213ec14b00c6451c85784f304f90e4605f80b1004a00640c990e7013509f63ae80c100c6009c0be890107120e3c1498939227a0a84151875f0eb2203c187827d235d0dbe06080b1217d0d4688390ff21510c3e00c8dbe84fb030405883d50635022e0a59057061e022c83a827d20160d442d480631fd206bc076812126da1f4c3de88111bee203c05f80b1004a006406f81dd201205d40be81771f663fe404e809b02da398c348855b0ec216dc83b84c90b210d460318fe90296415c187827d201606bc076812126da1f4c06f84f303ba05d40be8fb301be018c7f481af01da04849638065205a02c402c801901360a741a89041057213cc272904911aa0b7c295435181be018c7f481af01da04849b687d30f6a4e24032902d017e009403782e5040e0284a0684e306ba07740b581771ff10b1e0be82c6869302c400c82bd01350b1e068808484fb022c09d90748117110405f80b10052006451c85450a1a15248348427069209f4045857f03fa0d64540427d80c614dc081813e811743746fb880f01161d841ef92a90ec62982045c0631fd203b4032902d017e00941eb836f02421eec13e808b1ff205ac0c5835d20c60bac1a583a68117018c7f480ed02421ed49c880290032109c24d8065205a02c4036808b1f663d5c04d9073057e0b1c26290491f7e0384970408b80863e5c0bd808b06ba0a741c84349888228e401480190a1a41a4213854500c63fa4076858306920d447d98103201606a4068900886a307cc7a74349888200a400c84270b064374032902d00c63fa46fb880f1eae02648398071098a0f7482482df01c202840d781b52016266c7fc430f8296018c7f480ed00ca40b482b8df7101e040c22080bf016200a401280190c7a0c3c83a851f0a76115c83b906921f20d442e383490eba10248318e5b0f6a4ae429785b51ff244740b5856b070e26ac3d7d2b5084d16d60318fe901da01948168e5b0f6a4ae4297938905d602c400c85b51f6636ac04d82bf20360a748208201184d16d6021817b021d14be0318fe901da05d40cc810f00863eca204c3d7018202fc0c58ff9075a1d740318fe901da37dc40780b100320d741c389ab1f66010c0bd917b021e1ebc3e1418b817e00940c5436f80c63fa405f8025037606d48318ff90317062c1b7816a869343e46fb880f06910d4603185bb027d0d2686e8760861f14dc31e90570296110406180bf016200a401280190aaa04ec1a883490b6a15e42bf858120ee05b42138491013a3fe483490731f66012c18743518c7a) (q (ReplayFast.packedGroup 6 0x11041d9852f089a296c279872909ee2a047f0871b115a1adc43940498246022c024840708923f22024c3d7078a04ec03181230116113c7ec8fe70246018c0328fdd07ae022c0a584c714b613cc06f89d51fb6012410083711fc20b7c1e38f9f072206647eb838f02ee24021e3c4f3029605f4153908708110dc63af87590eba018c3ec83dc83330dc4058806300b200641c8809f01363f5c256819901de3fac7ec83f7035a1de21b8c0c100c6009c037806b00da3f7c7cf8fd7057e0dc414943c5824613941eb808b0766296c22090f9078e018c3ec90dd1afa3f6c1e283dd1fc10f16031806504c63f721d9c44f1f9109f60c4809c831713fc28741238316052c1eb84410052006409d84e504fa0f1c25483cd024601ec1d9875b0ea243e41b784272022160c5048408876712a413e812300f61104187c0290032109c86e84bc8247022c0a583d70316139413e84a9089a131c1e68441078e04ec03281231f7640bc7d3903509e601c42978729061e13dc812430f80ca04ec80081af01da0094187812101424db417090070fa640a40ee817502ee4b247fa430f888214bc032813b20020f1c06180c1017e14b4819830f05c240a42d285b721ba1d8427a83c507650c3e0d780ed018202fc03280590862078c1dc83bb076a40a2091c3d70316139413e84a9079a11041e3813b095643e486e812314b235f41ee8fff04c64012091c44104fa00a400c818b0956109c24d814b0116139425490dd21f212f42aa85a9089a131c1e683c70a6e03b4091842f0a5a14a4276830f0c5e01c4036907f1ff616dc1c887608c5f037c0d780ed00b210c42dac31503c50c3e0a5808b07ae139413e84a901be06bc26383cd08820f1c07680590b6a01c4187843126d21e3c0f181dd069612140bb83bd229a15922dac3dd209513b6045814b01da062c29b827d0952131c22684ab0aaa110409185290a62437487c83c7080e0bac16f82ed011611341e684ed148a16d433c8aa48b6b1aec44b884725b513b638a88ad116622dc423878510321aec34283bd0a1e24b44a689e28247037c0d785a900b2234c530812126da048c05087d305be078c3c1871a8957022c0c5844109e6294c29690b4895309f422080290032109c220827d0052030c1b283c707ae12a425583dd04fa12b422084e501160194276806b1f4e3eac2268fb91afa098c7d244ed84fa12b4254849b031613941eb813b0116052c08180bf004a13b48028fa3098e296407085b5037a06d48078ff30ad644740d4816c8b6b010c032900105be01640a882a713aa3ffa276c27d095a126c0c584e507ae04ec0a580ed011602fc0328059004a06bc2da8fa71f56131c06f84f305be13b4218852d03ba3edc0ba8a090bff15ac0b645b5835e052c02180d109e6383a27ac7590ea61d740588019070e26aa276c1af01ba028222ec2410c110f3606080bf264a02b2187c7b5079a50ba13ec08b09ca09f418787bf05be062c1eb813b1f9a03747d88729035e052c076844100b2117450784ed088613cc0f1843100de000c81f85ff28664322276c4e5061e022c18a87be89c750343f2930a88bb022c272827d061e1efc16f818b07ae04ec7e680dd035e052c076805900d605f421884f303b910c63e987cf26da20bc1e6c43102410c3e272818b07ae04ec045814b08823f347d881af0e52431c8788a3d21920a741dc82c3141e010c0be80d11cf909f603284432055062e045844f031506362968fc3033d062e045844b0296040c031813f07ae022c0a584410886131c83684f504fa063418781bb0316419a187c0ed00b24da403580711f6a41f42568fa0831b030407084ec83171104045844320da063487c81b51ffa062c22e427d81160f5c0a580ed098e0f340329031017e0d2c8338c75061e09f4826430f861e0f5a13ec6b5210906361eb808b09ea052c07684c7079a110c83680c3018202fc058805903fa05d427185b520ce09f41d6835d031a14ac05087c50a5a2abc8bd92b302ce3ff20c6c18d023a13cc529418d87ae022c317844320da052c07684c7079a09f42da80bf016207f427184f503ae380403290311052110402c9369037a06d4279854d1ffa27bc540818d09ee25cc8268263255913d6032903101820b7c276d29f209909f6700882909ea13b406a80e1144e3ed4826827d096a0f722dac0bf01620f340fe84e31c020194818882900b20bac1a581bb0b6a4da427a84ed01c2289c826827d07b9138e035806d1f6a06247fe43cd80ca40c402c83db079a413483382df01c20d2c0dd84e28b6b110486e445da1ba022c70088290ec216ec22e908087af022c0a580630032009c2728fe301da110c2638a7920aa16d40de852d0e46410c1eb804300923eb4861901687af1eec24d87af09ca11040a580631fc603b404584c7088641542da81bd0a5a1c8c821863d0f6a4e441eb8a7900ca409c6f38499018202c402c90dd1afa405c100876f07ee416425484ad07b23eb406a945d010d1eee27284410116110c7d090548f5f1394045844320aa1104468849b1f411c8e0318fe300ca409c16f80e110dd16d61eb84e50b6a40ea31ec3d709ca022c81d814b00c63f8c076819f0b6b41742dc84f3150514be01480190966109a272c44f0115067e0de852d0241022e045819f2156022c0cf84e508ce4912272c19f0116) (ReplayFast.packedGroup 6 0x4afc49d50859866397468e4e418bba3902839c7f720e542062099008a0ff1514208850e934b1cfc4d2507d8cfe22fa83cc4ff20113bf619488a11df941de97590738d860cf282cc53d1ac1412e11c8fd2a093038c04d50478da61b5c313503b84f63a7a81cd1610a2d129e39b84a6a06b21ac455503186521c2c3bd4f138c1618142118f12a0573e8c69b502591d20d0a80dc3890af612340b388d30ae21bac37788c106fa182417d84ad052a06940f780271255406637688c0a023088c302500f9b923dc2806c4fd1e6b3cd44e5500b8a7a152466950098df24caa803c2391f9b3f3493b4a258652289438c41ef811e07bc0d2494183ae0f0a322c6451281401611c883986520cf22dbc50d1219129e209867d0df222fc44f8a5d107221e425382a30b6d234e2be838911a525fe201897ea00740343a15001870a398a7ffc53d0a8e35627fecfed1b193fee11c834296af19ec5ab4b1b8cfe19f458d429991b201e414c838902ce069406480c725de07c41da4ff59e8e1d0a7f9cb9518ce08e47ca4fef9fde1a243438b5a9fdf2e243458d1696af19fc33e8b569fdb151c7f5c1091e9d3f9e47483409fc30c141684fdf8a8e3d3e49b8f4e9fbb14f45f04fdba6121c527ecc7f50fee21343a186c70a2929e653c85149faf1bec7514f439e86145a7cfcf9f1b153f561ad813c9fa71cdc2e6867b1f9f4afc2f84fcd8652289276cc73f1db13f2638786309f874bd42b34fbf806605327dec38b1cc53eee37a86f717f53ee60248a1a9433012450c4fb7a192182a527c705149d3ed6178829a9f6700c4019829b019205327b9c0c5018e3dca7d6c10327c93c563408f149f574d144444fa789fa22127cac329068100a60148f949f4b1bf43b187608f031e0438c4fa38a82349a7d0c7051ad13a7e33d8e9e9f3f14e46b34f97820629327cac0c302993b9e2c188ad108e3b9a7c0c84d10f93dee26d82fd1ee5087e10f82110c093dce14d80350299335e29e854919ad3dbe29e8d5c9edb107c3334f69839203e40b64f4f8e322a2645687ef108e2a2279ad1210a213c6611184070c113c5631f87e09e1322b438d4edf90e6227c45692eb1faa1c5a758c64f0bb23ac2766c10906853b063278fbc9d733d0c28a4eb18e1e189a754d2eb06853a763f6833c9d2f15042a58cc69d0f04247434e9589fe3a6c97b850e9d273cec4564e8783b2272c7c083c29c1f13f47074e838042091a6fdc4fd1bf539f62a385168c7b18f40a24e6586320b62731c6fd1ed13976194839e9c871a5c6a44e4184221822718c4f319dd16f62a885bc9c1f04246fdc7051e3137e67e792769b93213c3fb89ca9b8b108c11f86089b7f1bd437c8bda9b57108c26046758e6e19d24adc04912b535f6178832299b322b438a48ed809223b264ac0491405309e37b8a5c959b19044a04ac183b205fa55fc21705f20a6a55bc6310cad2abe07a8116954b15142a3853919b1297639b867b14b92a262888a798d9e0cfa530c73b1d7129762e6867494b71a046cf47e18fc21c6a52cc5470a722f9252bc5450a8e2f0a529c7371805293e2a08ea294831a0433c8bf8947f18d47664835836e20d24e9c75513a5185606d861492631a044984a2780be4b4a507c0d703b920b606d882c8f7f1a043df47858dda1e122dbc67b0b6d118680c8460933f06e44cf49418cf62502504c1f31ed927be26a92e693ab03546fd49ab85ea4b124cdc0f11f2925f606a8e4092e70b9c61348c985d22322462c03b118923562be88d48953015c25443dd898a0f721e2c1cd078924e60e685fe858f010c163492d8b0642ea486c67b254119be33c866e920318d47b948fb83a631d2142c05d050922a606788a89117001c445489980da01c474b8e9500de3a1ca128e831dbe3a7437286dd113105c639e873f02e200cc99780c7029a072c05648f7817e203c39e80c3149e169c41848d9919e236404f429988f2124c01a84031e2a0a6246cc01f00420a54064849291ab059c2b948d382ce15c437792d091a301b40378eb0919f02d405b8295006a124a44cc6190c622a82157c2af131921be39c8a72855f0abc556485784720ac2339c1f912650abe33b82af0ce63aa44a5868f152d19ce33b87370df63b02157c7370df601c4037867300d601bc94086b5055d204694082ae8f7f08cc9ad47bd911a1fac15747bb85e6097a3d7c031003a091a3c2c37d07060e1c55f4723841e097235bc6ed0c591a963c580668d474c7c033463d9c2a051a317c4db046917be103897c8bc3014c08b45b788264a82297c6790d061a0468b44f78d0a2da21a4c44f069113d6676869719dd13b696882b511811396325864919cd12ae34085f711321aea254c2b50c0209161088244886303542658150885f1bc464584098bc200da1eec3f3093a12121ebc3b7076a0e1496843cd842e29721e3d00304d243fa1e2c4d90ad6168a1d9c3b3156e08cc56043b3845608bc56643918d460324352419980da03c40da877882971a1c2f74123824628fc2a08a388247151c29e8a5281170ca494540498092048c045844f00c6112c7f6404980c6048c1eb808b0092113c09d8fd88093022c22781230116110401480190092109c1d940498296048c03181991f3e05f40eb8049078a040c20483718b0606a20ccc12300c637146e48dc7078a14dc3ec83d70116))) (q (ReplayFast.packedGroup 6 0x353c74b901b227e31025a8cb510d1619f45b44b5199ee19fc5a851fda51a4aaa8fcc5f911824364304801f23231d6c8e54b1b9636464459051cf881a41e28e5c1a3034e038c04f519589fe49fa8bec01f006a109a8afc7390e6e35d289dc5f91182181280dc737227539066728d771c82152483c4ea39d761fdc19e86c90d863a8a740ce810cfa19fc5aa4e819a221a2c5c04e7d8d920cf2720cd13081a339270ac5dd0bb646226d5c3890bf21a343018605083a4b5c8c444f78cf213da671c7390e6e34c25dcc5830d1a02546d54a57a862090419a837a8cbb0ca438383528bf31bb42ee90d88a270e241be837f18960cd48ca442f81820ed210fc21f1786473c5fa421f843e295c2a58bb8843f2ef42a48bd480530e240148167079e137c2c1868d0b4a02f4061848d09ba10bc73f841d083e108c37086eb0dde141c01b92d1079a087c318865c89bf02e485a442f891a12da1e7c68d20362352187c07300f212f2047c4fd201100a6720841f0ab2453421791fd011e00a41e784de8053108c20f841d0b061a341c48c4b07be0dec1bf9185031e00a418744df83e2137c031814489bf07c426f8075017202ec05e8e8089bf108c20e868d07120f7c8c285f925a110be2ce8e41083e2a942ac8423083a45342c1868d07121bfc39f8601085e1da45fb919d2396492c1e783d5189648049178263241110be720841f154a1564211841d229a0e248fe808f03e2137c1e78c4b085e1b8c380837d031e144a625c0750046462a552cce3154a3a5c8fc4513811e040c37d8e41083e101c2898c4b223a36047a184f3199d312e2ce85830d1a1c6445688471cfa312c25e4513811e040c72084071b2e1c6445688471a7a144c367898e89bf108c20e84de8bf33e240a244df8712137c0a280631f12462a26fc3ab1c2a0512047c68d1c82107421183890b0645f404783df23fa453426f83cf06f61bb419a82410c09137e2c1838922bd0f7e10f9194811f0e242c1917d23fa16747208423083e10748a685f90c0247fc1ef83cf034606a4900815f011e3d5c21786e30e2218841bd84df04424652217c5f9085e19728ffce410712160c8fe915f883e15648ff442fa2be46240128509085d457e018850922bd480603283cd201746141bd4221804e088414880ca885f1bfc8af842f258601940608d3b8d5218c2671cd3b2016338a8ffc1f103463e240a05195a32a462269dcd251a76150c66451fd8ed245328ecc075005a4362671cce30a76357a720ce410d1a11742c18f6d0e22476c2c1868d09824764039809522be46228fccd2b0a7e333a8edc029096d47661c486eb0dde14243048163118139063468e4108bb00d401085db08b939068a687690ab2160c34684b70d1a160c260809500e645341c48029029a46248c280c9018e00c4720812706f64b441e7818f02852ede27784f3176d473e29f8be4a3931ce439b8bea973f1c1c3828b9ea38b1c1c75951ab8b0e2f928d1c4d90b4946765f7858717cd4656060829483eb0e2486c81a3034e007c0fa809e8fc31bd43f051918d162f2a8c5c37d06fe01dc8c251898712461401b816321b1461619a8337006d45f603a8073034d45e637d92bca2ef1cdc94c4d818e721cdc6c051758b0e4a4275dc8b71d7545ce36486c31fad45c63828707188945be37d8d7518b21ce494e516187fa124a8afc6ff0e7e0cd42ee86f0a23719e488d511d8cf244728aed15d0cfa19fc5ae515d97261a2c68f4b5b8cf22d6a8a9c685165d45460fa83e8a033180c80c860aa29f08ac19e50b5818a074c9774c4ba24a2db46258d3d0cfe1cdc37d8477216a34d27b6c68d1ed9453637f868d1349431e13d90c6a29305242b3511f8726075c1e04c4b972a447c7f98d4d1b2a43bc37d8da10472312c44f86c50d922c540848341228f1fcc43d87be98974bac424914702120d047b883291895451e41c8ae0a2771ce46c14fa98df6227c45292eb03420d04158807b1f514456194833f21ff0f0c08181d703453fce6ca8ff32276100c78b91149fe7160c6ca911f1a9a0e2487f816711a612342b886ef06fa436401381ef1256068c0818d6f1ee2213c6d087f71fe543fe23b911f21de43fc6ca4e3f820638fa88ad11f21de445288fd11f225a365288fd11f083e38c46ca5143845620e289fc7071fad41e639c9078a27b21cc40a83c2a277125c2be829911a544b62778d20a23f365488f912d1b5238c432a8470a26f04244e58c58a1ff1bec87f512d9a9a44ae7f68b14a253088c2ec91278c66181a88fd11f224b15f446982990d1a406a88fcd952236445288ec6851725445637d9114a2371a145ca511588ee43fe87f8d82885f1cfc01b8335085d44361fe849696b71a0c3428b5aa20f1c1c63350ff8e7222fc430926f1add43f63828fd69263040c4984a1fa50e22b43668a1ea1f31b0c74c50f3809a026a878c2391fe943be5ca86891b4143a62808562a1cf49bc6b850e5847242f286fc737113d4366968837d05f60a52869c6f5253a318a865c6f51d45432638187051ad93ace37a8eb2a18f0e4c1bf50c3a5ba1c62860c103139542fe1158b84a17b1bec7fa50bb8df635148258b6c9c83390414a50b98dc618b23c1c7830e2d42d645f886124de34b24a0c305128142be2808d2aa15349bc5e8493b8e061c146b5487d92760a96152887ca10f) (q (ReplayFast.packedGroup 6 0x144a31cc8bd10da0e7c289cbe9186511762fc90d91182007c01a84270c0d10be2778d0e87bf295c5de88ff07121a345dc851300ea057c31c841f08ba180c1ef86ed1c2a10bc1bd46399772144c33c807520362f4c203863909e6337231cc6fb10e6225c31c84ff20f215146128e5d19d918e66a48ca716da18e46684bd39772160c34691db1c2a180a555cb351a0a46546964a57977a2aac47f4a1780521c3c50b85d907121a342c18bb908461814301830f02be10748c48a57041e31d43144aaba25a1a345dc851300ea2aac71845138d1a0e242894aab883e180c5558e148c7318e45e94bf397be1bbc8d1857497db33ec69a8d4917d311fc3374bdfa5a23d941be4bbd8052195447f86330c9e2ef433c8bdf09e62d3a5efc7370df621cc44b8bd309e632725e9c3130d7613cc27a4bbd805223fc32a8e3096f31bec5de490b82763afa47fc6fb005223fc3b2914d1d02365462e87370e861fdc19490bf06792256435889491ff0e2448585f90df600a45bc8e81195e344c6ca8b850e6e21cc3a188150fee0c4c47f8c5d17870ca441c83c3067e088c0eb81030c0a1d6c0d148ff8caa13ac672421f8bf2087c47f4b7992161bec0148d950e6e19e44398897195e2a0c5c28423062618cc32786bb13371a5c6c84513a032108c20e80bf01820ed428944238b061a341c4901908460c3c6d5490b805205240b3915f12161d948a68e811b2a266c0a486fb117e21845bc499b8df622fc430899a9217059c8af81490df6242c74088bf10c236544cd8b799a2646546bb499b9a5e33cc93f85011a49242e0b3915f0df600a469e8d950cf221cc3a188bf112e1fac43081671772160c346814900ea32bc5418b851aee0c4c70a8e9b08ee242c34b866b1b2249b4327901092171a1434686bb0c6612f4302807b04460aca014c029066a242c5e684ef17e9242e4cd838902aa059c01483351b7e15f458d858514a62d6c5ee890b14a62f742a386d096c70e2426f8915165702dc2d2499b80520cd45f9873717aa36fc5ad899a866b00a419a8d9709de348a19ac15516562c6c2c28029066a0e240b386fb16b615f4543854716c61cdc368890b83ae242c0d14b638a8e0e240b3857d220e319c1948e3f131d2a1e2778cfa866b0e240aa816700522d6c69e86fb0bf2365439b8873113e22b49758c5d15062a1c1948707227e2fa438b833d0a920cd419b86330446339447a8606965700a45958b7916c613bc6514b6380520e240aa816716562de42be84ef22ba1bec5ae8d1f16c630c25cec3b525dd2e0e39b8da896f32cac014915d0df605540b3857d07122e0c6c98cad06261cdc439889f102a4bac88a8c5a96df13642494b638e6e0ca4189887322f2205487f4b55881a4b6a595c38902aa059c2fc857d00521bfc39f8b1b0b0a1da43b08b5516b62d8c1c98b2b16b61bec5b68d4d22ee329a5b1c38902ce137c1bf8077260a4bba5aac38902ce1bec7408a87195e36545c28737062621cc94b881507260f0c97781d7016a2452595c5470df645cc7a78ebb02061fdc8e581a7034601440eb92dd16552c6e0b3857d224a15ca47fc8ff1e3615d20aac02902aa36fc58d8b5517da2f4c8e48cff17bd2d560aa8b5517b600a45e68bf51b7e13fc60091ab25212d5601481551b7e2d548e48b6316de13bc2a38b1b23922e725b7cb1b178e11fc45f886121512d8e58d91c917b2151c94e8ba496ab2f5458d91c9133733fc5f0421fa276406419a833711e90556014815522ba087c37d8d8116f2227c975914318a124ee1949178843f1bec6c0915d117e21846d48d971a4611fc8734155805205545ad821f1276151c4cd8737227e3f5c3828c4293372d6c37d8c4f16ee0ca475d87f7229d182e3a7860a92772d6c37d8ce316c6227c9759143186d087e8af8d2f0df633fc6a841558052087c0aa8bc2844f1dac40e841882ab05542a384ff0e721bec220838916aa22fc44f913f20f2213443092eb115e101c2888103020a042c113893b029217e44cd832716571c6c78c833c9333088c303493b8a8e13fc93f87190e3649d4894893a932f17643034227880e151c1c485e31656089c0a485f924ea3c6438d4227932e26642a38e9b07e6106440e876b044e49d25aac7391e21266e1c491f882ab30ac74087390df62d5467f917116de1bec39c8cff117e218427f927f00da227c97588bd0ff205d41ae899b188a0ca4945833d22f20d5c2ea823700be055267fc7051d8d2d5637d8e810e722d52615ce811ede45ba5aac89f25d62d548a18c2a97d30e2486c801f0df6227c457871722f218cc081919122752f2629e8cfe97872d4439c86fb16da31045dec329113e4bac8a74777966a34a20aac7392522221493f81b90ba603bc0aa421f80521ddc5de821f179a13a45e1421f8eee00a45de821f163647246df8bc909d24a745cd4bc996362e7694e8b9c977b087c5e48bbd17422fd45ea8e9717d11dde01487769e33088c8934f118cee47fc3838f189d2f1034720c7071c811dde74b87771e2245746c28d2319e2473e2a291ce9e232d6c78851ffa3fe1a2c33e8b2e9e3313fc37d83290e3222b43f7884711420cf40c585c91e3147fe617867f16553c462a3901b227e314c2a3913f20f230cc2068c248eef3a5c74087769c833c440c547779c82365a0aac1550f8a1dda74bcd3d16a2) (ReplayFast.packedGroup 6 0x4a4442d8849179e2cd42c181f11732129e0a481a2846f2f9c3868c030b9a19ec4c6898914a61bdc1c4855b02ce297427d86ef25a243645ee827b03fe14e48048c27117a4a2c209840b082a21b41998b570ee61344419848483df08cc592408b83de00a404582371af6346c6d08d6917fa14042c386fb252108de014808b07be07bc80d82370dee129c5af8b950a122dd2253c6f70e861fdc33684a7180608e441c8c66894f1bdc45e885b08fe49bc2538d2c8cdb2f3c11c8839186508de01481ef01160f7c11b8b7a811700a43bb808a8ac70c5432186ba890311dc18986f70e861fac159807b114a21ec4868423880e12e211bc6f720362fbc11c87431e8e314a045c237005207bc80d808b029235a46bd8b3510c222fc1e0c6fb17f908de37b808b029207bc80d823716ea220c5bd42378dee406c44f88bd25d6216c11b8bef166a2f9a11bc2391072314c59a8c4c811700a43bb802903de0f0424d901b19662ff46d08b8d152635a46bd86fb0b0e140445e885b0aca158c2408c630df621cc40a889f25d60c4c386808b10724a641e1866d046e0e646368810878300a45d786f70712160c0f7901b0782108c1c9837d06fe0c9c13d8bb704723ea25dbc6f720362cc45ba8b7b0a021c3404585cd1729108e1c485832036108c5e08815077e075c0d18103176d2f0637b8872977b0acc03d81a4976f2edc11c893b16612ede37b900288471bdc80d8c1b195632a42118cb88783406c1c48c03176a2c945f383130a2621cc42688151732069c0d1807b03ae204486383c09733040c7b88bdc96af17343384b4784662d1a158c23905620a665cc918083df07bc14c46758e7e4c3c86c41ef82ce0e245ab86ef176e0e240b38b570dde43642be81ef06fa4b4413d802709f619d40148573091a24ac0d18103177a19e45e18bc11a8a151429c8cd4978715f40b3857308ee309a5e0c73717fa1bec7828d44977b3fcc60146758cea0a660b3838914ba1bbc9688299176f137c5ef42998afa059c14c857294bb15f40b383891e2e15d426f91a28ceb00a433a87778cf243ba33aca5d00522e343bb8b570712059c3778bdf02ce0e245ab86ef25a209ec8ec86fb0afa42d42b984771fe619d439b86cd04563ea25d7c67b21dd29761c4816716ae1bbc52e8bde975b1cdc84349a9847226a41588b998fd621fa52ec16707122d5c37792d104f647643bb86fb0afa42d42b9847714ba3fca3bbc77700522ff25b1c115012a069a3bbc029071215f42ab8a410dee294c0b38b570dc21bac37792d106fa2f7c13d83cd05f6031c0f386a9034a18c403d8bdd0eee2c94408c31310212d4e2be8167071247645ef81e7216a2d4a5abc167071239fc78b848d09be16925a9c57316a312c40d24b47907223a48c04b1b8e721cdc5bb4a17865208e448ace99230123fe39c87371af1220e9468b349097173c38586970c37094c30d477784862e6458c8bb3175e2ec4129822f0a72467a392c8610a2504ae095812f034519be6118b4d21e22f022fcc41120f1167e23f841303163a544258149110640ec968408f8826023a284c50122e9108e2e683290a0211ea1efcb571fdd0f3e39f90d925a200c401a85092625087e7c085f682ab180c02b8240805300a410f8bdc8053087c5fb815502ce087c014859f229a0f3c3b285850a9a108c32787250caa0f7a2cfc1550712059c2be8b1b09be2fcc58d80290afa1cfc1c48e6302ce137c2d280b703e22452289c73720f911763818fab0cdd0cd626e859e82ab055410f8c0282ab055410f8bee82ab055410f8bf682ab0cd410f845d083e2ee434681550712195480c860300ea38548ce854c88bb087c5ee821f0df213fc5e7919d252110be26c8478866b055410f842f08ba193c10f8335229a1c945fb8bdd07bf0c741c88c03164a2f145da8bff0a8a0c4c34b9232866b11743278633043e2fdc5ad8335175a2f1c5e586f907bd117610f8bf7043e2f7422e868d0b060c3c5e98407043e2fbc2898545223641e2289c21f1789117622e821f179d117610f833517ed10be3b2914d176e2fda19ac4e91789087e1c48335043e285c3b2914d085e059c289885d08b9144e3718a56885f10bc19a821f142e23fc289885d20361d948a6877702922d6c2fc4777a0361bec5a38b511a6222f442d8776968f360c5ad91cf19dd144e80d842f11fe1bec33e88bd0e86216c3fb851308fe49bc5ba9143189910be19a821f142e1d948a6842f1a4121762ab835910b910be3b2914d085e2aae3878a5786b2239a217d01b16b61bec3a187f719f610bc37d84ff2109285e014821f11fe1d948a6865509de13cc66245f98df61d0c3fb83890bf211741939179067a040c11186050c0e1d6c8e5863980a2069a217cb53228630a21efc73710e6225c27783df09e62d1a1efc3130d7613cc34b8cbe843f00a41c48bbd07be15f40b38b1b0b0a137c2a6842317be1bbc371857500f2087c3a78b630e5a04ec39543dfa0362ef447f86fb14ae0f7c50b8b5b0e861fdc217851398a6450c5bd442f8bb21bec80d8b5b117e21843a187f710e620541c484ef186632945af83131786052455543df94ae406c5de88ff0df60f7c5ad88bd10da2fb421786fb16b622fc43087430fee21cc40a838909fe144c68e8b91196e31948ca8313029217e45e145138df622f443686390652)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c9658f2107d9023e5c183891a9e0c8404782211706348c2cf8acc86430e240b392d104f62e0c37b80290b0207cc0d2807b172e204465d408b81160c820afc38902be137a190cda9064200a43b381f909a216046b88d4f09fa2f0c2ae8cf0864336a46b88d4f09fa2e5c65d8b8309a21bdc014858106260c846c2851310e6213443088150a22040c32281490ace120411c8c04864300a42c0838902ce0df4968827b05f62ddc2cd81eb11aa069423b807b0f7a3a7a0fbcb7b19560c4c3b185810aa216f45d781c703ee169c06484dd064248cc34b8d7f120b1c3c5de408b811600a4336c1f9079f1d8c2c085550b8d022e3368777011600a46a683cf0bf233ba045c777011619b21e7c4ff0ab61d8c2c083890b7a2ebc2c281c717be169c0a4818909b2159425c890510bd022e5a984ff0e7200a45e183cf0e1e16040458b4f0e4b07cc5d7408b8dee022c6768cb7175e0c4c211c1d722790f3e5a984ff0ab61bf4014858107120f3c0a4815f084613fc5e18725169d108e3b185810aa216f45d7872b0b4e062431984d9084621f2392c4ff17861d8c37b8bc10b7a16143924bc38822190443e4bc189fe1ce437b8c9d0a2621842b3848104722f125dec7630aa22ede329872a96a71ce45a9870f16da022c6a44b538ab600a437e858107120f3c0a487390dee2db46538d2d0a2614044308567045e1202336c66d07562d4c6c14baf8ec615442e34b5396a62dea5c9c7630aaa3d7a5a9c6f70c86412c5f743ab8712059c1be83a907562dda336c0290712160439f8fa516a61ddc6c185cd00521cfc1c485811f4a2d4c80d86f717de19b444f4b7787124764014816721b24ba401380cb091a166446a43718dee0dc2597c41119852b366a590811a3d1c963928564811f35540478d0c94bb0e2401485810e7e1a4c7d2464587120df488f81a2844313fc857408b8c6a1a5c566402994ba088401486450116362c7ff8d3694bb088401486451b121cdc5be867f0116362c5f890fd1ab11916110808b005219146cf8a5d0a82359252ec029011608843228d9f171231845fc822b1f99191601482210c8a297439b877721a529767ff8fa2949f1bd45274879989e401c5bb45df8dee3aec3fb833d04722c6c52e4409a1f217c214cc5df0811088611082991b29179638385e48533088459786450cf61cdc37b8d3d170a227c975887905312cbe1108bf694bb44fc597490d9d3224321b8c23906520dc2110c64500522e4c5d78221203629745ca8b9998ce43946014a5da036151c37a85cd14ba191c82591c5175129765bd84ff176d08860148baf0c8a2e4c2a386f5044221b64368b948443297427d8029175e19142a387370b9a2e641108bb78dea2c944c48b3084431bd4825822f173e08825ccc6470c892e4e32280291a9a2f7432390ba90db2d5c6014645811600a46d1808b172e022c26886f717061d0c3fb85b7980a401463444d18d1219ec5c942998dee1a2411c8ffb0b6e3a8a11dcc270d12173437b88bd10da19c4268889f10f2191431f829910222eb411d80d513aa104c5b1d3f309f10a6631f829924d917ae2a386f71d4621cc83c85eb1e112d5e11c8ea2959b1a2437b8873117a3f4c44b886d0d760a7c5ab4a93840e138e16e84e28bcb1bdc194877b06ce1794455833d0bd61c524cdc329279d26263838efc920341dc44f488d8a1215d2441c6f71e29088638a92852301022e110808b0052315469b8221011600a45be8d890cfe1cdc37c889f25d6450c5f846658dee1992110c08b1b2a08842e687370116220a444d1470679220e37b8d77170a31746b08bf704720ca428083718e1a36e441c4095812a0dc2368c0791cd914262be81670712123c5b19184844315f40b385cd0cf61cdc37b808b0dfa00a41c482210eca254452e869309f61bac37792e523b20df496890d907560ea413d83cd004e032c24688d509ba3f244cd8b5718ba35845fb8885111108860b3838914ba1bbc8ec837d25a20bec1108b9c846f21e4480422182ce0e2452e86ef25a209ec8ec857d0442022c33d81e7216a06942b9807b08ee3a7c44687eb10ae2e12110cbf70117022c014817506ba08dc110901b077235a46bd8da1171a2ff42c3867f0df622f442d8b350da23512110c23701161d9437e80290712059c2be8a5d12a213ec37586ef0eee1a4c8ec837d11824b4486c92e507560f34110848d11aa13747e48da117fa318c6ce87370df6397211bc237011600a4284838906ba406c37b83b902ea1ddc45e885b1106360c6b78d4d166a161c36848838dee22940d088bd10b6227c3b283b902ea1734441866d06b207c41f68305131213fc955929102921b445ba8d050472160c5de46d1913e212429c8f710da21e840d680df1c5526266968c410a022216194870d1109220e2e686f7114a227c43d866d0b0e2dd4696904b159a18cc42e8cda8cdb355c6298d3506521c347d34509846e022c0148a5d09f61b8437586ef0712059c86c802725a20f341be83ab11821bf43b2857d12a219dc37b869325ca440c24688d509ba3f242848b951ade319c6a68da504720ca4386853909e6172c9458cef0aae3b6a284c6f70e6e1bf43b289510cee0e2444f884906b207c439788e7034614dc31981030a2242ea11bc6f701160e245298be718062ea433d823717de467428088bd113e) (ReplayFast.packedGroup 6 0xcac1b4452794ca28942938a83069215044c586f50e021b7c46188ad0fde211c63689d90e760cac59b88a10446292444e8cff080e17a454ac6770c122a52636c3491506150446188ad108e1a4c2c2898b0dc23c5c4888c6d1ee22922636c109149128964c58a8306921c4c3808a650a8201244618a1b11561fe438889bf06520d5c512806304ca08cc1338a950ca23fc2627ca8300c629247b88103021204f40f8891094eb13f429945df81ae076c9d4806686930d24558436f880e11ba1a4c54d14ea1d942ef871f0aae1a4c36986e114360dbc2b88c6d21ba0d221b7c36f06930d247d845df9f7202fc012801910ba0d6431e8c4f0bbd31d6032852d0a3e2a7c129920298db23dc05f802512a21d841c6816a98a3151c8614c4f83e2045a625c73b06561dea622d0270c32415a621c4fd266e1c5261bc52d117130ae197839506a530a679c88ac95030fc45054a458246291429c8a808c2b131c30a459f8132167a158c57d056119ce3b38672983f1a446e24a098ec628222a8c57d0aa1177634785dc983b1bec7dd490d8e7e24321cfc737073d12ee02e9368897312ec3ad84b89803116c02080669173185422792c71172004c0028e1c97f31be47a14bf38dee4c9a5f6c319062e032a5f5c10927c92fa602a842697b34bb49f24bd385ee4ada5e5c6790d06347a5e3c08d1cc92f0e0398079097d2f0603a80790ae9111e230906d088e420a5decd6f1b2a161c6c14bbb8dc21b8c0804baf871202e405d83b518952e961c681f91ce1125e24b80ac8bbb177411e86049107220c65d4b9da3ca09948294b9b818e11e40564a6184fe2982156c27f05592e669de856097271cec39b8c9896ef1d4c0d44a5d80f229725abc1d306f92d4e2b093bd01592d461ca8ba88aa305942a84b498ec2502c0d24b2f8b4a15ca4eac0570c05011e02389d482ab1bb410981549653072c1d84b2180623a32566c8f7034a06a403a890d01ea4f0402a80ad14bb0ff401b4a23892e176c1fe8608942f03b4090499b85f60a6a143c66b050d243601a80310e7a0ec499180c711ab0d94056488d8df636fa442c52d2159220e64d839518d1111e22390748acf15f428381650ace2dbc2ba45678afa159c2b8849302ca4b0a43cc03d00cd21b634582b28b9b173480b8a232335204611582748f7b08ac59b472583a20512368c0b5016e1ab22e6c5cd04de098c8134693950629c42c38a648cdf292429c8a648ccb417c90d826923e1191604c82a88bf31bec53045df8e421c7c09381428b9b477451190428b7b0ce464545b78b023e92284c50923ba09b4821459f8b0639822b3c57d0add154628385708a27432438b450984d609cc81344df8dea3b1a240c68323490f7e0e983b4879f0c5444d423987523882045c08b0a6e08e401483718b021d9c979423986e2022c3bb83cf04722e5437b87370b9a2db45928b3116f61c1c4cd42398a6e08e21e7c37101161ddc29b8239079e406c5cc43cf879e0f7c31f8549178a285c61243cf8e2614dc11c83ce87bf191c24043cf805216040f9855d0e9e17140af8389267a169c06484d9173a4ad47c4818f1fa90eae66b8ccd0a8634a21b8c77707560dc211cc0290b020e240b383cf17be1bbc1588079173a030411c43cf80520e2426f81eb0b7d0eae014832183e60f3a15bc2b706790ac60b38574847702d405983b483eb136c368408b8eee0ac401481f50ece07e4045858107121cfc2a891070c7e1c5445688470ffa08ec37786db0ec21a4c284856709fe144408183208477441c31f823b20363aca190c76703f216040d1814921ea24ca11dc16707560c820fac08b04760ac4193877703ea159c2ef873907be2c820fac6db005216041c4873f03ea1a4c289876085630ac404543df8dee1a2494e83de8acf21e45f5455197b22da48038c3c847708ec045901b11050f7e5ab8ba485631cdc441423b871200a4045816725a209ec1ef807b0aa205d42d48777056208ec37b886c847718fc39b823b16ea1c1475942b1997218fc5da82b1168915463bb8d4d0c7e2f741588b6c88f71cdc6a6408f88262cba045c08b011e11ea289c0290ece1bbc2c0838902ce3c5c2ba859b0b3216ec03c8493034a2e7401080b5013d14261c4816716a215d211cc6ef047111ee268837197061bdc44f92eb0b6e2e5a0fac6ef005216041c481671e2e15d42cd8079173a0304284408f94ba023c01483890b021cfc7d2867703ee35342b3901b03ea360a11cc167111907d627f81f4811f00a43718b9300520e242c0873f1f4a19dc19383710a26023c0fb847b0aa208e439b83270cc907de2c08724811f2fbc0fb8b7b0472023c11c8737217a307a2a8c4ff0b9a1cdc37b9079113e10445a48885165111ee27f85cd0e6e1bdc2fc8bbb08f62e6a1b8c0290712160439f8fa50cee1b8c2b38b6d1a6a2f743b184810c661cac2a886410b9a1cdc6638c1d0a020dc22b3c0290a270e242c0873f1f4a1bbc0b3857509624cea240cbdd142e31021efc0290b020e2499d41f58dee4024208866e811f1044486408b81162974240808f1b520e246c2859f1a45023e014808b07be2974047876703f20e242c0816703e9120604583df14ba023c5c186f71a56352c67c85cd064205240b38d33044249fc42f8c3f110a2f6a190c0290ece07e42c0838903eb436496881f5034a)) (q (ReplayFast.packedGroup 6 0x29aa645c17903b92fee03b807517f531b603b8075070e0dfa5fdc38506fd2a463218a9097e302f405c85a697c30d8c8314bd3a0f618448164b478d1a3c4a19cc03500660ce257dc68d0c052b2e33d8b469487191c521498b870e262c147900a931700dc0b4918a8e171bfc652450d9c12113c7c14107820e1bf42868be117a114363858acb0a1a1bfc37e898b1ace08cc37f86fd189e359a4c5c1070a8e262a565c6ff0dfa2f4c69543518ad64aca095d31b0c51041e0958351025e36dc08381f30e162b2c2868afb04664b0257ec2331a852b2e083812b03e62bf43858aca97a7349c636840886a304ac0fd86fd06b60d42565cca318691bce38390fb10710d4629b8350820f04ac0fd853702061bf4083835b0285041e09581f30e161bfc37e86f3025e2f445f18be5159614342a481071b6e379c7a584c701b6019c3c5882517a610f25f0ca5917c12c8e5fd822f16452c765f8822f163904ae0958be69343015c6f98428825714dc081813f02563e244d04b7d846608ac5be412b8256322c2868afd15f61c1c119868125492b5e1198c4e8257322c0848537020604fc0a387570eb23e240958ad6994b0b0c12146cd8d9a0cf2645c70b18da322a651c7070e2e22b43f78c6d1071322e5e886ff1a4e1bf42048d2a98eb1bfc37e865e98db1bfc693823317a1314637f8d3704662f52627c6810bee21fc3fb8e7d258110263408408985712b42154bd38d02172c8ab498b8dfe1bf43798d251abe35642868681131635725d6c0db18012bf637e8afc95f71bfc57d8be296af19ec5d64afd97ca1bf4695810915f92cd608c814295f7042457d470b8dfe1bf432486431acd082602582088c371c2c30d4811a7f22042435c86b0fd92b061ca9273077a09ec7f04a958e764a5a538cf3b19b1293e1478380948708cc2044a1f8e72227a50dc68f0c09283e26e8bd293e707345ab49eb80b601740308fe883c316bc0f049e780b6036416e852a93c71d6c3ae81a491ab23541fe80ac93b3151c72049c38e0e465a4e0c4dd278526863ac8757034526760d880df08f9264617e829a931f1c2c1298c2a931718fc5d6496f8c9225ba4c4c22b045e2fea4b7c6430c76366a4b5c0d102fa0b1c70581e48efb1df40654965807e019a4b0c03b0105257e078812092af03c40ab4953871a0692488d3130525242e26c856b136523ae17093328c3f187c37848df82e21aba466c2eb105d21461fb84cd08710da601d8066865f0cbc1b445bd806a00cc2de482382f20114042479d90461e723dcc68f0c051eb63b185c685f3085c17c93388f03112c70c471187fa2dba351c30104bd1a4e1c285710aea13641fe82392315102634986bf08111a4e50f87168cdf1bec4c4424980ae1ee412445ed80ae09222d6c6eb0ae215d42028b6e8923136424844858c321844922443f838205aa044c3f7099a018403881b508fa50bc21f938927221214a06814f0111162610d825c8a6b134c4e04533898e148c4e04527899a0fdc21b444581de06b40ab43d38b5a06cc50743c981f224e21ccc03d0f590dbe1e983c90ec10a160de8de084130fc4222850d082d06663888814830308cc51f4059931601644df40c381ae0a1401e86a280b301641048a65030214dc389813902760d6c54188c3115a211c5248f7102122444024870507720e341b789d91486030c05f85a515061a4c0cc436f918622b4423889d080e13f43f786f50e762cdc4c48cff044608cc2e48a94830314dc0c088c3115a211c6274181937e230c45687ef0e0a0194031832913f620e44c78223020604f40eb81810f01082655880590aae3ee202cc05915060304058806314ca0824558854d1ec627ec19183150cde09468a2852d245508260248a1b14ca2a0c2a088c3115a211c1288a4880b32a0c3378058824715f40b3838912150166091854d00b1048e532812300b3016455841238e1e26fc0248a1b0aae2a7c032806318ea44e202cc12300b2255c104858515061c0436f86e106de279c4c88fcd04461c64456884706523f344c789e30212227447584071e2e270c39d8a4f0cee17b430489f286df2a0c4f5858713cd09461b7889c83030c142e6405980b21c040918181137e0ca44c7810303ae1c4c0318fd483031c0438c88b7103229fa02cc2090b0a2a0c38086e100b223344a79277115a22dc3e387ff103225ac2c585870b1225bc128839307320e544a98f1711be07643c080e1285e4e44293814903022b04021853309365024043453389de2582293c6e30dc215c43af837c84a3094478b857d12a615c4197895e84a34bf446f420995061c0438c88b510e2149c4568847024608244b2871300c609447b8420995061c0429381230e3222d4438853302061c4c03182088a671c6445688471ee2263c194899c8a4f2a0c09187010e3222d4438871300c625ac4d08329131e094608182098b66075c7ea41998e3222ac42888ad0ffa211c37a805914ca29245388f7109fa314439c926f166a042c4c485350a66037c0d783f7099a0524636820904a206621a4c049140d048e1a481230a4d1c463ff85e88a4f149c4c58a8306921c4c1dc870114ca292427e87111f7226fc30684410e32314445688ab108e21447b8889d0a6a14cc08483f1023a131c06f81db26aa10e2636c065206645b40338177283d289608489ca8bd3) (q (ReplayFast.packedGroup 6 0x1b40d581cf21320bac9be93a726f21864641c067001210e22dfc1ff21220fec84481cf21320bac0d581c9211601b40e1908d01be017c7ce844f098e4df49bc85bf190e186464190a6990f10e4132826d07e2423c84b90a51bd6426a641c0c7018a3daa355c1ff21220fec84481cf21320bac0d581c9211601b40e1908d01be017c7ce844f098e4df49bc80c7018a1aaa4f7c4431c2d16fe1fd9089038642340e890a30b5e42842df844b0a3a334a355c43d13de183435590a687f7131c0ff909103560fec84680df190614b485181d3039a426484590c505d60d2c03684ba99070fec84684c701be314645c8f9c87f7131c0ff90910382071c0e28f9d2116428c84c80db0a5a0fea615d31305352cbe06c8f9c83ff3e7405980c52672083c847826f212a0c8c7ce909704de42541ed83cb03fe423257ed339212107fe0ff90a51f3a035c84c81ab018a016c0f482f904be423c8498623213a429c26a869f274e113c4b241ff83fe3e722c6c2b5063d07fe9d08271041e423a08dc217212601bc107908f21122bf417f852d2146074c0ff860d165e163408d909e8b1b085c10c82ff03a616342b583d6965f423c844852d214607fc01680270196136484f8f9d02370fdc030803f265220b4413811b0edd2bf610b9093041e423c016802705d2429c57e8e03214614b484e4afd85d2429c16e9095165e2bf25f8c1cf024d2f86291811f214206bc09d908c97a7136485143f3898a0fcc2434a918776078a12ac2f3212a04961808a90802306ec02e834b001e4df49cf93b100220952007c00d001e0492597cf9d0c4609c48524afd956a4274073908d1f3a06bc037805b019a113c45c852d12ca428c3c593a7105e1a7c17490991c0e429a55ac4c7213923ee1e588fa954f0ad418e4a9d83620b84417469f80de0b9c9be44d78d3e078a12bc2570432085c10782cf070e0dec71782170062423414e909306ba07fc26380df09ae429c1748a9c89af085c10782cf211e135c85282711f392a8e1e59096953b0184037940d271250bc0d78a9b824e422254cc3db212d2a4635a90a694d7424c780908a94af09a47ce49f993f2425a528c26f211d27e6097908d035a3e24845461d8c4218724f6c443089e41b24eeccb7192e0e5463249d798c632cc1ca8c928f631bfc3d849cd98fe22c24dec0570855269e0679348930f013408b48e380a21bfc471494780aa045a471c3fd18551e1637e88e30f0a14e42a08bda8f0b238c37e878518a1238e37f86fd11c6314429e82331b15238e37f86fd0a72150457e48d78a7a33523c2c53d17e91dfe37e835b1eb11ade06d896518023b42356c013086d099e13391c123e2099482f42678d5a09b413390168d5b466c13890268ccb155439545098a1219922d1c5a304b6032a31ac0ff02d517b66208c83072a329a2ebcc87189a0e5465445778aaa167226fc429006a17b21c1c01f006a10a218dc70509bd0a0e27e853d0a210a06084917880471924011425b817a02e403c8075165d034e03980770e9e1d4c16b40898d224a5203fd3390c5101f637186ed0c4d01a63429298804701f455a8023017202f405780bb0efa01fc00d802d076a01a4636831b011101a605d80b9004602f4057877d0c6601a45f888e30c7629ac551406984e609b401180b9017a02bc05d877d00fe01e401680750c6601a42bb927d0d5a2a8c8ac91e30c1e477a034c07f004602e405e80af01761df413680d3076a01e403b807500d2458c8ea91d30abe27344f68395134d01a603f8023017202f405780bb0efa09b4069915500ea0ed473b805b00f201cc034825b22d645a4859912322ce133c22a80cf0a5a0b9c3bf852684b7455403f80bb01720ed41368023017a02bc3be807913ba47dc89a91f50abe14b452840d3817602e41da807700ea475c8fd89dd22d901fe319807f0bae23c42fd407f804602e405e80af017618cc3be801b00ee00b403a8bfb07ae1b8c47383cb00fe0226120826d04e609c48cc407f80e6006c03b802d059e01fc123407d8c662a6403e933500fa01dc03a8633011217ec636838107962a6c37188e7153902268ac807c80ff01cc03b868f152101f603f807d017602e403b80750c660ed41eb8a9b0dc6295c54e407f80fa02ec0168633267202ec05c807700ea1adc1eb407d8c6a01e4039806900ee01d4319807d17a6235c4de8aa713f2096c1c1915513ae2f841ca8ff7207a3ebc83290451fca0a0413f828301a613341fb81b501e20224295877908fe1f1403f8156870702ec03b807506fe1e143ae8ca284b718d4553873713f226f405d8077005a01d43198a9d04b6329465689d707060dfc63689870dda1d744a386050cfe088c7fa4cad97c20e543099028994b37d43098dd897a718d46528aa3153702ec05e86ad005a096c54d8bd2994b02f405d86a91d612f8603b807520822f847fc4a9b8c262a6a651c1e9219d01f6039807717f601f4347838b05a92a660578023017202f405d877d0c571aa43154a91870e0b5231ac63515211ade37186b68f0b18ac03b807507061e1485c4635817a02ec05c8023015e1df454c863314d618d2471c07900ea1b8447185790ae92a663878635954618d454c4a9b817602f43558a9a93bb0d8c4ee4a9b817600b412d8079205e01dc65190370c1e2a6a651d0230cd640da535c0bd0176) (ReplayFast.packedGroup 6 0x424454c908d01ae02a485384dd09b60964851909f26f201c4513828595464262054cf9d05da09948479097056a0f2c8498c9707f620b405442599f3a136c12c425785121d7c3ad820385f2503c16b40a7a13a032418f84c301923e7402d800f03920a74142875d06460aec1629093211e01bc10182652122425c94f83cb211a06a484c80d703620b9c9f487bb18121f9412b8973014d0a1606483231c2638441ea909682d305a484c424f83d24244306909d0c320e4485341e98c1a1eea0b4c3d12119056e178858c81fb0b8c9be40a997a6427a053c16b21150286263844305a501f60d88a90805706cc96f401183d22942007c033213a01f4845800f0986134c26683512145003e0b490a702b6424400790a3004a00ac008908d141e1aaa008c01102d2429c07e81ff049e02a484480a701d606bc050416983fe093c84e80a9211205a4628908c82d300441429095049e02a4844815b212207fc053909d0c3205a2142c15b04010046127815b212242740549089014e07fc14290a70c3200441459098850b093c0ad90910152422405380eb06060bf484c909303760d2c406424f83fe427405490890a4642840ad9091001e428c03e908b01d6093c0d7811d211a16e41428f9d04aa429c84f861907ee22c441592c717c2425a127c15b212211f484c824f05170bd4355424f851602a4844815b21220db484b847d213201f4845805d014e0724a179389049e295c84a83cb1e020eb4849835d281a0a7418e447d815242240ad909106960db60549089014e03ac25d828b801e428c03e908b006601c484f84d905150d4684f828b8ad60532142c4dd07c5095626c8350801f003c848815b8062095499c400f81524224007834b050a4262007d09d02b6429c30c80a9211206f429680a701d607fc007939e850b0a148468a57212a427403e908b0152422405380eb212e0f2c780909300de0a2c06b8f9c851706f429680a0850b295c84a909d02b6429c30c836d213a02a484480eb05e20bd4849909906960a2c142436d83fe42740ad90a70c32295c84a80a9211214b405381698022426484b83cb27f9056e52b9095015242240de909d0a5a029c07582f703fe028407ec07d211600cc018806f00e2424c84f84db053605a40a6407d80fa056c84a407d81fa429c03e9091015242240da806d213a029c07581ff098e425c44284bb21460d2c47d909882b701f410040fd80fa4244054908902b611f484a8b2f01fa3e741a5836d213111f60ad807d212202a484482f521320d2c0ff80fc82b707fc03e90910d5602a4844807d212203f484b834b2132427426a81b5014e01b402e847d287e50bc9a3861901d600cc0e483cb075a0d740ad855b1f3a0c8c05b814d04b34ca484f40fda13a135412c407d80fa00c412e407d80624d7484c807d214a188c07e42598152422403681b501d6029c25d40fda13a429c26a80a9211206d4036805d014e03ac0198031039203f484a8b2f26720be4a1780c921264d1c1b1815b0ab6053484f899f0b4e428a03ec0a9029218cc03e830104b101f65dd807d0c4e1bac080436d85ea1652145d3210bdd03f61798258815302a407e90a705ee4254180820194ae424207ec28b015203f484a82f32122017c07c908b040201b40538cc7285e425c7ce80d7190d0a2e07c908b015203f484a82f521320bc4849836305e6424410382010192029c075803327124d1c145815b0cd6156c0a6909e81fb295c8488f9d006203ec07e8e131c2209cc852825d0c4a187a100c0a9019203e48458025005606b40db908d213226ac17f8a771f3902a601580250392080406580a9213209648488f9d04d2425c84a83cb0475080605b80a9213209648488a57212a2a8c19140a981f2422c07d80eb00620e4c100836d0f8a187426e84db0152428a30ec20104b2424407e80fb1c2638443b9861d214a09b47ce47738d4e0802054d09f133e0d8c054436d83fe03e484581b704b2424402f806d014e2ad4295420183fe0802054c0a92125080685380f9211606dc1c982592122017c07d80310152424c103820112e60a747ce82651642423a100c06d014e4e24663942e81530a6c4d78294814f0b6c018933900660074012802b21220bac16f82e5213242548498f9d014e46141bb836d09da099484740a7a1220b7c84a81c900560b6c05382eb2132009406582e5212600c444983190759029e84882eb21320b6c0e483b705da429c26d909f213a0fdc26e90a3004a0b9484982df212a0bac84c80a9014e03ac019801d00560d748c2837706da422c4cf87c309da423c1008773007e3e72663c4d52139330e0ff8cad80ce113c84e4ca589960bbc9be4ca380be424c037878b105e425c64bd099037642240d88c87825e4232475c3bb11d51aae52b90948b7f035c03343fb87f606fc0d99099211a2a8c71943fb89aa0ba403785bf0d5618641fd46ab80de0ba426a806103fe11f4a1f882f0f16113c4e645bf80c207fc23e943f105e1e2c227860d13990a1e174828687f71eec84841c9839242720ffc0db1f3907260ff909100be06ac06380c5098e0fec84481cf039207440e190992116428c84682eb00da037c9be93791f3a113c35585bf0a3a428464390a71ed610e413683f1214a11ac84d4c879f3a113c0ff909100be0fec84481c3211a037c26381c92116)))) (q (q (ReplayFast.packedGroup 6 0x1b7c3034b7d893e22a2007d251248a134c922918f2296003c82f4b0d961a3fac6a04b1d96fa2c72272c64309c9331e00580ac995b110c656402b8b5e00aa26ac4d50879330e1c3837a95331c1454c4cad87e2018426a937a993b1cf437885078a0e3272651c1f30b020b9264ec505006d04063758100992f485c29191409917010c0bd927085570aac05644b3896639ea643c04f048d31de39d8c9a98a3136c2494ae780da31da31ac51f12bd00ae26280df005636ca1bac1cb06ea18d2566cacd15cd310e85b8714986f0e141bd41ef845e07ba242d253090a47c25f3cbe70a7a2f72600c06f05ba4df25f0d3f904f10d960e684d90f1200cc1b244d189a22e2c33f8d9e97b31a045e342b78466190c15b4bd38d0622f20ccc14903312f1e32185f0977744849a84baf872a38ec4c74b578dee2d5a5bbc6f51dbd0efe32890ce833306641df414186b60502597c679180505fe00c8025165d053e0a7810902fd2d46571810918812cbe08b8142959b2b345754b21a5b2251a14ccb5117550406080829895fb0c5465d432f872a0cba566c39515c52456195823312292ad633c8cf682ff2f640bf42cf85360b3a554c2eb05ce4742553cd451ffa2c3a551c6e30db61ba43778c2a953703ec5f84a998e0e3132548c70d18d125860d68960895301042544a77871a4542156c67f0559279e03789e69047034441145678062159a538c38d178d28f639f8a3c8117178c0454a6b84d24b52530c4cd21610fce24e83f2815315fc05449ef898e27ba513c2bd26010da606783688a6b147429a444582ee1112017c02f144d07060c381c094af1b74372862d07210d9e37c8366922b19ec48a45eb8e7217aa528c6f91fb121f633d887c8acf00742b34a3d8e962b324d4c6891351215e3448856944f006c5d7455d8afe157250ac0e31cf509f6071827c941f014c981496181a2322a4afc1b512bd06461508960824b073407a819102490bf617e8eaa93db283c22589ec941f435c22b846520d127e617f825e93ef104c2a38a7093e73a4c38d49af89fa3b9a4cfc02912e71a444d249518bc6195a47dc6f510e51f063878eb1142a1f0486748c98ca623c245cc5d9142a4c343134893a5121c5a253c103094d22163488ed890971a1444f480d8dfe27da0bfc10902fd1f966d386971b5112fe2bd868d091e107425f477d994e0424575477381024a0415946ab80aa10a2351c2f904be0bfc1bd46458c76212a312c233204a1efa30fc6f91e09187638385f38dea2aa22f8c2330df622943a1887b0fee1b342f845ef8a82230a12cc53904b10ede2d38167076d165626388b88b1b06bc0ee42b786560ada2b4c6230d4512e6260857b029a12e2267c76712a112ee1ca8c9c8953117c1e993a90b7d12262679224809b069402681a288fb014c02781a6846b08d46eb837a87f71a1c33e8da086db03d40b641c181ea07040b64351809a0272054c6d30dba02a2169c23305a60d0a19ec70d0c8e14f462142e5871e068a169c8e90be50b163408a42853f01e426c92b082b7056c87090cd053e436a15dc6811b190ac637d8a60855727047ad428b85560a263cf833c850f1a3c30442578712095a142c53d04b109860898a4c84b313f4209850e84af3c5c15889f3234509560e985a4849f1ce437c91fc84031a4432241ff899206fc41741c986064aea0b4c4ad221903f606e80fc82b7056c90782a32365056e15382a1234d046e3a88b768157037c724401180a22972007c0d7186d00362569318800b00147ce800d21220b7c17582e504ca425484c9093211e425c1e58aa6801b0014055800d21320b840b49094801b0014055800e800b2ad400680052122003e00790890022033405a8f9d2672097c988908f04de4254073908d213a046c45c4005801a003c8448011019a3e7402d8269212a425c07383cb211a06bc0e4882f26fa1e2c9bc815b0012001425d8253116242720e4c06f00da29aa0adc011019a32b47ce400d801e422400880cd1f3a016c84c81bb02b642540e49091069609b413290a5001a423a0e4c15b212a42640b4cf9d281e423c01f8011001e42240dd80cd00b60be4849869f274e330a0adcf9d04de09a40ad908f041e42420adc011016a3e741348afc814f16e412a400d801a20bc25d878b000a32b2006c011001e42240668f9d00de0034849811f09524b1c84d87911801003e00781c9024d00460538011040104962b4816c8023029c09280a700223e72053c0a7212902a6348894c814f029c84e824f039202a484f815b212601dc244931b2122095c03190891f3a05a441682eb050905a60d781bb02d1056e84e824f1f3a02a484f81ff04b24244172815b105a27e48444259814e072403282f30ef907fe054909f213a07fc7c7909083ff093c7ce9329104e4e2410382e5105a098484b90a7192e0a1c17a945c815342742638f9d03fe029c02d800f039201e498d90910152095c849832304c2425c17a90a72132325c34f93b111920d2c54d4257839228f424440a9814e072403c931b2122427412780a9214e0bdc06580632112056c729909282b7131c7ce81ff00b6425c1e59099192e0d2c34f93b10bdd02a62638f9d089e07fc127805b05da0994847909707b60f2c84690990362056c8498ca30d3e4de464140a7a13a032405383230512130c1278f9d04ae) (q (ReplayFast.packedGroup 6 0x22d4438913f0bd61cec0a5831b867a31f2142c9d90e0e192438b88b510e222b44238d33050a151c4fb8a8d1aca3dc408188ff0a5e0c6a142cd5d050a362247fca7b067a23fa4eccd331a7213bc67b48d79a6632e2337c54709fe27642d9c66f080e17243044333a6a2062c08185b2802b0ccc19880148507211c38386f509fa0a0c45083330219150e06d8066873734945e8854117a90d562a188d6823b0e6c08e83548b8f19e443941418b0207cc2a981411f12068c3a985c68f0719243c19143167134fe1198838989719e462547838e0e20e43c182630cb934de1288059082d34ce33c8ccf8e6e4d7a645c2d71f6a0b62636c92d132a0802625c7370fc12c66119822f1631052e3248d751af2052c68548e5818a239246ec6fb1895056e46e815a8297151c0a548ed8b0623b25e0c0d519152a463828a908323033c0c8478181be1e020f0c0df03c1165606b859492b7176c4ad45678066159a51ec7491479176e2ed8cce95470dcc5514a9d835a3a240d793151cd11a4e5e086928ccb1d8c33247c18c9e1f0206ec0dd153902ae0d980aa8f03131c3c041e1836607823f8c73b0fe1262e636898a98c31a0433c8c6096730e5459c49b98dc226e2697c09700aa1302696ca990be5228e0fc8581174a03d44a945b3880e228a19ec57d14260cf40eb80930b6616140ad4d2b8e9e1d4c1684d2783a6054a192c2c3064934360a28d0d17e1223e2a98767111d179629e84fd0bc915763b381fb0ab934962a38fdc9a3f2f8c1418bd69a1b051c0798144992332442a3905899ff3ffc8154cfb89fe4d5a61dcc570a8e30ea679cc5d0a8e3102360c73718cd19fe33f86c099cf19e43428b4c8cff1b1c28742b18cfe0ac22a1c5430a92349a09cc13702720f9a66cc73b0e6e2ce266bc38f1019333e20e8afa956b1a0c55a4ccb809e014c0d44b598d0a1a0c5ac4cc98b021d9c9714cbd8a0e15ba64ec68f12992e3e33c8685171d325639b8da488db107c23648b9a19e1d6c3a788b90b852d1e5a380ac9793151c5e44c919a7a150469641558dda05543024c6b816e031c0fe4bf39f5a324a5f6c5790ec12e666b18d871ee234fa53dc73b14f52cae0598b2a968f05745cc4ab18ade1d5c3784a9f85a2321c16a477380ae11c2345c68b0ee52a3e3418a1e95071cdc6d04a7b8e6e32421dac3b5197929a608189cb1805235e46b8cca94cb15fc2e34a5d871e292604c8583034929161628bc49147160c45144bb948a304452284bb18d5291663d83951849286605a92a29423397c1f34a0f8b961892503d141225e09bc7f149ff8762254a4a0c8391396088c0818a4d1282094220bc38f082d1ece3d982d093731bac31849b58e0a17ca00cc0191939141e00c85068203006408049b18032283a14fc019053d004600c8010839300640e4498b8032262a4d6c0191de9168e00c85a2935700645f6469380321a4a4cac01914b908e600c8238930700648c249638032462a4adc019168d23d600c88f492570064495495580324ada4a7c0192205250e00c89aa92630064747492780323b5a48dc0191c05032e00c80ca806f006401b48f783b229fa211c89f25d620e44e58223020609445268305084523b6442808a91cb00640638962877b0ef413d830511f11b0680486c121951afe3488fbc8297104c4fb86bf0d820a940a548d38466172c19490311d39228e1c780990b3e069c23b91488a9b1a041a08bc6882f1a4404c82d6876b13bc66443498a8e1f821a0c73719dd023e667808f19cd0cf61c48f2883cb2fcc44b417f8c76094c786415b8032234c78b828f0a0d019639c928e80b3039c6be401980ca00641ac801902fe0162060c3f1082d02c627e861e80c749048f68619249d01263b3838d270d006600c8a1900c600641da8049192a281c46188ad108e1fbc024806503f61d9c47b895b132a3fac8a188ed124e0e342c0880d14220a1419e8f9713fd018e00c806500c62a0c0608a450ab201242f78c95115a13f44238511020602c409f40c180320d22058c1f114d1009e2638e6e804b098c6ed401980b20d044dc802511ca00644d689b9129e07941198930803301942c0838d0c921d9c47b80c10162006401386ff0ec21a3c346831f1236027c4da829506222e942a688a3136219440ad402582ea009400c811703cb01942a9895483bf079405281de86830d0445689c315610d06032855312aa006401281170b020e34081876711ee1fbc524898306520d048a18233128620345474a4980ca2554081884714920a0c53249fb89fa0d9a0bfc55502fd26fe8f1826520a121de26384368a9b1c0c2a646cd90ee1fbc36687be80cb01947dc454d8cf21a5c449406580ca2922128c38f04a101964fd806484a3026434882d8817f0e3c34785b680cb29944df80bf018202c4032806306460d6c2ab8251120a153454f82532262148c8ef454d80ca0064013904d23c2099413691b114f648c2128c0631506153429c82509473029403349fb862a27ea4fbc68713ed280e0d981dc82ff018c0a281f302fd0ed61da85490a8628e21daca070a7a280a1b5c70f0e5d02fe06080b1064627ec05f806500c60ed44df831506d518e602a863892231bc41bc891095470bec5514cd5a3521ca48d84cd3883e2bea44aca51067e1b243678eb88c17191444a86ba8c0f195430586550e56) (ReplayFast.packedGroup 6 0x465c45587f9115a211c20d84ff03e21454081813f02320d5c1298d5a84b701241d482870bb2172432487070e2a22cc44088ad0fba034c3478349071e406c12d8ab50c36235c13d8fe11125096e32487070e2a22b437a8bc9065201241d482870b9222842ec80d309fe096c6858a2f1a11106e6ba8a2f1ae50ea6069870707520f5e55a8ce323490ea620380d30c921c1c38a88ad108e22740c58cfd080e19243838715115a211c28786c70901096e3838480824702b41c9865d09324eac9a9856081a701241a487070c921c4c37a8717115e048c00a80d31726227c33c86831a41056e3418c7c81a715f43478a71071e1624069816702b63edc8be86390a0e1a4a091c3490afa1cf434786ff129a0052024cbc90e0e25e40248cd916b64d7a024c34900520054024853706e1012637f8349002a00a439f8cc900922d6c5e48649173a2c6c89f4049805207e42c0838d02ce278c0268f850092048c1b8415b8afa159c12d81670b5a0a1c210841b11ea056c4c58983051e074c1d483d688ff094c6a4445d821224dc54487148693192446a840b06921b0422e85f30e0a30d222ec6c108161174324847f15732e7c2f9447f82122dda22ec6c10816192437a8ae1158e2b5422e8ab9113e17cc115907688bb005437f838b0d1e2a3456c847f15a6117456f4ad38d1e0efc2758ad2869323542058649069230f439b8282881719e4205434995b623543248af31742294c1a44af382123fb45bb873718b12b6e46a8ad509de2b6a46ac6490dea1c1c38b88af11aa2ad423d889e91ab19243838717115a1fbc5e48a2515e62f2432487070e2e22b43f78a25002a2bd43b388af06521bfc37a914f199e2b0c1c5868f11aa287c5804af58c921c1c57a8ab508f617ca57ac6490e0e1c5c45687ef1792289457a8af38cf21a0c5794af5979219243838717115a1fbc5128af5179219243838717115a1fbc51288af0dea437c2778b069793300c33c86490e0e294c2f94bbd9896300a4cbc651132d2e763838fdb22852d0e8de905b04de486259cc10915c510c62a4847b0c3a31020a3c2ed0861050e0a381430386049a338c46b0ab1186e46b8ab50ce230f430d8d46958328bc5984a8d8ece235253dc67922a529a62a4818a94bf2e748db456d8ada080245bc315116d284e3428a1294b7190c6a14325809e0c92519c4ff11411c0e3f087030be522de1888b4282031bb4080422f845e22da517c9c3206a1912515cf9f1a85284e188889293ef19e452d4237846e227a207c01f0135023e207808e93b335bc29e8d4c8e071c0c3838c3a931f1c9431e49418e6a1a5c5de48ff8e7a28aa285c8a517f2402443d850a8033008401a8079003211e246bce431a991cd639a8d90881f103c6a1840d08223462207c40f082233e246ac73d17d922de37b8fce90db50446bd47d98d2e367239acd7f0b0e35b22f5cd971b0a161c6b844618e921cf43a380ad11aa1cd2228c1ad035e1abc98a87d8810302044364447888e118422885ea8c2722dc813436b8eca0daa224cfc10891184646b86110c26491a46bd1e90c1e47ca45bc44f23d122d6604935d07d121c67428f0f203e09a48d8480b8a5a165226fc60109bd0a8e8cd90d1054647423c1cd0d07cd1cd626084788d974074810866b202519fe18193ba800b00f401d80048cdf035c0f14667a07e41c4335906a8bd7118487145e79016110c40744598bce119c22c90548bcf417c22d923e8b6716cc6f74449889248f22f2c64f11e116ce8558fca8893416c224924082a70fb41f3815305ea395a2c4c73d0afa203220ac165006d102e3418c2e867b1a142f94015867a005463343ab8cf215243f0433d8c921cdc33c8d2c865f0c44156431b95321c5a141ccf30fc100566998c030c921bcc1158d3318060ca43248707002a43dc1418ac302122da2141cd331806005414187070c920c6c38b88ad11561fbc3fc87830e0e192419490f7020607cc509901b2236187218dcb41050b1c1c4bc4283850634cc00a8c030e0e192438b88ad0fde22ac3fc878322862d02141cd33002a300c38386490e2e22b43f7802922862e045618fed16d1052e03b807322b5005600a8d330e0e1924601832921ee4edc58a41418d96145200acd330e0e192446b8717115a22dc3f78819002a250460140159a66348434180151a66235c38386490e2e22b43f78a6919461c1c3248717115a1ffc0a4832f1a661fbc5348847115e1c4c37a81410756287c0a5867f0c3a10341a0414b9902059c69840159a66235c38386490e2e22b43f78a69116a21c44ec8015029634445198bc905061ce439d831b1a15052e341814a85071a3c38386490e2e22b43f78a69116e206445a8871108e1ffc1c7854718061bcc1118ac10cde0a0c6428d5314be0cf2141c4fd0b6622720a5c9d9002a1a3c38388d70c921c5c45587f9115a211c699814b1aba2d5429e889d19c2101c3338c031b1e1bcc89f898f0446457c64686090afa059c2d6414b8d1e1bfc38386490e2e22b44238d330e26151c60186f3227e19fc1118735080e182437586df0bb216241ad8ef104ca37a200ac9d90e0e192438b88ad108e05d469986f5050a28c468b8d03179228bc27e889d082a102c0a587410bce179414180151141052e38386490e2e22b44238d111ee2040c6018d111466345c38386490e2e))) (q (ReplayFast.packedGroup 6 0x2c3a48601096e044c0b293770ac2237c1a3848306be203c3f48363098e2a4a0b2c3450415044e793869880171d2430084b71e4e05c444c81131eb6002c10693a51e623a9454e8f2d1dd6186406f8cac82c711443ed41138e7a0c0c0fa40958d1e1d24300873d018e0254019814d096d025634787490c022f0c03a874b0e7a237404a8f270226058c1f481d3086a170c7b6891f128236b20b1c6011e4e044c06380b3018a1d245e1817111321cfc0b18165038a391c46f83470ac2120c41887db077631ba0e2c17102ca1cfc1d781d482cb1cf42ce4163818a1d2439f849b0b52170c0e88e2d101e158424189eb0bce1f6c1af84c701ba36ca089c3ef0936071c0e28495101e237c1a38561090620c42f380e106c61db429240958c021d2434784c080eb1bfc1c780990226293452480f500ea25cc04482830e022ca4063846080eb044c526838f149203d403a8417047e058a03ac1650e8a044c526838f149203d403a80990dfe025446e841d097e167c4bf83791ee63e6a04ac113149a0e3c52480f500ea025412881e7177226b4143841d006e0a3c10041e784a20bc41c78113149205943a286ff02ce15b46154165822629341c78a4901ea01d404a86df183e05940f3895b050e1c7420e8037051e085c748801511060d6c52f4201a8020ec20f3c165022629341c78a4901ea01d404c88dd083a12fc2cf81e71ee60ec20f3c113149a0e3c52480f51222059636f8c1f022629341c78a4901ea105c0b1c23d18d9044e04a80990b060e3c34781e7177224b4154830f083a044c0d38d37047a23740b1816504023ecc06493fd11f1044e347892d083a160c1878113012a237469b42018c8e12fc20a4095812a0984300892c82c31cfc7b98788812b08042c186ff01320e3c347841704a207c45268a4901ea02544d68609083e107451e803719921afc1ea828f02c20ec47b982a882c305842ac863c84c30984100c079040109860f88260894f0a3c04543bd8df61cec3418bd31a0e1d0c9cc81d7094d06660cc810327ca1fb43f79399102a0ef46ff41998b0602641c78a4d034e075c0cc48958df22252253c7f7094d0ea634283a8828321340a043a9a28608ac3f981a1075125e606b8ddc92a31bfc30487470de11ace30084248d5f19e43418cc08d432f341158b5c8c5315ac24843c18dee0f022b4c24309323b8225dcccb0481126624c8989171512661198b22886b10d40108033006a12ec24c815c897710d45a98021006600d424cc9950bcd10d601a8629086a15a460486a0886b12643a5873d0e8a1cfc01980350fd21acc33f899127c23e2c24180ad068e1e240fa84bb0d5e0bdc1f48363025e10d460346b38dca1b74105863109e918a637286dd0f4a1acc52b820b0c5213d2359cc092672158418086b30415240637a8901234924de0e9894e92230a3c5dc8c6c91ff1d0c83985f28e5b1c3c39648118c760c44129881122850f3e31d83ce8f3f0c443cf47bd8c92284a3cfc22b055b0ab43cf87bc847708ec71348f5889e0012472c31506222cfa46ec23f047a00da002c00500cd23560308071099a4df2469c4a31043110c3cc882126f20fc405084190c1a254245ccb19176208ac59f48b396ca08ac5eb486d8bd60b144368d68846f1a0411b48ab8d062942451c6fb200521ae322886b1395224e251929b01411ab6262849d1195134e11888250a5a134c356819e869b03241a6472d8c9e1cb23eec2d700b20b62130c5db04c21f72409c38f0d2202642c18b488fbb177401b823f12b51e8e39e857b0d7d1df633c8da08e03160c3468b488d27160c3d14689961e2ff40848d448beb0c74272865f23650a9637b82a48a171d3c3ae83ec812b0e340f88094854b142c36286c7054a17d2343cbf514b22f6a33dc54717b9197690a91b704de414a328c16325a1191e7df83b08c7f4cb41f34095822a02522f4c0351d05129e9f284a70bd1186e0e688e48853090c1eb422f8d1208ba04bc09708510b1631f82c50c3619ec521461b858a19ec39b8ab8858b0b1460145fd958611745b445ad8dee36d22c4c4130a290d5e19489cb06ae040c59a45678e723932283d3d91221120639e8ab088631bec46942b78d020ada210c1a901ea2ca2204c2330811106e188868a87af0f5c162804907f7346c1fd8a831f4246921ebc04917fa191c5e78bdd08261a1c5f389f2850b2ff4631828517190ea618882b286730ce44bf4349871a23fa141c38f0b1109ee4ca8cbc84b7096c29e8ab484c71cdc6b7425b8cf21a0c681415b89fa237209fc77d1769048e05683cb093104660fc8581114627fa024c0490816046432486c1050504661a480150dfe16043b3811902461a3c4a68ed9144602b433f84990fc64d4c2b082631025048e5ad8049069200540fc86c10c92048c2f987012192194445c411980920d2400a838d0dfe2a3433b86c10c9204642f98123132e4322091c7e10862309208cc349002a0e3437f8a8d0cee07e402486c10c9217f42f9870111724322069c67902b501265e483290e0e0d2437f80490d1e034c00a8a2304b6465c45688ab0ff2048c6648119050e17242ec83d70e0e1bd42a3915f1466106a08cc0d30e0e0f5c0698349002a012434786ff1792288c383919711561fe40918cc904b614dc19487130a8e14f408c83bf1549046600a84070e0e) (q (ReplayFast.packedGroup 6 0x24402385df03ba43442d480e5259e47742ad83bb02ae47940788034812302448688151230e03d48b281772216000c07b80e9130d03d600891e7204e2eb43c5881b01d2000c05980ff02da24e410340918022479c0a89027175a1e2c40d80e9230e000c0598179012245948f580ff02da156c1ee40e982ea00448f3902712fa0aa486840118022409a06ec1b1035e479401aca9b226500460a8918701f644cc00891ed006a47a2048c17d01e900d62918594802305448c380fb226606bc02d8003019a47a426380e901ca01448ee8091274e30048e8821d006a01c403691eb22ca03fc0084035800605448c391e901d203948ee805b01f644cc0d784c7019a014404893a71802474401a8aa323c9024600185cd0122084c7c6403582a2461c8f480e901ca477426380fb226606bc02d83bb01ba1f3c01a866e81f7000c05980fb024d054610a91e7015e02dc05a895523ba02cc49890d1204e054424d815882a3184c0a84215815e02dc05a895523ba02cc49890d1204e000c37186ef0c2603347778ef3094608d48b2897d134e05ec14e82a72216466c07b8053136208541f785e3141508d605980b5016e24c486884a3015e25548ee90270c26076c4d342078ab6081a0edc0030dda1b8c37780b51dde0a7415081da840f0f748f541db8a0e4742048d0270c260da486880e50a1101f681391dd000629ac2e682131f2100662d887a70b7d000e0ed90d101ca477411a91e9098e076c868809123da409c071918701ca477400c861300fa16fc00180d91382479206cc05b0362037406c407d83b6434404891ed01c6461c2d880e523ba006406687910faa270403e91e483b7081c05780b7003202d40ed918712aa47748138613047a269a0a8c9a7053a0a9c150919b23a2015c122860102a1083626291ea840f126c16f41dba04e00ec04891ed0032184c2d885bf0f1a1e443c993910faa210c4b09165041a479c103849b093e076a103c613019a02cc163808509f2442c2628206841b409c04891ed0076184c2df879310861e349c885b1003202cc25180470d5a0b1c10640f581ea442a17ec36d22c9024604891e9003202dc07483e3230d0b7e25191e70032056624f871123d503a686890270076131c29b8613019a3bc40eb81e701d21e643e187d3106620fc18283690f1602c48f3815909f2258424d849f05bb45940edc90b23d5056603584c700c2033477685a9259e156c16e849f094a47ac2b5916502f206b40ed8159105e0e5c54a42dd819a02cc163808514c20832058c3690f1a207c3c588250076128c72c89ef058e030434280b08123039481391dd0552479c02885cd04e647c423586b30122137a15fc3930776037412589e0855303948ee902723d2131c06680b7016a39bc30686b50d4e47ca01ac5a91655006600c803523d1054635c91f0806b47bc27780b3016a02dc2d791871262434407391dd006a0a7415382a12336474417e8234806b02cc05a80b70b5e461c49890d1204e00ec02d80e723ba16ac8f684c90c260334454879926f229ac2e6830b02a2162c4f7843d23ce1834300846b0cb100668f791e9003200d48684297825244ca01ad027006a132430980cd03ce20fc27c849b093e128c8f591e707fa314201ac4c90c2603348138035051f47ac24f84f903ce20fa01ad1f30d6a47740738061006a1ad48ee80e7230e06cc81384c90c26033405b869d1126479c0f3883f10ce13e42c9849b0ab626ca0f3c613274e0da201ad18700d6184c055878b03cd00668f491ef01ca477400c8035046b1ad48f94035a3de47ac0719187036603948ee9027016e02d401a91d105ba3dac416403581ca02d42e682bd1d5500660719187036603948ee80610992184c06680b71dde00d427c86b90d6a126c8f891f300324744600828f26f208d200cc96918a218bc3108018851f02dc1f8916123cd08d607291dd0d6a47cc81388b10c1a1b4201ac0e3230e409c30980cd107e4de413080e523ba409c05b82e305ba47cc8e8828f0926233c01a83ef057e2644458860d04690a3e07291dd05ba474417191f301220bf42e6428783ce4342130c05b107e20ec9d380ab0006019a11fc05b204d08f614e82a70542466c75591d0842f112c8f4420da216081e07a91ea8403116c81341f5816e126c24f916123d503d60ba817922ca03d42ff41e786d2409a0ead16503933e2489940d98f9e03642d885b4838b131c06d84f9107e4de49d38c8282cb1bfc349415d8722494a0a6c3950331051e20384aa8227090c18e91b281471c3c39540458a7625ea005c6e50d1e002c2ed8603083e011204ac29705a9011639e86e50dba1e945a3814d101e136c226862709ea082a005c7490d1e002c0228601057a1302022c73f00162afc03a817111321d2c39e86e90dca1b74373849b0d1e0a744a8841d11be1f8c3f4805f012a0b643db815d008a3dec445820b0372051a04ac73f157e1fa402f80770e7a126c0b48091057202b43318561098a038416f86b50416246c407883107ee12240dc836080171b9460f874b0e7a01d4347800b05ae028c3cb816902b9002e3a4868f0c021304005809100ea3c9c34787490c022f0c14e84b7012a05949bb88df068e158440780e10fd2082c263820709b607242418363036e138a04ac0750225002e0b180751e4e1a3c04a8091053a) (ReplayFast.packedGroup 6 0xd4424d84ad23d601c426284f9107e20f49d3878f0b7e2594004919b090e3c9c15e891923ba246c06c91e48033008c00c8144819b037c01d83690f1a1e449c887d5010a49ec4b0849b05b900660798019112247ba00cc02323da00640ba9027019a461c06e851d23d10336066829681bb0f4c3ea861523d1033601191ed019a01f200cc02323da01f400c9187025244cc066d027088247a406d81bd0002134c35240198366037c264802323da16ac03291e700fa1104001902700b6021c27c849b1cf64344035803b06d200643c583b901ba02aa043c1b301be20fc4208261274e1f541b489650cde4344184919b1e4e4772032c02323da01948f785ab0992021c8c39027175a12a43c981751086038c465408780ca47bc264802323da16ac09491330a3e021c0de91650382156c2c888670163409c9d38bac810f01948f7802323da04a48998635258e1e445d6902680cb0334011d1e9026e461c0969133035e409c02d80df00fa110477684c70b2a14b429491ef016211ac8f8802301ce459403680e90f321f0c9be80f123ba021c868803b02f20214252895724f60192078c00301fa0b848f9891b23c9021e813805b026e461c0969133035e037c03e85950a5a47bc058846b01ce459403684c7088203a49be82db010d03a68f8902726f24e9c1b4806721a2002428482671162184417b93fe81cf47c4813807d08820f140e691eb01ce4e9c1b490d10a12099c0c78f2681cf008c00188d505b6032c26e8034816304b48998137230e409c2ca852d23de131c06f807d0a6e11040018eed1de2479c2388041175a0fc473786330f161e349d38231272202c486880e722ca063c09283c521e60fac1a840e78b2a14a429881af00b6037c03680f118161dbc19885d1114221d43fd8ca506a5038e001849b09460d448684087a7fe099a03ec08700fa04dc8c340c18e1a29d203ec08701c604b48998003204e01f48f380410a6e040c7788201175a336c3c6881f01ce0d4424d91e907e2030429484190d02187a073d1e7175a1e349c88ef121a202c48f440e3a04e01f48f3817501c625f486840e3840205d40c7916500da06b406f8003204e016c0208bad0bbe1e2c3c883b90faa0774273882f01bb0b6c186832323b903362ce855b204e2eb43c5881b07ba47ac26c83a10e4a169203ec07d010f47b48f4844b19b6148c8998129230e16c4672407d819a126c09b9187025a44cc0d790270ab247a430985950a5a47bc03e86ab07fe10041fe85771cfe07342d284dd23e63f2427a407da3d2035c2ac80870c02193c8cd89650f161e349d38825272201f48f58f57078a4344411916480fb2354428869d00f903368138137230e035c09691330ab214dc8f4806100aa101c0818eef1de23bcc5f483ef07fa47ac03884cd0c26165429685310a5247bc1da8517108a216c04386b30e3e466c1f0803f12ca0c9c3c5878d06ce209440d820511621dbc2e780f10aca122a043d1f10d721ac48ee8e3723e501f61c891f280a7409c06d8eef1de6014c1b783d923ca20d48e885090b9a1804513405380a2000c64484b51f0a1732023c69d23e500d635891f2802304c48994003806a434481380e523ba00448f78053230e033402391d100060af42e64047836616bc26489e70faa16d2001c03521a2409c02d80e523ba00448f78053230e06cc2d784c900061bb437186ef019a02d4777821d0526141c1b9916523ca01b44754035802247bc0299187036616bc2648613019a01f427c88410faa0774023910b00a6461c01a80b302ea05e417e407d894607d48f34047802247bc02991870b5e132430980cd008605f402391e703ea2d8c0424053802247bc00180b7016602d449880e721a24774029910b00fa1f0c043829d0542076c8e8916503720874149817b01de36ea043c07d0f3202cc05a80b712624344813803b006a033472c8b7d010e479c8f5849b136501f605980b5016e24c486881e7204d014e05980b5016e24c486890270076039c00186e30dde184c0578eef1de603dc029807d042626c41f78509048e09042f18601053a479c2518e590f3a106203ec0e70b99014e0738052806b156c01a807d22ca0374868817902f6461c88580e701c6014e02985cc81c7000c2ad803500fa459406e90d102f6442c07b8dca81bb000c2ad807d22ca00d40ba80e3230e05dc88580f7130d01f601a8175002247bc2648003016603fc1ba816b23ca0de40df91d100fa434407280e3204e47748c389e70b5e0eec3ea866e80fb000c01a817506ea479407f80b302d60de48e8801123de06fc26480cd204e016c0f3869e806b00448f784c9019a00d486880dd230e039c81391dd00fa16ac8f680e9026244cc07d895701ea459207dc03b00b601ac3e2879b0a560c1c04140f581ce4774813861303b62312074c01123de06e40de81d480fb0334309801123de132401a90d101ba461c073804700fa479a023c4a316c6011a06ec01123de06cc2d780cd03ba00448f781b30b5e13243e7809190ca164a01ac01123de13240018613019a0394071902723ba461c02d85af006a2a6c8f2824b07760b840f087cf057e07fc2e289f0806b00448f780e3230e16bc30980cd226616343e784d323d100460018613019a05448c380dd0022479c8138bad00821e2c3c6879102e64e443ea80f522ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1b40198043004212bc24d800523ce01e40018eed1de224b40d1838900960b6c06581d323ca0bbc554877523e5012e22184c707e2018406f804b105e4df43bc87ab103a4de40868419014208a411b4055808600cc0e6856b0b4d00ce010800523ce110c2638011230e037c24d91ef006606cc2d781dd09f205d404390268087008400291e70886131c008918701be126c004910b09b212348f78033036616bc0ee84f902ea05dc41d916509a63da489940218022461c00291e70012442c00180df0042031c26184d923de00cc0d985af03ba05d40bb809d22ca409c00e8bad02da1e2c2ad8090804347a40109026806b15ac2174021898e00148f383f100c2008401a85850022461c06f80092216012c23b8eed1de22eb4737878b104a05cc4f78709008616a41e2916500da03bc0d68177118e055c3d0876b21d2140419585d125e1010e00291e7175a1e443ea84c700c200d4008918701be01e4004910b0006015406582db008645942b58478808701b40d6817712f100d6008918701be00148f38009221647bc0d985af006607740bb9165204e116c5d6878b01c647a2019c0050162479a010c005125100468f480210022131c0108033000a479c8138bad0f1608c49d380db00b6000c0cf91ef0b720f1414f916505b601b40da937c8067002488580ed002100160108009221600cc86891e9008603540be817b230e45948138613000a1e2c098913309a6029c8f74033806600847ab846b23e2136c01a4033895a4582010c02100ca47ba010c0092216033486891ed0042126c25691e7204e2eb43c6881f041247a2010c03300422dba019c71123ce1364004910b0066459407780cd21a247b4001809d02ea374c3d5817308f2156c0ab80a50732409a019c06523de01f40ba803280fb47b406690d100ca47bc26c856b136e479c004910b01ba44cc0768dd30f56209403e40dd80ca47bc07c889080cb11dc81380db00c90336004910b019a461c067c17d00850336004910b019a45940bd8042819b11dc06691ef0ad647a426c804302ea0f2495991330012442c2d480cf23de00ce2b589390066221a067c4c7037a0372066d027019e01968f691eb0012442c813803d00b61194033878b0f22209442c80e9019a01948f340e990ca209426485ab23d6136c8f491f30a3a1ac426a861710ee153c34e87170b1e0fe45738fc2819b47b42d5902708ca1324004910b007a019c3c9884309f2126c4d9855b204e47b42328009221600f4033878b10ca16ac26491e90a3a163a032c53523d1010e004910b008603b489980ef0045010e07880092216010c06691ed01d20ff410b902700ca231424d829d01e6015c12484270c0211d2079c29d00f6000c2e692af054503a606691ed0012442c02191eb093e409c2328064819b00248858043204e03348f5849f0c260192066d0270a6e03c406a80092216010c03d91e90c2623d4032878b0f1a08c40b992b9021e03348c384ef01d247bc0cf801081d3002406a807b23d223d43c98843098e0ff403c85b901e60f1407440cd8012442c0218065094a03c420380f5019a47bc2d483c520f211148b240e98ab603a48b240f58012442c0be85af019903a6004910b02f603bc3c5878d02e64e44074815681e3409c4be91e681d30024885817b000606e40db91ef23ca1364495894301e1038e26981c881bb03b40c640558012442c0e881c7039a44cc8c3916502ee1632020cbad069e1ab2011cf8922c9002600491e8802701042df40098012479c26380e3204d00268f480e923da008c001844b002620fc9d3800923d60a1c2568350802747a407a80e923da112c2638055000216a481380db01ba004c27c90d123d6126c1b48be908561e4423a87d510b218041eb854f0a3a148c8f791330c5204a48b28961230d03d607491ed0896131c1fe91eb001220fc8138013800216a406d80dd002613e2004c0e923da112c01180010b524de49d385270a3a148c8f79133204e04a41b4918700124342079c4d9092226dc24d90d101aa13e206ec02300060d4407491ed000216a406d846501b903a600180010046409c2d48ef323d203cc30984c701b6038c8f380f50936071427c860d107e4e9c074836912ca43448cd90f3096a15fc30082cb1f4a196a07ac0e323ce036c01180010b52000c73d8be921a20ff414740f38aa60002071c023000216a40718bad069e232a058c0b10fa5008e07991e7004643440cb9187031e45940d6800102ea16a4813804101ae07743e993a71252019a079c02321a2065c8c3818f22ca06b40368175000216a406f81dd0fa61f5c9d3884323d201842638ddd204e184c4b280dd0616466c19291dc81bb126c256820d09f1008e00081750b5203748f390270046461c30980cd819e0da4066879123de1f5450140f1a3a206448ee402382ea00040c381eb03f2459414b9027019e016c03580f10046039a078d0270f16184c1b440e7836a08c40b9882f181645ec16d839d06ba0eb48f240dd82ea25f481340d983e6461a03ec53323d101961b480cf1c7900661cd86868003006409491330002008e26391e88003008c8f680010a4647a2000c01900ca479c02a91e9000206d48b28187155d004e24f90d08003008c8f6807d08820004009878b0a86409a009c825046210dc00981208013037c001807321e6) (q (ReplayFast.packedGroup 6 0x10a0b7c9d902de19e439b804282df19240b78d290e6e19e430e8c3482df32442a48cdb0aba00520b6c413189d05ae3878bb682cb172c69f82330c6e248a0b0c6f502b31cdc2e3403f8cf218ec01f4141821208cc1a182d302821fd208dc74f0fba046a0abcbbb1395054639e8160828b1cfc80040d58daa05c43a3874b0e921d1448684bb05862d240e5873d280e091c06a8b9a825b1a14767411d8e1a0472095c7630aaa263c2e040ff86b203fa094c3890e7e23b40b28ce8824f1cf421a8496824b19f4090c6f511fd002e3a2800a823f1bec44f889525d6101c4cc834282231bec425822b1d5103be18a80ee821f19e49af410d86b21cb2033c8470ffa019a07fc765268103f637d842281f71a3c16b40f9862208ac5f0914e81ef1a0432182331fce17da07ac6250d8a2f62079c233062a09e436687de81e31fbc69f40a38c9e028a077c74310320f0c0eb87ac81d715fc44240e982122252073c40d19b5038e4ea860481bb154c4c740d9936a336a06ac2c100162032067d21d238609bc83040cd8c221212058c1ef171a08ac5fe40a789323b22052c1d3076d027637f8c9c81371a3439e86ff00ea00a466480148123094c0014087a212443c1328fd080fb01f43bb86810cee2e8c61c8c471c1e14f46fd8add1186040c04c89af149a07cc62a407d802a1c1c3bb86810716021c03e8583013207c40d48719020622b46fc88471a3d01f6340807d010f0d542ae8cfe80fb2cbc33c86811619019e27f833280cb05bc6324055a0c209a490e4053988a4182028c8810c89012e34787c0808f1a145bc40438c9226d2020c68104662f1c3648a3e807f1a5c18a860a802f010c1628043008e005c01f835b11ca090c18e91a9231a22e41e18815102e1fbc45787170d861c140208103067e2f8a020c243235244440208b1d0a8e22ca020c1f3076622cc0848be2807f010432f84410cae005c4728043063a0d6c30682432352410c01f85bf04ca1e2c00188250c46487490b804b09a901064728047063a0102025c53d1165005e4728047063a005c32b804186b6486a00bc60d009623940238043063a0d6c90d92191e4a197c38d88ad183a154c58e88b30fc219e4342822d163e24f449f8b7100823f7c112870509fa0cec08288a107ea005a025c8e50086011c121831d235217d476291b32362110409d846b230640548d691af01be1f842508a80808f1924021c31d116e090c24c835b235101065c58b710a8e00f661485ee806719e43428b808047005445b4021a20a44441378fc480231d743a78a110a15002623f8c40800b02d417b812a8007184c011800523d6000c8f48527287e1e4c0234003a3d2012c8f680210022461c0198051204e114c004910b007a000c0e181fd0a3a47bc28c8521000a47ac1fb84cd00c201c47768ef11de6010c06d804123ce019c2a085390f161e344129391257221440938f89003a03ac8b2876b02222f042e8832d21a21dec4508a15096641243f687fb0d7e0d5c61f4051a3d2012c8f68033000a47ac26685a90896409c020c011230e00148f58009221600f406d804100ce479c3c9884309f2126c24f8a1521a1012e008918702620082019c011230e008409891e9006600448c38021038600144b88f89009615f42ba404ba3da14742ce91ee8067004406c402b86ee266a010d13323d200148f580092216409c01e80210c2600ac2934021a04e008489991e90a5a148c8f791ed0c2600448c385b9038e0024885803d000a47ac8f483f7099a036c033878b104a206c4288a610066121a021c011230e071c00291eb099a2eb406d878b1cde206c1f983dd00671a5c2ad833523e500860109132805720aca1f92c70f2628e450b4021893600148f58011230e000c24f849d21a2479c0288a15263209f40ba819b22ca0084011c0db204d00860da8009221603b48f48011230e00148f580210f6a4db49a388d502ae0b6c2af91ef038e24c426e91f305c60ba48ee82b923a10086004910b01da00148f591e9099a0184008918700e2067c8f781c7204e184c01e806700a6039c3c540118006008c0d9802101be16bc868801123ce00ac24d8e7b02ea077402587d2805708fc011800523d600cc309802a806700cc89980430097184c9d380df008f00248858879204d010e01090d10022479c0288073004616bc06f81b30b0a0014004910b00061f4c0ee81e302ea05dc186809b096645948ee82b9058603e47b4827b139e15ba019c2db004616bc06f81b3000600cc8ee804326da1f4c26b40438012442c0768023033e47a2019c009221603b401185af01be06cc18681e30fa647a49b6819e802300148f580230b5e0042009c05b08be035c9b080128047184c004910b23de409c01e80d700ce1e2c0b98231000a47ac8f484cd00c201c401090d1004644cc07681af023e20bc01981cd03a645948f2839d0f41008e8f7802121a247a4004910b204e00f406b80670f16074401981ad004500ce039800523d613341fb8825087201840388003105e0b6c06584dd008d00460209026800b00148688011230e008600480cf221500168f48011230e008424d8009221600148f38eed1de201548b2806d01de06b40bb804b00ca00cc021807900060b6c06581d323ca2aa417091dd0572103c14a40658012442c008918700aa45940bb81ad01de) (ReplayFast.packedGroup 6 0x28c204dc7370cf223ec022407180da011416288ad0ffa1ffc3e3807100d6032449f891d01ce012448b892f11a2060c74d892111b6026c49a40e7915a1fbc1118839122d032634288ad0fce3b92015c02b028901be00a804580de039c4ac8993008a249403583a880df01bc022894a80df01bc115898c80df263437d831300d601bc14586c902590116064804500da01c40358a731226292c74d88630f9a0542064c98d01ce27f40be80c9150a3a843e48a4b109204247b88a66819304a44ed8387156601140a280c882fb01144894129808a1cec09488e10df623444038743008a19e4484412980da01ac5258129100a1f2c0a8c183131903262bc82af1f49011655980e7008a032401480c900d601bc4fe894b13b605f44c640c9819201d4038806f152e309c556412991a22632064ca8509de28da022c04500560e3c094402b80e201ac037873f0e7a22640158e2302a238d2015c899121a1cf439f809927ae0634015829b015a032423c418d91324c54038806f1cce3c743b883651e3d01163b1807100d601bc022889927b2388c78e93d706ca24ca022c0e703ee26342aa81290ec601ac0378389129601144e389c5139214ec0c6870f01461cac4e88633082226a2022ca090b0a1d8c035806f11a2200440188550342215c0c889e913ea27844f2804501462a820c8c06b00de05f20c6c389138a2724036806b154210cc876819322fd04b6035806f025a1a14940417d91a2200c0d0812c81cf039c55981718aaa00020a8cfb302a105160b8889882530abc2db40e780da01c40358145150a039c5368a471d36217c43192eb10921f344c289bb0306243c8a189450252040c7b88a628253051454280e703e229342778a3481cf29cc00082af0aae0d6429b87650dfa01b4038806b02fa218c3e68807031a23440c8812914763a540c180e7134a23f2094ca4b0b0e14041ac87650002155c0be8863100e23440c887cd10be2154424853700da01c40358e950306101c0948aa1260e2872094c6fd1d82066c477812909de28020cdd07f16aa241c4cf8a2c831b05f442f8855109225b44ae89670a02161c83f8045031a25da0c8c17d10be215442489c71392271427f858720fe01144e8818d8e5a2a820bec06d00e23a6c9378a3a828b01b40358ab30dfa1d94000817d031a2fdc2ab8a55141a34f41578145069215ec4818a2903064be45aa418d82fa1d9437e818d055e0d24489418d855e05142bd898d1496000429b806d00d604240c187c91092145c7b8855701cf039c510417d93b61d9437e8a4b055e0d244c6806d00d601bc46888050f96060c48184ef0bf21a1447987a311b505de2ce873524a105bea2082d8806f00dc4c18a4e82af27dc5e580752239050e7278e510ec104ae5488d7081ff234c72c400186b2000207cc20f190d02a62d687de810f0be43dd82d08063017c466400180622ea401880010eca4a9c31980870caa2ff42e580a9070a0e2c5d58b250e7608ba054c00104a61d941b58176810f00c45e284f301522fda018c00100621d94953836b01f2021c05480ff025603fc05481431ac214ec69e414381fe03e4000836b0a7e15140be412b99b6339429c8cd081ff03e40b7800081f31d949538c4d01fe195461280f900021d9462692a70caa3094219924081ff318c0008031141d03e629d8c4081ef0e2c1f282b5186d02a607f81fb131d021e32a832904a620440018173071621ac0c08b8880031d94953836b0002021c32a844919d9021e1b58c65015206340188765254e18cc1b5808704663e543f9887b21aa363c0c680870eca4a9c319823300623e543f9887b21aa1fd4426836b01ee3dc46a440f786d635aa043c18d015200c41b58dc917310006000818d00621d94953863306d6021c32a8243080e03e45c38b2d065203da07cc685080e08ac07c8fc718bd03e61948ecb22f1021e00080a9031a1d94953863306d6196430080f918ae337c0438b7e81f31d94953836b0cb20dac000818d006203e41a08b4b184a1a1449d40f98eca4a9c3008001031a18cc1b580f90a7e2e4411591bc81f331245b98087865208ac07c91bb08a646f2000c38b01521d9439786dd06d61bf40b980870256050c4ba87a30112167439a89470f5e00020a1c76518e607c43c1412b810e04ac1d28142825702a4018836b0f4604aa043c765254e0e2c1b58173015200c432a860102ae06443d1859d0e6a021a0c8d2d90285055e0ab859d0e6a00020abc76505061e8c5904001800246fc132905c8257167439a911681530634018836b0eca4a9c39786fd032219dc34186850d0202a40958d15185a34045ac8655071632fc546853b02ae3422054ccf501522d9a0c8c18d00621d94953836b032219540cbcd6d18ca352467684fd0a763cd20c8c18d00621d94953863306d635b46a48d9d09fa04ac68e8233032104ae0fd857f0255020618880808323104c10f8588831b0dac5ff40ff83f61d942e0875f0f0500c6018836b17fe00c41b580ff030f2c4c0848d4882fb1d945e882531022000c5b0838b02e505e60b9809082ef000c0b9c9f90f760f920b7c36b04a6000c39187bb168500c6081816f04a60dac0a1803104ba000a0b7cba916a203fe1c680ff03e23432021c04304c605bc1eb822304b6192437a8873115a1c5c0908b9e808714f423d816f04b6))) (q (ReplayFast.packedGroup 6 0x3de17b86d30dae00f437f86fd156d016607b93fd05ea1b6c3ac86fd06b63d1402c837b0287005444140f787b6379c0f883d107b611043ab86ff0db61d643a6875503763b2438582430f5e03dc2f08e29053a10fc0a188c502f63a2a0ddc1fb07b600f437e80b31ea219c47a48f4b098e036c1328e6f03d2000a059c6ff0dfa00643c2823319fe359a01ec441007a06ec072847508e214dc05986ff0dae1b4c3ac86fd0eaa1dfc0e082030c5a25ba059c40701ca02dc05986ff0dfa0c640e384d1093206f46ea8e1b1b5e3b5452d896f06d2131c306878b104a10e421e8503201106ee0e8803d03aa06f418b81bb03961aa482341bb807a06f418b87570dfa1b640dd825f208e136c26e888f0ade17ac7c941bb807a1b5c369862d037507560e8803d0eae1bfc36b86d30dfa1b644b7862d208e075426d84dd111e15bc2f581dd1dba1dcc3d841dd84e238120eac6fd0dfe25bc82381d1007a075418b86a883a3074401ec03d002a076e3ab888e807b00f42038470807b077437f82c519fe2a6438c88ad108e076c01e8d6883bb1bfc1628d4483b71bfc69e889d1ab1072e37f86fd0395075637f86d70da61bf4a118db1063e06f4002896e83a7104c15241d1869a500437f86d70da61bf40658005039725bc0dd41c98dfe1bf443641c78dfe44044d58242814f1bfc37e8243014d071637f81c3858a0a120e0c6fd06b61bfc12180b11d9106f637f86fd0ad106ee37e83910fca3e62078c6971b4103663ec8d9880bb1604078405180a233b402e80d90f8233a42a68bc48323205447b41798c1a05e2028cbc519de19e4612834100a210b2078c73f032101765e2805d01e21534674875d0e9e1d1c3ad880d18222cf433b834116f103c63ad875d0e8e1534674874f101a2d3c1158c250eb61d743a3854d19d21d3c4068b4f06261a346628cef0df60d04156868b107231ec57892eb01e22a3c086c16701cd017602e868f037a33a202ec05d0e9e03640dd81bd19d2308c5a68811021a33aa0dec54d0377300c02ec05d06ba2f140dd868f19d2190c48a405d837a070431d8c79038a070c347805c838b1a3402e41c3969630845df91430fe6068406c8001197e02045768555005107060de80d90c662aaa0dec1bd0d1a03640008cc509de155467241bd99d22f145658c24837733bc5e28c7b0f3e2d3a06cccf1068219240de80d90c3a319a06cccf10376291406c8ce90d5e06fe0058014837733c40dd80d98c920d0467380d8837706ec6748cf1037a3384611864906821874357807515de06d466641bd8c920d0433c80d88377291467840f5821203d20adc5cf02b506e618e91a8836f44dc58341b58c92151c7f68bbc8063152401840d3965e2cdc06941b388621d040b240338066151c27b41ad965e19e411585fc83530b0c1eb419f871a10844a9419b965e3f3453d415b8e12056a0cbcbff0327061c0cb419187123e920c6c6ef17bd060e327870f0cc904b63df88e9025905f68bc86cf0c3d002e2bf800b013905de592832f1755048609086bd0d924e52018c54b1a7900ae0158030802700ac009416d80563772055c02b01550576015899c82a300ac417414589ba0952098c311062a2d12096cbd9046639f2094c723010d03c6194831313be431c078412585fe0bcc12541198cae03ec32c408184560202082c23302d903c6144926c81db00fc60140e797de03c46c2811918a60ca437d80ed19ba34d40738d7b0caa0414482846d1afe355c68784fd0d060e7c6c141059a6a2fbc6298d771aae14e480781050216049401584fd18a61c3407680e717de0ca437d8a6f0fda1fd4975884d113a406c6c1877b113e174c2ea867d044d0496629870d01e236140768cdd0232039c6bd865517de0ca441c914304462dec3038a1b080e406c2e489fa823303c46c280ed0aae337207dc557000103c65f780f118a634d407d8fcc81e303c41158b7a81e319242048d7b1a6a03c403a8b0308ba03ee29e8d5681e310246bd80490446343c80d81251b0503b662981191af603ec6c2864d01da1c6c07888ac823303ec6c2864d01da1c6c45687ef18a60464111883917dd046662980fb1b0a1934076871b115a1fbc0248bef22862dec69a807508ba2c0a07dc0fb0aaa046207dc0fb02321d8c05180e71af504662798d7681f735fc2798d770aaa00046298cab007e360a078c0f117dd03b669a853b1aad039e5f78bd9019b1b14364823311110326202863080bb190c674400f801e0e2c3b288f102e6000c1c8885d00ba192c27a405d84da4182007c8e70dc6000447887650716003c0988f8907da0f9c3dd81cf0c7e13b4133400f90ba3de447386e30dc223c43b2838b00ba0fb41f3813d001e03240bb815d0f46095c27a8b2108b103261c5876500ba0fb447887bb0135003e693800e81370e44066405d8056452c02e800111e21d941c581ed026e446482f80ed02e6000c28483d12472026c1758e5b037626ac9b684c30b2d026e5fd85fa80e30e2c07d406f8fee08cc1a1406d83f216043b389530c360462035c0991749011637c8742805701140159197008a1c1c38289a2805701bc456809b008a0b145458071115a026c60188ad0056011437a806b01ce02742bc886f10e501ae3e3806d00d61a0c06440e7915a1f1c036806b14fa13bc064c0c91212060c52540c980ea) (q (ReplayFast.packedGroup 6 0x5c47640dd802e267a06bc0171109030e00b84ce8183005c2de4089802e0222059c01707c102b600b86748157005c4a640a9802e086a053c0170599028600b87608063005c378400b80ce012400580750c920144050802900622e4c88d87e08143005c00a838d0092160c3468649099e33240fc8a8d0dce1b7437286e901ce25442038a3d014205a433980ad055619fc69388d7198e18c2050c5490f0e29a2005c0670c92014400580a10e6e0eaa050cc4100ce0144699800b9806353432491070e2e22b43f780150092152422e8ae1228617f400584f3160d01ce2bd80e680cf005403380730e261394162807d98c602c4379406780ce01f403982c5154d019e03e8073058a01446c6854b24f222b43f780a103e235145268a5d00ce040c07393e502ce324a050c0511b1a13a468d406b802e16040fc876707161a44013806b0112026452e8d2f121a091c645407d80ee19243b38073058a014463187070e2e22b43f784eb1a36009c5f9806a80ef01cc162864918c60ca4383868921ed01ce1628bfc80b316cc028403d8c8603ca01cc4eb00a100b62088050805719e40be4027802e03aa012c2330d99006622b8050802f00e4015860d005a005c37f87590dfa1d54012824305aa009c02c8ddb1bce377c02f803d1c12197c00c8df7080e038426380a108de4de4099813b1802371c0d78dd08033110470486ff0bd237c423588e3137a37dc7008dfd09360fdc428801926f2371c41f812f0f02374202cc755002e1d6437f8243153e007c16a85e90f5e1bf406d827304d23c2c32f84410c1a016477b8bad0f1620940508efa80b31bfc47189bd1df63bfc04c9329022e50fc02c8e44804f00e43aa80170eb21bfc016802504862a7c00f82d50bd21ebc015860d0dfa378c77480db007a3cf432f8441004e3cac79788e3137a3ccc04c9329022e50fc72580598f2621e2013c60d002e009c7974039802e1bfc02c8243042250cc14e8e7500ae00e46f18e2500e63caa01cc059042239d402b86ff04860a74a19802d007209a470f8ef700e7128c22d89a680730164a1982111cea015c01c86ff04860a7401686fd1bb636f46f8803d1cb2128c70488211bed0166016802580b200940398dd4804b09bc0124059802e378c03b8ec2805700b400b86ff0dfa195c4b7802b1c1100b600b86ff0dfa01f432b896f106e382479e8059002e1bfc3ac8755041e00b203ec07d014e02cc05380a900fa1bfc12180ab0c460162055c6ff048602aa054c07d014e02a4059ce090c461ad470640a980fa029c0548f830c461ad47c340a980fa029c05986230a1a014423880a900b102ce14e807d0c1a1bfc05980c11eee028441393911cb209bc71c80f91dc5030635a807c816702a4055c6b504de3b8a03ec0a7002e1d643aa8f3d1e5e02ac03e8017014e3cf479780ab1d861bfc05840ab802e1bfc37e80a90f6203e41218f2b0072389414e80fe814f005c35c8de308ce01443198471002e029c054c0570f61029e1388ec280fb0be4168407784ca3ba2039c2691d7901661378ee0807b005c136826b1bc500b654f824280573cf41348f0a80331bfc3d78243002e1d643aa8523020e10ec6e0882b1cf21784963816f12be063c6e64017803200ac00b86ff0dfa1394704402b802e014437f86fd0056119c32f8f828057005c00dc44f00a1006663a8017802e006c03b802d00e6274c99a4017807a00ac12680f7002e01643198441060a1bfc37e825f05f2503c306807d13ee029c05980c313022f6c5f28ba71806006452984fd10fa101c05482770b5a214c44b86bb09961a6c06d86b71cde1e2c75780ab0181030e18286db0dfa08cc764827507961f7c61b87ef166e326a059c1db002d029e03e86ff0dfa368a03ec02b281e01f454c80430dfe0b1454190ca805700ac00b803d0dfe0462015c02b007a005c02c87570dfe1d643a686fd0eaa037405980e506321e0c33884c10852029a059c059005603dc06e8759002e1d341f3803d0c1a02cc72384c30f061bf43388ea71bce3d247a580df1cdd02ce3ac874d07ce1b5c3698631028a3a9c6f38f4b1cd6202c7aa402b807a03dc02c87570dfe1b5c369874d0dfa00ac2a985c1279a2ada015c03d01ae06ac00b83cb0c1a016436b86d30c621a54059814708821d643a6846f027204cc0158dd11d5a3abc06d8026805727ac0158df71caa39cc77d8f610696030a015c0df098e05440158ef71cde376a0a8cded1cde3d72015c4c701be0bac015815d0f1650fc050843918fe37c20a3c4410dfa19c47008eb51e063d9c7be805b01b60bac263815d02a250fc3c589cc816700f431983050dfe1bf429b80b302f6051c23740d7802e00f402c8633037606f454c8715115a211c06b89ab0389035e16286d70da618c430686ff0db61b6426184db09ba12040e48eb71c0a3dfc0738d4501ae39bc0c541bd8dfe1bf46d180170dfe1b5c36986db0dfa1b6431881bd093226ac26d84dd0902072478382651c0906f636b86d30c621a5401e8633060a1a040f286ba837700f431983050dfe1b5c36986fd0a6e02cc318846f0d2a101c255817b99fe28aa07bc03d0dfe1b5c36986fd05e60bdc55b40dd8eae1d342a980dd0b81005e07b82f30dfa1bfc3ac8755002e1ea4101407d8dfe01f41eb40f781ee1bf401e86ff0cae0d3436b86d31a75) (ReplayFast.packedGroup 6 0x1cdc01b80750106036403686fb117e21840468149024249fa046c083006e02040ab873700da1bec3a1881901e229fc0eb8a1f25d6160417290c100f901261c483df06fd00de0ab802f07121cfc0868169009220343b4817b031616ec02681a5011a032c146815d25a20dfc01b86ef0dc6270417a82ff03220324091835b026648720abc03b00ea051e06c84ef018501260b4810d071204ac02480e700f21bac201868f006e237431c8608828b0e2408686ef25a20df417d8029079a062c35489b8825704340b4819a814b0524052410789fa145207fc07701aa1e7c04040b7827203c40a18068814b4654086404f80da0424053403599f6020200fc01f02e2029c0b880ab021201b200fc7670b0207e42e18103174a007c3b380e514ee02dc05a81f90b020e3405281a2803f040c0fc8581071a068c1b88ba5033e0c842a9814900760e340fc85810ece071c070801107963a4400f84b10069007e01d804f0cee3be448d838d03f21d9c040812b028e1a3404f9319003e22d40ab80ff028a0184083866682af1b2c8da82692341051e272865f028d04ae44685850256055c0c5824f0155055e0408737072608e403680d51bca37fa095c081025608e403b827f01a904ae04086690cd622342c2818b024201b4095815700f9071e9ec836505560d1c331866b0101013e121804f0d1a027a0cfc32103f20e340818581034600ec0fc8767071a0fa46d88149033e0204036807705620352083c01b24c103fe083822b01fd051e0a391cc833f07340cf810c80230fb405080e5059200420e2c00b046601b20e1c0c30b0e034a028c44b00a107062298050837f116c02841bd88ce01420ddc45500a106de2318050836b13cc02841af88ca01420d6c46900a106ae219805083531514028419f8ab6169a073c57101cd066e2b980e6832315d4073418f891e039a0c5c59901cd05ee2cd80e682ef141407341698afa039a002c0c50009059e340856282bb0e240ae4005817600120b1c64100a105865d98cb118e2245465a408f88e6023a0aec3370ca1055e19485668017002c6d1412b801604aa0a8c00b1b4d051e0058498828b002c3504139801631da099c00b15f9048e00587e48243002c110411980162e0a08bc00b1861043e0058b08820f002c5ed40ff80162daa07cc00b18b503c60058cba81b3002c69140d58016326a069c00b1ae1030e0058d968157002c6a740a780162c5a04ec00b1795022e005808b229a368a04bca250fde0642041c00b02ad02060058da880fb002c634407780162e5a036c00b180901262a880e6806703c406c4015862a306a005c077002a00cc04080490e6e19240058b2f17ee19ec3f0400b80ee00cc04080490d1e002c11186490cf20482024c68f0016088c324910718061c5c45687ef02421bcc1a18c3d0816042403a8ae080170efc0054033802a19240198b9300da01245c78702809301b4024801500ee192437a8075013a144c4568159162206d46c7406d809200cc5c9801500ee19240368075013a144c456807d180644ac6ca407d8cf223ea036d0c900da01f45ca406d97264324324833c809300cc03b86490a2622b45c986f50fde025a019d0c900ee1924019806d00ea012411180a708161bcc597406d8c92005428988ad0fde027437a8159180644ac0db4033802a192428988ad0052192437a808310e600cc0d6806c81071fbc041407d80fa2b02053c6490be60484529409d8c92144c45681611a99025e024822301a621ca00ac0150103446c37a8081115a1fbc43980838d921cdc5ca914f14a50206324831a802b00540df8076808705646a6401580ee01241118649002a30cc3798bce802b025c2bc80770e7a005404e804904461924053808300862a6438a88ad0fce1fbc41c8ae301022cc2041c0970af201dc39e8015013a012411186490106010c54c8c430de6303a053c0970af201dc39e8015013a012411186f514a62c945d48c030836270c56788ad01061f9c0bb409780ee0124111901b012e1a0c053935f1751029e3418900812f30cc0878d20811f111c028407d8d2e1ef203bc077002a0b140e1803b1b1a0b145fe864918c601f44e1808f0d2202646a289af1ad1023e16283fa810715f40b3838908fa373a036c033033501ae34884bd012e12da033c64b00a10186206805080bf00ec1c6873f0e8e1d1439e80e700be018412882d103e20fa49da8e911b8611e42d04061862e017c39e80e7071a05d40f8806b01320ae403687db02c60d1c03388310b4211e4769880f09860d7c10580610b5e0ba40b6406d871a017c0f8806b013200ec98a93d30e7a019c09e883106b206a42f5406b8e921d1c39f8c8b121a069202fc749071a07c4035874503e21d2439e873f00760e340ba83b907d24ed4988819f1b86026415e84790fb6058c2b087e91062198c9cb93cb00be4b7c330406b858603540d240678e7a10bc091403b8cda03e4036806b0076019c047403b80da03e403584250ece19b40fc85810b520a740ba83b909ca197c8c98f7503be02ac3e89391014e43ac0688083007641ba053cf75014e0b2483791c704de489a036c0f900a21d9c77c85810d1e027403a8283018601b40498435084e179a07cc581111d03de29d805081e727b4237805080571cdc0154017802e0ce2075c0171025038600b8cc881bf)))) (q (q (ReplayFast.packedGroup 6 0x48401681248003000400a415b80021eca04fc00102c1002e04f800a81df03bc005405d80ba002a0abc1830015028e051800a82a705ac005411b8002046a098c00102610546332800a82270004089414d80020d320a5c001280104fe000813e828f00040a541458002175a0a1c00118d504f60008a1882730c84005413799aa002a05fc0bf001504ce0008acc82571f0400541258002275a091c00113b9048600085ec82333b04005411780024ff208acf4d0015043e9df800a821b1ccc005410b90d2002a083c001117503fe2ab800a81f7155400540f9a54e002a078c72b0015039e393800a81cb1d8c00540e18e1e002a06ec00115a103660008ae881ab000460c40d380022baa068c001182503360008ca68197000464f40c980023282063c0011575030e00083ae817b00045da40bb8c9e002a05cc653001502de0008b26816b000460b40b380020c72057c655001502b6394800a81571cc400540a98e5e002a053c001168902960008b408123000460a408d8002306a045c001196502160008cb88107000465b4081800232ba03ec001166501e60008c7080ef000411d407180222bda036c0011951017e0088ac880b306d4010404f8016013c0e081bb2462180439080a910e1013e005922b035a48b4300872101520f1a021c001026206e201ac001048602c4098831d00f200a60008243016204c418e91b0804300640148d3d17ee008401c8d12804300840008caf00ea2e14189849b008605d437d874300d2206401a40438d0a1a0c5c280751a2500a669e8bf71b1a00b40b18ad680332fdc585801102120062010c7371b2900666ca86790056006444a401d8cf23652008c00117ba329c0078d3d03b200046538f230df6010a007cbdd001600046208ca7001e35140c18d49007e3532007c0010016329c19486430d0234fc1198181007a1fcc6a4887b120a06fc2fb400180160d640058011001e05c402780010a6e00a469e802b18b100460058011001e05c400e804f000214dc0488d6d0052403469e40118016003c00e80010e461eec0088137004100a602c800a801f002c007801d01f6013c0c9800b00be00a41c58765001e05e4571405f801600a41c5801d009e1d94084806c8053013c014810900bd01b60b98009000500a6007804f00522b144088ae280bf002c0b88d3d00b303ec0da4029801603ec00e800f0326013a00ec01d0016017c46485e5001e06d402c806d0f5e26842f09113005a00a2036c00b0bca2324007910518e61aac80b81bf2371017e00588c90bca013c119805f1a8a06d40b8800b009e000429b803a80bf002c02782330bca003c34440598016179402780010a6e35140158da0805305c469e401d80161794007804f0d12033400585e5001e013c5ec86888023049412f400f83e2002c036801100ee00742128601001e00a200ec07700b100460058029071a1d941f6805f07ce007415c8011032a067409e81cf15360e0431f401d805201dc036801d00e2109402c401d801600a4000838d0eca0f9c00e807700da017c17c8aa304ce1c7c05980588053002c0b8802900160e343b28152803b002c00e8765071a0f9c08a8bf1027901b60058765071a01b41f6942302e2037431f407781f6002a036c00b0eca017c044404f801603ec027404b8096002a027c00b02e206d45fb404996ae300a01dc02b1b1100de12f825d018a0e8a011cd1d04a630ca00fc93b18a900365fb8bd91609002e0368119001a002c37d808b0e861fdc00f8d3d021e289407c401f8df6022c08c8022801b0464006801f011601f2011c8bf109a013c005c023011601243f881c500ea03640068023007600dc09c804901161fc405586fb117e213411188bd0186034c005853900c22272024c023006e0352011c00d011603fc04680230232007c11583430fee01140554035a81208ac017c6fb0e861fdc59b90bd005d0036055800d0116020439b8082805f06c445281a111464a0c159810b05ce034404283a710121e52006c077001a00bc0408737011a01b437d8035011602ac06c8bd300fa216c0f98103009101de03680a50df602dc03b40a581e2050c06a806d006a02940538199022d029e1c78035077902961c7814d077a0362050c109020d002e12c8539113a002c20389970102056c0a8409f8e5220a43298051101d027654f820f1a55013e06980ab009e3dc2045c6790101020e03680a7021201f649d807c80f306bc80a40498712020405281a2806b160c04e807902d21ce444688bd10b6012401a80aa80f3160c06c404d80c20322024c581038605a2006c00d0e72008c041807d16f201b2017c74f006e022a011c03700ed0036086873f02d2003403c80af017202ec05e802f025603842d1400d806e0e2400686eb0dda1b7c056400d811a031c39f838902d2028401b800d025606442dd86ef034a0df496888c1126e03944e08037079a1cfc0708037028a048c01189bf2369003604680c70e7e03841c48169014200dc00680e702be16ec0d2804d01964b440248983016a063c04f40cb87122364974818f129e258a006c08d018e05a401b83890dde05dc96888c121b2124c14884a725d2249c00581a5001a1822063c73f01c20e240b480c703160634073408d805200de040806d006e023400540c9835241e2046c73717b100de03a81470102) (q (ReplayFast.packedGroup 6 0x352000c00117522f7405e86f9062a300c5298679007e2ffc070815117ee00345fe8643003a2d5c89e84ef080e07645e7892d159d003600080bd18062ea401f8bff006e028c3a7812a8003008c0068021006e000401880b30bba3024019817f192900ce025802080630c5439b8f371e7e18ec64a8d4d1ade055c29c8d948047000439b808480430004007c7370d8a04b46d040018002003c5ec8d44801f2f64011800f000200340238d8d01162e3418a90bd1d0e14bc0108b0e8047003c000800d016208cc6c6808b062a3a1c587802109de346a010c001011600343be80fc803b04c401d400f82a2000400680e117b2022c0218d9c8003003401b80010d1e0074072815102ae045436e86df044602fc3dc800f080e20e43f987f527ee2134010802304a609d418a806d0142034a011cd6d01422c4a010c06700a6013c31d818711550076000800d009600c400e8033004618ec01040338002012c00e803100ea13bc02740238c76352200ec00100621774025825d006e007403a8a87006614e490584ef004500ce2778d048063012c00680811b2200fc6ca401d80021774025825d001a00dc194815d00622c2c00e8280806300340108253241614e40198afe804335b40c3900e8003003401b86fb0002011402880e10bb2028c3a7874502aa433c08c80310446101c27d88390fea1fdc426874309ee2d6c287846d00410146028911b16f10116000815700a208ac02240518c762e42022c0370002019c2368b5b0089013e31d8d1c808b003441c87f7008a003a000c131016600dc7a0804f01ca05440ab86e10dbe0144346846d15f6045407182410002413a028c00d02622d6c2d483290df622f4439889f16f2226c3fc881525d62db4053894916ea2d7c5c884f109c21a7408e8a7f144a05b2027c0b30262003401b9231004211b45ad8b79170a13bc5af4021801a00840d4804716d900de07f80fb00b10036360800d0cf2319a006c08d001a2f646318c5d0df600dc2ec8c6500ca0f3a01bc4ef1866014c0da400d81f6054407086df18ca1b0401b8c650c763134620800d18661a0c0468c410df603bc08f85811671003602980f70019010e01f8da0807702c4089403582fa1b1c364934e80670424019401f821200ea00bc1b50072032a006c1ab24c9000602780008017043c000400981ce0002002c0ad0001000e0008005000602e405d80ad084a03ca002c003000a000402b8009000602e4056800b0186057c028400b8002000c05d80570012002c00780ad017218cc061805500a2101c09981410249002e02b8009000602ec0eb8107028604f4005800d0022017c39d8ae4801b02e405d80e1036a1a445fb8c8f0e7600345f58109029e1fd403987cb0086061400b807b097226841c182ce8013000400180b90176039c01a800b01ae01cc39c805f0e7201ac0da8bf702120aec004801e80d706d4006406380222af201ac001000602e405d80e7015a009c01a40578002000c07380890017000400180b9017602b401a400580160002001c0010276038407880e500c600140a1813d0d52015c07080f101ca018c0018005027a050c315405781c217742ec807e800b000403180e101e21d4c3a78147026a04bc3a88057060a053403b811705e2001437685d9198601ac0a481890236088c043812502be2e4c5ec408799862e4c1e0808714822eac54a80bc810f229c5ec8c9280d7069c049810080af038407880630e9e015c095800280af000409a806301c203c43a9874f028e04bc02b818901260404316405781c203c43a980630e9e0b5417c862d0bb20384078875300c61d3c16c816f048e015c047406388ea02cc0988063035e06dc8274063a09a06f491840158fde2054072857f01ae00549f5405f80be2f64038405581f603ca029c0af19a5010e25b80c100d5000e3a9874f05f20274179940f02b50006001805901fe000201dc1b5007500ce807809700d9006e00d81b51a79006e119802d189d002601686811129000e07d8001803604840008063006604343dd80030086094c6268c5d0a720022021cd911ada319429c847e8067048405786330002018c3dd80030066094c01bcba90082318a019cd9d18ca36945658bfe8003000408580b902410006000808300660c5490c92170382410a019c0330c6600045ff8083015e367418a86811e4a17c2019c001021a364400d8d6d0a723522000c00101f202ac3a786df00661814391809a8067000407c87530e9e010c09485088003014c02a82ff0602000490e80330cb2058490b4033a42a486412e8219106e02bc0218cc3006e325c0a2400180aa0bfc12e8219106e04c40008cc3024202bc01b872300aa0bfc1808b43019e19745038033028a057c28d81b280ab097c029c3910006015402986191409010e12180b10085018e05c810a8037018c08580b90035018e0318121010e02bc23a40879ea62ffc5ec8d9c80c70e449208063249e058c9268161010e19dc3a7875d015200cc37189f90d46019491a816502bd021e0148837249e021c05486e313f21c8c91a8cc3006646f4119815e82c302bc0d58160810f1d4c41b8029010e4bfc04e41638722493c307924082c31a5c6b741218242006e82d801b248105760088af880a305740d7805120c5057e14c80bc82bb419c00d9256824306bc0289056802b) (ReplayFast.packedGroup 5 0x48c0618010802f000c00080bb0016065a008c001000a488490f81c12089003e00e8003000202ec00580750325000e00e800f002e006c0158019000600440ba801d001a1bec18a8039003e090c05980b1171a460c342802f00d1007e0818a4d1a35005e00d802b0006004400e803902222e341c78d1b002a005c3488099018a052c04a401b97b2007200cc011036a04e469e401180220572004c00902a5005e00480ea802b00240444011802201c400a801d161e346c030868301d1005600b8b0f002e01c400a80f71ad1005600b8071001a0074084803500020014630802902120ca481c8a25002a007a00bc02b0012005c00080050006299200bc0010c66006c00e400d80120004319808b001a03340058017005a02e400c80df013d0066000808b019a005c01680b90016007407a80d8802f002400e808b046600043198681001a033400582b70bee21fc3fb8017017201e406f8ecd01b1005e00e808b001a1a040008633046617dc43f87f70056000c00b8233019a34fc1a181030212293406e4017801200ac001808b0d020004319801d046617dc43f87f70fd60adc006849b019a02cc12183430212005c03e80df018d005e00080cd06220acc09b9183035225aa008c02d003a08cc0008633189d003604580010c660334006802d15ae0072006c0010c660334005801d01720414064400b802200cc04580090076003403a8021002e335c0058126802f0084008803b001a01d400b80d1019a1a0c2c08169009a024200bc0750d1e00841c7860d04a604a43f480bf002d00360068011003a04fc4358084801b00cc00680110169003600e8019002203340108047019a0424006401981ba004600e86fb0022000431980270032009c008803f1629009e01d80410d1e18341c78129004e094c3f480bf00420162013c01d0df60c5400086330062319a00cc31500622b82008c009003a00ec0208021000218cc0ba86fb062a004440a88f7007200c46338baf1a4200640138c98806319e401840118012004408486fb0fde211c0ac8a25067e4f9453c86cf00c2144461781a9181a009c62c40418066010c631403b808200ec031801d008a031c08480b710d60292023c0f700d90116598803f172900ee0048033003a04c401d802100822cc40538baf1676453401c8b5e8083007409880010c661bec40886850062319a01dcb8d1022318a004c009000100ce020801c80571964000401d800200745fe80bd01762ffc0768ba8803b000401580b917fe1a0400e86330dee300c018c7370d2e226a015c02b005a2f72015c0010c660122011c0b9000100860578000803b0c5405e400d8056))) (q (ReplayFast.packedGroup 2 0x24007801d04663524006805b000218cc18a80250fbe205444b80db04ea4fac53f816705da06c42d884cb002605040b64009806e003c006801d001600f4001800f00123672007c0210007000c00080bb0016020c001800f000202ec00580391a39003e001831500b2000405d800b0d1a003c059801700ba) (q (ReplayFast.packedGroup 1 0x340088d490002061c6b684fd0a2201bc4274001801e007400680111a9200240038001000a1a040148233002a074c68e4011801e3672006c00f1b3a) (ReplayFast.packedGroup 0 0xc011800b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39836 : (runProg 6 (evenMask 217) (s39836,get4 s39836 0) p39836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h56 h63 h64 h68 h76 h84 h90 h91 h99 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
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
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R Z6780 u68 68),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),Z4471,(R Z7605 u99 99),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,(R Z6014 u68 68),Z2602,Z2602⟩⟩,⟨⟨Z267,Z3784,(R Z6878 u68 68),Z267⟩,⟨Z1038,Z4666,Z1038,Z1038⟩,⟨Z1885,(R (R Z5547 u106 106) u117 117),Z1885,Z1885⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6240,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z436,Z4094,Z7073,Z436⟩,⟨(R u71 Z1174 71),(R Z5032 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z5720 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4305 u90 90),Z7399,(R (R Z676 u30 30) u46 46)⟩,⟨Z1498,(R Z5294 u117 117),Z1498,Z1498⟩,⟨(R u126 Z2390 126),(R Z5833 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3331,(R Z6644 u99 99),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3635,(R Z6805 u68 68),(R u65 Z23 65)⟩,⟨Z859,(R Z4519 u107 107),Z7701,Z859⟩,⟨Z1754,(R Z5449 u91 91),Z1754,Z1754⟩,⟨Z2644,Z6052,Z2644,Z2644⟩⟩,⟨⟨Z297,Z3835,Z6897,Z297⟩,⟨Z1079,(R (R Z4707 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u40 Z1936 40),Z5603,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2851 u63 63),Z6300,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z515 u12 12),Z4199,Z7173,(R Z515 u12 12)⟩,⟨(R Z1232 u120 120),(R (R Z5204 u90 90) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2197,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2197,Z2197⟩,⟨Z3106,Z6488,Z3106,Z3106⟩⟩,⟨⟨Z700,(R (R Z4334 u91 91) u107 107),Z7500,Z700⟩,⟨Z1574,(R (R Z5320 u90 90) u91 91),Z1574,Z1574⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3384,(R Z6715 u68 68),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,(R (R Z6822 u68 68) u99 99),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4564 u106 106),(R (R Z7750 u28 28) u99 99),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,(R (R (R (R Z5472 u63 63) u91 91) u106 106) u127 127),Z1818,Z1818⟩,⟨(R u56 Z2678 56),Z6112,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z328 71),Z3875,Z6937,(R u71 Z328 71)⟩,⟨Z1113,Z4931,Z1113,Z1113⟩,⟨(R Z1976 u104 104),(R Z5659 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2940 57),Z6356,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4240 u117 117),(R Z7238 u28 28),(R u76 Z595 76)⟩,⟨(R Z1312 u28 28),(R Z5243 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2248,(R (R Z5775 u106 106) u117 117),Z2248,Z2248⟩,⟨(R u62 Z3181 62),Z6528,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4368 u63 63) u91 91) u127 127),(R Z7529 u28 28),(R u71 Z733 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5359 u90 90) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2503,(R Z5958 u68 68),Z2503,Z2503⟩,⟨Z3443,(R Z6735 u68 68),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R (R Z6847 u28 28) u68 68),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),(R Z4614 u107 107),(R Z7802 u99 99),(R Z969 u91 91)⟩,⟨Z1834,(R (R Z5495 u91 91) u117 117),Z1834,Z1834⟩,⟨Z2722,Z6176,Z2722,Z2722⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4059 u90 90),Z6990,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1137 7),(R (R Z4962 u91 91) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5689 u117 117),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u121 Z2956 121),Z6394,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,(R Z4270 u90 90),Z7309,Z629⟩,⟨Z1459,(R (R Z5268 u106 106) u107 107),Z1459,Z1459⟩,⟨Z2313,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2313,Z2313⟩,⟨(R u126 Z3210 126),(R Z6574 u99 99),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z782,Z4423,Z7584,Z782⟩,⟨Z1652,(R (R Z5383 u90 90) u107 107),Z1652,Z1652⟩,⟨(R u121 Z2548 121),(R Z5984 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3512,(R Z6753 u68 68),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3606,(R Z6785 u68 68),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z4480 u107 107),Z7627,(R u1 Z827 1)⟩,⟨Z1714,(R Z5423 u91 91),Z1714,Z1714⟩,⟨Z2611,(R Z6022 u68 68),Z2611,Z2611⟩⟩,⟨⟨Z271,Z3805,Z6884,Z271⟩,⟨Z1047,Z4674,Z1047,Z1047⟩,⟨Z1895,Z5559,Z1895,Z1895⟩,⟨(R u62 Z2790 62),Z6252,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z459,(R Z4107 u117 117),Z7092,Z459⟩,⟨(R u20 Z1187 20),Z5040,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5727,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z3032 57),Z6440,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z680,(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7416 u99 99),Z680⟩,⟨(R u126 Z1536 126),(R Z5299 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2406,(R Z5839 u117 117),Z2406,Z2406⟩,⟨Z3341,(R Z6652 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z6809 u68 68),(R u65 Z27 65)⟩,⟨Z873,Z4527,(R Z7712 u99 99),Z873⟩,⟨(R Z1762 u106 106),(R Z5456 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,(R Z6062 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z312 7),Z3854,Z6901,(R u7 Z312 7)⟩,⟨Z1095,(R (R (R Z4717 u63 63) u117 117) u127 127),Z1095,Z1095⟩,⟨Z1955,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1955,Z1955⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6312 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z573 76),Z4208,Z7202,(R u76 Z573 76)⟩,⟨(R u57 Z1239 57),(R Z5210 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2204,Z2204⟩,⟨Z3117,Z6500,Z3117,Z3117⟩⟩,⟨⟨Z704,(R Z4342 u91 91),(R Z7512 u28 28),Z704⟩,⟨Z1581,(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),Z1581,Z1581⟩,⟨Z2454,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2454,Z2454⟩,⟨Z3390,(R Z6719 u68 68),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R (R Z6832 u68 68) u99 99),(R u1 Z43 1)⟩,⟨(R Z915 u90 90),(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z7757 u28 28),(R Z915 u90 90)⟩,⟨Z1822,(R (R Z5476 u91 91) u107 107),Z1822,Z1822⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6124,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z332 71),Z3879,Z6950,(R u71 Z332 71)⟩,⟨Z1118,(R (R Z4942 u90 90) u106 106),Z1118,Z1118⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5665 u106 106),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z2944 57),(R Z6362 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z599,(R (R Z4249 u63 63) u127 127),(R Z7254 u28 28),Z599⟩,⟨Z1355,(R Z5249 u107 107),Z1355,Z1355⟩,⟨Z2256,(R (R (R Z5782 u63 63) u106 106) u127 127),Z2256,Z2256⟩,⟨(R u126 Z3198 126),(R Z6538 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4387 u107 107),(R Z7548 u99 99),(R u71 Z742 71)⟩,⟨Z1635,(R Z5366 u90 90),Z1635,Z1635⟩,⟨Z2507,(R Z5963 u68 68),Z2507,Z2507⟩,⟨Z3454,(R Z6740 u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z194,Z3754,(R (R Z6856 u68 68) u99 99),Z194⟩,⟨(R u20 Z976 20),(R (R (R Z4620 u63 63) u107 107) u127 127),Z7849,(R u20 Z976 20)⟩,⟨Z1838,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1838,Z1838⟩,⟨Z2732,Z6192,Z2732,Z2732⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4068,(R Z7009 u99 99),(R (R Z386 u68 68) u104 104)⟩,⟨(R u7 Z1145 7),Z4986,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2041 40),(R (R Z5697 u63 63) u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2960 121),Z6406,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z644,(R (R Z4276 u90 90) u106 106),(R Z7325 u99 99),Z644⟩,⟨(R Z1470 u30 30),(R (R Z5273 u106 106) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2325,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2325,Z2325⟩,⟨(R (R Z3315 u120 120) u127 127),Z6592,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z787,(R Z4435 u107 107),(R (R Z7590 u28 28) u99 99),Z787⟩,⟨Z1656,(R Z5390 u90 90),Z1656,Z1656⟩,⟨Z2570,(R (R Z5991 u28 28) u68 68),Z2570,Z2570⟩,⟨Z3531,(R (R Z6757 u68 68) u99 99),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z6791 u68 68),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4490,(R Z7646 u28 28),(R u65 Z843 65)⟩,⟨Z1726,(R Z5431 u91 91),Z1726,Z1726⟩,⟨Z2620,Z6030,Z2620,Z2620⟩⟩,⟨⟨Z289,Z3823,Z6888,Z289⟩,⟨Z1060,Z4688,Z1060,Z1060⟩,⟨Z1919,(R Z5573 u117 117),Z1919,Z1919⟩,⟨(R u126 Z2818 126),Z6264,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4118 u63 63) u127 127),(R Z7118 u28 28),(R Z464 u12 12)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5047 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2159 u46 46),(R Z5734 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6448,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z685,(R Z4318 u91 91),(R Z7461 u99 99),Z685⟩,⟨(R Z1547 u90 90),(R (R Z5306 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2423,(R (R Z5846 u63 63) u127 127),Z2423,Z2423⟩,⟨Z3355,Z6700,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z6814 u68 68),(R u65 Z31 65)⟩,⟨(R u20 Z878 20),(R Z4539 u117 117),Z7728,(R u20 Z878 20)⟩,⟨Z1770,(R Z5462 u91 91),Z1770,Z1770⟩,⟨(R Z2665 u99 99),(R Z6074 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z319 71),Z3861,Z6918,(R u71 Z319 71)⟩,⟨(R Z1101 u30 30),(R (R Z4730 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1960,Z5638,Z1960,Z1960⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z6324 u99 99),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4216 u106 106),Z7216,(R u76 Z579 76)⟩,⟨(R u57 Z1250 57),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2209,(R (R Z5764 u106 106) u117 117),Z2209,Z2209⟩,⟨Z3121,(R Z6508 u99 99),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z713 7),(R Z4350 u91 91),Z7518,(R u7 Z713 7)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5346 u90 90),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u40 Z2472 40),Z5902,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3417,(R Z6723 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R Z6838 u68 68),(R u65 Z68 65)⟩,⟨(R u20 Z922 20),(R Z4592 u107 107),(R Z7766 u28 28),(R u20 Z922 20)⟩,⟨Z1826,(R Z5486 u91 91),Z1826,Z1826⟩,⟨Z2695,(R Z6132 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z336 7),Z3931,(R Z6961 u28 28),(R u7 Z336 7)⟩,⟨Z1124,(R Z4953 u91 91),Z1124,Z1124⟩,⟨(R u7 Z1993 7),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),Z6370,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z615,(R (R Z4256 u90 90) u91 91),(R Z7274 u99 99),Z615⟩,⟨Z1361,(R Z5258 u106 106),Z1361,Z1361⟩,⟨Z2285,(R Z5789 u107 107),Z2285,Z2285⟩,⟨(R u126 Z3202 126),(R Z6554 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4399,(R Z7568 u28 28),(R u71 Z749 71)⟩,⟨Z1640,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1640,Z1640⟩,⟨(R u57 Z2522 57),(R Z5970 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3470,(R Z6745 u68 68),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3762,(R Z6862 u68 68),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z986 20),(R (R Z4646 u63 63) u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R Z1867 u68 68) u99 99) u104 104),Z5516,(R (R (R Z1867 u68 68) u99 99) u104 104),(R (R (R Z1867 u68 68) u99 99) u104 104)⟩,⟨Z2741,Z6204,Z2741,Z2741⟩⟩,⟨⟨(R u1 Z398 1),Z4076,Z7037,(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z5001 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 (R u40 Z2046 40) 56),(R (R Z5707 u63 63) u127 127),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u121 Z2964 121),(R Z6411 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z650,(R Z4284 u90 90),Z7332,Z650⟩,⟨Z1481,(R Z5279 u107 107),Z1481,Z1481⟩,⟨Z2344,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2344,Z2344⟩,⟨Z3320,(R Z6604 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z796 76),Z4443,(R Z7595 u28 28),(R u76 Z796 76)⟩,⟨(R u1 Z1663 1),(R Z5397 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z5998 u68 68),Z2582,Z2582⟩,⟨Z3566,(R Z6762 u68 68),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z6798 u68 68),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4506,(R Z7693 u28 28),(R u65 Z851 65)⟩,⟨Z1735,(R (R Z5439 u91 91) u117 117),Z1735,Z1735⟩,⟨Z2632,Z6044,Z2632,Z2632⟩⟩,⟨⟨Z293,Z3828,Z6892,Z293⟩,⟨(R Z1074 u117 117),(R (R Z4692 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1923 u117 117),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2828 56),Z6281,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z493,(R Z4192 u90 90),(R Z7135 u28 28),Z493⟩,⟨Z1222,(R Z5195 u90 90),Z1222,Z1222⟩,⟨Z2191,Z5741,Z2191,Z2191⟩,⟨(R (R Z3094 u28 28) u64 64),Z6464,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z692,(R Z4327 u91 91),Z7490,Z692⟩,⟨Z1558,(R (R Z5314 u90 90) u91 91),Z1558,Z1558⟩,⟨Z2429,(R Z5853 u117 117),Z2429,Z2429⟩,⟨Z3375,Z6710,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R Z6818 u68 68),Z35⟩,⟨Z882,(R (R Z4554 u106 106) u107 107),(R Z7739 u28 28),Z882⟩,⟨Z1788,(R (R Z5467 u91 91) u106 106),Z1788,Z1788⟩,⟨(R u56 Z2672 56),Z6098,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z324 71),Z3866,(R Z6922 u28 28),(R u71 Z324 71)⟩,⟨Z1105,(R Z4922 u91 91),Z1105,Z1105⟩,⟨(R Z1972 u104 104),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6340,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u76 Z588 76),Z4226,Z7223,(R u76 Z588 76)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5231 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2243,(R (R Z5770 u106 106) u117 117),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6520,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4362 u91 91),(R Z7523 u28 28),(R u7 Z720 7)⟩,⟨Z1606,(R (R Z5353 u90 90) u106 106),Z1606,Z1606⟩,⟨Z2487,Z5918,Z2487,Z2487⟩,⟨Z3427,(R Z6729 u68 68),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R (R Z6842 u28 28) u68 68),Z88⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4598 u107 107),(R Z7780 u99 99),(R (R Z964 u84 84) u91 91)⟩,⟨(R u40 Z1830 40),(R (R Z5490 u91 91) u117 117),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6148,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z3967,Z6974,(R u7 Z340 7)⟩,⟨Z1128,(R Z4958 u91 91),Z1128,Z1128⟩,⟨(R u71 Z2018 71),(R Z5678 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6380,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z623,(R Z4263 u90 90),(R Z7297 u28 28),Z623⟩,⟨(R u76 Z1439 76),Z5263,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5796 u107 107),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3206 126),(R Z6562 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z774,(R (R Z4418 u63 63) u127 127),Z7576,Z774⟩,⟨Z1646,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1646,Z1646⟩,⟨(R u121 Z2535 121),(R Z5977 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,(R Z6749 u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3778,(R (R Z6867 u68 68) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),Z4654,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1873,Z5527,Z1873,Z1873⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6224,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4084 u106 106),(R Z7058 u28 28),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 Z2052 40),(R Z5715 u106 106),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6420,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z654,(R Z4292 u90 90),(R Z7359 u28 28),Z654⟩,⟨Z1490,Z5290,Z1490,Z1490⟩,⟨(R u126 Z2377 126),(R Z5824 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3324,Z6628,Z3324,Z3324⟩⟩,⟨⟨Z800,Z4464,Z7601,Z800⟩,⟨(R u1 Z1674 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2589,(R (R Z6003 u68 68) u99 99),Z2589,Z2589⟩,⟨Z3572,(R (R Z6772 u68 68) u99 99),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R Z6781 u68 68),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4474 u106 106),(R Z7614 u99 99),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,(R Z6016 u68 68),Z2607,Z2607⟩⟩,⟨⟨Z268,Z3789,(R Z6879 u68 68),Z268⟩,⟨Z1041,(R (R Z4670 u63 63) u127 127),Z1041,Z1041⟩,⟨Z1888,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1888,Z1888⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6244,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z440,Z4095,Z7076,Z440⟩,⟨(R u71 Z1175 71),(R (R Z5035 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),(R (R Z5721 u107 107) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3020 57),Z6434,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4306 u90 90),Z7400,(R (R Z677 u30 30) u46 46)⟩,⟨Z1499,Z5296,Z1499,Z1499⟩,⟨(R u126 Z2394 126),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3333,(R Z6646 u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3641,(R Z6806 u68 68),(R u65 Z24 65)⟩,⟨Z864,(R Z4520 u107 107),(R Z7705 u99 99),Z864⟩,⟨Z1757,(R (R Z5450 u91 91) u117 117),Z1757,Z1757⟩,⟨Z2646,Z6056,Z2646,Z2646⟩⟩,⟨⟨Z298,Z3837,Z6898,Z298⟩,⟨Z1082,(R (R Z4708 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u40 Z1937 40),Z5606,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6304,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4200,Z7175,(R Z518 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5206 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2198,(R (R Z5752 u63 63) u127 127),Z2198,Z2198⟩,⟨Z3107,Z6492,Z3107,Z3107⟩⟩,⟨⟨Z701,(R (R Z4335 u91 91) u107 107),Z7501,Z701⟩,⟨(R Z1577 u63 63),(R (R Z5321 u90 90) u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2451 u127 127),(R (R Z5862 u63 63) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3385,(R Z6716 u68 68),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R (R Z6829 u28 28) u68 68),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4576 u106 106) u117 117),(R (R Z7751 u28 28) u99 99),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1819 40),(R (R Z5473 u91 91) u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6116,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u71 Z329 71),Z3876,(R Z6939 u99 99),(R u71 Z329 71)⟩,⟨Z1114,(R Z4933 u117 117),Z1114,Z1114⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6358,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4246,(R Z7241 u99 99),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5245,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2250,(R Z5777 u106 106),Z2250,Z2250⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6532,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4370,(R Z7530 u28 28),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5361 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u104 104),(R Z5960 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3445,(R Z6737 u68 68),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3741,(R (R Z6849 u68 68) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z971 20),(R Z4615 u107 107),Z7813,(R u20 Z971 20)⟩,⟨(R u40 Z1835 40),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2723,Z6180,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z362 71),(R Z4060 u90 90),(R Z6993 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2035 40),Z5691,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 Z2957 121),Z6398,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z631,(R Z4272 u90 90),Z7320,Z631⟩,⟨Z1461,(R Z5269 u106 106),Z1461,Z1461⟩,⟨(R Z2316 u46 46),(R Z5802 u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3302 126),(R Z6576 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4430 u106 106),Z7587,(R Z783 u12 12)⟩,⟨Z1653,(R (R Z5384 u90 90) u107 107),Z1653,Z1653⟩,⟨Z2560,(R Z5986 u68 68),Z2560,Z2560⟩,⟨Z3519,(R (R Z6754 u28 28) u68 68),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3609,(R (R Z6786 u68 68) u99 99),(R u1 Z11 1)⟩,⟨(R u1 Z828 1),Z4486,Z7628,(R u1 Z828 1)⟩,⟨Z1720,(R Z5426 u91 91),Z1720,Z1720⟩,⟨Z2612,(R Z6024 u68 68),Z2612,Z2612⟩⟩,⟨⟨Z272,Z3806,Z6885,Z272⟩,⟨Z1049,(R Z4679 u117 117),Z1049,Z1049⟩,⟨Z1897,(R (R Z5565 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u62 Z2792 62),(R Z6254 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z460,(R Z4108 u117 117),(R Z7097 u28 28),Z460⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5041 u63 63) u127 127),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2145,(R Z5728 u117 117),Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z6442,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z681,(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7424 u28 28),Z681⟩,⟨(R u126 Z1541 126),Z5301,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2408,Z5841,Z2408,Z2408⟩,⟨Z3351,Z6664,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z6810 u68 68),(R u65 Z28 65)⟩,⟨(R u20 Z875 20),Z4528,(R Z7714 u99 99),(R u20 Z875 20)⟩,⟨(R Z1763 u106 106),(R Z5457 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2662 u99 99),(R Z6064 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z316 7),Z3858,Z6902,(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1956,(R (R Z5631 u63 63) u127 127),Z1956,Z1956⟩,⟨(R (R Z2876 u120 120) u127 127),Z6316,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4212,Z7203,(R u76 Z575 76)⟩,⟨(R u57 Z1242 57),(R Z5211 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,(R (R Z5759 u106 106) u107 107),Z2206,Z2206⟩,⟨Z3118,Z6502,Z3118,Z3118⟩⟩,⟨⟨Z705,(R Z4344 u91 91),Z7513,Z705⟩,⟨Z1582,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1582,Z1582⟩,⟨(R u40 Z2459 40),Z5890,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3412,(R Z6720 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R Z6833 u68 68),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4587 u63 63) u106 106) u127 127),(R Z7763 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1823 40),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6126,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z333 71),Z3881,(R Z6952 u99 99),(R u71 Z333 71)⟩,⟨Z1119,(R (R Z4943 u90 90) u107 107),Z1119,Z1119⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5666 u106 106),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z2945 57),(R Z6363 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z605,(R (R Z4251 u63 63) u127 127),(R Z7255 u28 28),Z605⟩,⟨Z1358,Z5253,Z1358,Z1358⟩,⟨Z2259,(R (R Z5784 u106 106) u117 117),Z2259,Z2259⟩,⟨(R u126 Z3199 126),(R (R Z6542 u28 28) u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4388 u107 107),Z7561,(R u71 Z745 71)⟩,⟨Z1637,(R (R Z5369 u90 90) u117 117),Z1637,Z1637⟩,⟨(R u57 Z2509 57),(R Z5964 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3456,(R (R Z6741 u68 68) u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3756,(R Z6857 u68 68),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z977 20),(R Z4636 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1858,Z5509,Z1858,Z1858⟩,⟨Z2735,(R Z6194 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z387,Z4070,Z7014,Z387⟩,⟨(R u7 Z1146 7),(R (R Z4990 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5698 u117 117),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u121 Z2961 121),Z6408,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z646,(R (R Z4278 u90 90) u107 107),Z7326,Z646⟩,⟨(R Z1472 u30 30),(R Z5275 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2336,(R (R Z5807 u107 107) u117 117),Z2336,Z2336⟩,⟨Z3317,Z6596,Z3317,Z3317⟩⟩,⟨⟨Z788,Z4438,(R Z7591 u28 28),Z788⟩,⟨Z1657,(R (R Z5393 u90 90) u117 117),Z1657,Z1657⟩,⟨Z2576,(R (R Z5992 u28 28) u68 68),Z2576,Z2576⟩,⟨Z3534,(R Z6758 u68 68),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R Z6794 u68 68),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4494,(R Z7650 u28 28),(R u65 Z845 65)⟩,⟨Z1729,(R Z5432 u91 91),Z1729,Z1729⟩,⟨Z2623,Z6032,Z2623,Z2623⟩⟩,⟨⟨Z290,Z3824,Z6889,Z290⟩,⟨Z1070,(R (R Z4689 u63 63) u127 127),Z1070,Z1070⟩,⟨(R Z1920 u117 117),(R (R Z5576 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6266 u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4119 u63 63) u127 127),(R Z7129 u28 28),(R u76 Z467 76)⟩,⟨(R u56 Z1197 56),(R (R Z5050 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2160,(R (R Z5737 u63 63) u127 127),Z2160,Z2160⟩,⟨Z3071,Z6452,Z3071,Z3071⟩⟩,⟨⟨Z686,(R Z4319 u91 91),Z7466,Z686⟩,⟨Z1553,(R Z5308 u117 117),Z1553,Z1553⟩,⟨(R Z2425 u63 63),(R Z5848 u117 117),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3359,Z6702,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z6815 u68 68),(R u65 Z32 65)⟩,⟨(R u20 Z879 20),(R Z4540 u117 117),Z7729,(R u20 Z879 20)⟩,⟨Z1773,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1773,Z1773⟩,⟨Z2666,(R Z6076 u99 99),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z320 71),Z3862,Z6919,(R u71 Z320 71)⟩,⟨(R Z1102 u30 30),(R (R Z4731 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1968,(R (R Z5642 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u56 Z2885 56),Z6328,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4220 u107 107),(R Z7217 u28 28),(R u76 Z582 76)⟩,⟨(R u57 Z1251 57),Z5222,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2210,(R Z5766 u106 106),Z2210,Z2210⟩,⟨Z3123,Z6510,Z3123,Z3123⟩⟩,⟨⟨(R u7 Z714 7),(R Z4352 u91 91),Z7520,(R u7 Z714 7)⟩,⟨(R Z1603 u127 127),(R Z5347 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5906,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3422,(R (R Z6724 u68 68) u99 99),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R (R Z6839 u28 28) u68 68),(R u65 Z69 65)⟩,⟨(R u20 Z926 20),(R Z4594 u107 107),(R Z7768 u28 28),(R u20 Z926 20)⟩,⟨Z1827,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1827,Z1827⟩,⟨Z2700,Z6136,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z337 7),(R Z3939 u107 107),(R Z6964 u99 99),(R u7 Z337 7)⟩,⟨Z1125,(R Z4954 u91 91),Z1125,Z1125⟩,⟨(R u7 Z1995 7),(R Z5673 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z6372,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z618,(R Z4258 u90 90),(R Z7276 u99 99),Z618⟩,⟨(R Z1363 u28 28),Z5260,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2286 76),(R (R Z5792 u107 107) u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3203 126),(R Z6555 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4400,Z7569,(R u71 Z751 71)⟩,⟨Z1642,(R (R Z5374 u90 90) u106 106),Z1642,Z1642⟩,⟨(R u57 Z2524 57),(R Z5972 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3471,(R Z6746 u68 68),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,(R (R Z6863 u68 68) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z989 20),(R (R Z4647 u63 63) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1868 u68 68) u99 99),(R Z5517 u117 117),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨Z2743,(R Z6206 u99 99),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z415 65),Z4079,Z7038,(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R Z5008 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5710 u106 106),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z2965,(R Z6412 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z651,(R Z4286 u90 90),(R Z7333 u28 28),Z651⟩,⟨Z1484,(R Z5280 u107 107),Z1484,Z1484⟩,⟨Z2345,Z5818,Z2345,Z2345⟩,⟨Z3321,Z6620,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z797 76),Z4446,(R Z7596 u28 28),(R u76 Z797 76)⟩,⟨(R u1 Z1666 1),(R (R Z5399 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2584,(R Z6000 u68 68),Z2584,Z2584⟩,⟨Z3568,(R Z6764 u68 68),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R (R Z6799 u68 68) u99 99),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z4510 u63 63) u127 127),(R Z7695 u28 28),(R u65 Z853 65)⟩,⟨Z1741,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1741,Z1741⟩,⟨Z2635,Z6046,Z2635,Z2635⟩⟩,⟨⟨Z294,Z3829,Z6893,Z294⟩,⟨(R Z1075 u117 117),(R Z4696 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1924,(R (R Z5586 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u56 Z2829 56),Z6284,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z506,(R Z4194 u91 91),(R Z7145 u99 99),Z506⟩,⟨(R Z1229 u84 84),(R Z5197 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2193,(R (R Z5742 u63 63) u127 127),Z2193,Z2193⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6468 u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z693,(R Z4328 u91 91),(R Z7491 u28 28),Z693⟩,⟨Z1559,(R (R Z5315 u90 90) u91 91),Z1559,Z1559⟩,⟨Z2431,Z5855,Z2431,Z2431⟩,⟨Z3376,Z6712,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R (R Z6819 u28 28) u68 68),(R u1 Z36 1)⟩,⟨Z883,(R (R Z4555 u106 106) u107 107),(R (R Z7741 u28 28) u99 99),Z883⟩,⟨Z1789,(R (R Z5468 u91 91) u106 106),Z1789,Z1789⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6100,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u71 Z325 71),Z3868,Z6923,(R u71 Z325 71)⟩,⟨Z1106,Z4924,Z1106,Z1106⟩,⟨(R Z1973 u104 104),(R (R Z5652 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6348,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u76 Z591 76),Z4228,(R Z7228 u28 28),(R u76 Z591 76)⟩,⟨Z1296,(R (R Z5234 u63 63) u127 127),Z1296,Z1296⟩,⟨Z2244,(R Z5772 u106 106),Z2244,Z2244⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6524,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4363 u91 91),(R (R Z7524 u28 28) u99 99),(R u7 Z722 7)⟩,⟨Z1614,(R (R Z5354 u90 90) u107 107),Z1614,Z1614⟩,⟨Z2490,Z5930,Z2490,Z2490⟩,⟨Z3428,(R Z6731 u68 68),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,(R (R Z6844 u28 28) u68 68),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R Z4602 u107 107),(R Z7797 u99 99),(R Z966 u84 84)⟩,⟨(R u40 Z1831 40),(R Z5492 u91 91),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2716 u84 84),Z6160,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4055,Z6980,(R u40 (R u7 Z341 7) 40)⟩,⟨Z1129,(R Z4959 u91 91),Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6387,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,(R Z4266 u90 90),Z7298,Z625⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5264 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2295,(R Z5797 u107 107),Z2295,Z2295⟩,⟨(R u126 Z3207 126),(R Z6568 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4419 u63 63) u127 127),Z7577,(R Z779 u12 12)⟩,⟨Z1649,(R (R Z5380 u90 90) u106 106),Z1649,Z1649⟩,⟨(R u121 Z2541 121),(R Z5978 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3503,(R Z6750 u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z247,Z3780,(R (R Z6868 u68 68) u99 99),Z247⟩,⟨Z1023,Z4656,Z1023,Z1023⟩,⟨Z1876,(R (R Z5531 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u62 Z2777 62),Z6228,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4086 u107 107),Z7059,(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R Z5023 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R (R (R Z5716 u63 63) u106 106) u127 127),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6422 u99 99),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z657,(R Z4294 u90 90),Z7367,Z657⟩,⟨Z1495,(R (R Z5291 u63 63) u127 127),Z1495,Z1495⟩,⟨(R u126 Z2382 126),(R (R Z5827 u63 63) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3325,(R Z6632 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z4466 u63 63) u127 127),Z7602,(R u76 Z803 76)⟩,⟨(R u1 Z1675 1),(R Z5406 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2590,(R (R Z6004 u68 68) u99 99),Z2590,Z2590⟩,⟨Z3574,(R Z6773 u68 68),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z6782 u68 68),(R u1 Z5 1)⟩,⟨(R u1 Z821 1),(R Z4476 u106 106),(R Z7615 u99 99),(R u1 Z821 1)⟩,⟨(R u65 Z1704 65),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2608,(R Z6018 u68 68),Z2608,Z2608⟩⟩,⟨⟨Z269,Z3801,(R Z6880 u68 68),Z269⟩,⟨Z1044,(R (R Z4671 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1893,(R (R Z5555 u107 107) u117 117),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6245,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z450,Z4096,(R Z7085 u28 28),Z450⟩,⟨Z1182,Z5036,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z6436,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4307 u90 90),(R Z7404 u99 99),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),(R (R Z5297 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,(R (R Z5837 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3335,(R Z6648 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R Z6807 u68 68),(R u65 Z25 65)⟩,⟨(R u20 Z866 20),Z4524,Z7708,(R u20 Z866 20)⟩,⟨(R Z1759 u106 106),(R (R (R Z5453 u63 63) u91 91) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2648,Z6058,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z304 7),Z3839,Z6899,(R u7 Z304 7)⟩,⟨Z1083,(R Z4714 u117 117),Z1083,Z1083⟩,⟨(R u40 Z1940 40),(R (R Z5607 u63 63) u127 127),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6308,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z519,Z4203,Z7179,Z519⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2200,(R (R Z5754 u106 106) u107 107),Z2200,Z2200⟩,⟨Z3114,(R Z6495 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z702,(R (R Z4336 u91 91) u107 107),Z7503,Z702⟩,⟨(R Z1578 u63 63),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3386,(R Z6717 u68 68),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R Z6830 u68 68),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R Z4582 u106 106),(R (R Z7752 u28 28) u99 99),(R Z913 u84 84)⟩,⟨Z1820,(R (R Z5474 u91 91) u107 107),Z1820,Z1820⟩,⟨Z2680,Z6118,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z330 71),Z3877,Z6940,(R u71 Z330 71)⟩,⟨Z1115,(R (R Z4936 u63 63) u127 127),Z1115,Z1115⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5662 u63 63) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z2942 57),Z6359,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4247,Z7244,(R u76 (R Z597 u68 68) 76)⟩,⟨Z1352,(R (R Z5246 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2253,(R (R (R Z5778 u63 63) u106 106) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3195 126),(R Z6534 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4375,(R Z7532 u99 99),(R u71 Z739 71)⟩,⟨Z1633,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1633,Z1633⟩,⟨(R Z2505 u104 104),(R Z5961 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3446,(R (R Z6738 u28 28) u68 68),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,(R Z6850 u68 68),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z973 20),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7828 u99 99),(R u20 Z973 20)⟩,⟨(R u40 Z1836 40),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2725,Z6184,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z363 71),(R Z4062 u91 91),(R (R Z6994 u28 28) u99 99),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z4969 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R (R Z5692 u63 63) u127 127),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u121 Z2958 121),Z6400,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z632,(R (R Z4274 u90 90) u106 106),(R Z7322 u28 28),Z632⟩,⟨Z1464,(R Z5271 u106 106),Z1464,Z1464⟩,⟨(R Z2318 u46 46),(R (R Z5803 u107 107) u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3303 126),Z6580,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z784 u12 12),(R Z4431 u106 106),(R Z7588 u28 28),(R Z784 u12 12)⟩,⟨Z1654,(R (R Z5388 u90 90) u107 107),Z1654,Z1654⟩,⟨Z2563,(R Z5988 u68 68),Z2563,Z2563⟩,⟨Z3524,(R Z6755 u68 68),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3610,(R Z6789 u68 68),(R u1 Z12 1)⟩,⟨(R u1 Z830 1),Z4487,(R Z7636 u99 99),(R u1 Z830 1)⟩,⟨Z1723,(R (R Z5427 u91 91) u117 117),Z1723,Z1723⟩,⟨Z2613,(R Z6026 u68 68),Z2613,Z2613⟩⟩,⟨⟨Z287,Z3809,Z6886,Z287⟩,⟨Z1051,(R Z4680 u117 117),Z1051,Z1051⟩,⟨Z1899,(R Z5568 u117 117),Z1899,Z1899⟩,⟨(R u126 Z2815 126),(R Z6256 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4114,(R Z7100 u99 99),(R Z461 u12 12)⟩,⟨(R u56 Z1191 56),(R Z5043 u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2151,Z5730,Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z6443,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z682,(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7434 u28 28),Z682⟩,⟨(R u126 Z1542 126),(R (R Z5302 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2412,(R (R Z5842 u63 63) u127 127),Z2412,Z2412⟩,⟨Z3352,Z6672,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R (R Z6811 u68 68) u99 99),(R u65 Z29 65)⟩,⟨(R u20 Z876 20),Z4531,(R Z7716 u99 99),(R u20 Z876 20)⟩,⟨(R Z1764 u106 106),(R Z5459 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2663 u99 99),Z6068,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z317 7),Z3859,Z6905,(R u7 Z317 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1957,Z5636,Z1957,Z1957⟩,⟨(R (R Z2877 u117 117) u127 127),Z6318,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4214 u106 106),Z7204,(R u76 Z576 76)⟩,⟨(R u57 Z1244 57),(R Z5217 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z2207,Z2207⟩,⟨Z3119,Z6504,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z707 7),(R Z4346 u91 91),Z7514,(R u7 Z707 7)⟩,⟨(R Z1600 u91 91),(R Z5341 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2461,Z5894,Z2461,Z2461⟩,⟨Z3413,(R (R Z6721 u28 28) u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R Z6835 u68 68),(R u65 Z66 65)⟩,⟨Z917,(R (R (R Z4588 u63 63) u106 106) u127 127),(R Z7764 u28 28),Z917⟩,⟨(R u40 Z1824 40),(R (R (R (R Z5480 u63 63) u91 91) u107 107) u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u20 Z2686 20),Z6128,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z334,(R Z3911 u90 90),Z6957,Z334⟩,⟨Z1121,(R Z4946 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R (R Z5668 u106 106) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z6364 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z606,(R (R Z4252 u63 63) u127 127),Z7262,Z606⟩,⟨Z1359,(R Z5254 u117 117),Z1359,Z1359⟩,⟨(R Z2266 u12 12),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3200 126),(R (R Z6544 u28 28) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4392,Z7566,(R u71 Z746 71)⟩,⟨Z1638,(R Z5371 u90 90),Z1638,Z1638⟩,⟨(R u57 Z2512 57),(R Z5966 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3458,(R Z6742 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3757,(R Z6859 u68 68),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z980 20),Z4643,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5513,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2738,(R Z6196 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u1 Z389 1),Z4074,(R Z7018 u99 99),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z4997,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2043 40),(R (R Z5701 u63 63) u127 127),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u121 Z2962 121),(R Z6409 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z647,(R (R Z4279 u90 90) u107 107),Z7329,Z647⟩,⟨Z1475,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1475,Z1475⟩,⟨Z2339,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2339,Z2339⟩,⟨Z3318,Z6600,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z790 76),Z4440,(R Z7593 u28 28),(R u76 Z790 76)⟩,⟨Z1658,(R Z5395 u90 90),Z1658,Z1658⟩,⟨Z2579,(R Z5994 u68 68),Z2579,Z2579⟩,⟨Z3563,(R Z6760 u68 68),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R Z6795 u68 68),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4496,(R Z7688 u28 28),(R u65 Z847 65)⟩,⟨Z1732,(R Z5436 u91 91),Z1732,Z1732⟩,⟨Z2625,Z6036,Z2625,Z2625⟩⟩,⟨⟨Z291,Z3826,Z6890,Z291⟩,⟨(R Z1072 u117 117),(R (R Z4690 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1921 u117 117),(R Z5577 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2825,(R Z6268 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4120 u63 63) u127 127),(R (R Z7130 u28 28) u99 99),(R u76 Z477 76)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2161 u46 46),Z5738,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3092 u64 64),(R Z6456 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z687,(R Z4322 u91 91),(R Z7472 u99 99),Z687⟩,⟨Z1554,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1554,Z1554⟩,⟨(R Z2426 u63 63),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3372,Z6704,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,(R Z6816 u68 68),(R u65 Z33 65)⟩,⟨(R u20 Z880 20),Z4547,(R Z7737 u28 28),(R u20 Z880 20)⟩,⟨Z1779,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1779,Z1779⟩,⟨(R u56 Z2667 56),Z6080,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 Z321 71),Z3863,Z6920,(R u71 Z321 71)⟩,⟨Z1103,(R (R Z4732 u63 63) u127 127),Z1103,Z1103⟩,⟨Z1969,(R Z5643 u117 117),Z1969,Z1969⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6334,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u76 Z584 76),Z4223,Z7218,(R u76 Z584 76)⟩,⟨(R u121 Z1279 121),Z5224,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,(R (R (R Z5767 u63 63) u106 106) u127 127),Z2212,Z2212⟩,⟨Z3124,Z6512,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4354 u91 91) u117 117),Z7521,(R u7 Z716 7)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2481,Z5910,Z2481,Z2481⟩,⟨Z3424,(R Z6727 u68 68),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R (R Z6840 u28 28) u68 68),(R u65 Z70 65)⟩,⟨Z943,(R Z4595 u107 107),(R Z7769 u99 99),Z943⟩,⟨Z1828,(R Z5488 u91 91),Z1828,Z1828⟩,⟨Z2706,(R Z6142 u99 99),Z2706,Z2706⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3947,(R Z6972 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1126,(R Z4955 u91 91),Z1126,Z1126⟩,⟨(R u7 Z1996 7),(R Z5674 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R Z6374 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z620,(R Z4260 u90 90),Z7294,Z620⟩,⟨(R Z1364 u28 28),Z5261,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2287 76),(R Z5794 u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3204 126),(R Z6558 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z754,(R Z4408 u117 117),Z7572,Z754⟩,⟨Z1643,(R (R Z5375 u90 90) u106 106),Z1643,Z1643⟩,⟨(R u57 Z2525 57),(R Z5974 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3472,(R Z6747 u68 68),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3773,(R (R Z6865 u68 68) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4648 u63 63) u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u104 104),(R (R Z5520 u63 63) u127 127),(R (R (R Z1869 u68 68) u99 99) u104 104),(R (R (R Z1869 u68 68) u99 99) u104 104)⟩,⟨Z2744,(R Z6208 u99 99),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z418 65),Z4080,Z7055,(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R (R Z5011 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 Z2048 40),(R Z5712 u106 106),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6416,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z652,(R Z4288 u90 90),(R Z7346 u99 99),Z652⟩,⟨Z1485,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1485,Z1485⟩,⟨Z2346,(R Z5819 u117 117),Z2346,Z2346⟩,⟨Z3322,Z6624,Z3322,Z3322⟩⟩,⟨⟨Z798,Z4447,(R Z7598 u99 99),Z798⟩,⟨(R u1 Z1669 1),(R Z5401 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2585,(R (R Z6001 u68 68) u99 99),Z2585,Z2585⟩,⟨Z3569,(R Z6766 u68 68),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z6800 u68 68),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z4511 u63 63) u127 127),(R Z7696 u28 28),(R u65 Z854 65)⟩,⟨Z1744,(R (R Z5444 u91 91) u106 106),Z1744,Z1744⟩,⟨Z2640,Z6048,Z2640,Z2640⟩⟩,⟨⟨Z295,Z3830,(R Z6894 u99 99),Z295⟩,⟨Z1076,Z4704,Z1076,Z1076⟩,⟨(R u40 Z1925 40),(R (R Z5597 u63 63) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u56 Z2832 56),Z6292,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z512,(R Z4195 u91 91),(R Z7154 u99 99),Z512⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5201 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2194,(R (R Z5746 u63 63) u127 127),Z2194,Z2194⟩,⟨Z3102,Z6472,Z3102,Z3102⟩⟩,⟨⟨Z696,(R (R Z4330 u91 91) u106 106),(R Z7494 u99 99),Z696⟩,⟨Z1564,(R (R Z5316 u90 90) u91 91),Z1564,Z1564⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z5856 u63 63) u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3380,(R Z6713 u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R Z6820 u68 68),(R u1 Z37 1)⟩,⟨Z897,(R (R Z4556 u106 106) u107 107),(R Z7744 u28 28),Z897⟩,⟨Z1790,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1790,Z1790⟩,⟨(R u20 Z2676 20),Z6104,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z326 71),Z3873,(R Z6925 u99 99),(R u71 Z326 71)⟩,⟨Z1108,(R Z4927 u106 106),Z1108,Z1108⟩,⟨(R Z1974 u104 104),(R Z5653 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2938 57),Z6350,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4229,(R Z7231 u99 99),(R u76 (R Z593 u68 68) 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5235,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2245,(R (R (R Z5773 u63 63) u106 106) u127 127),Z2245,Z2245⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6526,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4364 u91 91),(R Z7527 u28 28),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5356 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u104 104),(R Z5954 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3430,(R Z6733 u68 68),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R (R Z6845 u28 28) u68 68),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4603 u107 107),(R Z7799 u99 99),(R (R Z967 u84 84) u91 91)⟩,⟨Z1832,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1832,Z1832⟩,⟨(R (R Z2717 u84 84) u120 120),Z6168,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4056,Z6983,(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z4960 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R (R Z5686 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),Z6390,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z626,(R Z4267 u90 90),(R Z7300 u99 99),Z626⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,⟨Z2308,(R (R Z5798 u107 107) u117 117),Z2308,Z2308⟩,⟨(R u126 Z3208 126),Z6570,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4420 u63 63) u127 127),(R Z7578 u28 28),(R Z780 u12 12)⟩,⟨Z1650,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z1650,Z1650⟩,⟨(R u121 Z2542 121),(R Z5980 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3505,(R Z6751 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z261,Z3782,(R Z6870 u68 68),Z261⟩,⟨Z1027,(R Z4659 u117 117),Z1027,Z1027⟩,⟨Z1877,(R Z5538 u117 117),Z1877,Z1877⟩,⟨(R u62 Z2780 62),Z6232,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4087 u107 107),Z7070,(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R Z5027 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R Z5717 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6424 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z663,(R Z4296 u90 90),(R Z7370 u99 99),Z663⟩,⟨Z1496,Z5292,Z1496,Z1496⟩,⟨(R u126 Z2384 126),(R Z5828 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3326,(R Z6638 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z808,(R (R Z4467 u63 63) u127 127),Z7603,Z808⟩,⟨(R u65 Z1692 65),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,(R Z6006 u68 68),Z2598,Z2598⟩,⟨Z3589,(R Z6775 u68 68),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R (R Z6783 u28 28) u68 68),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z4478 u107 107),(R Z7616 u99 99),(R u1 Z823 1)⟩,⟨Z1712,(R Z5419 u91 91),Z1712,Z1712⟩,⟨Z2610,(R Z6020 u68 68),Z2610,Z2610⟩⟩,⟨⟨Z270,Z3803,(R Z6881 u68 68),Z270⟩,⟨Z1046,(R (R Z4672 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1894,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1894,Z1894⟩,⟨(R u62 Z2789 62),Z6248,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z458,Z4099,(R Z7088 u99 99),Z458⟩,⟨(R u20 Z1183 20),(R Z5038 u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2128 121),Z5725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z6438,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z679,(R Z4308 u90 90),(R Z7413 u28 28),Z679⟩,⟨(R u126 Z1535 126),Z5298,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,Z5838,Z2402,Z2402⟩,⟨Z3337,(R Z6650 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R (R Z6808 u28 28) u68 68),(R u65 Z26 65)⟩,⟨Z869,Z4526,Z7710,Z869⟩,⟨(R Z1760 u106 106),(R (R Z5455 u91 91) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2660 u99 99),Z6060,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z309 7),Z3840,Z6900,(R u7 Z309 7)⟩,⟨Z1088,(R Z4716 u117 117),Z1088,Z1088⟩,⟨(R Z1949 u46 46),(R (R (R Z5616 u63 63) u106 106) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6310 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4206,Z7185,(R (R Z545 u91 91) u107 107)⟩,⟨Z1235,(R Z5209 u91 91),Z1235,Z1235⟩,⟨Z2202,(R (R Z5755 u106 106) u107 107),Z2202,Z2202⟩,⟨Z3115,(R Z6496 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z703,(R Z4340 u91 91),Z7510,Z703⟩,⟨(R Z1579 u63 63),(R (R Z5325 u90 90) u91 91),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5868 u63 63) u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3388,(R Z6718 u68 68),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R Z6831 u68 68),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4583 u106 106),(R (R Z7753 u28 28) u99 99),(R (R Z914 u84 84) u90 90)⟩,⟨Z1821,(R (R Z5475 u91 91) u107 107),Z1821,Z1821⟩,⟨(R u20 Z2681 20),Z6120,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z331 71),Z3878,Z6947,(R u71 Z331 71)⟩,⟨Z1116,(R (R Z4937 u90 90) u91 91),Z1116,Z1116⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5663 u106 106) u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z2943 57),Z6360,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4248,(R (R Z7250 u28 28) u99 99),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1353,Z5247,Z1353,Z1353⟩,⟨Z2254,(R (R Z5779 u106 106) u117 117),Z2254,Z2254⟩,⟨(R u126 Z3197 126),(R Z6536 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4383 u106 106),Z7544,(R u71 Z740 71)⟩,⟨Z1634,(R (R Z5363 u90 90) u106 106),Z1634,Z1634⟩,⟨(R Z2506 u104 104),(R Z5962 u68 68),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3452,(R Z6739 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3753,(R Z6852 u68 68),(R Z163 u12 12)⟩,⟨(R u20 Z974 20),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7830 u99 99),(R u20 Z974 20)⟩,⟨(R u40 Z1837 40),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2726,Z6188,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z368 71),(R Z4064 u91 91),(R Z6995 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R (R Z4978 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5696,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u121 Z2959 121),Z6404,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z635,(R (R Z4275 u90 90) u106 106),Z7323,Z635⟩,⟨(R Z1469 u30 30),(R Z5272 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2320 u46 46),(R Z5805 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3306 126),Z6586,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z785 76),(R Z4434 u107 107),(R Z7589 u28 28),(R u76 Z785 76)⟩,⟨Z1655,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1655,Z1655⟩,⟨Z2566,(R (R Z5990 u28 28) u68 68),Z2566,Z2566⟩,⟨Z3528,(R Z6756 u68 68),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,(R Z6790 u68 68),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4488,Z7641,(R u65 Z840 65)⟩,⟨Z1724,(R (R (R Z5430 u63 63) u91 91) u127 127),Z1724,Z1724⟩,⟨Z2619,(R Z6028 u68 68),Z2619,Z2619⟩⟩,⟨⟨Z288,Z3820,Z6887,Z288⟩,⟨Z1054,Z4686,Z1054,Z1054⟩,⟨Z1902,(R (R Z5571 u63 63) u127 127),Z1902,Z1902⟩,⟨(R u126 Z2816 126),Z6260,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4115,Z7104,(R Z462 u12 12)⟩,⟨(R u20 Z1193 20),(R (R Z5046 u63 63) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2157 u46 46),(R (R Z5731 u63 63) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3046 121),Z6445,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,(R Z4316 u91 91),(R Z7451 u28 28),Z683⟩,⟨(R u126 Z1546 126),(R Z5303 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2422 u63 63),(R Z5843 u117 117),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3353,Z6692,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z6812 u68 68),(R u65 Z30 65)⟩,⟨(R u20 Z877 20),(R Z4537 u117 117),Z7727,(R u20 Z877 20)⟩,⟨Z1767,(R (R Z5460 u91 91) u117 117),Z1767,Z1767⟩,⟨(R Z2664 u99 99),Z6072,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z318 71),Z3860,(R Z6910 u99 99),(R u71 Z318 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1959,(R (R Z5637 u63 63) u127 127),Z1959,Z1959⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z6322 u99 99),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4215 u106 106),(R Z7205 u28 28),(R u76 Z578 76)⟩,⟨(R u57 Z1248 57),(R (R Z5218 u91 91) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,(R Z5761 u106 106),Z2208,Z2208⟩,⟨Z3120,(R Z6506 u99 99),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z710 7),(R Z4348 u91 91),(R Z7515 u99 99),(R u7 Z710 7)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5343 u90 90) u107 107),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u40 Z2463 40),Z5899,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3415,(R Z6722 u68 68),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R Z6837 u68 68),(R u65 Z67 65)⟩,⟨(R u20 Z919 20),(R Z4590 u107 107),(R Z7765 u28 28),(R u20 Z919 20)⟩,⟨(R u40 Z1825 40),(R (R Z5484 u91 91) u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2694,(R Z6130 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z335 7),(R Z3915 u91 91),Z6959,(R u7 Z335 7)⟩,⟨Z1123,(R (R (R Z4951 u63 63) u90 90) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1992 7),(R Z5670 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6368,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,(R (R Z4254 u90 90) u91 91),(R Z7265 u99 99),Z609⟩,⟨Z1360,(R (R Z5257 u63 63) u127 127),Z1360,Z1360⟩,⟨(R Z2267 u12 12),(R (R (R Z5788 u63 63) u106 106) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3201 126),(R Z6548 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4396,Z7567,(R u71 Z748 71)⟩,⟨Z1639,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1639,Z1639⟩,⟨(R u57 Z2518 57),(R Z5968 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,(R Z6744 u68 68),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3760,(R Z6861 u68 68),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z982 20),(R (R Z4645 u63 63) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),Z5514,(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨Z2740,Z6200,Z2740,Z2740⟩⟩,⟨⟨(R u1 Z392 1),Z4075,(R Z7020 u99 99),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R Z4998 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u121 Z2963 121),(R Z6410 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z649,(R Z4282 u90 90),Z7330,Z649⟩,⟨Z1476,(R Z5278 u107 107),Z1476,Z1476⟩,⟨Z2342,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2342,Z2342⟩,⟨Z3319,(R Z6602 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z795 76),Z4442,(R Z7594 u28 28),(R u76 Z795 76)⟩,⟨Z1659,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1659,Z1659⟩,⟨Z2581,(R Z5996 u68 68),Z2581,Z2581⟩,⟨Z3564,(R Z6761 u68 68),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R Z6796 u28 28) u68 68),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4500 u117 117),(R (R Z7690 u28 28) u99 99),(R u65 Z849 65)⟩,⟨Z1734,(R Z5437 u91 91),Z1734,Z1734⟩,⟨Z2630,Z6040,Z2630,Z2630⟩⟩,⟨⟨Z292,Z3827,(R Z6891 u28 28),Z292⟩,⟨(R Z1073 u117 117),(R (R Z4691 u63 63) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1922 u117 117),(R (R Z5580 u63 63) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2826 56),Z6272,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4191 u90 90),(R Z7134 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨Z1210,(R (R Z5056 u63 63) u127 127),Z1210,Z1210⟩,⟨(R Z2162 u46 46),(R Z5739 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6460,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z689,(R Z4325 u91 91),Z7489,Z689⟩,⟨Z1555,(R (R Z5312 u63 63) u127 127),Z1555,Z1555⟩,⟨(R Z2427 u63 63),(R (R Z5852 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3373,Z6708,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R Z6817 u68 68),(R u65 Z34 65)⟩,⟨Z881,(R (R Z4551 u63 63) u127 127),(R Z7738 u28 28),Z881⟩,⟨Z1787,(R (R Z5465 u91 91) u106 106),Z1787,Z1787⟩,⟨(R u20 Z2670 20),Z6092,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z322 71),Z3864,Z6921,(R u71 Z322 71)⟩,⟨Z1104,(R Z4921 u90 90),Z1104,Z1104⟩,⟨(R Z1971 u104 104),(R (R Z5646 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6338,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u76 Z585 76),Z4224,(R Z7220 u99 99),(R u76 Z585 76)⟩,⟨(R u121 Z1280 121),Z5227,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z5768 u106 106),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6519,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4356 u91 91) u117 117),(R Z7522 u28 28),(R u7 Z719 7)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5352 u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2486,(R Z5915 u28 28),Z2486,Z2486⟩,⟨Z3425,(R Z6728 u68 68),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R (R (R Z6841 u28 28) u68 68) u99 99),(R u65 Z71 65)⟩,⟨Z956,(R Z4596 u107 107),(R Z7778 u99 99),Z956⟩,⟨(R u40 Z1829 40),(R Z5489 u91 91),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6144 u99 99),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),Z3966,Z6973,(R u7 Z339 7)⟩,⟨Z1127,(R (R Z4957 u91 91) u107 107),Z1127,Z1127⟩,⟨(R u7 Z1997 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z6376 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z621,(R Z4262 u90 90),Z7295,Z621⟩,⟨(R Z1365 u28 28),Z5262,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2288 76),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3205 126),(R Z6560 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z758,Z4416,Z7575,Z758⟩,⟨Z1644,(R (R Z5376 u90 90) u106 106),Z1644,Z1644⟩,⟨Z2530,(R Z5976 u68 68),Z2530,Z2530⟩,⟨Z3475,(R Z6748 u68 68),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,(R (R Z6866 u68 68) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u20 Z995 20) u28 28),Z4650,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1871,Z5524,Z1871,Z1871⟩,⟨Z2772,Z6212,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z421 65),(R Z4082 u106 106),Z7056,(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R Z5015 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R (R Z5713 u106 106) u117 117),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6418,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z653,(R Z4291 u90 90),(R (R Z7355 u28 28) u99 99),Z653⟩,⟨Z1487,(R Z5288 u117 117),Z1487,Z1487⟩,⟨Z2347,(R (R Z5822 u63 63) u127 127),Z2347,Z2347⟩,⟨Z3323,Z6626,Z3323,Z3323⟩⟩,⟨⟨Z799,Z4450,Z7599,Z799⟩,⟨(R u1 Z1672 1),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2586,(R (R Z6002 u68 68) u99 99),Z2586,Z2586⟩,⟨Z3570,(R Z6770 u68 68),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z6802 u68 68),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z4516 u106 106),(R Z7698 u99 99),(R u65 Z856 65)⟩,⟨Z1750,(R Z5446 u91 91),Z1750,Z1750⟩,⟨Z2643,Z6050,Z2643,Z2643⟩⟩,⟨⟨Z296,Z3833,Z6895,Z296⟩,⟨Z1077,(R (R Z4706 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u40 Z1928 40),Z5601,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2837,Z6296,Z2837,Z2837⟩⟩,⟨⟨(R Z514 u12 12),(R Z4196 u91 91),(R Z7156 u99 99),(R Z514 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5202 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2196,(R Z5748 u117 117),Z2196,Z2196⟩,⟨Z3105,Z6484,Z3105,Z3105⟩⟩,⟨⟨Z699,(R (R Z4332 u91 91) u106 106),Z7497,Z699⟩,⟨Z1565,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1565,Z1565⟩,⟨(R Z2449 u107 107),(R Z5858 u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3382,(R Z6714 u68 68),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R Z6821 u68 68),(R u1 Z38 1)⟩,⟨Z909,(R Z4562 u106 106),(R Z7746 u28 28),Z909⟩,⟨Z1791,(R (R Z5471 u91 91) u106 106),Z1791,Z1791⟩,⟨(R u56 Z2677 56),Z6108,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z327 71),Z3874,Z6934,(R u71 Z327 71)⟩,⟨Z1110,Z4929,Z1110,Z1110⟩,⟨Z1975,Z5658,Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6352,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4231,Z7235,(R u76 (R Z594 u68 68) 76)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5241,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2247,(R Z5774 u106 106),Z2247,Z2247⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6527,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4366 u63 63) u91 91) u127 127),(R Z7528 u28 28),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5358 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u104 104),(R Z5956 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3441,(R Z6734 u68 68),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R (R Z6846 u28 28) u68 68),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4608 u107 107) u117 117),(R Z7801 u99 99),(R (R Z968 u84 84) u91 91)⟩,⟨Z1833,(R Z5494 u91 91),Z1833,Z1833⟩,⟨(R (R Z2718 u84 84) u120 120),Z6172,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4058 u90 90),(R Z6985 u99 99),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1135 7),(R Z4961 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5688,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2955 121),Z6392,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z628,(R Z4268 u90 90),Z7308,Z628⟩,⟨Z1458,(R (R Z5267 u63 63) u127 127),Z1458,Z1458⟩,⟨Z2310,(R Z5800 u107 107),Z2310,Z2310⟩,⟨(R u126 Z3209 126),Z6572,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z781 u12 12),Z4422,(R Z7581 u99 99),(R Z781 u12 12)⟩,⟨Z1651,(R (R Z5382 u90 90) u107 107),Z1651,Z1651⟩,⟨(R u121 Z2547 121),(R Z5982 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3509,(R Z6752 u68 68),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z265,Z3783,(R Z6871 u68 68),Z265⟩,⟨Z1032,(R Z4660 u117 117),Z1032,Z1032⟩,⟨Z1879,(R (R Z5541 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u62 Z2781 62),Z6236,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4088 u107 107),(R Z7072 u28 28),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z5718 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6426,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4300 u90 90) u117 117),(R Z7379 u99 99),(R (R Z675 u30 30) u46 46)⟩,⟨Z1497,Z5293,Z1497,Z1497⟩,⟨(R u126 Z2388 126),(R (R Z5831 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3328,(R Z6642 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z811,Z4470,Z7604,Z811⟩,⟨(R u65 Z1694 65),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,(R Z6008 u68 68),Z2599,Z2599⟩,⟨Z3591,(R Z6779 u68 68),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39836 ok39836)
