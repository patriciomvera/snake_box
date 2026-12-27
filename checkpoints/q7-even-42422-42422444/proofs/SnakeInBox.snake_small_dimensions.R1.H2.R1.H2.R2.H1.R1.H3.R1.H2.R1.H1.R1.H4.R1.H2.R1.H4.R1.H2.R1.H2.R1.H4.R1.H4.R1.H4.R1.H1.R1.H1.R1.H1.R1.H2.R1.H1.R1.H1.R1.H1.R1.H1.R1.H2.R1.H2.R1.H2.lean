import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s32051 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136349911965816) (lf 936839987864404006) (lf 155653)) (node (lf 26940786663461) (lf 102263037575208) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 1103473177297993736) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 8560027915313891016712) (lf 2056439) (lf 2056439))) (node (node (lf 614411) (lf 116557293109332) (lf 107758045675588) (lf 614411)) (node (lf 12819243183) (lf 954857687458938924) (lf 12819243183) (lf 12819243183)) (node (lf 16510599318) (lf 16845832218) (lf 16510599318) (lf 16510599318)) (node (lf 17249018049) (lf 675616914617319436) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570224147) (lf 8043555118842196099096) (lf 5570224147) (lf 5570224147)) (node (lf 12684992669) (lf 8486421113790339317824) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 1130531061228175402) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 936830092259754004) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 981886983817871418) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 123159530176596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274537) (lf 630578716770140168) (lf 7047274537) (lf 7047274537)) (node (lf 3359079) (lf 104458302767136) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204363) (lf 136348770959400) (lf 101166881636400) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 116555346772008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223377) (lf 1103509461182251016) (lf 6510223377) (lf 6510223377)) (node (lf 991351) (lf 828759097586614280) (lf 991351) (lf 991351))) (node (node (lf 112711552835717) (lf 1117012562409111559) (lf 8560226109981379395658) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 1026915281496997932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51133398278219) (lf 138001460477984) (lf 51133398278219) (lf 51133398278219)) (node (lf 3547567) (lf 828759097855049740) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670533) (lf 9150503878454858579992) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015844126878) (lf 1026926275271098432) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504023779) (lf 16443179078) (lf 15504023779) (lf 15504023779)) (node (lf 3473719) (lf 792716003695263766) (lf 3473719) (lf 3473719))) (node (node (lf 10625756967207516225552) (lf 1008918477186793548) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7046995977) (lf 1008926170412744794) (lf 7046995977) (lf 7046995977)) (node (lf 59930565173291) (lf 6493920521460625080328) (lf 59930565173291) (lf 59930565173291)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 11543863340) (lf 1044931877553242160) (lf 4630814725)) (node (lf 26941055082509) (lf 15435874344) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 134699570364428) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284712) (lf 7453340364479616499720) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1302667) (lf 1117019160485757030) (lf 1302667) (lf 1302667)) (node (lf 20669825044) (lf 9150449853951027707962) (lf 20669825044) (lf 20669825044)) (node (lf 6241869901) (lf 137999715713060) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 675621310113693716) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233367) (lf 125354526933016) (lf 48930482233367) (lf 48930482233367)) (node (lf 1597507) (lf 954875279644983372) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 1130534361105285182) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211591) (lf 792723697592205338) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 1026943870812586080) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 1117012562812010586) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315497005) (lf 7231799291609604079624) (lf 7315497005) (lf 7315497005)) (node (lf 3359103) (lf 101166076330020) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122439) (lf 102263037575179) (lf 1071971072872398928) (lf 1122439)) (node (lf 8707709976289488486540) (lf 864785693569187884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132995510293) (lf 1130500273559961622) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056381) (lf 1071931485487415304) (lf 2056381) (lf 2056381))) (node (node (lf 3288473609) (lf 1032203) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 123157785346106) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 134701315194918) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 738671708655091732) (lf 3244321) (lf 3244321))) (node (node (lf 50031738707987) (lf 126454307012648) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042086981) (lf 1035940072937799756) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 138004682096710) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 936838887815544864) (lf 3359067) (lf 3359067))) (node (node (lf 125355869642914) (lf 1278078) (lf 125355869642914) (lf 125355869642914)) (node (lf 130306155323595) (lf 15301853284) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902830) (lf 747672307484590088) (lf 16040902830) (lf 16040902830)) (node (lf 981868287690473479) (lf 792724798580326438) (lf 981868287690473479) (lf 981868287690473479))))) (node (node (node (node (lf 548883) (lf 94567328481320) (lf 8781695105466144456742) (lf 548883)) (node (lf 57727649128487) (lf 1026926274868150312) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 1130500272620437512) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 828753600028393480) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 14227767307) (lf 909834882774548548) (lf 1155085)) (node (lf 16040452267) (lf 981879283881033772) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 138002265882650) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 76970511826956) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 774702705905336344) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956091) (lf 8265096213702441074752) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589668560) (lf 134701986136112) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244337) (lf 82468069916694) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 102265051398202) (lf 6375596055) (lf 6375596055)) (node (lf 4765294601) (lf 1026937270387376212) (lf 4765294601) (lf 4765294601)) (node (lf 8121032745) (lf 6493884492663606050824) (lf 8121032745) (lf 8121032745)) (node (lf 3391851) (lf 107756837699616) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597587) (lf 837764092583575563) (lf 855780692129726512) (lf 1597587)) (node (lf 102815948431523) (lf 1035947767908483112) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322190992) (lf 137998104739852) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130791) (lf 7674638242969750470664) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046280383705464964) (lf 15033524320) (lf 1044949469739286608) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 94566456573996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 138002265882656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 936849886958714892) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 954846691000483864) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028256) (lf 1035933475868033088) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 16443179096) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 101165136805910) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 1117004868243882060) (lf 2617548835) (lf 2617548835)) (node (lf 7047159817) (lf 1026940568922259546) (lf 7047159817) (lf 7047159817)) (node (lf 61030076604459) (lf 666607516339306504) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 8781397866791225835556) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 864793387331960839) (lf 104465953390654) (lf 13221568645)) (node (lf 97318390292621) (lf 1032232) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 1103472078591655956) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 8781505937789120135176) (lf 2056315) (lf 2056315))) (node (node (lf 1433735) (lf 1106026) (lf 1433735) (lf 1433735)) (node (lf 170428463366166) (lf 8486421110491804434490) (lf 170428463366166) (lf 170428463366166)) (node (lf 1826911) (lf 1130525563267301412) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 675621313871790100) (lf 3162391) (lf 3162391))) (node (node (lf 48929945329673) (lf 1116976278525526040) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 119860458373196) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 138001863344196) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195211) (lf 936842186350477338) (lf 3195211) (lf 3195211))) (node (node (lf 2751766563) (lf 1117015863360159840) (lf 2751766563) (lf 2751766563)) (node (lf 981897982156300426) (lf 126458870415456) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906480301) (lf 675614716802023432) (lf 15906480301) (lf 15906480301)) (node (lf 3506559) (lf 936838887815823396) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2751602697) (lf 12886007872) (lf 7674728344649111994430) (lf 2751602697)) (node (lf 3288719403) (lf 8265060173910305767468) (lf 3288719403) (lf 3288719403)) (node (lf 12544200348022960848916) (lf 137998776188950) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007277) (lf 936823495189987336) (lf 2007277) (lf 2007277))) (node (node (lf 5436219409) (lf 774704908015599640) (lf 5436219409) (lf 5436219409)) (node (lf 1414197357163397146) (lf 1035930175990972474) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1843297) (lf 1130531060959739942) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 7674593213570546450452) (lf 3227941) (lf 3227941))) (node (node (lf 85232590957989897410068490) (lf 10470015016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 136353133035596) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365787996386) (lf 1130534361910591562) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3490139) (lf 936839987327189024) (lf 3490139) (lf 3490139))) (node (node (lf 1368103) (lf 954857684640038952) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 16643981418) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 74771488571400) (lf 131407076245678) (lf 131407076245678)) (node (lf 10201653272) (lf 882806693175001126) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 1138821) (lf 116557292929064) (lf 855785095679164458) (lf 1138821)) (node (lf 57727112224777) (lf 981896874993221672) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040730831) (lf 1130511267736879112) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 7453232278088559411208) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 1026940570868416602) (lf 8560226106682844512324) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 8412724198492798189612) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120967257) (lf 138004279394330) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 738667309400621068) (lf 3252619) (lf 3252619))) (node (node (lf 5704458261) (lf 7527109335172172431384) (lf 5704458261) (lf 5704458261)) (node (lf 96114251527134608856825886) (lf 954868682575216704) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 134701986283568) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 738672808166719510) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 1008911880117026880) (lf 14966841503) (lf 14966841503)) (node (lf 7047159879) (lf 126458065109076) (lf 7047159879) (lf 7047159879)) (node (lf 15638249700) (lf 630578719320277000) (lf 15638249700) (lf 15638249700)) (node (lf 3285391) (lf 111055641034784) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 1008900883591462956) (lf 882802289893998640) (lf 1409359877)) (node (lf 837765199746654346) (lf 1026943867054456872) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123159329734800) (lf 1130496974353940492) (lf 123159329734800) (lf 123159329734800)) (node (lf 1693419988264484952) (lf 855785093397463048) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 647185) (lf 1035953267949748324) (lf 1044957166320730200) (lf 647185)) (node (lf 105564995960976) (lf 7527136375461634375738) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584825608357357895706) (lf 138004682096672) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 882782497476739084) (lf 3244301) (lf 3244301))) (node (node (lf 10268893331) (lf 8486484142194890063896) (lf 10268893331) (lf 10268893331)) (node (lf 106115691389105) (lf 12885934144) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134568226422340206660) (lf 138004682702958) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3350935) (lf 936831191234428950) (lf 3350935) (lf 3350935))) (node (node (lf 10699552938607316860963) (lf 14228357204) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 58829979623499) (lf 126458467762266) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261412394) (lf 8191020976244990836744) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3219847) (lf 828759099465662500) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 981886982677020730) (lf 1044942878038360132) (lf 11074183301)) (node (lf 97318390243469) (lf 8043618180232095678508) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 1103509461987557396) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 882780299661443080) (lf 1007675) (lf 1007675))) (node (node (lf 1695919) (lf 136348770959466) (lf 1695919) (lf 1695919)) (node (lf 136902151184537) (lf 8265096210403906191418) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825364451407) (lf 1103478676869480486) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293463) (lf 936830091722489876) (lf 3293463) (lf 3293463))) (node (node (lf 101715094462601) (lf 94568469332008) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235375299) (lf 1008918473831350348) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041038983332) (lf 1130534361507938372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490125) (lf 1044942872669356058) (lf 3490125) (lf 3490125))) (node (node (lf 55528357437477) (lf 1117018062383415396) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 136354475212896) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 792708304429334536) (lf 61030076833871) (lf 61030076833871)) (node (lf 112159246352395) (lf 1044925280483475492) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 684626317392527492) (lf 105561572507659) (lf 1044939574134489150) (lf 684626317392527492)) (node (lf 3154468903) (lf 9150503889449974857772) (lf 3154468903) (lf 3154468903)) (node (lf 134154714497172) (lf 1130525562327777302) (lf 134154714497172) (lf 134154714497172)) (node (lf 69826975227967) (lf 1044909887320686600) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11879456905) (lf 1035913686403563544) (lf 11879456905) (lf 11879456905)) (node (lf 1126004373065261226) (lf 102263037968442) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 53332690018337) (lf 1130507971483648042) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 7231916391796985692180) (lf 3227943) (lf 3227943))) (node (node (lf 12617752716) (lf 954857689472204844) (lf 12617752716) (lf 12617752716)) (node (lf 125908377182341) (lf 8412697198885266473044) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365787996326) (lf 1130534362313244752) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3440993) (lf 96761721258016) (lf 3440993) (lf 3440993))) (node (node (lf 3154436131) (lf 11543085096) (lf 3154436131) (lf 3154436131)) (node (lf 1062963875027697804) (lf 1130480481410842632) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1007699) (lf 6272631650169745866760) (lf 1007699) (lf 1007699)) (node (lf 10470121512) (lf 1044936279760633894) (lf 10470121512) (lf 10470121512))))) (node (node (node (node (lf 1138823) (lf 1105960) (lf 882798991359115306) (lf 1138823)) (node (lf 1400875) (lf 112158642372648) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1130517864806744072) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 8781397851398063046664) (lf 2007269) (lf 2007269))) (node (node (lf 112710479126669) (lf 119856096428122) (lf 114355115524166) (lf 112710479126669)) (node (lf 35737416605713) (lf 1008900882987483180) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 138000118136864) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 747674509863337996) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 7822338305145354944536) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935583406) (lf 981890280339488832) (lf 105565935583406) (lf 105565935583406)) (node (lf 6913024067) (lf 1130531061630828592) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 765694404723032086) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293649) (lf 12886179904) (lf 53330676293649) (lf 53330676293649)) (node (lf 7047094341) (lf 116556689129556) (lf 7047094341) (lf 7047094341)) (node (lf 61030211084387) (lf 666607513386516488) (lf 61030211084387) (lf 61030211084387)) (node (lf 3359091) (lf 114355115524128) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 94565113888779) (lf 999895880608301104) (lf 2483134469)) (node (lf 26941055131685) (lf 125351439925288) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 134699570216972) (lf 5704933395) (lf 5704933395)) (node (lf 141303956300009) (lf 101164197281800) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1187975) (lf 126453166194790) (lf 1187975) (lf 1187975)) (node (lf 102266595197074) (lf 8412580091001303466042) (lf 102266595197074) (lf 102266595197074)) (node (lf 137453652033738) (lf 1130500274499485732) (lf 137453652033738) (lf 137453652033738)) (node (lf 3211535) (lf 76971720097804) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768341) (lf 8412724187497681911832) (lf 18143619768341) (lf 18143619768341)) (node (lf 141300197695665) (lf 8412670172889455689804) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134568226422339960868) (lf 1130517868430622782) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3506497) (lf 8781587010278994346006) (lf 3506497) (lf 3506497))) (node (node (lf 15235063971) (lf 1035947771532460122) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1117012562409242714) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 6124994647185017716744) (lf 7315742797) (lf 7315742797)) (node (lf 3441021) (lf 8781442902787499622436) (lf 3441021) (lf 3441021)))) (node (node (node (lf 73735) (lf 12483354682) (lf 127555697705030) (lf 73735)) (node (lf 130303739076749) (lf 7822284272944942678060) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 137998775877654) (lf 46734814781461) (lf 46734814781461)) (node (lf 893021) (lf 909801896486158344) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 16644104312) (lf 2214731789) (lf 2214731789)) (node (lf 16644513944) (lf 8486484160886587736122) (lf 16644513944) (lf 16644513944)) (node (lf 15101321435) (lf 1130511269750145062) (lf 15101321435) (lf 15101321435)) (node (lf 3244315) (lf 6493992585651732906004) (lf 3244315) (lf 3244315))) (node (node (lf 101165338640532) (lf 116558702215208) (lf 101165338640532) (lf 101165338640532)) (node (lf 5704818755) (lf 1026932872340865100) (lf 5704818755) (lf 5704818755)) (node (lf 57731273252903) (lf 16845045830) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 1044949469739221018) (lf 3424597) (lf 3424597))) (node (node (lf 88255274378863047984037892) (lf 126454307209318) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947084) (lf 15301689444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291503) (lf 936823494652674056) (lf 69826438291503) (lf 69826438291503)) (node (lf 83571943735320) (lf 7453250308979743342630) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 1138699) (lf 13691347020) (lf 1044939574134636606) (lf 1138699)) (node (lf 7449468967) (lf 8412670155297269645356) (lf 7449468967) (lf 7449468967)) (node (lf 16510599378) (lf 137999715434522) (lf 16510599378) (lf 16510599378)) (node (lf 14093884496544902529086) (lf 7231790286609372577804) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1543675923) (lf 774702701744554008) (lf 1543675923) (lf 1543675923)) (node (lf 12685107373) (lf 7822338327135587500096) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600517712) (lf 1130517867088445482) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195179) (lf 7674728321559367811092) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 94568469839916) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 981901275455766612) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274597) (lf 1103512766159634536) (lf 7047274597) (lf 7047274597)) (node (lf 3424613) (lf 12348604448) (lf 3424613) (lf 3424613))) (node (node (lf 1035923583015338118) (lf 981886979388424232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 137997836304392) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 738665110377365512) (lf 2056437) (lf 2056437)) (node (lf 126454307315814) (lf 882796792335859750) (lf 126454307315814) (lf 126454307315814)))))) (node (node (node (node (node (lf 548869) (lf 94560953106439) (lf 8560226090190170095654) (lf 548869)) (node (lf 22542605918217) (lf 954868679756480552) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 1130494775062216712) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 8781388844198808289288) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 116557561544788) (lf 1044942872669372484) (lf 1155211)) (node (lf 16040468655) (lf 8265123224305089069100) (lf 16040468655) (lf 16040468655)) (node (lf 135254830104726) (lf 138001460477978) (lf 135254830104726) (lf 135254830104726)) (node (lf 17248821441) (lf 7674521151578461880332) (lf 17248821441) (lf 17248821441))) (node (node (lf 5570256915) (lf 8264916047727113371672) (lf 5570256915) (lf 5570256915)) (node (lf 864795044787617948) (lf 112163071557696) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 140752589668560) (lf 1130534359763107882) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522861) (lf 8560226080294565445652) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 1026922980091658298) (lf 4228112411) (lf 4228112411)) (node (lf 5436399685) (lf 9150593983432754987092) (lf 5436399685) (lf 5436399685)) (node (lf 8121032805) (lf 6051162634893771505672) (lf 8121032805) (lf 8121032805)) (node (lf 3408231) (lf 936853181466918944) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335435) (lf 9060728872) (lf 1044936280431722544) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 14227767336) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709085573325) (lf 1130531058946473992) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800679) (lf 7010555456314998652936) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552966797) (lf 1117012562409111563) (lf 999910174259609674) (lf 112711552966797)) (node (lf 11215908654132681310224) (lf 126455380754476) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133398278171) (lf 138001863180320) (lf 51133398278171) (lf 51133398278171)) (node (lf 3383707) (lf 792710504929165324) (lf 3383707) (lf 3383707))) (node (node (lf 702645114753925252) (lf 8043735262827291246616) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1581121) (lf 125357211287616) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 16845832262) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 855785094336987158) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972919787536) (lf 1035940074951065676) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7047159889) (lf 123159932829786) (lf 7047159889) (lf 7047159889)) (node (lf 59930564976683) (lf 828743704423596040) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375481) (lf 747687702794911780) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9463472261) (lf 1116987274648551468) (lf 8781695110963702595632) (lf 9463472261)) (node (lf 59926672416805) (lf 868392) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916739) (lf 1130525561656688652) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284664) (lf 7674701293364533772296) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1433739) (lf 1117019160754192486) (lf 1433739) (lf 1433739)) (node (lf 4228177943) (lf 7822338323837052616762) (lf 4228177943) (lf 4228177943)) (node (lf 6510321749) (lf 1130514568150859812) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 6051207677487115059220) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346057) (lf 1026904286380720152) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 8265123241897275113548) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132901) (lf 134703328313412) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227975) (lf 765703198936973338) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 1035951070067343456) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 1026943867457142880) (lf 120410282221763) (lf 120410282221763)) (node (lf 13429720636300764741676) (lf 675614715594063880) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3383707) (lf 1044936279626416164) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 102263910547514) (lf 127555697705048) (lf 1237127)) (node (lf 8707709974640019669132) (lf 105564659515436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544200349672429731908) (lf 138001058545686) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2105589) (lf 7674755336560062316552) (lf 2105589) (lf 2105589))) (node (node (lf 5435957257) (lf 1138814) (lf 5435957257) (lf 5435957257)) (node (lf 1414197357364863018) (lf 1008908579568877626) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 14967070927) (lf 137999850078246) (lf 14967070927) (lf 14967070927)) (node (lf 3277089) (lf 6494001592850987663380) (lf 3277089) (lf 3277089))) (node (node (lf 10404224882845061103626) (lf 10469851176) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 55531042021381) (lf 13691076684) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118569510) (lf 1130517869235929162) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391835) (lf 90165859352608) (lf 3391835) (lf 3391835))) (node (node (lf 125355399856260) (lf 136349911859320) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082829) (lf 15435907174) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 792708304429383688) (lf 131407076245678) (lf 131407076245678)) (node (lf 981868290710913048) (lf 792724799788285990) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 548899) (lf 102258474024971) (lf 828759099868315690) (lf 548899)) (node (lf 57727112241161) (lf 105560230330408) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449862223) (lf 138001058430984) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 7010510420318724866056) (lf 2056403) (lf 2056403))) (node (node (lf 42334217707533) (lf 1117009264881107028) (lf 8560199085085080240196) (lf 42334217707533)) (node (lf 12819226791) (lf 119858310889516) (lf 12819226791) (lf 12819226791)) (node (lf 8120901717) (lf 138002668584986) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 936825693675978764) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 94568200896536) (lf 12013723795) (lf 12013723795)) (node (lf 8523358271) (lf 8412670166292385923136) (lf 8523358271) (lf 8523358271)) (node (lf 17181712592) (lf 138000521019440) (lf 17181712592) (lf 17181712592)) (node (lf 3260721) (lf 82469277876246) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 918839887569453120) (lf 6375858207) (lf 6375858207)) (node (lf 5973352519) (lf 125358553464916) (lf 5973352519) (lf 5973352519)) (node (lf 136904835916005) (lf 828739306377019400) (lf 136904835916005) (lf 136904835916005)) (node (lf 3441003) (lf 936856480001851424) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597603) (lf 864785690750451723) (lf 8560145030894435418160) (lf 1597603)) (node (lf 102816082649251) (lf 119853881704488) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912791199888) (lf 137998104789004) (lf 114912791199888) (lf 114912791199888)) (node (lf 2040055) (lf 792708307113869320) (lf 2040055) (lf 2040055))) (node (node (lf 7527046286980775231620) (lf 1117015860944044039) (lf 1071971067906162768) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 136350985551916) (lf 105564995961004) (lf 105564995961004)) (node (lf 50033349713947) (lf 138002668584992) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 101164465717260) (lf 3260681) (lf 3260681))) (node (node (lf 954848893111279748) (lf 116558433779736) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 175926222913568) (lf 12885770304) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 16845832280) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 882787995034877974) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 981901277469032532) (lf 2885984291) (lf 2885984291)) (node (lf 12101532535098593296452) (lf 125358956118106) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 58830516477995) (lf 7453151213295266594824) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506553) (lf 828755800930730020) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 864793387331960843) (lf 107764488126532) (lf 10000375941)) (node (lf 95119232770189) (lf 136347898544168) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 1130496974890811412) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 882780298453483528) (lf 1040507) (lf 1040507))) (node (node (lf 1695879) (lf 868363) (lf 1695879) (lf 1695879)) (node (lf 170432221659174) (lf 918836585679126586) (lf 170432221659174) (lf 170432221659174)) (node (lf 69825498701915) (lf 1103509463061299236) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 81368558288916) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233353) (lf 83571340296216) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 9150566957436944203852) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1130525565414785092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260747) (lf 96762929217562) (lf 3260747) (lf 3260747))) (node (node (lf 3020202019) (lf 123155772325984) (lf 3020202019) (lf 3020202019)) (node (lf 981896882577490058) (lf 15033253984) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 130307430383788) (lf 8559964864919107715080) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539327) (lf 90165859631140) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2751668233) (lf 12885426187) (lf 882809986475393086) (lf 2751668233)) (node (lf 3288719399) (lf 8412634126500250615852) (lf 3288719399) (lf 3288719399)) (node (lf 12544200349672429617172) (lf 1130514567211335702) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2007229) (lf 8191291192222633558024) (lf 2007229) (lf 2007229))) (node (node (lf 9731940489) (lf 954848893110747160) (lf 9731940489) (lf 9731940489)) (node (lf 105016045559979) (lf 126456320278586) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690051161) (lf 1130534359494672422) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260709) (lf 747678907909849108) (lf 3260709) (lf 3260709))) (node (node (lf 103914386137229) (lf 837764099160358956) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377247941) (lf 13691240524) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 134704133767248) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277151) (lf 91265370996768) (lf 3277151) (lf 3277151))) (node (node (lf 2751782947) (lf 981879282806915112) (lf 2751782947) (lf 2751782947)) (node (lf 130306155323533) (lf 1032298) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007735) (lf 74772696530952) (lf 1007735) (lf 1007735)) (node (lf 1116976279532273688) (lf 101166210400294) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1204357) (lf 123154362794024) (lf 101166478983210) (lf 1204357)) (node (lf 57727649128457) (lf 1008918473160097832) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972619) (lf 134699301781512) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 7674593206973476683784) (lf 1728691) (lf 1728691))) (node (node (lf 9887797121270329483274) (lf 1026940571136852058) (lf 999906875724726340) (lf 9887797121270329483274)) (node (lf 1450033) (lf 8486511174787770613804) (lf 1450033) (lf 1450033)) (node (lf 6510288921) (lf 138004682096666) (lf 6510288921) (lf 6510288921)) (node (lf 3260675) (lf 738667310608580620) (lf 3260675) (lf 3260675))) (node (node (lf 5704425477) (lf 8043618169236979400728) (lf 5704425477) (lf 5704425477)) (node (lf 106115691405487) (lf 8265123235300205346880) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778806339) (lf 138000521166896) (lf 6778806339) (lf 6778806339)) (node (lf 3424565) (lf 747680006213517334) (lf 3424565) (lf 3424565))) (node (node (lf 122058542669974) (lf 1026926278626541632) (lf 122058542669974) (lf 122058542669974)) (node (lf 5973270537) (lf 1035944470984310868) (lf 5973270537) (lf 5973270537)) (node (lf 136355080093924) (lf 7453115184498247565320) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309935) (lf 114354578571296) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483101701) (lf 1035922481624170540) (lf 8560172052492199690288) (lf 2483101701)) (node (lf 837764100167843978) (lf 123152416636968) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1728595) (lf 1130500272888872972) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 882806691161735176) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 647175) (lf 15301640203) (lf 647175) (lf 647175)) (node (lf 105564995944592) (lf 7822284280641524072506) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584816600607743361050) (lf 1130494776941264932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260685) (lf 882782498684698636) (lf 3260685) (lf 3260685))) (node (node (lf 10671562903) (lf 981868288764755992) (lf 10671562903) (lf 10671562903)) (node (lf 141300197744825) (lf 1116998269160849472) (lf 141300197744825) (lf 141300197744825)) (node (lf 13134568226422340206628) (lf 1130511271360757822) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3375425) (lf 82469278236694) (lf 3375425) (lf 3375425))) (node (node (lf 11208532131) (lf 1117009266290393172) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 9150621008329054142554) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288167125515646877738) (lf 8559955857719852957704) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375485) (lf 792723699068698660) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 1035930178205564986) (lf 114361557975110) (lf 13221666949)) (node (lf 103915728511117) (lf 837764095804915756) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972369429) (lf 1130531059751780372) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056411) (lf 8191237149027105013768) (lf 2056411) (lf 2056411))) (node (node (lf 7600842271574581133446) (lf 9060728938) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12886417560) (lf 116560715481146) (lf 12886417560) (lf 12886417560)) (node (lf 69825364451359) (lf 1130500274633703462) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326231) (lf 81369766297620) (lf 3326231) (lf 3326231))) (node (node (lf 101715094446217) (lf 102265050841128) (lf 101715094446217) (lf 101715094446217)) (node (lf 1017928978064244931) (lf 123158993305676) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1892455) (lf 138002265882694) (lf 1892455) (lf 1892455)) (node (lf 3277139) (lf 5906153498) (lf 3277139) (lf 3277139))) (node (node (lf 2751766533) (lf 125354795581540) (lf 2751766533) (lf 2751766533)) (node (lf 51132727140427) (lf 15033417824) (lf 51132727140427) (lf 51132727140427)) (node (lf 69826438324303) (lf 855758700152045576) (lf 69826438324303) (lf 69826438324303)) (node (lf 1105931) (lf 1071946878650351652) (lf 1105931) (lf 1105931)))) (node (node (node (lf 79174032212100) (lf 13690830855) (lf 936853182003937342) (lf 79174032212100)) (node (lf 4228243499) (lf 918828890439909420) (lf 4228243499) (lf 4228243499)) (node (lf 1098995421161226388) (lf 1130531059885998102) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975096895) (lf 8560289124092278980616) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14026940553) (lf 10470227992) (lf 14026940553) (lf 14026940553)) (node (lf 1126003273486450858) (lf 136351925076026) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332689952801) (lf 1130511270018580522) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 7674638249566820237332) (lf 3309863) (lf 3309863))) (node (node (lf 103364630315148) (lf 981879287236476972) (lf 103364630315148) (lf 103364630315148)) (node (lf 1026937276964839618) (lf 981901274113589332) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365720846502) (lf 134705744511064) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490145) (lf 936845484885409824) (lf 3490145) (lf 3490145))) (node (node (lf 6912598055) (lf 1116987273641295912) (lf 6912598055) (lf 6912598055)) (node (lf 1062962225558880396) (lf 1130484879457419272) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 6493992579054663139336) (lf 811091) (lf 811091)) (node (lf 105563585773575) (lf 8191210143922015158310) (lf 105563585773575) (lf 105563585773575))))) (node (node (node (node (lf 1204359) (lf 327691) (lf 936842186887659562) (lf 1204359)) (node (lf 58827831877675) (lf 981901273039798312) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223439) (lf 134699301928968) (lf 6510223439) (lf 6510223439)) (node (lf 2007253) (lf 6494019600652427411464) (lf 2007253) (lf 2007253))) (node (node (lf 112711552868493) (lf 14630469639) (lf 1044949469739221062) (lf 112711552868493)) (node (lf 35737416572945) (lf 1026915280154820652) (lf 35737416572945) (lf 35737416572945)) (node (lf 52233044189267) (lf 138000520839200) (lf 52233044189267) (lf 52233044189267)) (node (lf 3416479) (lf 828755799320117260) (lf 3416479) (lf 3416479))) (node (node (lf 86321931657349) (lf 8043699234030272217112) (lf 86321931657349) (lf 86321931657349)) (node (lf 105565935583390) (lf 123158187999296) (lf 105565935583390) (lf 105565935583390)) (node (lf 6913024035) (lf 1130534360165761072) (lf 6913024035) (lf 6913024035)) (node (lf 3359031) (lf 7231916392896497319958) (lf 3359031) (lf 3359031))) (node (node (lf 10625612834976808763408) (lf 1116998271174115392) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5436383241) (lf 136353669906516) (lf 5436383241) (lf 5436383241)) (node (lf 61030211084363) (lf 666607513789169672) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391859) (lf 122052099637280) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 11543085063) (lf 1044931877553094704) (lf 4630618117)) (node (lf 26941055131661) (lf 15301640232) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 137998105100300) (lf 6107586579) (lf 6107586579)) (node (lf 141303956299961) (lf 1044936277747367944) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (node (lf 2523172) (lf 8486367067296275890234) (lf 2523172) (lf 2523172)) (node (lf 1126021967331868874) (lf 134702523777060) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244303) (lf 999876089399148556) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 1008889886529028120) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231151800) (lf 954875278302806092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307766132963) (lf 138001460691006) (lf 130307766132963) (lf 130307766132963)) (node (lf 3522881) (lf 999881586957287446) (lf 3522881) (lf 3522881))) (node (node (lf 11476983971) (lf 119857237278810) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 119855224012890) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742765) (lf 6493929528659879837704) (lf 7315742765) (lf 7315742765)) (node (lf 3473789) (lf 855785095276511268) (lf 3473789) (lf 3473789)))) (node (node (node (lf 188423) (lf 12482723851) (lf 111063023157322) (lf 188423)) (node (lf 6936768500368374268044) (lf 8043645201829859950636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51133264076869) (lf 1130493676490096662) (lf 51133264076869) (lf 51133264076869)) (node (lf 208915397443676) (lf 936823494653034504) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 3288473613) (lf 16643981323) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261784) (lf 981886980462428218) (lf 136352328261784) (lf 136352328261784)) (node (lf 123710025195727) (lf 137999849930790) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 828752501322055700) (lf 3277083) (lf 3277083))) (node (node (lf 101165338640520) (lf 119857237147688) (lf 101165338640520) (lf 101165338640520)) (node (lf 5704884293) (lf 125358016593996) (lf 5704884293) (lf 5704884293)) (node (lf 61029808136231) (lf 138003608223814) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 747687700647411744) (lf 3473749) (lf 3473749))) (node (node (lf 125905692565667) (lf 1278058) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939107644646129676) (lf 1117018059967381604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503516619794991923246) (lf 74772696481800) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 774702707851493400) (lf 8191120071929467584550) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 106507) (lf 981901273039798283) (lf 8781695118660283990078) (lf 106507)) (node (lf 7449600047) (lf 954857686116761644) (lf 7449600047) (lf 7449600047)) (node (lf 14899888278) (lf 137999849668634) (lf 14899888278) (lf 14899888278)) (node (lf 14093884496544902398014) (lf 666609715362562060) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1812111379) (lf 1026904284635398168) (lf 1812111379) (lf 1812111379)) (node (lf 12685107357) (lf 8043699256020504772672) (lf 12685107357) (lf 12685107357)) (node (lf 12986944728738600517664) (lf 138000118513706) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244331) (lf 882786896731209748) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 11544002604) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 8412724220483030745172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 1130534363923857512) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457381) (lf 114361557975072) (lf 3457381) (lf 3457381))) (node (node (lf 126455045701766) (lf 1035930175722176552) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465223) (lf 137997836353544) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 7453223270889304653832) (lf 2007267) (lf 2007267)) (node (lf 10469851143) (lf 936839987327451174) (lf 10469851143) (lf 10469851143)))))) (node (node (node (node (node (lf 548871) (lf 94567060045864) (lf 999890383050309670) (lf 548871)) (node (lf 57727112241189) (lf 981890277923356712) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 1130496974085505032) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 6272640657369000624136) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 14227767303) (lf 1071964470836248644) (lf 1400971)) (node (lf 11745452199) (lf 8412697176895033917484) (lf 11745452199) (lf 11745452199)) (node (lf 6510288981) (lf 138001863180314) (lf 6510288981) (lf 6510288981)) (node (lf 141303889002688) (lf 675616915825278988) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10134659219) (lf 8412490000317058220056) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 918839885556187200) (lf 1564735) (lf 1564735)) (node (lf 15101313232) (lf 138001058758704) (lf 15101313232) (lf 15101313232)) (node (lf 3178801) (lf 999880487445659668) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 102265051234362) (lf 6375596059) (lf 6375596059)) (node (lf 5973270597) (lf 1008922873220038740) (lf 5973270597) (lf 5973270597)) (node (lf 66527500738601) (lf 6124949611188743929864) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457383) (lf 104459510726688) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597579) (lf 8456044555) (lf 1071957878195994672) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 116556688949288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556881) (lf 1130534357481406472) (lf 123709085556881) (lf 123709085556881)) (node (lf 1040503) (lf 7231916385199915925512) (lf 1040503) (lf 1040503))) (node (node (lf 6346382602072256233604) (lf 15033491552) (lf 8781650089261079969866) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 11543593004) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133398212635) (lf 16442245152) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 792710506137124876) (lf 3178761) (lf 3178761))) (node (node (lf 954848893111279762) (lf 8265096191712208519192) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 35738356162593) (lf 1026926276613275712) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 138002266783818) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 101165136658454) (lf 3359035) (lf 3359035))) (node (node (lf 10625756967207516176400) (lf 112160655884364) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 5973352457) (lf 9150593986731289870426) (lf 5973352457) (lf 5973352457)) (node (lf 61030076801099) (lf 7010429355525432049672) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408249) (lf 747687704002871332) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 1116987274916986924) (lf 104465953243198) (lf 10000343173)) (node (lf 11068532857727317475340) (lf 8456585256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521933496) (lf 855758701897170952) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1695883) (lf 126453166358630) (lf 1695883) (lf 1695883)) (node (lf 7986470951) (lf 8265060181606887161914) (lf 7986470951) (lf 7986470951)) (node (lf 6510321741) (lf 1130517866685792292) (lf 6510321741) (lf 6510321741)) (node (lf 3227925) (lf 675621312663830548) (lf 3227925) (lf 3227925))) (node (node (lf 18143619751945) (lf 126454038577176) (lf 18143619751945) (lf 18143619751945)) (node (lf 5570601027) (lf 8412697194487219961932) (lf 5570601027) (lf 5570601027)) (node (lf 128108474179749) (lf 138001863196740) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342663) (lf 91264163037210) (lf 3342663) (lf 3342663))) (node (node (lf 8338730055520019054755) (lf 123155772162144) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 125359358771296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 7453160220494521352200) (lf 15906676941) (lf 15906676941)) (node (lf 3408255) (lf 855774093852000292) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1368199) (lf 981890281211904064) (lf 130854232637528) (lf 1368199)) (node (lf 8707709976289488437388) (lf 864785694911365164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544200349672429731860) (lf 1130507970141470742) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2105581) (lf 909801897425715208) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 136348771008632) (lf 3288604689) (lf 3288604689)) (node (lf 1414197357364863002) (lf 125356808634426) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 14967070879) (lf 1130525563401519142) (lf 14967070879) (lf 14967070879)) (node (lf 3359011) (lf 7231871355800711905300) (lf 3359011) (lf 3359011))) (node (node (lf 10404368998033136959498) (lf 1277992) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111747289283) (lf 1117004865827848268) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643239) (lf 138002265997386) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 792724797103849504) (lf 3440987) (lf 3440987))) (node (node (lf 1026915284114751620) (lf 837764092583575592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 136354877866086) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040706222) (lf 101164196823048) (lf 16040706222) (lf 16040706222)) (node (lf 1008889888475185176) (lf 8560081975002093977638) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922920) (lf 792726997603581994) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 12885426216) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448523) (lf 1130507969201946632) (lf 14027448523) (lf 14027448523)) (node (lf 2056371) (lf 7231871349203642138632) (lf 2056371) (lf 2056371))) (node (node (lf 9887652990688889487364) (lf 1008926169741606919) (lf 936856480538820676) (lf 9887652990688889487364)) (node (lf 16040452263) (lf 9150566939844758159404) (lf 16040452263) (lf 16040452263)) (node (lf 5973385241) (lf 16845045786) (lf 5973385241) (lf 5973385241)) (node (lf 3219847) (lf 76971719786508) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 9150359763266782461976) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 116561118134336) (lf 4228341807) (lf 4228341807)) (node (lf 1859683) (lf 1130514568956166192) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 82468069965846) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 954868684588482624) (lf 12819095703) (lf 12819095703)) (node (lf 7047094343) (lf 9150611997831264501844) (lf 7047094343) (lf 7047094343)) (node (lf 136355080093924) (lf 7010393326728413020168) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457387) (lf 107758045659168) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7158066364012550996100) (lf 954857684640038923) (lf 882802288686039088) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 14630469672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008921229322190992) (lf 1130493675819008012) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 8560081958509419560968) (lf 2023655) (lf 2023655))) (node (node (lf 253969) (lf 1117015861950873696) (lf 8560289163674697580624) (lf 253969)) (node (lf 97318457409680) (lf 11543756844) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584825608357357961290) (lf 16845045792) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 1044936278015803404) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 8265123213309972791320) (lf 1237015) (lf 1237015)) (node (lf 106115691421881) (lf 105561572851776) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930162520101) (lf 138003608961118) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244351) (lf 7674728322658879438870) (lf 3244351) (lf 3244351))) (node (node (lf 2886000675) (lf 1008922875233304660) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1026940570264436826) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 7674512142180183867400) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539321) (lf 765702101304426532) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 864793392365174842) (lf 936856486981271620) (lf 11074117765)) (node (lf 130303739125901) (lf 7084387488397454164012) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569923) (lf 1130514567077117972) (lf 14698569923) (lf 14698569923)) (node (lf 1007723) (lf 7453367386077380771848) (lf 1007723) (lf 1007723))) (node (node (lf 1433759) (lf 1138794) (lf 1433759) (lf 1433759)) (node (lf 170432221659158) (lf 112162668904506) (lf 170432221659158) (lf 170432221659158)) (node (lf 69825498701903) (lf 1130534359360454692) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227927) (lf 738671705165398036) (lf 3227927) (lf 3227927))) (node (node (lf 84122774184073) (lf 136349643374616) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235326147) (lf 981896877409255500) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 1103509465208782916) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375437) (lf 936853181466918938) (lf 3375437) (lf 3375437))) (node (node (lf 6778298403) (lf 125354795417700) (lf 6778298403) (lf 6778298403)) (node (lf 981897982089117834) (lf 1117015860944126048) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 738665108095582216) (lf 1957999) (lf 1957999)) (node (lf 83571943604235) (lf 936838888352776228) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 79790579942186610048679940) (lf 12886040640) (lf 936853181466984510) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 918828889097732140) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 1130517865746268182) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941693) (lf 8560226073697495678984) (lf 1941693) (lf 1941693))) (node (node (lf 11879456909) (lf 1008892088639291416) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150620029098) (lf 1035930177333149754) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690051105) (lf 1130500274902138922) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162407) (lf 6494019607249497178132) (lf 3162407) (lf 3162407))) (node (node (lf 10537304204) (lf 864785696924631084) (lf 10537304204) (lf 10537304204)) (node (lf 117111747289221) (lf 1117004866230616140) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071984270166999206) (lf 1130525566220091472) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3318163) (lf 93463186325536) (lf 3318163) (lf 3318163))) (node (node (lf 3154452519) (lf 1008900880973791272) (lf 3154452519) (lf 3154452519)) (node (lf 130305886822541) (lf 136347898544234) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 1044909887320227848) (lf 974947) (lf 974947)) (node (lf 83571944439832) (lf 936849888703545382) (lf 83571944439832) (lf 83571944439832))))) (node (node (node (node (lf 1335429) (lf 126453166161960) (lf 8781505956480817807402) (lf 1335429)) (node (lf 10920940892388331929636) (lf 13690830888) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714443) (lf 137997836664840) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 747672310840082440) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86321394720901) (lf 1035947770391609434) (lf 1044942872669519940) (lf 86321394720901)) (node (lf 35737416622121) (lf 1008900881645305900) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769369) (lf 137999715434528) (lf 66526963769369) (lf 66526963769369)) (node (lf 3285391) (lf 6272640659568023879692) (lf 3285391) (lf 3285391))) (node (node (lf 10182981044251920580612) (lf 102264782405656) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691405471) (lf 8412697187890150195264) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778806307) (lf 1130525564072607792) (lf 6778806307) (lf 6778806307)) (node (lf 3473717) (lf 7674593214670058078230) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293663) (lf 1035933477881299008) (lf 53330676293663) (lf 53330676293663)) (node (lf 7047012361) (lf 14227947604) (lf 7047012361) (lf 7047012361)) (node (lf 16644907238) (lf 630578720528236552) (lf 16644907238) (lf 16644907238)) (node (lf 3342703) (lf 5906153504) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630585349) (lf 94565113888775) (lf 936845484885590064) (lf 4630585349)) (node (lf 837765199679471754) (lf 15033172008) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107603027) (lf 1130507969470382092) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161176) (lf 101164197134344) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81605370723245044590002182) (lf 15301959780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 8043645209526441345082) (lf 12550824099) (lf 12550824099)) (node (lf 137453853434066) (lf 1130496975964553252) (lf 137453853434066) (lf 137453853434066)) (node (lf 3293453) (lf 8560172032700990390284) (lf 3293453) (lf 3293453))) (node (node (lf 711652314142883974) (lf 119856968712216) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 141300197744817) (lf 8043735291414593568844) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134550210374361710628) (lf 138001460543550) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408193) (lf 1044917583901933590) (lf 3408193) (lf 3408193))) (node (node (lf 11476967587) (lf 116558702559316) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1035947769519194202) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941613) (lf 675614713043927048) (lf 1941613) (lf 1941613)) (node (lf 3391869) (lf 792723700276658212) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 102263641948218) (lf 12348751942) (lf 13221798021)) (node (lf 130304007577741) (lf 102266124582956) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132995625029) (lf 1130534358286712852) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056379) (lf 8560172030501967134728) (lf 2056379) (lf 2056379))) (node (node (lf 1187857) (lf 9329164394) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 954865384040333370) (lf 16644571321) (lf 16644571321)) (node (lf 12913153249393756454942) (lf 138001058676774) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 6125057704176870785044) (lf 3162395) (lf 3162395))) (node (node (lf 828746454143238280) (lf 105563585773608) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 9150593979034708475980) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 138002668585030) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 936859778536783898) (lf 3375445) (lf 3375445))) (node (node (lf 6778331173) (lf 126454307045478) (lf 6778331173) (lf 6778331173)) (node (lf 44535388921869) (lf 1117015861346893920) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324271) (lf 882780298318921736) (lf 69826438324271) (lf 69826438324271)) (node (lf 136348770959367) (lf 8781695104366632828964) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 83572078723204) (lf 13691314252) (lf 8191291221909447508030) (lf 83572078723204)) (node (lf 7449468971) (lf 8043735273822407524396) (lf 7449468971) (lf 7449468971)) (node (lf 134154714382484) (lf 1130534358420930582) (lf 134154714382484) (lf 134154714382484)) (node (lf 69826438225983) (lf 8781650052977196253192) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14027202705) (lf 1116978479696379928) (lf 14027202705) (lf 14027202705)) (node (lf 1126004372998078634) (lf 12483280954) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555800609) (lf 138000118366250) (lf 53332555800609) (lf 53332555800609)) (node (lf 3408169) (lf 792714904183635988) (lf 3408169) (lf 3408169))) (node (node (lf 103364630315148) (lf 1026915283510263852) (lf 103364630315148) (lf 103364630315148)) (node (lf 954875284410613892) (lf 119860995244116) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 138004682096728) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 96762929217568) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 94566456066088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062963875027648652) (lf 1103464381204840456) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1666398940256026706) (lf 828752500516749320) (lf 1666398940256026706) (lf 1666398940256026706)) (node (lf 123155772399712) (lf 8560145025396877279270) (lf 123155772399712) (lf 123155772399712))))) (node (node (node (node (lf 1335431) (lf 1138728) (lf 855785096081817648) (lf 1335431)) (node (lf 58827831894059) (lf 1008922871206674472) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223437) (lf 137997836812296) (lf 6510223437) (lf 6510223437)) (node (lf 8523817079) (lf 7010528434717234380808) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293049477) (lf 14630469643) (lf 127550328864838) (lf 95118293049477)) (node (lf 91880723694654925561987088) (lf 125355869110316) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52233044189259) (lf 16443179040) (lf 52233044189259) (lf 52233044189259)) (node (lf 3449251) (lf 765688907164893196) (lf 3449251) (lf 3449251))) (node (node (lf 117108525703317) (lf 8265060162915189489688) (lf 117108525703317) (lf 117108525703317)) (node (lf 864796144299262110) (lf 9150593972437638709312) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181459523) (lf 134702926594110) (lf 7181459523) (lf 7181459523)) (node (lf 3408183) (lf 792716002487304214) (lf 3408183) (lf 3408183))) (node (node (lf 10625756950164884619280) (lf 105563586281536) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7047159877) (lf 14228111444) (lf 7047159877) (lf 7047159877)) (node (lf 61030211084331) (lf 6051198663690790535176) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424627) (lf 127550328864800) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483200005) (lf 11543830572) (lf 936845485422542896) (lf 2483200005)) (node (lf 59926672416811) (lf 1117018059967332392) (lf 59926672416811) (lf 59926672416811)) (node (lf 12470404363979179180050) (lf 1130514566540247052) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 136905775456441) (lf 7231979435594699227144) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433745) (lf 15435874315) (lf 1433745) (lf 1433745)) (node (lf 2523156) (lf 864793390150582330) (lf 2523156) (lf 2523156)) (node (lf 6510321755) (lf 138001058660388) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 1044912086343942156) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346069) (lf 123155503644696) (lf 48929945346069) (lf 48929945346069)) (node (lf 1153027620231151792) (lf 116561923440716) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 128108474425541) (lf 1130525565012131902) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 1044917583902081046) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 14631010394) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 136354072559706) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 828744803935240200) (lf 7315693645) (lf 7315693645)) (node (lf 3506557) (lf 101166076182564) (lf 3506557) (lf 3506557)))) (node (node (node (lf 319495) (lf 12483387450) (lf 114361558040656) (lf 319495)) (node (lf 8707709976289488486564) (lf 8265006130714777223212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51133264076821) (lf 1130494776001740822) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105595) (lf 74772696842248) (lf 2105595) (lf 2105595))) (node (node (lf 5435957261) (lf 16644137080) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261784) (lf 119859250413626) (lf 136352328261784) (lf 136352328261784)) (node (lf 123710025195679) (lf 1130514568285077542) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 7231862348601457147924) (lf 3178785) (lf 3178785))) (node (node (lf 101165338624136) (lf 123155772080168) (lf 101165338624136) (lf 101165338624136)) (node (lf 6778626117) (lf 9150611993433217990732) (lf 6778626117) (lf 6778626117)) (node (lf 65427854647335) (lf 134705744511046) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490133) (lf 792723697592205344) (lf 3490133) (lf 3490133))) (node (node (lf 125905692565637) (lf 10470015082) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114897932) (lf 125352782151780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584176538449985582) (lf 1044909887320178696) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 918817895927611416) (lf 828759099599880230) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 221195) (lf 1008922873824018516) (lf 909834881834991684) (lf 221195)) (node (lf 11879702699) (lf 116559775957036) (lf 11879702699) (lf 11879702699)) (node (lf 135254830104726) (lf 138000118136858) (lf 135254830104726) (lf 135254830104726)) (node (lf 14093884496544365527102) (lf 7674512144379207122956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5570207763) (lf 10200875032) (lf 5570207763) (lf 5570207763)) (node (lf 12953559213) (lf 8265060184905422045248) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738332016672) (lf 1130525563669954602) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309867) (lf 936830091722801172) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 864793393506025530) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276964839556) (lf 8486511196778003169364) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8121032807) (lf 5460866824533992112136) (lf 8121032807) (lf 8121032807)) (node (lf 3506533) (lf 12348751904) (lf 3506533) (lf 3506533))) (node (node (lf 126455515504774) (lf 102261695397928) (lf 126455515504774) (lf 126455515504774)) (node (lf 6376005711) (lf 1103472077786349576) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 7674584199774221926408) (lf 2007251) (lf 2007251)) (node (lf 1277963) (lf 91265371258918) (lf 1277963) (lf 1277963)))))) (node (node (node (node (node (lf 286739) (lf 94560953106443) (lf 1044926379995103270) (lf 286739)) (node (lf 26940786663433) (lf 1008911876090232872) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 1103478674856214536) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 6494001586253917896712) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 14228185172) (lf 7674755369545411149892) (lf 1663115)) (node (lf 12819226795) (lf 8486484153190006341676) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 16844898330) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 936825693675929612) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 8486276976612030644248) (lf 12013707411) (lf 12013707411)) (node (lf 4362592315) (lf 8043735284817523802176) (lf 4362592315) (lf 4362592315)) (node (lf 17181712606) (lf 1130507971886301232) (lf 17181712606) (lf 17181712606)) (node (lf 3211569) (lf 1044916484390453268) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 12483526714) (lf 4228112407) (lf 4228112407)) (node (lf 7047012421) (lf 8486529211176512684116) (lf 7047012421) (lf 7047012421)) (node (lf 7047258153) (lf 6272523563778688778248) (lf 7047258153) (lf 7047258153)) (node (lf 3359083) (lf 999903577189629984) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335443) (lf 9329164328) (lf 855780690921766960) (lf 1335443)) (node (lf 102816082665643) (lf 1008926169741606952) (lf 102816082665643) (lf 102816082665643)) (node (lf 123159329751244) (lf 1130485979237498892) (lf 123159329751244) (lf 123159329751244)) (node (lf 974951) (lf 792708305905909768) (lf 974951) (lf 974951))) (node (node (lf 7526974222789667537028) (lf 15033171979) (lf 999913472794493008) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 1116987273641803820) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909905947) (lf 16844898336) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 101164465569804) (lf 3211529) (lf 3211529))) (node (node (lf 954846693886673028) (lf 8412670144302153367576) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028272) (lf 126456722931776) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 138002669437008) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 936849887629803542) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 13691486284) (lf 1335331) (lf 1335331)) (node (lf 7047094281) (lf 1008926171754922074) (lf 7047094281) (lf 7047094281)) (node (lf 61030076801067) (lf 7231790284410349322248) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424633) (lf 8560036937906308562980) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074084997) (lf 94566456066059) (lf 936853188446388286) (lf 11074084997)) (node (lf 97318390292645) (lf 16643981352) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 137998641659924) (lf 1794259) (lf 1794259)) (node (lf 1153058410180968632) (lf 8560145008904202862600) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1302663) (lf 868359) (lf 1302663) (lf 1302663)) (node (lf 7986470935) (lf 8412634134196832010298) (lf 7986470935) (lf 7986470935)) (node (lf 6241820749) (lf 134701180977188) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 7674521155976508391444) (lf 3277077) (lf 3277077))) (node (node (lf 48930482233365) (lf 10201415704) (lf 48930482233365) (lf 48930482233365)) (node (lf 5033746499) (lf 981896876067078220) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 134703328460868) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408201) (lf 999890383049900058) (lf 3408201) (lf 3408201))) (node (node (lf 1351717) (lf 15033663584) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1026943868799320160) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 7674521149379438624776) (lf 15906676909) (lf 15906676909)) (node (lf 3441023) (lf 8560172045895129923620) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2751537157) (lf 1035933476740448320) (lf 882809985267433534) (lf 2751537157)) (node (lf 1433647) (lf 7822338316140471222316) (lf 1433647) (lf 1433647)) (node (lf 12544182333624451366932) (lf 1130511268676403222) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105533) (lf 8560199052099731406856) (lf 2105533) (lf 2105533))) (node (node (lf 5436088337) (lf 85772107841560) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957843482) (lf 1026922978078392378) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1008928926708908190) (lf 1103509463195516966) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195173) (lf 747678906701889556) (lf 3195173) (lf 3195173))) (node (node (lf 10404369013426501148682) (lf 136349911810088) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 125907840311491) (lf 112158642618444) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 1130525565817438282) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 91264163037216) (lf 3473755) (lf 3473755))) (node (node (lf 125355869642884) (lf 864785690750451752) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323589) (lf 15436071014) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407076245678) (lf 882780298318970888) (lf 131407076245678) (lf 131407076245678)) (node (lf 1035911486239457304) (lf 855785095410728998) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1106053) (lf 112159246352424) (lf 792726998811541546) (lf 1106053)) (node (lf 57727649128485) (lf 105561572507688) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966989007) (lf 1103489669972656136) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 747672309632122888) (lf 1859795) (lf 1859795))) (node (node (lf 9887797105876965343236) (lf 1008926172627337306) (lf 8191291225207982391364) (lf 9887797105876965343236)) (node (lf 16040583343) (lf 981879285223211052) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 138003608223770) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 828752500785184780) (lf 3227907) (lf 3227907))) (node (node (lf 5704425491) (lf 774702707247513624) (lf 5704425491) (lf 5704425491)) (node (lf 8523341883) (lf 9150539929242110165056) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 1130517867491098672) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 82469277925398) (lf 3375413) (lf 3375413))) (node (node (lf 14966579351) (lf 981890282352754752) (lf 14966579351) (lf 14966579351)) (node (lf 5436399625) (lf 1026937271729553492) (lf 5436399625) (lf 5436399625)) (node (lf 136355080093924) (lf 7231754255613330292744) (lf 136355080093924) (lf 136355080093924)) (node (lf 3195245) (lf 1044942872669356064) (lf 3195245) (lf 3195245)))) (node (node (node (lf 872488965) (lf 981879282806915079) (lf 7674728336952530599984) (lf 872488965)) (node (lf 783720904639398026) (lf 119855223881768) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123159329751184) (lf 1130494775330652172) (lf 123159329751184) (lf 123159329751184)) (node (lf 2039929) (lf 8781442887394336833544) (lf 2039929) (lf 2039929))) (node (node (lf 385041) (lf 1117015860944044043) (lf 8781695128555888640080) (lf 385041)) (node (lf 864788446912544912) (lf 1116987274044571692) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961242) (lf 138003608223776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 855760900920426508) (lf 3195149) (lf 3195149))) (node (node (lf 10256524826167014998022) (lf 8412697165899917639704) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691421873) (lf 136352327729216) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731139018789) (lf 134705745166440) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 882787996242837526) (lf 3277119) (lf 3277119))) (node (node (lf 6644129827) (lf 1026937273742819412) (lf 6644129827) (lf 6644129827)) (node (lf 50032947060803) (lf 1035947768177016922) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261609002) (lf 666607517547266056) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3187075) (lf 765702102512386084) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 981886982408585274) (lf 107764488273988) (lf 13221601413)) (node (lf 103915728511141) (lf 7527109346167288709164) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 134700107235348) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 7674728314962298044424) (lf 1007707) (lf 1007707))) (node (node (lf 1695903) (lf 136348502524010) (lf 1695903) (lf 1695903)) (node (lf 170432221462550) (lf 918836587021303866) (lf 170432221462550) (lf 170432221462550)) (node (lf 69825498701855) (lf 1130496976098770982) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277079) (lf 81368558338068) (lf 3277079) (lf 3277079))) (node (node (lf 101715094462613) (lf 10201579544) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161633475) (lf 8412724216084984234060) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1130531062973005892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 936856480001851418) (lf 3457357) (lf 3457357))) (node (node (lf 3020234789) (lf 15302099044) (lf 3020234789) (lf 3020234789)) (node (lf 1679437) (lf 123153758896224) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 747672307484540936) (lf 69826438324327) (lf 69826438324327)) (node (lf 94567060045835) (lf 999889283538681892) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 684626317392527492) (lf 1116998270033264704) (lf 104459510792254) (lf 684626317392527492)) (node (lf 7449485359) (lf 112161729380396) (lf 7449485359) (lf 7449485359)) (node (lf 134154714497220) (lf 137998776336406) (lf 134154714497220) (lf 134154714497220)) (node (lf 1153058959936815292) (lf 8781587002582412951560) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14026940557) (lf 1026906487148806168) (lf 14026940557) (lf 14026940557)) (node (lf 1126004373065261234) (lf 12483117114) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690018385) (lf 138001058709546) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 828759098391920660) (lf 3211559) (lf 3211559))) (node (node (lf 12617752724) (lf 918828892453175340) (lf 12617752724) (lf 12617752724)) (node (lf 125907840311429) (lf 8265123246295321624660) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108013067185963174) (lf 1103509466014089296) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3408225) (lf 882802288551657504) (lf 3408225) (lf 3408225))) (node (node (lf 6912548903) (lf 94565113888808) (lf 6912548903) (lf 6912548903)) (node (lf 1062963875027697860) (lf 16644030584) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974931) (lf 6125057697579801018376) (lf 974931) (lf 974931)) (node (lf 10470088744) (lf 101166210547750) (lf 10470088744) (lf 10470088744))))) (node (node (node (node (lf 1597573) (lf 327687) (lf 882798990151155754) (lf 1597573)) (node (lf 10920940888539839889416) (lf 1117004865827602472) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16040845519) (lf 1130514566271811592) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 8560036922513145774088) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 119855827992666) (lf 8560289157077627813956) (lf 95118293082253)) (node (lf 35737416605737) (lf 123156845821996) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120901657) (lf 137999849668640) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 747674508655378444) (lf 3293443) (lf 3293443))) (node (node (lf 117108257235091) (lf 105563317338136) (lf 117108257235091) (lf 117108257235091)) (node (lf 864796144299262110) (lf 119859653066816) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 1103509463866605616) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 747680007421476886) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293657) (lf 105563586117696) (lf 53330676293657) (lf 53330676293657)) (node (lf 5973352517) (lf 1117009263874359380) (lf 5973352517) (lf 5973352517)) (node (lf 16644907236) (lf 5534689829625983565832) (lf 16644907236) (lf 16644907236)) (node (lf 3482023) (lf 127550328717344) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 94567060553772) (lf 96762929397808) (lf 1409392645)) (node (lf 1417261) (lf 123153758814248) (lf 1417261) (lf 1417261)) (node (lf 5704933443) (lf 1130511268005314572) (lf 5704933443) (lf 5704933443)) (node (lf 206716307046488) (lf 936849886690279432) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1187979) (lf 1117018060974129252) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 8265006138411358617658) (lf 12550824083) (lf 12550824083)) (node (lf 137453853434058) (lf 1103478676735262756) (lf 137453853434058) (lf 137453853434058)) (node (lf 3162383) (lf 936825693676290060) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 9150566928849641881624) (lf 1253401) (lf 1253401)) (node (lf 106115557171377) (lf 8265096220299510841420) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134568224772871192612) (lf 1130514569895690302) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3440961) (lf 936831191771381782) (lf 3440961) (lf 3440961))) (node (node (lf 12013838499) (lf 1008926173768187994) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 14630600794) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 6051207670890045292552) (lf 7315742821) (lf 7315742821)) (node (lf 3416479) (lf 8560081973902582349860) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 102263910383674) (lf 122058139484230) (lf 1105927)) (node (lf 103915460010125) (lf 837764097147093036) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995624981) (lf 137998775828502) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007725) (lf 8781532959386884407304) (lf 1007725) (lf 1007725))) (node (node (lf 1140957193) (lf 16643981319) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261784) (lf 8265123232001670463546) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913288357382577569822) (lf 1130507971215212582) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195163) (lf 6272631656766815633428) (lf 3195163) (lf 3195163))) (node (node (lf 84122707067016) (lf 112160655638568) (lf 84122707067016) (lf 84122707067016)) (node (lf 5167947843) (lf 1008918475173527628) (lf 5167947843) (lf 5167947843)) (node (lf 61029942616103) (lf 16442392646) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 114355115524122) (lf 3391829) (lf 3391829))) (node (node (lf 6778363941) (lf 15436316774) (lf 6778363941) (lf 6778363941)) (node (lf 100344827939109294114947140) (lf 126459138850916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438291535) (lf 74771488522248) (lf 69826438291535) (lf 69826438291535)) (node (lf 85772108619800) (lf 7010528451209908797478) (lf 85772108619800) (lf 85772108619800)))) (node (node (node (lf 83572548509830) (lf 13690830859) (lf 999903577189843006) (lf 83572548509830)) (node (lf 4228243495) (lf 8265096202707324796972) (lf 4228243495) (lf 4228243495)) (node (lf 14967005335) (lf 16844587034) (lf 14967005335) (lf 14967005335)) (node (lf 14093884496544902529118) (lf 8781695088973470040072) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 936845489248239752) (lf 85772108546072) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953559227) (lf 1116994970625966138) (lf 12953559227) (lf 12953559227)) (node (lf 53332287299617) (lf 1130514568553513002) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457321) (lf 882786895523250196) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 1035922482765021228) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 9150566961834990714964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755045) (lf 1130534363252768862) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 104465953177632) (lf 3391845) (lf 3391845))) (node (node (lf 95668720124038) (lf 864793387331960872) (lf 95668720124038) (lf 95668720124038)) (node (lf 1695823) (lf 1130485978969063432) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 7231862342004387381256) (lf 2023669) (lf 2023669)) (node (lf 125354795688036) (lf 882796791127900198) (lf 125354795688036) (lf 125354795688036))))) (node (node (node (node (lf 1597575) (lf 136348502523944) (lf 936849889374634032) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1026937269984591912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448785) (lf 1130525561388253192) (lf 5436448785) (lf 5436448785)) (node (lf 8121147495) (lf 765686708141637640) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479093893) (lf 14630871130) (lf 130849266401350) (lf 112710479093893)) (node (lf 11215841098488869093392) (lf 9150611975841031946284) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52233044189211) (lf 16845832224) (lf 52233044189211) (lf 52233044189211)) (node (lf 3514795) (lf 765688908372852748) (lf 3514795) (lf 3514795))) (node (node (lf 117108257235077) (lf 112160387203096) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565935485086) (lf 1008911878103760960) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181459491) (lf 138001461477438) (lf 7181459491) (lf 7181459491)) (node (lf 3424567) (lf 7674638250666331865110) (lf 3424567) (lf 3424567))) (node (node (lf 10625756967207516225560) (lf 954875281658249292) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 5973254153) (lf 1117009264277127252) (lf 5973254153) (lf 5973254153)) (node (lf 59930565173323) (lf 6124985639985762959368) (lf 59930565173323) (lf 59930565173323)) (node (lf 3539315) (lf 6494001601647080685604) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630683653) (lf 11543085067) (lf 999895880608448560) (lf 4630683653)) (node (lf 24741897609229) (lf 125352782102568) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 1130517865075179532) (lf 1745107) (lf 1745107)) (node (lf 141303956185273) (lf 855758700689211400) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695889) (lf 15436177510) (lf 1695889) (lf 1695889)) (node (lf 20669825044) (lf 105565599039546) (lf 20669825044) (lf 20669825044)) (node (lf 6241869909) (lf 1130507971080994852) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 1071933684510818316) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768329) (lf 1026904285038542872) (lf 18143619768329) (lf 18143619768329)) (node (lf 1153027620096901296) (lf 9150539935839179931724) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108474425509) (lf 1130531062570352702) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162439) (lf 747687700647411738) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 1117012564825276506) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 14630764634) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693613) (lf 7010438362724686807048) (lf 7315693613) (lf 7315693613)) (node (lf 3539325) (lf 936849888569327652) (lf 3539325) (lf 3539325)))) (node (node (node (lf 581639) (lf 1116994971498381370) (lf 1044949475108126800) (lf 581639)) (node (lf 8707655931444491223180) (lf 8412580083304722071596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 1130496975025029142) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 1044909887320539144) (lf 2056429) (lf 2056429))) (node (node (lf 2214731785) (lf 1106046) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 981886981804605498) (lf 1531963) (lf 1531963)) (node (lf 15101321423) (lf 1130517866820010022) (lf 15101321423) (lf 15101321423)) (node (lf 3211553) (lf 7674584206371291693076) (lf 3211553) (lf 3211553))) (node (node (lf 50031738740763) (lf 125354795368488) (lf 50031738740763) (lf 50031738740763)) (node (lf 6778691653) (lf 126457528238156) (lf 6778691653) (lf 6778691653)) (node (lf 108203214782563847118798886) (lf 138004279394374) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 90164651393056) (lf 3539285) (lf 3539285))) (node (node (lf 94569074278532) (lf 16644276344) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 136354743648356) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902862) (lf 738665108095631368) (lf 16040902862) (lf 16040902862)) (node (lf 954846692946640920) (lf 7010555472807673069606) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 352267) (lf 1026937269984591883) (lf 936856480001867844) (lf 352267)) (node (lf 11879702695) (lf 9150539918246993887276) (lf 11879702695) (lf 11879702695)) (node (lf 16510501014) (lf 138000520839194) (lf 16510501014) (lf 16510501014)) (node (lf 17249018081) (lf 666609716570521612) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812127763) (lf 7822194189957278826520) (lf 1812127763) (lf 1812127763)) (node (lf 12953559197) (lf 8412634137495366893632) (lf 12953559197) (lf 12953559197)) (node (lf 12986944727638820388896) (lf 1103509463463952426) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326251) (lf 81369766608916) (lf 3326251) (lf 3326251))) (node (node (lf 6375612447) (lf 918836589034569786) (lf 6375612447) (lf 6375612447)) (node (lf 6912860231) (lf 1008922871877861460) (lf 6912860231) (lf 6912860231)) (node (lf 66527500754985) (lf 5534653800828964536328) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539301) (lf 127555697704992) (lf 3539301) (lf 3539301))) (node (node (lf 1035923583015338118) (lf 12482723880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 1130493675550572552) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 738665111585325064) (lf 2007219) (lf 2007219)) (node (lf 1278091) (lf 1044926379994955814) (lf 1278091) (lf 1278091)))))))
set_option maxRecDepth 524288 in
private def p32051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462c8c6c3230631460e1038c2500de04dc8d151799962467c064828b19d645e461291b7026e01743a5880304a2346c072918d0caa0c648cd832302a2066c63a86dd230646ee34486c9025d45e63a588030496340c8cf828b19d603241288d1b04d2195418c832322f146de3a5804d22e601ba893c7af0dd93156030806e8e971d2c06091268e97311440191b519620364140807b0cc2197c8db8d0304c61d2c89380c7032206346bb8c75192646ec09b813f027231528ddc05b22fa46348d180b504e207dc6755127900646d414086552375315662a8c2500a2449a3a5c803236a0a0432a874b2377465c18e474b988a200c6588c93236e340c330865f04c606cc675827100ba00ac06c918d00f6194c0678191031a0f346bb8c751ad245f407f84a90e9546e63d886d6a36f311440191b5196203648c6828100f608dc32a8653048e08d4666802b0072324c04686ad0d121b548db831d019e06440c683cd1aee31d46b480ff095205928dbc803232e46d6330865f0caa09841328085050e46c28d9c265236306d411a474b82ca02d436b86958f621ae2002c1650dae1b6c34686950d721d2c05a8005076d200e4018d30a35f1b6c3c8874aa35b1b740ce51a381fe016c8d151ab8dda1ebc36e51a98336467605a91870db9466e330865d0caa0c641908281067d200e8c98d030caa200c03080c70192309418e8331196246a468d48038caa46744018d1b06620c7405d82a89007464c68188030472333411d8c45233a32c48cd8c2523530164072918d04d201fc8cf8191031a35dc63a8c9322fa04fc8d3c0ff234b02d48d1c6bb23431a44366812ea33f1954190519b809a020c33080eb233602928cec8032326340c3308655017a030c066826705160a046758d1b047208ec6668c45009a029418c8323196245e4612919b80de46660a9816ea2f345e409b8145027e315463a8105026945e610380e5231a066c37186950e160a8a8bac15300dd1b0e3d886c2900745d432a8321100645e4145828119d6346c10081e11999465e1988d30a32719548c7c085231d46461f183c8a30703fc6495109810e4422401c60b0c02464c40189e58322120a401c65510060c62404c7c5100f1edc3c448039a620c8c4f7865513ca20248c88d03043a200c40381e7066232c468d80e523160fdc8c15193900a198432e818d12a205c40b781052326465c19f814f0269465e14080ed0559465637980b50d321afa8c9c6550631464632a918f850e08c20f3d18d196107860f0801503cd46360bc8c92a2f345ec8bc518b853a462605a8705230f1ebc35b518581d20a7438286890d6e02d41fd8d60a307194c072829d0e0a1c2c34486950d6e1b8c05a917d1aee4606273917f89d206828bec4071ac145ee32a80c701920c828bcd17322ee0a2c1408ceb1a3627c41038c251a6245a40378151063545de32a832122eb06440c690f58c1643d28b9c65522e302ec05e8320a2df01948b6c28b22d706cc0fb407580c201d28b4c65f0c1217e402380490a9d459e00b802b03bd459602490e8a18319e4351c7c10d461ece3d9865a8e471874860431b8c16180423f43198636033418c46a18d421c8a8b1c2e50e4a1c9c351869b0e1e1e8c38e82bb0c6608141655147a28e1c928b0c61b0c8506fe0de81bf0c29457e17f91368d3f1d7431a869f0f55457630e9148a2834504392515b8f4a1c463db87108d3b1e9c34e8737064d45663b9869f0e720ca28abd10d005945563518732a2a7189433d5151832e0ca28a7c329059a4536399871b8f861c6a8a5c61b087e047423851498c9619ea389c71306521a7439b51478f861c3a8a2c2bd221f196c8878712a28707bc165479d8f3a17d23acc7a90eb11d863e18760a2831f0c3d1513f8d3a1c7c166513d8caa0bbc17882b5045d44ee3d48712a273070c144822ea26f02640b851358c1217ec86b5133850a08ba898c5c506d60fba897c4f908631e9c3d48770884f109c05f8430a25b189418582caa25706dc0da911ca2530bbc88e8085036a0a1c117512780c203c40375125820e048a891d1231cd20e3472e46478cfe191a891d1171cda0e4472d51218cfe165a88fc29f0dda1ebc38242f38caa0be4179511d8caa0bca88dc0bb017e139a322c62b0c89446617e866ea22f0e8c1c58e5e8d9f1e443675115818a032c01651138a72444632d8779221f1ea43dc510d836e06e430a510b810e307c884c4130799441e3158640a20b105c06951038d02191a880c6290c8943fe30b8646a1fb195457850fb80c203c403950f980c201ca87bc2830bcd43d6300847c89031204302847aa1e7197428550f18a0219ba877c40f085e02ec27350ed982e12a460f50eb8d0619ba1e2c08706920f12874c06101e601ca873c06101e601c21e2c3df081a0f12872c65b064e1ed43db8734a1c71ee4870c69d0e260aea86fc621092a18d286ec5c90c1617f486dc3010cdd436630585fd21af0bfc33750d58982193c1d885b921a712b4868c65b0ec2433e3e187b28b63193c2dc83b10b614336319853321971e943bbc7b70eed43262e4866ea18f193c26083b109654316084816ea1871874325856f0ae615d42e690c18c6619e485fc7a3217b1f0c3e050bb8b12124431b50b98c4218d2222c443088a00b285bc5bb148542d6328830705c542ce0dd828503fd) (ReplayFast.packedGroup 6 0x2d23abc7b70ead491609c82bca48708d467850fd864648f418590fca47f195491f52418caa2bba91fcabd247b0c1c1878b2ca47748c48aac32722aa1c9291cd1db246f154c2ef5235a40a34da919cd37080a3502871d0e30cb548c618782e4a45f0a3c916c4110bc91f063e187c122b948ae39287c30f4618ca914cc7d0b523222913c435219d43b68768bf8a44b105c2f25223a4160a4c8e65221a4320c8290fc655031a0c8290ec28f0bc9482e9058293243a1a42905d20b243b0a3c8bb521b80c6063409a5219819e1792905d20b0e9607a43048601155a173c2b98aa2a41748643298655151227bc529820102be195452983050c92482a90cc29324311a5611080b50d2a1be28fec7ad0c65312e62591fd18614866300874b0d221744305847ea42b03ac037520f88120ffc1fb920523c547ee32983c9240a0f3c8d4c02f011d32d63d086f0989b08041038bfe9897090411d8cb48ba31954031818d063245cc19083230186034414385d101ca036c9018c2b0086311e0a8806e8ba3472403186610ba232646238135002604140378c4b02de3014103814511cd311e09b8151029e3014625819b0ff626ee37086898f421aa22e8c0630cc2194c4dd8135002600a4082806f079a05bc2e886890d4a1b749078c4717e647ec6264c47a352311a907cbfb195247ee10385a912c546a60a281471839311e3fd819b17f526ee09b8151029e174434486a50dba066c5fd87fb188d174602e826f0d6e1bb405a8409182a081c8ed85d10bae29123fdc05d040e47ea348c74b04de001432a9211241e48543488063031a31ec18c8321192e0c8c06180d1050e05e466787fb026a04dc0a88c0300b246a23fdcc7b192e05e490886610ca600a408283cd02de33742d487fb1376485e05a84a90d6e339434484e70dba45fa348c005242a483c62e869102f6325a90ac07d18f5483e0728c968d23001462e805b0e96484413780b50d761a443668c97241e0504671520fa41e484e02d812ea423102466d520f81fe31ea906c0e90169482e15d914705c948263e187249abf155c2ad8d5ea38f038406d91c723222fc2903c0cf064148163298087079230ec1f18d54a40703940708bfaa4030aec8ffd15b0c6547f611c8c2ca3f700c403651f999ba156c6a95197a32e0242357c7b10d5d46268c4829ea3ef156c64350cf8bea196c86787988cf71a8c33d51f58d4645728f9c04d014947c603f805d035a476c11086ef8dde47be3d886f8a3db01748ed51eb82f202d404791e98d6e1ebc35651e78106010c0524071a3ca01c40a6816ea3cb1984021804502e546462069190a3c710142048d52a3c31aec05a51df8d320a7a8eec05d00be336a8edc1ad03e9476668591d78ab647528c8c0830ca646428eac3470701474e2048d0a8d1b16a41a384a9077900163a580050d194746521821b13fd473e02390f8a38b03a41ff82a0a32f1abc3d88706a2f30114037468da36a464c14580650cc21954329831922e60c840fb83230182033c0bb8191002a00ac0d381b302e20f348bc868d18fe30cc65c8ced1a2a3434254823f12e51a3602d91c9239e465c3468239047630b28cbc26f00b6330c6548c891ace465c072840b238a469c09c8c4ca39f19840b88653186232d463e8cf719fa09042548972a2f30634060919322f2317a002c28b00ca45ac00251cd8cc2197432a833f0631472e3d086cc8e1b2cc459585cf164d0a8605a86bf05421a6634c870ca39301f403f8c7ca38f03a40708c18a38706cc8e0c04d03bd46be3d786c8a34f016c8d3518780da02d48c386a4800b0014417c28b0d3701940fb40058cc2197c1458083100609743a58653002a00ac34d91c30176033c0bb8191015202941e6816f079e00140c6882e800b069c00a86610cbe0a2c401825d00ca01fc13a91c100b600148e28c7f1a2a343407f840b095216a41dd91af02c91b6e3c886daa38b083411c868d1a4a45d460b468d84ea01fc32984050b522a2411086f90d1a1ae405a80e518ee12a46574005997231e464a8cc9198603fc0728004a3870a2c8cf51c18cc2197c145880304ba195419091798056194c0678191031a0f346308c5b18ae31ac63882390b5212a4544482fa2f2317a34dc74b00560054330865f0516020c401825d03d219543298305063245cc19083230152033c0bb8191031a0f3c1e6869b18c2317c62c8c7118b6315c635826f00fe039420584a9047220bc8c5469b8cc2197c12e805b22f21a6c8cbc27500fe34346618ca91ace08e4072840b23151a6e32a86530c9216a44f789fd1456291431282cb0e3a1a6c39382e50952332411c8d14a2f332646768c7d19fa33dc072826f00fa03fc002c40b09520012401c65523811d2e330865f0caa200c3a5808322f2079c145919704ba47060dd8234a37f154c1c051bd8caa0cc418c41e7a2f233343a591730c16180467581e70406309469880612307010c037815108fd079e0f39182a36f0a1c1905183a306346c8cbc655232e0c628c1d17919d6200c11b86610cbe0a4c12e8c9300fa46dc8c180e5196146de32a82870e96020c11a801d22e60fdc8be80d3032235da8c1c26b00ba19548db51798e9645cc40182370caa092c128804d1a06346c03f826922f2031c0bb8191031a35dc63a8c93196245f402d80e5016a45bc6759183236f)) (q (ReplayFast.packedGroup 6 0x30bc01a808e80cf01f402c855b23b6019c1c491eb186d45b6653849f8712328a162c2c519560e3c65342c580021bb432e85090182033c0c6840b02ee016403e80b50d721ec436b874905461adc3d786ad0caa0b1433a82e115da2b8c27991fb0ab6337a162c6c91a710a8e03e840b02ee0b1469b84a90b520a8c1de42c58ca6192432a867505c22b7c57884a9094e127c2d3859d19ba0b1486746f38ca619543798ca08e5b1bb40c68001019a194c32a80df01c2035c0718c77194232bc6588c9b185632ac93a919119321bce65482e10b5212a456d46ed800243d235fd19503e90a8e0048164800300040c78c5d054607bc0c7800118ba0a8c1038c61252e315c0c88c650406316c9348c5f05c2195457586090c0215ca151c001031e064463282a30caa0c1c1858a00854700040c78c5d0d7e06446328277019e033402c82a303ea154c2f48c750ab631a235fc0cd018219540d381ad046a317a151c001031e06446328c5d18b2037c13b86ed0f5e1c1435f82a325051afe0c7800118b2037c62b807d18ba0644632827702ee0164379876d0d7e02d437887a10e5a1bec35a80cf019a468c62f81ad05c20c4411285d322d9468e0c78c5700fa316406f80cd018219541189275046e4a546134cef8812329a214c5a919e10c3613c805901c202d435b87af0e0a0a8a000c001061a10a43cdc19119411aa63db879b0be90c36161830c8d2306b41708237043d10a609690f4861b000464b41ed8ca61954183830b15bd07ae329865516320c3c55a400188520c3400081eb237a33520f5c30d0852000406780cd19a647342f286908003064409f80df02ee033c06080590ca633bc8d186e10dc61e843c8868f0d521b3435e800100da081c0f681eb18fe345403e80ff016a0034201834124f9000609f817700b2000409751a3827e037c0bb819a99df064409f80df02ee01648de8c811a5a03fc6778cbd237648c2677cc8100fa04fc06f8177019e030402c926919de066c8d182710dc602d43c883fd0806101c35991fb1a4948c602c8203006601b2186c42924620c3466b5297819e490e06685e4861b490c6178c7b085204fc06f8177019a030402c865503364684371830d05c21e44667870b046a08c493a81b5046e334c659820d0539490e63d807d085204fc06f8177019a030402c86550336468437182e10f22333c3598231046e4a528d0c0ff00fa4682918c13f01be05dc02c82c3190603fc91844298caa0c8c18c9297058610a28ddd1bb0d4946a606680c10caa069c0d6924288531b2469c84291a660e7c69d46c9874a34ea214cc8301fe01f409f80df02ee033c05d8059025e1b243d786ad0dba06742748429079e0fa48d48c34a52f0c8c32a8319027e05dc02c8c7b19ae01f407f83072343058c36cd1a10db14a56017808ca527154c2f452919a0649a4666528f84e609a4683528d84f6340a8dfc325054507fe8df81fea2d70334063916aa517033c06685670bd14a26205917ca50f02ec06682b0a50b100c05a52839a0e0b0c6305281a3961b628d8d0fd15791bf63b686fc9973195465c8ced010a46c293fd27f192549a60da9268a4ff0b84681527d879a343293dc1b504c149e6082921a8e8b1cc43a2527786620ac293ac0830caa09241185273850617928f4d1e9016949c6026824b036a077a937c6b9016949b667682e11a0d49ae0428c84a4d3195404282470465499e4dd819aa4cb0b840b152638d121ac2930c2e1043d21560328854a4bf01fc10f5175a2ea02d292ec28104b90cae14b832aa4b70a5c595525986120c9a642c6551909495e3e287278f6e1c9a92ad1cb0dc1494e37e876d0d6949460768251055147ce04180ed04a247ca920c7a70e6d32160dd82850469234e1c48c848e4b1984469816f24821c9418789dca49f1bf4006876d0d2d493613f81f6a49318cc91dc65b0f4a1edc3da523183364684370520b8e2a1bde3cb86f6995b1804305847898df32b463751fda33a06828bac7910d7932b66568c5902962fda656c14302822fea637cc6f195a04fc60e48d38e4a43f491f83050cc2197419e8725060a43f491f920b24622fe48ba8c57021a49044698c8105a247f2469c30f11a547f6920872514860c3c16382c317da31ec15e88550e3231e439e821123f948c6330865d02a60cea905d2410e4a43f491f83050cc219749058c57246248ec5fc8061008a01bc078833ca477050c6465231861e252a8bcc0bb018e45e2905c72500c6041409a80cd019e063c647920b24621794649523198ee19d45e784f11919482e32e8506a2eb198432e814f067545ce141922ca2db179463a485584fe45aa218c43109f51c963928c829007080465f47258caa1c94521885710aa200c32a866102de2612401c6610cbe32048de8c7f22da31e40e78201241631ec12e828b100545b68de8c7f22e645b40288c7b040e45d45fc51638c3a18ca596c50b09cd1d8e3488cd28e531edc3b147258e4a2cb432487290e392cb63128649059a04b492491530f8a1ca63db872724611c9652186490e4a2fb431091628e4b1ca4596864905ca1c943e1870f190217e430582d112960af4086811108e22e62394cbeb0c920b9439487a90e3e1c943e1870f148648ec89682010575492e31086330596082419352498c02182c264847c8f4f1ea43d352478d7e) (ReplayFast.packedGroup 6 0x1bcc1708caf031e316407f8193192a06cc12891c08327016401981ab249e08920b0c161190e127c0c946c18d8202d2346cc71095231aa24fc18f03220584000926b239205dc02c8ca718d2127c07f813f0db1127e6348cf51a6a03fc93243118f421a3a0fbd17d2319064e0fb849f032646f40b08d2283ef00040b081f724d633d48e4817700b2063469a82e104e602d435c87b10dae1be494b8163000e087c11b8d5b000249ac8e4817700b202d435e87910e5e058424f80bb019a358433a91a3062107de06780cd0bca4a246ad416191a607dc94b800124d6194c32a81610d9a2b6c346819119e2350469985a91a6d1a3634690f48d9b058434681f702ee016436681910f3643f463246cd8d1a318c94b800124d647240bb805918ce45b405a41618d1a07dc6319297000249ac8e4817700b2058436680b5232a43d2366c68d03ee127c000926b239205dc35c87b10dae059407f887118c9058634681f718c64a5c000926b239205dc02c81610d9a02d48b691958322463667882751a8145b6000926b019e030432981930e9609d467e84a919ee0f341a4838919e51b360fb81770d761e843668c67099206443cd812f1aa1319e35b87af0dba1a3424f81770caa064c8de8c9f18ce04fc8c6819a98cf1a3406780c10ca631c42548c6b079a0e241a48c668d1b07dc6319297000249ac8e4817700b204b40c68d5119e2350413a80b50d721ec43a48d330d1a34da699c1f7019e030432983cd07120d2469944d78cea135a469d297019e030432991a111a60f3268cc3cf079104be02c813f025d07de000926b2392318c0bb8059252e45f405a86bd0f221dac35b87af0dba34648d081f71a0633dc64c919522d907de94b8d192342000493591c918c605dc02c917d016a1ae43d886f905c207dc10f8237237d07de00080cd018e069c0fb51bf893e46ee05d80cd0559468e19182a8a343000493587258e4a48a464943bd8b520ef28cac00124d631f40bb8059031e317c09f91a1060e066a8b6d16d19f945f6139928c9a33033c0608653079a00ac00080cd018e07da631d297000249ac0bb80590812101c6498d030e9635dc6a0818f05c232c487e8c7490e346f4631449f8002127c4388d07000a4a2c68c83951a1521c624f88711a150ed613982e10012002c0b483b5044921c624f8871072a3462438c49f18fe00049358ced05c205dc06780cd018e030402c928b1a36326c4388d15031e318487ec13f234121c69358ced05c2194c32a867515be12a468683cd005607da24fc0cf019a17944388001000a328487e800124d6001443886610cba19546588c7719320cf4170849f157943f64388cb1000221c4002926b194243f464c849f8b52033c060865319520f346538349093d0b1e16390ce90e319743308001019e03342f28005067a49ac32a887122fa2cc455f8b2b04360c3c678517da4d61954192829723a233c2438c00124d6033c06685e5000a1cb432e8661067a05dc02c865f22fa21c4044817104c225ea8bed1c90caa0a845988abf1656174c93f8d4090e3033c1928d4110e20ffc2028409246921c6192800124d647240bb805923120834438516ba3c635842008d689aa334f40c78c6499931adc05a4ab7864a0b845264871a2d632fa396d28f04da33c2376c0b523121adc3d78705237e33c411c8cbe8003033c06685e500010c3617084f3156d0006376818d0002019e033827904f6335a033cceb04ee3502000c72d0dda06340008177019a030402c865500ce33ac6498cb11a8235dc8be807d016a1adc3d786a5061a340c11a81b5199a48c40a58d74861b324c03e817700b245f405a86b90f621b5c06780c10ca60b840b384a91ad20f346b08349058b0e246a840678e5a1bb40c6800100ce339469e8c8f058a33f4170830d0812356a186c2c519fa06b4647807d02ee033c06080590ca602d435c87b10df208942d48d67079a356c1a483891a950b16647807d02ee033c06680c100b2194c32a82350056069c0da83cd1992359c10184050d7e156c6ad40678e5a1bb40c686610ca619748ca833d00ce21c4162830d192e335c66e8cd30cea468a186c0cd061a081c1018cb8a3470c942548b18861b102c0bb805900fa02d435b87af0e0a1974330818d067a46ec33a91a3061a32a425481eca3770334060865519e2341c1188237053d468e33a830d064a468c0f6430d80fa102c3298b19061a468e2548d0c90e3197433086ed031a0cf4205817718f6320c63b8c7f0cea081c19288710619019e376818d232a102c0bb807f00ce31ec6418c7718fe081c192830ca32b102c39680cf0182194c8ca872518f6468c91483cd190e234e1a488d2a34705dc06680c100b2195411a927524d2069c6148c7900f6080c8fb86bea32b102c396817700b201f405a8067058a1af43c8876b0d6e1ebc35686ed031a03340608655234619d48ca84a919ee08c493a8237252a30f28d1c07d019a030432a8cf1046249d411b9295186946560bb84d6a2db19d425484d6986f194c6788cf70cea12a45da42c5819e033406086530caa0f340158349046a0a8e679838919e9019e205872d02ee016403e80b50d761e8437886b90f621d2436b86b70f5e1ab4376818d019e030432986090c020a8c1e483cd0ae60f3c1628349083246448b68c3700ce47ea61bc07d19b2))) (q (q (ReplayFast.packedGroup 6 0x102402c83810726156c6714aeb801632b43048601082e32545758d351a66342c0028cdb251715cc1038a411486173c5244d338002034432a800b1a662bae0058cad082e325420786090c020e3c69c8aeb1a1e001466f85730ab6081c5204aeb8002034432a800b195a103c1c78d39063a0cc46934acb8caa2baa564c26f04f2334a4b5c65f01120f541f8865515962b3c2e78ac88017002c06f896b194d49fe2078d5492d7002c06f80d71856020c0708c9b249e0b8406a80010ca625ac93a926507920f946a4527580ca09fc069496b995a104c4b552658c12180432a92730ae632a46588c970b5245f22aecd631ae216a42ae524f993245b461551fb987e45b467c518d9a0645b4622496b8016038c06b80e1195a103c13d8d631a1e30fc8b68cf905c216a432a806913f906be36b86f90e9206ba2aec6090c0219548c68cde8017002c170855d23f6493c4b5520587fe478c6b0496b810e194c6568413079a0d246a282190cc2197c32a926524e6342c1cd9205011208ec130817112d5499620986610caa35841ff9205011205c44c3524f995a157491bc0870ca6104c1e683491a91328e0438653079a0d2400f83c90cbe09fc3798ca301a547ee2ae80870ca632b420983cd0692002c139807d0306016405a86b70f5e352435691fb074a35626a4c393071235222aec55d19b2354c005855d05c219541d98aeea4530c9455e4cd98802088a2aec00b04e6060c03e8059016a1ae43d886d70df21d242ae8cd9035e354a66cc55d195a1c146b091e319b1468e13f85e499b332b4382800b04e601f40c18cdb035a358466c91978bbe01642a986bf040e342a66cc2830e0a17946b04705882e35822aec00b04e601f40c18059016a1ae43d887490df21b5c2ae81af04470e4c6b241af85c209cc0c1807d0c92195425584a5076a16a41dc822504462bc42e081af0ce2433a2aeccad0aba1c146b48789882e478a382ccd9051a48a22aec705001609cc03e818300b202d435d87a10de21ae43d886f905c232b426486490caa465c66e8d0d035a081c112821f23b616ec28b85ad0aba1e243db87c50cee28028cbc00b04e601f40c18059016a1aec3d087430d721ec437c86d704320c1465683b5071e09ec1628291246e0e0266cc00b04e601f40c18059016a1aec3d087430d721ec437c86d7195a0ed41c782c48e0b32b438291a11ad11c16005827300fa060c02c80b50d761e843a186b90f621be436b8cad076a0e3c162828324510b1602c827b07020e4c2a985e91ae909ee20784171ae1002e0c18cad00fa194c32a800b010e104c1e483cd079e00ac1a4827b0546321424f8235046609f411b82c51ac2336c6858d4507fe081c01a9205232e49fa162c40905890a8e043865308260f341a482a284f7194c2098087079a0d241a0801f00560c1402c865504f6321424f823500ce09f405a86bb0f421d0c1628cd90e0a336a66cc05907020e242ad8cd884f709ec67a400b995a468c8b5800b24d633d4616d26b04f70e4c67d400ba49e09ec0c19265185a002c0c1807d19b609ec02c80b524ea0324382c0850d6e1ebc38286a500021954685820724fe08dc1198027036a3304161923118d204dc09a527f84f60a7a93ac0850caa08c411b86b70f5e1c1413d8d0b040e0a7a005c27b00fa060c02c80b50d761e84378874324ea33748fc8d0d040e07d40058380a4eb01f493a839319c549d61a380591a8302d435d87a10e863502616c08500fa016405a865504fa49a48b68231046a08dc0d38c2d24e949f607a850aa4eb1adc3d786ad00fa330461d8033011930b603e8059016a1adc3d786ad185a00cc93a808d185d49d602c855b04061afa616c6b70f5e1ab403e92951859499613d807d0306016405a86bb0f421d0c67b8ccf19ea01648eb524f995a468c91acd6124530e4c6ba51f78d6e1ebc3528d03010a321467580010caa4a4413e9231046a04dc00e8027058604d463a51a3882e468c8f1c28d0bc9468e8d091c1234647346a98cf507f2064c6aa51cd88020fec67b81931ac54706136827719a5468e8d08417030601f402c80b50d761e843a186f1234633d48de91bf85124a4a8dec0590caa336c67a8d0b010a0a2411a8207034e07d28d1c41700b202bc1a383810aa60e4c2f4828919f502be67b8193015d468620b92729a97194c6ad8389071e352c1e28d6ca33f1554574519599ca35dc30486010caa356c8c6c57322fb156c574516d84fa49d287ec5a5219d35062ad83809a3308ec68c8c7099ab1bcc65547638ec63352699cd35063a0cc469146f3810e194c3794ca381da0fd2379c40d01ea1bcc1e64c958e963502162c2c51ac131c6017809098cf02fc1584c639ad2182430086550ae647e45764c3d864234da55bc001233d234e2a985e090e3038406b8c328f3730f4130872f84762ada379c01f01a51b6611c92228d9b0a3c190449f8caa021414482350056194c20a83cc875f099c2f241938822058614485e4815f0e3c6b14001819a033c0b080d701c600046148c8b232217948d0400182c2038406f8c9b000246f464f400182c2037c06b8c2b01c632ac8c88ca9000249ac64c9297196216a43298655194202bc170834315b6328c1d783e9159502be0b080df01ae30ac0718cab232232a4000926b19324a5c65885a901c2326c05791c91942) (ReplayFast.packedGroup 6 0x194c2d1841103260ebc6788183016a1ae41c487b119e61b5c3a483c50012179405780bd076e16ae1e7842a8b470d040f3865519be33e469c8277010a0a241188183046e168a1fecd0b000a334c68d86610ca61824300865f0caa156c2b98baf15b228a410183fd043216a410d8d0d150e464413043fd99da0a1c65c434183ee342c0fb83931a25079e0fb81e707ee0fec1ff8d61240a487468583ff07f60fe46b083fd0016194c32a8cdb1a6a354c103849f06820a8a1e9c20706810ed6103876283cf0e3c0fb83b507a6001469981e687a70e3c00586530caa0f4c93588991a690f4e1da838f00160f4a2d1c07d00b2002c10381ed23150f4e30486011a8a35821dac0010caa1b341c781f7001601f402c86530c9219546a58cc124d6478c3968417082a1c146a98d5b1a6a33d405a82e10d722b6c56f87b10b4616ac33986d70df21d241da8169076e040c1e94cc1871e33041c78d4b1ab207dc03e919719ae05841358d4919e1465e1c78d4b04da328c1c78d4b1ab2177c2a9807d00b202d435d87a10de207dc8de4d5983ee01f402c80d1082e1c1466d8d3504ee081c05a86bb0f421bc44698cdb00b2476c8de4d4b83ee342a6a4c1ad232d35162b98ac899470b846514bb58cea156c5da4ca3801630b6329865515b92b263298bbf176e173c5d844d780ce2b240f3434185c227e20fbc001068209fc0fb83f709ae30b42f28c3a985b135c1fb827f08022bac379927322d52bae6518d6289af0fdc1fd83f91946354a0fbc34104fe00046ac834104fe000432a832103ee2bac1a0827f24d60194005800109ae17946a48d39192a03d43798d4b01a5135e93f8cf509ae34d46ad86918ca61954170867515bd135e6b082c5882235520fbc34104fe000432a832103ed088e05a86910d7107de575834104fe49ac005807d000201648fb85e503ee02d435c86bb0f621e843a4874324ca135c6a28ca3185a088c1a383bd0589135e03e8059068249ac13f8aeb23ee17940fb80b500ca002c00086530caa135c1708adf10a219d406980f51ae147de575834124d601f402c91f724fa07dc05a86b90f621d24575927d068249ac005807d185a3514207841304f60ef46b1527d882e10446b6526599e234e464a86f3077a34da8fbc4c9195935660c19264911f13cc4474d4b885234da6a4d26b0016000432986551ac2328c67a82e115b616a46a94d45801601f46bb8cfd1a960ef46b34aeb868209fc000865506422baa1dec347077933060c18d3495d70e3c69a834124d60e3c00586530caa226667a82e115b9135e35e87910ed6002c26b91f68e0b060c0c28d3c8683000432a91a306811b262798ba2877700041408655063a0cc464f43418682002c1dd92730d9234d2214c653010a10a444c46c9992a335c32986090c021c121ddc3bb068234e466b800b0ca6182430084111a6a15cc3648c9486830eec1a083f724e62bac61dc65322d635541e28d45073e3562575c653081245ac6b889fb878a35221a0ccad077627ec0c1807d00b200049398067016a1aec3d08743246a0d0435b87af0dba194c27384e9194e35640a5819c93f7002c32986090c02103c20b827b24fe337c382c5730d93156c5d843bb87761b22348c7b10e910eee1dd83f707f60ffc9398d60877727ec20c80010ca619741dd8b2c87a3021413e80d28793021c1e443bb93f6105c03383bb071e336a1ddc07d0306016405a86b90f621d2437c86b70f5e1ab420980d1018a002c32a838f0e0a354c1e883bb076e16a4001869093f70e3c4fd8d3487fb0ff46ad49fb93f60e3c00592730ca6356c6b08675177d27ee1c789fb1a690f4e1e990ce93f70e3c02c800b13f6002c32986551ab6336c6b0867515be0b8467a92691982080c51749fb83060fdc06880c500fa195420a8d5319b609dc05a86b70d721ebc3d886ad0dae1be43a483d1076e000c1da869199ea45b41188c3b046e02421e8c277017e031403e83cf07a20f546a28c3b22da013c67a869101511746667916d185d099e61a916d19e100260c1800b00fa00241a3816905c202ba005c001195a002c13380d501be038406b80e31942326c6158281010632ac207917a84cf32b4133927d13f60a2c912800484cf099c57589fb24fa18043058cdb194e342c23f81790ba2348a93ec9fb000219548d1c28106412bae575800b192a48744fd4d338c12180466d928b1a1530f632990f309cd27ee133800b1a69099e575800b04ce27ec8f18005072634ea4fdc26715d6002c03e80590c12180432a8c3d192a15cc204834115921d0c3d086bb016a05e40af8c9b192e156c10389fa99ab156c5654c3d95d6002c1c9921d1a75099e3298cad00022bac273800b00fa016432a8267194609fc8d18c9522d6335413a9265016a34cc61e52658caa05e41908ca09a670d1c13f80650002016432e86bb0f421d0c1c0855303f2008c93e927499ab49ac32a832119e11cfe076927484cf2bac005807d000201649398c9508120e3c13383410e861e8435d80b502f21cfc6548ca10502335239fc00b15d649cc64a840900fa00041c7826700b20d043a187a10d7602d40af81790e7e1ebc35686610caa0eb4932924f011200bc04783b102e226121a0cd3306820d1c111928d8ca60f3604383cc84cf099c13a827900ce333c66f808501ea45ee8bd80d29a67)) (q (ReplayFast.packedGroup 6 0xe466b805d03ce48cc64a8d3700fa1954042827d046a069c69a83470ab625ac63280ff0e83003434587b10e8247524b5ccd703ce325469a855b0c0218242b98001181a002410c82671a6e1954042827d046a009c00e916d0cc2197c6568a05026a0fc469c814d07aa05cc4d1470581e225f20fbc18300fa079c03386550012021413e8235003a1c145148a0503ee45b4042926904fa19541188237046a01f430086090ae645ac8ee81a7043227e44b585d119be32cc1ea80dd007247ac64b496b8cbe0fc41618c6d184e31a41ea896b0ab60c3c5b049f980fa31d46b8918d2522358407f89f8945301f40c186010c16120c382c60103ce18242b9916b23ba1954004808504fa08d4013801d046208dc8b692690432198432f8cad140a0fc438280f112fa034c09a814d09be05cc6988a290ba2338c66f8c9709ee26841ea8d249453348c64f8d271a56156c27b89c2940b03d420780d293f7180430485730002194c6018c25182a43b45da8c1e83cf00240f3827d0bc927e61a3803907aa0374048800d06230c44358470580021c1460b497d803a005462347058002300c60c8bff17e209dc01c83d501ba01a68f4809080131824300865500d2002439281831a6e335c6788c950b5215cc69a83d30ab6057c57440098e0a320c8d080088e0b4684382468d89521a341618ce480d301a418d4899861625f2438c655058631a463a82a322f91cb60008c0305862fda038c4ab094a19c42d2859b219d01a6034872d00e21c923a5cd770cba21c2038c6010c1215cc3a580f100c6198444c8d3719ae34d464a855b0b5201c44ea48998c0218242b982e1113233746a98cd51ad1226617086010c1215cc07880630caa1d8c44c85a915d2357c66d855519d122666b08d75072235ea427c2e10caa213c2d48af10cea4652427c6010c1215cc0788d611aee12a43b1884e90e314244388d70911f16a4577455d8aba3552438c6530caa0b843488ad709e632c2427c6530caa0b843488ad919d615646bd47638b2245a4039474b8002182430086551806303460b8c2505c216a42b9917d18291cb60f392728317340c304860119ea15cc0c58c3680d333dc3968d03080a333c02e8001180a01a48e48c990e9602d406c8c31008603c403180728e97340c2028ccf00ba1aec3d0874319ea0d1c0c583808e5b45cc67c8283000230140788c7d19ee018c329865d1932079c8d080d30a1233f4254888e80d301a4139827119ad01a60348cf08de712a469646c7895219ce27984d48b471e443634407880234d21fec32503350a8e1518c7481c7343467685a91a3500060718001072632321ddd28f0e5a33b21dacc75075f0b0c67542a38b52317a0fbc00b19b9062e681855b199d038e0008c8680d309dc667400b858631aa004c18b191d0006000800b0012035407080e300d207dc4388d0f01060ff4147841122f507de034800901be0eea034c00901c2037c64d83af0002002c00480e101ae038c0fb82a30ca60ed413f86f3080e325469b85a9145601a40044407875e0b84000800b0012038406b80e303ee0a8c06a83b50caa194c4289275081e32b21dac3af0002002c00480e101ae038c0fb82a3076a30d464a91911a6e16a41e9ccd7192a194c30486010ae634d42ad8bae876b1954329800b075e0b840fb86090c0215cc56c89f903ee194c005865515b62b7c2e781ef19d50ebe00480e101be326c00480d701be493a151c6530c12180432a8d0f1a7235c48fd82e10d222b6c56f8d6d0b52173c6b18ad908262bac2b941f783ee1044939800901c2037c64d41f78012038c06b80e101aa002c00086530caa343c69c8c3f23f60a0c1708083109e034c0f3c4171959002600581f70012079c151874b000a0d0490882070b450a8e0f3800907ee48720f6c3251569079e0f383d31a69079e0f381ed054600243298401075e27ec69b43af8012101c20081f700160b841d7923719b10ebe10c86610ca6197c32a8d6723220984621823b14a1079e0f38d550012079c20084071ac648dc6b641ed83ee0ebc68341eb83da07aa151c00903ce07dc00582a306820ed433946cd864a07aa339c6610ca6197464a8d03010a3214675833d1962081c1928a04876b102461d4341a3a6346a151c00902ce33d420391cd054633f20b3c3f702c100260fb800b068200240b3874b000a0ed42d1c6530c1218045178a2b0b9e15cc514416780120a3c55b40098016168c00486731a6900262d1816703ce02bc03e8059068207dc004926b0e5a02d435c87b10e921adc3d786ad0016194c3668d39192a0ef469b80872322103468c8c348d9b328c2d1467385c230b22d1c00924d633c41e9c1f7075f002c162c6610cba07b419e81ea82cf079c057807d00b20d040fb800924d61cb405a86b90f621b5c14682c502ce34e420885e90ace34d41ca8d3e82cf002c03e8166858b0a349358cf9082217a42b38cf5072a3402004c0090c0218242b9800b159248d2004c1e7015e07dc03e8009058a0ebc94783d31a92335a1e9c07d00b202d435c87b10dae002c0b343af83ce02bc00482c502c233d2057c18302f23282004c009015e07dc9478341001601f402c80b50d721ec436b83af19ae059e1708166875f1aec3d086f1082201641039238815f0d040f3800b0ca6195466f83d31a710026005807d00b2) (q (ReplayFast.packedGroup 6 0x5c40b480d1133a265c27385d309d247f20d0cca9030601f494480b50d6e1ebc36e81a109e235920d7c2e1157d001e32e866100120cf40b38007035e0894148827b193e00045fd804300c2180430586f308fd09ee8e0832504f633ac30486010ae61c3213dc0e5064a060c03e865300ba09ec20280b50d6e1ebc36e918106230174042865501a2103c1188237049647148c58201198909ee02e80e5064a060c03e865304f6139c8bf86e30f221af405a84011ac109ee02e80850caa034413d8231046e092c8c2820119990a468e0818300fa1984329817102d2034427384e90522325c6588cef1856017406d80b50d761e843a191d7194d0a460c1807d064a03943f986530e95089632e866100120cf40b38291044a1cb467242918cba198419e872d195d089632e8661067a08940c1807d01ca01748e08405016a1aec3d087430cba198419e872d080a01748eb8d5a844b35dc25486cc843f19d458c41afa382334c64d83411a3606bc300860b08fe0004604804300c21bcc68241af80ba060c03e8c3301b202d435d87a10e8647620b4c0850cc2197c32a91b30461001e32e866100120cf40b391c1030601f430486010522038c656818b00c2087c04180eb01a60fdc20791dd0ae60c44170855d0ba21ae43d886d70df2089400381ad02d206bc67542258caa08942d48cb1064a2afa188cd0319320c94386421f8012059c32e8661067a038c32f865504c205c4188872f195a19743308009067a4704329821f081e139c274884e843f00240b3865d0cc20cf4071817106220b8432f82610e0a32b43298b2d035a017417091c1030601f41fb821f0f621ae41e9855c843f0b8403e86f9035e087c11d8c448623198432f82612382194c3248d03199e326402e83250ec6263c4b6899d132e12f425585bb0ce243f20c5c0010caa30946028bfb0b520b8491440e38caa038c93691b082cf062c32a8289010a08d40da8231046e00248e0818300fa0c4466e8d0d198632a402e8201064a03940b3918a862300240c582892432197c3308085051219541188235036a09940d38027003a08dc8e0818300fa00040b38311082e034c075884918110c4632e8661067a47040c1807d0ca61e6c42480eb01a6104428491dd07aa337c64b831119c90f5632e8661067a0f5434681ea87ab01f40c191c107aa1aec3d086f111a607d4100813502a232f2424c00118062fec9018c4d00ba0c948c5479b8002194c32e86551812326c68a80eb0952034c20885091a1e13cc5898ad706122e9a0c5d29703151cbe64b872f185d062e004818b058b000460b80610cc2197419e8ca9058a03ac0218072858b33dc68686610cbe19543cd418b8316104400491c1030601f433086530cba195419e82c5199e334c64b82e1064a03944248abd156a0ecc90b42c58cba1984004833d031610448e0865300ba0b1427384e9109e03bc43882e112d625f402190f892fb0004329865517f630741928abd156a0ec455883e918220e1460a496b8012062c16291c10cba198419e84110ca6139c274884f0002302403080431a0a0b0c3798c6090e3194c20884e709d21974330833d238219546768c9919f60c9407281eb10e22af41d88ab107d233d41c28cf290e3060c03e81a10dc61e4435e80b5076648f2427c05d0cc205c43b182e10caa22644c44763830601f43298ced1862326406d83250e9706844cb898f0dc60ecc8ba47418d7a02d2162c65d0cc2002419e81ed00c21a4402182c509521a343798d2c8e5b12a40f546f382a24852348c6610cbe195413081710d220b843798705095232bc3978c428e0b194c32a8ab514a20c9411d8c2a8de7194c32a8d1509522602348c65319da326467e83250952263a0f6c0010ca619546028c0917f643b417081ec8ba30fe4906418b8ca619740c58cac87ab0f4c6878cab1ada039494243d387f202d407480e719350ed632e85090ca633b464c8cfd19f20c4619284a909e62c4a0c5c4171659002632a8009018203340bb818b1906322463d808100ba09dc94b8725192649a48b68231046a101463c8c29046e005401c831100d2036463b431180022fe41ea90e91915099e69c8d370cc2197c61a83f102e20f544d241f78b5246c20f3c4a90d221d2a0c5c07d0012033c8ee927322d6062c69b8cd7192a34d48d483470ab6079c63280ff03ee16a4678826724d232fc01c874083ef180466b80cf24e6325469a855b0002303430485730cc2275468f816f02a645e20f3ccd7019e49cc64a8d350ab6180430485730cc2194c0968d5109520f4c2d48cf122da05c44dc418b8012062c66e800b019e49cc6b491f90c0218242b98661031e359c33a8c6305c233dc4ec916d02e1062e00480cf24e6019c30086090ae645ac8ee807d02ee02ec06680c7018219540c583b503ce0864934916d046208d411b81a703ee336c62e8c970ba232cc1a380ff007203640068311011907de00082c317ee31a462c8c5b184e1d8c2ad80d918e6081435f41e78c0218242b986550e5a1d8c0f38cdb199e33a417085a9233d062e00480cf24e6033406380c10cc2197432a818f13f6213c0c582350e0a0cec37981ea83cf0b0c43882e118bd062e0c58cfc8013079c63d8c8300120b0c62b400983ce00045fc86550012021413e82350e0a32020f3c009043207dc1339269197e) (ReplayFast.packedGroup 6 0x6c637281b0801b1a5c00646938d260032347c68f00191a2e345800c8d0f1a1c00642c781be016416342a382f20a8a366c0eb00863152364c06524991b1e31591608d7b021489c46bb810a44ca323c6170c8d1ae630b91008d6f014489246918c2e440a055c083015502a604180a88a9718642a543c7810e0f1a1e5c087079507ee03281fa83f301940fc41fd80ca07f211ac085046908b6042822c845f02141174231810a08c2177c65505dd190630b864088e3186c23844b58ca612d225bc653096d12e632984b8826b018c09a407780c201da053c083014d029604180a48a9318642a445518c3215422a6c6190a99153e30c854e88eb186c23a446f8c3611ba239c61b08e5190e30b864285eb195417a42f18caa0bc2176c65505d912ee32984ba83170eb40c5468d829e49e2339c04721f519c607991ce8c93019485945d1800230922cdc001183d15760008c1c8a13000460c44d58002305a255c001182912960008c1088530004604441180023012203c00118050fde0008bfe87ab00045fd43d380022fda1dec00117e50ed60008bf0876700045fc43af800230321a0c00118450c462e2866e858f499c03642a380fa03ec0b1429187d210aa13dc6850cdd099e3cb8700846703843fd42258b92097210fc68305fa43220ffc201053d07de05e85e6835f139c22384b88317001c140917682cf1ebc36a40b584c601ce07682b080df0004605400b83aa4332003c00724d6002c6448725190e10041a3806f24d647246418c7702fa321c02f8c7d04e631fc07280b50d761e843a183250cba198419e828d00ca01cc0d981fe80e731fc146926b18fa198432f8c7904ba08e44f385e1041e159c648406f8016001c9358725190e45cc0378c8b071a3242038c1b3051a1a6a037c27f0ace1782005c00724d6472403280010cc2197c005806f181a34dc6838cf100e232542d4816701e601cc023804323ca0974625897882cf01bc69b800724d633c48e4800b00e232542d48001181a198403282670086347c14889da80e30a349168407194205e468380e524d60eec69a805f016a1af43c8876b1a72478c20b86c71a7901be32e866100160cf4003926b0caa01bc6868ca919ee0c940d7406f800e002c32e8661067a062c0fb806f00e20b84119816683db053423f41e78366078a0b3c0f303d901c632e8661067a49ac1dd8d0324d633b464c832500e233f420780e5080a060c8e486530c02182c67a805f016a1adc3d786dd22fe07ac27340718ca612a410f406f800e002c32e8661067a062c93581f700e20b8411981e700de194c32e80bb017e2cb2037d26b0cba198419e807100ca1804305806f08fe05440b38d3080e3194c3248ced1a0632641928b31165601c458b41e7876a079c1708d15195e0c9411242338ca6197c32a804323ca01241f98981130a0ec44bf41f7800e002c32e8661067a062c93591e3017e105c348804303db0194039418ba4d6000460481ed0f12062a005c00b000e00040fb8c0c8017002c0008c1703ee001a0f5c18f08fd002e00381eb001607de078827f24d6019433086010cba197c30582b1055a0cec42a918304c5002e0008c25000249ac00541eb995a001c13f9224801302d435e87910ed61352003c0070012320c63f86610cba0cf463b832503d6320a0c9c04921cd001e00380091a6e01f46508179032648cc0fb8d1f1a0e32840728cd700ba09ac05a86b90f621be464a8001181a018413d80f3054601cc678801104650b1631290ce854709ac0008c0d00c219840d685a9044208dc11c823b197e30d402391e70523466490a427b9a0e32840728cd700ba09ac64a865d0cc20cf432a827b010a0a441188235046e06d44019188852303340688c3c84f7039402e826b016a1ae43d886f919e206b42d4822124b6290a0fbcc951a6e00046068d3d095210a40fb827b046703cc03086610cbe19548e78073002a010c132823284f734dc69e84a9192a32840bc807d1a0e039466b805d04d648cc05a86b90f621d2467883bd1a6907de69e8ca10ca6197469c85090d91064e6838ca119ae064c0fb84070002303407991cf197e06a413d841701ca05e4135805d00fa1afc8df829085430a242f4429180023034079817900fa0394135805d00023034030827b0dda011c039427b80023034030820100e6011c65f41f7882e490c61e41939a7a12a40fb819319e2000460680f30cc2194c32f865515ba2edc10d8a8b239e09720fbcca102f201f468380e500ba09ac69e8403016a1af43c8876b095219cc69c41eb8caa068655f830f1661059e32a82e103ed038e25584a5219d002e32a8c0505c2223a003c1670012470400380e319ba3434654805d064a03940d08d67031e002a071c007019a030432e866100120cf40b38655195a063c071823102d2092c148823703d6129425591c1030601f4324827b064a039491f83b3054616942cd82a1058e3172150c05d05410a8e6758ccd00ba08048c5427ba506334a071c65d0cc20cf4071827b0523325c1618c5884f70c9491f82a3075e16a41618cce844b194c32a8ab5157a12a42d48d76800f19743308009067a059c8e0818300fa194c0038cdd1a1a35a4654805d064a039416281a11ace0894044827b09ce45fc37187910d7a483c05a427b87ee0c42112cd0d1952039403e86610ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b52689c3b10b65343e2328d0d857a342e38c875e9a0f110425c4d058022008c0ef4d038e3e04b41664d01805e01b2010c0210ffd33f61308cfb818602dc1584cf98022008c0f14cf78ca21b72679c62119e533d689f87c699e70b3431a86a10f5933c6339833e99df10bc1f84cdf899612ba66bc08719ab111c25c402190ba00840608135025a020c66b8cd519de337c333817099df03040618083062e33b617f817099d7188415e87890599337e66f8ce985fe0cea672c08319c719b40b84cdf90da18840418307059a1c740b68cdd8e22336e08682bc99b31884183914e99ab0084060813519ae21740618cd30cce0c0417f831719a9335e041814f02d933560428ccf10de2114183901104362342669c08302e1333e3158642999b1d2c3e34cc998c2118a662c62b0d02190a431c30b10c5330e02780a89983198c32e81c18382070c30a4cbf8c2a070c88e4cbd98da0c04053468780ba06a43434cb981b603946c04cb38c4619e2658d04f073641723e0c7c10f4532be25f835f222532b686586329957018c2404ca98a2214da4bfc05512fd329e91d90b8994719fc31582d30c850ede25483b6993708ec64d4ca184d209ac74a4c9f80a2049a64dc08d24a6497a1dcc5a90771326621a90d48f7700fc3dd4c97810a0a1c0694c958e6a0ca2648c05b2349323e02a802c991b06ac11f925e8157153c2e285c70155322e13481ab047208823b8c4c309f21dbc3b887570f4e11ac23283870bde18c2642c5af060a086417642b381da02a2155c2b3017a0aaa641d13b0e6d134626885d30ced320685c90bf229131fe0518174934b0cfc4d2850a98f3143c2994c7789f631d63a187c882571a0433741258256004c0924c7386aa118a638c46f0c1e1522216c287063d0df6077842c86e70dcc00b837c98db03bc0544c6b809e0f94634c34906e9319632086030a95318e38c82ba98c31cbc3724c5f888211c262ec5b7183d316e18482e698b30c2c1664c578dae1c942d94c4d8c1e152c2a4805506960dd2625c43f08e1311e1b5854e988b44ec15e4c43860a0bba61fc35508dd30f6292802c9877132c2584c378c3a18d261ac7a50c6930ce090847298631494291802c985f111c25a4c2d85f219ba259c4bf096530ae9208328985304742384c278e4a1b5a2f5c65b0bd618d2612d23b0c611d9e3828766984706d41174c1f810201fc60c4c1da47618d23b2c7650f4e18d260cc5110b6512ce21a84b2982f004c0ef4981833626040464c1587920f341a483f4982301440f14c0da35e1ab2605c61903c530266029037073e40b2602c38918070e4c8184bff8086029a5fdc4e3096d2fe62e483f297ef02fc05e85e497e702344c0819c97e303c45dac04921f12d860a78134965b111c26c84ba963303442154b1381760ab2575c281063d2ba6129866e95bf0a041988ac895bb10fc2374adb8e961d942564ad9886a12b256bc18d063d2b2607a82b0957f443c15f4abd80c606340694ab7866e19ba55ad263011d2946082814f024528a60c7813493f746bc8d647b7808a1eda4fcc0f5085527562878536937709d48f04335866a19ba4dcc31501a526961408191140925f60c8897c9347067404789818d5e1b7a4bfc34d06f125f6147910492d71b0c08a48d393760672447c02b03c521c615d87110e6a0c9a427c4f703391b3e90982598d9e1a4a12bc25904ae19ba424c5530b29200e199866e8f331e6435247fb80560dda3f9c4f1033a1f0e92a92128f7f1cf48d647bd851e179a3ddc45f02291ee689581de8f6f054c62a47b5a4264a040b247b18b461a4a3d7c01d03bd1ea633f82da8f431a5c387479f820a04d212fc18101fe484a12dc25f0cda096a3ced1110a6d1e6e2a2837882cf03fc0bc86ad0d66059c371816303360b7c19183168f3346bc097479781de0fa405447958d621e4e8e592128f23196c39d8328869b0d341a586148f1f013412c83ed01511e36147831e8f131c6c3874787808a31523c2c6e50e8613e23c0c72d0dc901a603d80688d7f017435f467b8c9619ea3bdc0d923d51de603f92608eeb192c8fa47238c961c8a322c6170c891dce2ba91228edb1954894412f82f604ba3b5c07b18e11da613891f08ec701440ef475d8c96454a3a9c3a5222d1d46329910a80db016403645b38c9a16ca2d7c64d0b5d16b632685ac8963193c25844ad8c9e12b20b1c07d02c5024603d8090844301fc110416580fa0592046c07b01190ee604083b88703017c1c041f580ba07d21dbc081076d023e03d808e812701ec04946778c9619da171c65105c512ce32784b2895f193c25742e98ca20ba2173c65105cd0b9632882e48cf3192c33c467d8c9619f23a7c617220d1d2e3d4879c8e3f1ea438f47498f521de236ec7b70db91a3e3d0868e8dd31e8437446c58f421b1239ec7af19911a1e3d786868e771cf439d47198e7a1c62381c73d0e051d0e3ba87728e631dd43b4472f8eea1d72396c7750ea11c963cb878c8e1b1e5c3c247058f2e1d3a380c7970ef51a5e3e1869683631f0c0d846f98f861e1a379c7c30f011bc639887948ddb1db43c9443d8f2210f2371c7910dc5170e3d885c28d171ec434546e78f621b9a32dc7bf0cb51b963de865a8dbb1ed432d46d78f76196a36ac7b90cb517d63cf85f48d2f1e642fa45c38f1e170a21ec7530879) (ReplayFast.packedGroup 6 0x32405c82ac9dff032c030801f251a062e0c584d49a3312fc68c43e1819602e41f0842a9d93007c00783790b8a0dd26d9cf7b071e3de26d8cf89071e3e2a6d2cda51f9922962b888a49b570b0c8364da980ca3ff48d68ffa9b3336641d283a72139366684c83a9213509de13b80611b52366477e83a51dfd366603082771b523bfc1cf8ef700c236a40318ec51dfe050c0ab801f001e312c6cc83749b4b080c409427784ee0e241c9838f18963c040308063003e003c77d8ec91da6055c1ba813f1b330fa4460c16d0fad09de0308da31b6223048c0862b0cfe36bc320838b070a09dc6d68d991b4d23062b880611b6244140308da311820e2c1c883851b5a36cc6d382771b321f9424b88ac9b33018402b801f001e136462583c50f360dd46cd8dab1b3a0f3c1f48081080235f43bd8d98918301846d7427780c201946cf80c9017209dc1358da524ee36822b8c4e90ae204bc06580b900c223042178e5a8def0bfc09142178e2a1bdc10b51b38a2216dc29948c18ae2032c05c842f118145b6290854a8ef700e43bd51398c1e180c23f4e6fa2da385a460c12f2302032c064806500c2384c7348491227223042ad85e71cdd45862cb85950a42153a46cc37f03e91dc603e877a8ae31dc42ba812f11b20e4c2b886370f4a1eac388874309fa45848cfc1c7058142ae06f806500c63cdc8008fcd027e05ec01981a900da0b1c3528323224e42ac1618326a2c3037c06580c901720194031842f1e6e40047e6813f02f600cc10181a900da0b1c3528323224e467c855c065200209ac85581f48ae323641c983890ee215c40979181019602e4032801d085e40048468f531f9a080c40f4f538a8a304246cd1811ea6124446c4f53825e3d4a89cc491090a222c897c62d23293d4e06580b9225d1dc609780cb01721dc47a983a9225f10bc84c4f53819602e4217909a8ee30e4c1ca812f019602e421790a88ae304bc06580b90ee215c41ca842f1e05203e38882c08ae304bc06580b9101d15b62b886030ad91dc609780cb01721dc4407c42f1df91dc60978389072644cc77c8771101e46042cb480f80ca3ba42ba918106d6151476f8203103e203c31b84c5225d1dc61c9838922663be40328ee923021e6c76f82030ee13b3e76783a907264162767d055072a418a6a0d053071241323cdc01f001e1e6a408d15322c11dc640f8771102121d60b580a48fd3151489c412f8fd20e948d9812e909304fc76447d380c63c3409d8ece8843187433b412f8fd20e6c1d383a50fa610848c0812e84a7094c154412f803e003c84e90811f2a04bc1bc884906ed04be0318f3300ca3ff42a28fcb24621a948d7812f01fe3d4a424d19506d618b42c947e98fa601843f484f71bd11fa63e980611cb91f4e20d842123020e2c1c6838f0706236431b87a50f461eac3ab90bd0e86476c43a8887098611ac23184fb0bde10e421b87d3027221243f447d38fa60194031806100ae36e446f91490cee05f413b8d40909304dc0bd92130da61d14424838090eb107443a91db23020e2c1c1838f00c239441b58596a3b70e341c5838f00c239c28ecc30922b9475e06480c7065a0c7a45bc84303ae22da8eac1d50575474e6a58636a39b075c2df8538a3930bec0b751c5871e0e6c77b51c19b520e0c6d351bf897a19ea8dec38f0736412a8d9c063071e3ccc09f8f94a36301940308e0f1f473e8c1068fe0a35b0194030838b074a383a3d0c7a1057546a610082031c55469669c82baa157031c0318f3721320b0c2ad90730f1a42aa8d0c2071031461606580c700c646128cfc2b1207946663159194a32f019403180611c2a3c5c09f8f6aa32b018c8c6c43f08fd461623f844709cd40fe564903ea30717942b851819956032c063806309ce18ac223847ea2ff45fc03180611c7205046de517f80c237928bec01b001e049a8bdc32322d145e6185875d22ef0c9c8bac73b0f9545b61008e2ca2d7003c00e85c50b92079263fc30118fd45a606480b90561458603280611c123f741068fa0a2a7081c1018fb0a29f01946b1513f80c238d41018fbca273003c00e81e2a267032c05c842e8d7f09ac35f51298302060c8a751258c1e184c0e2512385f20bba0fbc0bf03ed44660df869aa22f0bec3374c9b84d2326a889c05b0312491a5fdc0b9016e0d24029802c87830f045fd510f830203fc09c87b4a21703ac87c51078dae1c942d649af91de04444d7510580c601840ab51038f4a1ddc29851018caa0bdc33750fd8b820f5a87dc683223143b60228074a1cf1644320446786be1d7c23385f30a6e34e415e475f8ebe42ce38c82be9d370d7c74ac5110a61343e2f78d0e9af716b440486769aef18743184d758cda35c60b8816f009602a2634c54b0a92015463443dd8dae1c141ee4d6d897a132c2564d698602172405182609acf0c2c1944d658d021d3a6b1c5210add3586041816c9abf189c28b90ce9ab7090474d4d59810e12da6aac0c31aa7008c34d4d518e5e118a6a5c7a51a931c4415e4d45857a1c643d686349a7f171c30c866e99f3020c042826104b6171c67c4d3d8a6634e638087149a6f18b423f4723861e1c8a69ac6351a671e94698c71105751ffe69387fe9a5b14442994d2b818603040438321000d349e17f8cd29a4b0ec42d64d23876212b268dc4891a3310d42324d15898a)) (q (ReplayFast.packedGroup 6 0xeae1c983890002032c06480b900ca018c02b801d0cde1acc7978ff9180a0f84070826b1f1a10ac844817b079e17241f58401045e3acc40c901885d70e4c1ca8389071e00048548d6b211a19bc2a088591d9100d613b88a502d614042858277114a05ac2808001018e019403182eb20aa3ccc7fe8d57006a42741d090810d6619bc161906f065a1e342b6909f0aae22ea0d1c27123d900d60b5806305d63ccc45282771f2a04fc06f8d5700ca3ff482a8501000215c4064801d0756420401a81a3246201b47e582070ec6304460485c70ef619ba0d1c0631e663e540bd813f01be032406386ab0dc6068c1918ac9206e0c9418f906e875715d4175841906aa0eac6a4874685d709dc0b5806300c20e7c1758ecf2096056c8be8869019602e421542eb82d60ea41cf88a504ee140400082eb21063574359866f00c63cd40328fff23ae0b0c83846b3819602e48ed42eb82d60e7c45282770a0200042b880cb019202e421586b31f12350c1758c091592232619b90c905590bae0318f2b02f604fc06f8d4300ca3fdc05c80cb0856000410382c320ce0bac191832d034619bc37083eb0d12340475842eb80ca3fdc1358d430172032c21583cf000203240638057003a0c5c3c6908505d619bc1f085c907d641f41178eb1080a405c40cc02f22090bae17c82eb0d7e20f480b823b1d611ace05c80cb08560f3c452827702d6140400e91e31ea60f9c1f486b31032207e149820723611ace000866f00ca018c359832d066e409c7f082c31e391ace032806322d23f8478e8f711d463ecc0a180df005e2ad4918450181921a0c359881f119214045649038919345a481a83a5206d207e34180c9071e0e4c35a850122d240f235ad03f214d1ace06580b900ca018c02b801d01c21ad41c78389072a0e4c40f82071046424c8538f3b21623d4c2158fcf1f360f3c1f4803302f61acc75d48238d06032406380630a023cdc161831f20e5207e802850120011ad635a905520ae0e9428090528d6b19fc34182d482d7229413b8061003a05ac3b9881f1cba36a472d8e5f072e392c7a98df90a161a0c8b486b51c4d207e40f850b00ca018470a80631b920324063868305860c7c722481f80c21dcc0328063003a0e2c1c28e131b8e39b47278f531bfa142c341867f22d238a41008823103e18748b187a3217a0b0c8a448758f82458a3e7c0611c6a38e41c58e3682d72294655806500c60184280816b1c6a382471c815b22fe0e4466787ed0fd618748b1848b0f461f7c85e912f0cee156c3f3416b819602e40b5842a85bb09048c4429d9cbe0e1472a416b914a09dc6558571053a0b740b546b384d606a412086b28d7f02e400788748d6701a4048837f0d6232d40fa431b862e38fa16ec0611836304c1c28c0e82d70b741e785010636032405c806300c2015c00e816b1cba37246f58dff1ca205ec02086b30cde0f842e483eb1cca0ab41178d95080238ac6c080d911be01a2359c0611bfe019470a80c90ef61ad4715416b85ba140418d80c900c205ac6fc86b321e21afc713877b866e2b2235fc06500c2383c35ac20110311ace0308df900ca383c06480b9003a17241f582ad045e364471388df040220120b5c0c9017201940318061070a0e447068dc11bce37dc72a81a9028205ec0b5866f07c217142e483eb1c9a16441568d8f010210042a98e2501b20c7610086be82d701840318dc102f637dc06480b9003a19b48b0831d060205ac17f82fb055e08b46c78e2501b2237c01c8bf2863b006c007919902510b7618d801b001e00748b58763181643c41808add02510a76452827719560c6c1f391e321e20a7400d800f003a1d8c608830106d604a214ec57104ee229465583cf07be0fa41f391e30d6a0a7406480b905ba0ac403087ce85bb09dc4528cab079e0f7c1f483e723c61ad418d90f10036003c16e82fb02521acc09142dd8d6a15c413b88a519560f3c1ef83e907ce478c14e831b21e20c74359919905b91ace03280611972015c09b811d11921acc70a8deb1cca36546ff8ddb04d60204200877a919301940308e0f1bf208043f746b380ca018c03083911b96385c6f68e671bba09ac0bd80810802469a14ec5010636440435988c905390c6e031831a9193007487d87628d67018435990f1066e1f3e7168e27072238aa35ad1e307ce0fa41ef83cf114a09dc65585010ae201940318061003a3d4c4649101053a1acc878832d066e388c70382c31b751ace0308eff08510a761918293053a0bf4132429da3ce018465c80c900c6015c00e822d0f9e32846c0829d1bf236dc6ff8ddf1bf605ec6c2840123390a76032806300c200e404886b30d6a1b8c34c829d040238546f08db91b0b05040bd81a29b030194030826b04d23812650c0611972019403180571b2236046c18d931b0a35fc650817b040210048c551e78192018400e8237045a237c6c182391b0d232613b91e307ce0f7c4528cab0036003c8f390f111920bec4348128a3d347fc15e48c984ee478c1f388a519560f7c8f388c921e1237e11d82411be1232618e886986d6216689791990b190c76064801b001e00740948301045a20f406480c7063a0184464885911be21a410d83091c39479e06480c70caa0c7400351e3803e003c30d861906f1476e1f3842aa35b00ec882c23b00d11b6636c8410a137) (ReplayFast.packedGroup 6 0x1940aa82c71a823fb482f92310fd23efa163c08f07120e4c827801b00620554036806100de3b3c0f887e9102107c635991e30196032405c8ac9085e43ec1564155858e1a94353801b0062023c1c9810d00ca018c030805702aa1f343618f7d1e523fbc129817b01f2416c200834703e11b0e00d80630d4a46bc047838f1ef63c9c2d5c17b06b303e490941f18d1607c439e42c7811e0e241c9904e84a7007c00783df078a317c1ba424f98960dd2116c2410119023e443801b049e3de41168f71011e426c12a8ca500c212ac434408f80c63c3407c80651ece04343e9803100ae007c0078e8900f6035c12986b1011a023c11b83cf0f5e3d7c91881a90d4e1a2c3618357022a3e24228837484a73a2406b80631e1a03e40328f67021a1f4c01886890d8a01b491881150586082c7af84511f023e5c3cd8adf1f120e6c7c9422d8036093c44380631e1a03e408687d300ca3d9c11986a50d4e1b9c36186af01c200c402b811508a208b47c982531f120d6c1ac808f156a3a247b692711ebe1a1c04087d107c63e42129c01f001e0dd41e783e9011e3a22116c0651ece081c07080c90172007c007801d08320e6c1d38db11f2e1e6c1ba83791ebe0f3c29581a9011e07647448237047202947b691c90459093e44380630b56093c129817b1e620e947994253910e006c0a2806500c60b1c7fd8f31206a03e412942c7910e006c0a280df00620194031839b074e04bc0ce86e10d121b14036881f0ec608cc7898ff7058e3ffa3b1c063205a40ec78e82c78f3603e42288114849f093c44380df003600c403084ab021a032405c806500c61e643f7812f058e34847f58f2517e646f40bd876302ea44fc3c790eb24a10b1e3f7812f110e0e941cd87990036051406f8031021a032405c801f001e1fd407c817b058e0cc40ce86e105521b1463f811508a20dd4840412f89d204ba163c01b110e1fbc1cd83a70b5636a41d287f501f245ec16347f580c63cca163c14501be00c40bd819b058e0b0c370820320ce41c43628fc5022a11443cd47ef8b56019403190531ff63cc48b483311b551e66443801b028a043403180611115094e3cc8232849f16ac333850b0b56221c00d8145006204341298089106205b455b812f00ca3fec3f78c05040e1ebc127903484a716ac5f9801b021a094c0b68eb7025e1fd2129c66b0cce19b444380610956006c46c8c05025e204c40f885904a530160a280310192031c03280631ff63cc47e4817b04060b1c3f7832305f60b0c18b906c97e716ac443801b028a0434031806120a6055409787e4956f05ec06f80c901722fcc3fa8763046e0bfc15487af103d20c60318f251e623a04097866d0192018c00e87f505f60c0411688311e3208ec11f8ab68b57018c2d5817b02f23c222d5c0cb017216ac2174ab78cd6018425587af180a3eca129c0c90172094a40fc81f236223261018fb28b57221c00d8ab70dc216ac344814500ca018c4648f130f2703e43c948c9828a018408680cb0172018c11981570fae10ac06480b918fe0fa41568c088b57221c00d8145021a018c03085ab02ea222a2d5c8870036051406f80310dc21a2436f86af019602e446485ab011d1ebe00787ae980b032405c885905512326335866d00c212ac06480651d4e3a5c11988c91d452ade27488870036051406f819c910f018400d8e35110e3972097c4f3025d2ad603f81ad0d15237e06c808e910f2ad4443845100c2117c725848500c6370c09e80f9156e01846c8810d1bd205d406c88de956f007c00783751d9201940308e0f00c6370c60984ab18d60fa472c8e5b01020fe44348e2704d603a4648817b1bd12ad603080631b8604f4086888b82ae1f5a443c10d1896221a43ec87d0922222a46fc06100c6370c0bd80651c1e0324063819d0dbe46e41618e3f065a0c5c16f82a31bad2366007801d04ae077a469c60f08e5232642c8ac88ec704fc3b140918482024245dc5210a912296135918890d345a442cc339156d201610d90b48f9f1dec71a839f20951dee1c983851c65006e00d86f7899232aa35fc0c9018e1a0c18f457187220e7472545018d06141a1d5c7cf07560e4c1f0c38f20b90eae82a82eb874a414a0b5c061006a1dcc0b5838b1cd90abe15790810752420a157c39f0742427213bc389072a0e4c84a4035872600d20b5c0610ee639c201ac38f072a42a200dc277114a05ac280803505d6142c1c4839307c2140400080c90172018c030801b001e0eac359866f0ae2056c35f86f7055d1afe00d800f0602048a2b8c0c90ef50eae1f080cb019202e48278ac9119210aa175c277114a05ac01a82eb07260e2403280630756413c7978ff90586475c83543ab84ee22940b5803507260bac1ca806500c60eac76790071e7a0b0c8eb9078875709dc452816b006a0e4c175806500c600741d58f0f1e423c5c7a9820704d63c442b886bf1d0a0904402457180c60e4c0328f170352037c02b801b001e0c040918f0b026e01f40bc92310d4a449c46c873c875709dc0b58035072615c4032801d07563f8c7ba8f5301be04fc0bd8fb511a648c240cc27119190eae13b816b006a0e4c2b88065003a03841d58f6b232e3d4c0bd8fa5006608343b1c8d300d91d1e2df81d705821aae69c8538875746840b542eb87120e4c1f0850107560baa1f0d1e31a8d))) (q (q (ReplayFast.packedGroup 6 0x29a643d15b0c6131f60e382ba98f7113c25a4c61881a0f1a62bc5770c6517c638b87190e5e196c2f88468987734cc8b14c338c9a14442db91110a6530b632685110b6e441a60fc521183718b430a4c1987be1034237844308820f32609c6551859303e043844508de11c41a48119005930261e6840d07e924e6248849712713016067831e86db0db46194bff85fa04aa5fac3070fb92fce18587dc96c345842a84adf819e04d255bc30505952ad608882bc9347185c33f866e930316dc60c49758c4a0c2c33c495f8c5a11e24a8c62d0ae5237e8a382e291b319448a248c98e5e1df2460c2bd22b6458a45ec415051208d401583cc8ecb187424387650fd922ee307860308f122b60e383550a9d1c4e38982bc9117192c3e948878aea15a2411c64b104521f63d286369027162c290881290d3162c45d483198c211a2411d0d10fd9207e3158478902718a42b448118e1e0aea3fac5cf17911fce2e78b908fdf203c3d247ed886a35b21d5c02d056e112c30a4035806a0eaa3f5c5110017161400547e9996238e23f3c01703c51f962fb866e8fc70a9c132412b8c2e04aa174c2e9228e0aea3efcd4b21711f7661590b88fb30dbc0ee854e8faf0dbc1fa47d38dba1e948b1475f8ebe11aa3e8c1bb050a08d23e6c5b7139d1ebe32685b70f5d1f0e7698f0109e63c123d7c51118ad1e6e32587998c3a30723cad23b0c6d1e3e3268c1c8f1b05fc3f9401b8aee006a116c0e5045902e606c80b88d4b036c64d45318c221a92157c5b70a61024601c809084ef09dc157477b897e346a3bcc5b71d351dce25e8c3a84e709cc3bc476b837a07ea3b1c03711bd1d562db8ca88ea70c2c3ae475183221e323a2c0ef19791ad606b876a800300043a8449f80fa02046448c8700fe31f49358c7b093e324c30486010d691bde33f8cce8087010c88546e985a23312361c6551a551aee35d86c301511b9e1e483c708821b4e1a484728d87005400b822f01a20f1a35fc4b50c26447235ec07d00fe0ba235dc0bd017e08bc01583c684cf099c46546b58ab615cc45e42678d6a19342da883f0dae01ec03f8267048a073c40d46b58c9a16d42e388b3184e307a359c58b0c811ac60d9869a84ff09fc0fe46a7804e004c0f146a585de0bd417c86bc8d170414009802918960de2343c1b303f51786308856e8bbf0144094453186c232a227ec4fd17b216f45b144fd8b7216dc5ad44af91d6122c47a4035806a1dca256c0f105610eae01a8e6d0ea639c201ac0351b310e060758bfe863b110425a40dd81ba0ffc03442c78c2a0d34129c5290059093e190831f05ee4472119c1bb0d7507c67d18207119105560aa81cf03aa25d20aac95103ae257a047c10516c1018e316856880c3177c06885e0803f16f4298401b8c3e143c88186328007018c0328003011e006c00f83931e2e01841e9838f1e6e0e2479781f11e42081c08681571e1e05143ec401f80c601841e9810d1b920e2c1c283911b8e37046e586b302aa07c46bf8dbb003e32ac03180611b922fd41e9810d21e2055c6da87e9028e36dc3eb824106021f6a0b5c6b10dd20762097c4bf086a118a065c677217e18d205cc037134502c60d4831c80af0434625403f82f6093a018c0f90f85003e06c89808007003c0478003071e0e4c018806520021bdc853850b011e0e3c1c988228063003c00d80030276023c1c48031072603e4086806300c2015c0ab87cd0dee00fc62584d90fbe1fb43f184350c9612fc23187550ec212b42578401068e060490986cb0da61a2c3a283810c46146c34b403f811e0e4c1c4801b021a424c12981550a02023c1ca838f003600c41c980c900ca42c48028ebb21461ad403d834704661a9434387e91f9d003e0078003003604ec086806300c24604058400f819602e4217801b0006023c1ca838f07120e4c086806302d6423424084c9007e1e6c09786370f561eb43a1873b001d00fe03184810196031c01f412f80ca40043cd8da4801f01948008fcd040642ac27e4003803604340078003003d00fe62f84e68007003c001801b027a00fc09782918cfe142a097c061021a018c058c1570fd500fe0078061003604f408680630916312c0ab87de8007006c0078003011d007e625918110fa121424588ac800704f41c280f9021a018c0308157007e379c0bd92130d961b4c8e586af0e8a1b8400f8002807f055408688c080070e1406580c900ca018470680030fce156c2f38e568007032c05c80610aa60e042158003068e0f3c46f8e4d07c6363a00fc0b106fe1f9c89787df090a0672007c01b01f2023c086806300c2007c6f5815702f6003c1fd837f080239a43f392131cca44bc36582530fbe1abc728835b007e1f7446f83e31b29003e00f80610036043403181570f9a37ac0328e15001e0b0c722829100c2006c086806302ae37ac734812f0fca1afc285429182f601940308e1501f22b7c715826b049f039464840df81920c7a00fc061003604e46f5400f80360184007801f027604f471c401f811e018c0308dbd07263ca2007c3ab00c2037c047800f0ef638e2007c00f079e006c03080df02aa362c01b80631b7a03e46f2817b0f2a237a007c01b021a007c007824e82ab032c05c829081bf055406b808f07120e4c06580b901be10ac75583e9209d037e0aa80df1b6505560478395071e) (ReplayFast.packedGroup 6 0x428c7f08bbca1470bec2d983b106d63f845b44937a29624da84ed09b15ba0dac5e18b4706aa192c17d865b0e32427420e83dd0112427e66d8174a13b0dac7f08b64a1372b741b58bc3211342245a48491098a1e6a849d14b1269321628b85cf190a32ca844c4bd09221e6a842c61d0c962d1c841c6d50f4e124431a507d976e16ec545507197d216ec555503fa07e16e42dd8a70a07f2a9c2e08b64a06b3ffc2dc8b489aaf10cc8384bc397a612765d18add1796127417d836b0a9a192c32a8b5317862f441d884c102561a0436b85410e4a32ac5e486290c8131c62a48d570aa112762a6849d06aa0dac2a6864b16a60ec481f4bc3952e2d4c26090348a9b16ec54b449d8a9a18742e28c710c961e943d188070dba42f424e8521178512763fa8bc908421274655454d8c9615342608b52a0af0adc30a454d8cb6222c23787190aea183c23a854d021a467a638c6330aea31c281fc4c10dae1e6c445870520770e8c1eb46d385f6021c369841309ce3e8e0668191227935b630c85c51b95208e4ba830b22ed1b4e7f08d6d155a35b4369831d10462a2c17d8aab075a16cc81d85b914dd35b67f08d6c8b6712f42d94d6d90461b4c2dd831d05f619346b68fa30daa1e9c5f790df2296253a7d1c4bd169a40fc5e04d6d8b760bec32683ad1f461b5c32d86d50e4a1c643d38cab0b662ef45d8903b22c6148415d83cb0aea071c1a4854c8b6719343d987610dae1c942658d6d0be617bc2d9867b1e5f08647974fa385f6131425e8bbd20762d22369ca97063a208c2dd8fa30c9a196c38c82fb20ae1b4a838ccdb08e5415e2e2836b1f3631f42a7503f8c4217141b58f9b0a92153c2ba81c724013e8e18e903f1f45412e88681dea07f0bec32a8ba317a613045a985c502562f4481dcf9b17853e8e18e82fb1fc23e8a369c2bd079604341a786d29f47186432a86850cde17147d150358c9a16ec3d990bd0cb61a8438c873b114e2e8c5e98b1b0c4a0c2c166897509a2439415e832901f249142ea803e9f8b192c3278bba9047208c7e28bcb172a30bc2619034a07304340b750359f9e2f645528bb7204f075c32790e28be317c415e5017839e0aea6dec64f1b79208e4ed8c2f1f8a2f2c80b90271ffe208a813cbcb05f6186432a85c50cde2e54813868117d1409e5f583ad176e2cac26587ed0f931cc43e4875290470eb480c8b95176e208c5f550179f8a405c5e55019898612f45b95017875a2e545db876517d50b1e32a802d056a0b1a7e2c31d1f893ffe5b185c115493f167e2843f1ffd40161a483ca9fff207c5f44fe1887e207a7e4c58317b13f165e58fc5176e193c25e84911f913f3e5ec85bf15493f265ec8aa5217216fc91d4fc59a6a3e8e1e5834f069211ba7cdc6110a4a2e9a69ac36b15b92f0e1b585c5188e15240e3857518752d1e26284bd168d24ee54a8bc303ae34d4238811d092e24ea5eecaa90b7e2f7229bcc3f0a6d3e5e2628c1c9e4b075c7924b45898a12f45a24f91a1f2056a7c0c1d703aa27b27b6cf6d098212f45aa4f6d974a13145a54f538996370279dc4cb0ea527ce0eb81d513e510c60cb84309bdb2e9c30385731bda08cc14582f0974f44741778287045d2d365d384bd098a2d325d3cb5709822e9a4f5c1d713d53cd64c784bd1321337631a847319ba1e92797c30505e13ca60058a26886310c431a4f258daa3c7689d8749057e3acc29b4f1988de0d546564f17a19618c274dc6d522763a6c15e49f58c42002c4fa4f0b888211bc62f8f0986923c1602983769dff160c8664a379532073c51b4ecf8452098a764c355021a32a275dc1cf146132a665487549d6f18b41634dab8b6e36aa759c355021a11ca758c9a9098a2722753c30b09da13d4275832922ea1d72276c30b21722fcc3d184ed217a1d724c5c991098a262a74dc10d08e1310e621915c9d2f0c2c8724e65852e4392404c5cf195620246594b4196f213045a04e5f8b7216dc59c4e598c0e15ba72bca75097a29da4d5c9ab097a26b234ec69d0c6538ce1858870995b16dc6568e949c5b32ac4048dc09aa30a5c438477d9d2a35443be49e783ae07544f34e17a2223a526fdc4bf0f3537b634d857297432e845dd8aa91bd3193c6f3c5bf1bb7075c8714ba1897e130c5d049b7897e130c4db4dcb8caa445a6e3c4bf098e2d326e1c61f183937062e786230ced36f621a8cc8986b1aa461a4dbb890e1e6a5a1c4bf098e130c5a14db9897e130c5d34db38222326a6d8c1d7186536ae2dd8a5e9b5307bc7d44da58bee17ec2b44d99863e0bc250fc1cf143d365610c89809b2734342354d8f83aa27d26c5c0150d9136163138696987b15442a5836f187936060ea89e89aff16145124d6b85f612d430786130eda153c1f281709aaf18443b6432b8e760caa6a5c5110c9a189415d87150e1e1c0434b84550ea9352607c803e9a83075c695cd33217134860eb8d349a3718d43d287770e221d5423082c096b32d645f647798b061de262bc61f18ad343e2438c1c997b075c15d4cb988be1d5265ac2fb0d7d32c60eb82c094d716dc5354cab8a2e173c2d64b598c962afa536cb590b7e16f45364b59953617045ac4a6b8b7616e4535499f9956267c26289ac9957131c26189a0995342cc3bf4ca585260972650c4871937343c6a24c938b7216dc5a74c8d8b7216dc5ae4c8981de)) (q (ReplayFast.packedGroup 6 0x1c6428f8a9694e7022c1ed86811ada29ca1edcbd307b62d44045864b17962f04539865b0f661c6437c8b9f185e127417d83c110612e7e17d8b51173e18a44518f9b17ab31f42a548319f3620c25e0c64b16a2022c2c58a730dba1ecc3e286f9173e30bc2648dc117912e7e5d18b5317920ec46554a73893a19de5398b8087b72f4c04583db179619342a686dd0f8a2f046b584c923022e7c312867697830bec2e291031782031e63887d706ce031c064831f1f0d2f06881808b07b62f2c32682fb0b8a153436e87c51f36162c3dc87f50a9e0d9c7c3830519662f221edc3db21a235ac2648bc117a51f5e2e282fb18e20dbc67787d697832c6c54b8a35174b0a5c8bc4b9f8b8a1fd4454858b10d20dbc3eb46b38c561aca5b3c11122892d0e332874e9147199432043c185f63e8c0b88d75010602f4457408b878212740458c2f0992228c5e888ad1ffe0bec7cd8b9b09861b743e28be917de1d746e08625060a2f9433b82f105de173411986070ae52cd659e84c5172a193436e87c50f4a2e748b184210aea173403187f294e7131c5a946bf8dba1dbc17d84f9099205c435f86bb096d22be18f913c915b192c3268bec9157104c1e348a385f6022c1e0849d185e132445588ad060a228c7ff88a10eea2e72456c2fb05de184c5b384b891570f6c5a984c717a62d4417d864b20724512451c487098640e464d48a1898a2cf2418cc69189a12e234fc1110ef5147e15d81cf1469147608691c8896717bc60e446b891e36ca1eec64f0daa44ec15d803d0dca1cc4867851f0c9e43543a590c7030a147407d908287b712745c041cb96862cd2045c3c10115044e3268ca681c7188434f408b893a0bec4188b4307b6337c17d88ab207e1b9432d87b30e5a1cbc3a187190df2038c5dc88a111462a345a58bc1090a0d6c20e8cc908d60f7427c83d70be610dc21c81130116100c26782bb039608fc34785af0baa4782071c7b3217a1b9439884b301c61696242908481c72d945b685b30c4a132c07185a50ced22ae66f8487115616d453990350c3a10d431a87a50e221d5c35482bb025e143445648ab890e40ea1edc2fb093a20c45a883da8d3f1a7c09743db9686337c16f86e50e5a1cbc3988b9f16aa2f5445788ab214e2e945e6905706b6189486a90cf07620f6c85281850a3e147401b810f2107058c36d8692973f337c2458b43194d20c666f8b3510622e0c5cf8b7916ee18748414b9f97062e7c248903a973f2e5c59f90ab173d40ee66f8ca697072e0c2e085b914f52e0e59d85bb14cd20c659a8cdf166e2e0c5c28b6f16fe20c41d88621183a1b94445872d073a40ea842c35b1b79415e5aa90a7174a431c5e644b398d612cc5b683b117d93f1621a90c69edb00540158374966b3db426284bd16693db659b84c116dd337e3268fc498c7318c2f54c6b886a337a5a8cb510b7216ec5344b5196a2170454a4831966e16e45bf47d785f63e6c2e285490a960d9c8958f6c878343948af82fb1f36171424e8831088e0f0425c842f0fae1ee42a78c6b02e11f5e2e2809f0fad20c62e28cef05f63e6c24e91030f72153c2a5835506ce1654316816f021a415c219908520e21e144188b9aa10b171417d8f9b19de440c3dc854f06ce152c2ca862d20ae10cc2ba835521de171417d8f9b22061ee42a783670a96430c2ca50578c32195482b9084a187440c7c383050c5a171467782fb1f3612740018c09223a08cc86151078b1228d2882cd310f89440e2e28017013e0dbc3c050fd839e438a861d0c3173943be24586370f4a1d5c23184c321a312fc5d14831a1a220c2875c621059543963428d6ca1a3130c25f8ba4a193124458450bf8caa18548c28c089f0f0bec17782f1213a0ad47c340df8b8a186432a861521360adc88a83cd07e2020c60480c701bd42ce09391c8a1630a5c19350a7974a10d45c150a5974a2e0c25f8468a1470ca469887349f4703047d14d6b8b8a35ac25b4cef8106021c05b80c519dd427600c8f82a1133024176422b803a071411580d2a10b186484d82c7222a019406485e50ae53e1e7c38f6ca0ef0304061831f1f0541d60118ba69f0f03241174f858996173c1d890a49f070bbc178808518113db617d8c09174d13be277907509ee3e1a277c4f109de3e0a279cf8520e613cc83b4c09856a0adc0164bc3810605ca5b3c2fb05e21aec0b84adf87922b7c2414937897a2ef23c2c64f0c9a2ee22f5c7ad0bd51e0660483f2893b1274382c441063a12e4209846f06d61b4e1a483c6893b1b4c3828b67093a29cc5a687851786427456e8bc117da0d543278781214d1e168518adc893b192c369870516ce452c26482fb15ba428c24e90851ffe42247b68b69215610743c28936a1570ec42d950858c962d1c7ff908516ca252420e878589261e12851c37106d210fc315918108e2046484d802d222a0304273509b8c32195415a85250c292d9e87791308e0b426c7f0870494e72d9c2dc85bb14e52d9e55485c116cd3f865f585bb15591c1684d8bc3213a2b741b58b4d0e0a3f845e047058c9e0dac1aa86d70e0a428c7f090a796da2abc1d8841d21f9428e7f08beca13b427456e836b169a2efc32686d70e0a0dac1aa8b6b076210741eb509d9f8a2eec25e86d50f4e124485c509b95ba0dac84d8fff9ffe16e42dd8a6ea1372b745e1909b213a) (q (ReplayFast.packedGroup 6 0x4622590c24517352b5e25f9226957f188461a445b9a36116c22e8ca8944f1d5422f82c0942716fc2db8a7a919318c48658d2c912f342c23445af91921d52122c24501162f141228bcb048a2a5c12285af03ae225c6558b80912f075c5d185b70c9a12fc87147f59b722e123adc2fb004e2e9a34fca130982289a2d7c61705f618ac617844716ae139415b8ad70dd22afa163c09f078e005c5cf409f85f60f0c04f8c08858b1fd45e942458116091437482c50b5e24fc64d82c717520f045c445af858a022c12286e90d02185c63b8cbf058e29b42d742c78d02185c045919922020b1c2e545af8c9a1b543ac85af17161a7c4a045af925e2d9c5b842c5848a1a0430b808b197e337c5a682c518ee16bc25e9019168e225c16345af8dd21b5489d875916f21d6c2d78c4b021a31123adc69f0eb516be65e8a7a858b0b1425e8b0113d632aa162c5110b6e1ba43408cb30daa2c842d78435058916be2db85ae964344ec59090e103ae2ad44804b21964229d25a6ccbf19be022c1228b4d17ba2eec33e8aa8969b1a042db8d5f233232cc1638b4c9abf16dc57f86d521c233960eb8d8e997f091464dc6e90c56185c17d8c2f088e13945ab82b7157f04d455f49eb83aa27aa63bc5b51b952de665e8a889643075c8704aff898612f45bc42c78c2e372c315843f15ba0db43208c4b06ca164408c8ce5058d2afe315847e8b6731dc8a4424581162b5c66f82450d2216cc5a28abf1756357c5f04abf85f62c845928aff21562c522d9c08b048a1a4456b8cdf157e32fc2d98c9a9abf1b743e28f3a99370914045869115ae326a65fc08b048a2afc34882fb16622c0c8558b2a957f2b5c122808b0d222afa659c62b15ba19041aa8cb2957f337c55f4cb38aea2d0a381c1d71955091656b8cdf011631c41228be1164616cc5d5424581160bec638862b15ae337c64d8abf048a16ce26584bd0dba1f143a945af9bb629f2122c4bd1656298c0eb8db10a2216bc32d86d70b6615d42d487030e020eb432082450eaa1994044835507e52afe5458bb703ae2afc8498b0121c52afe6558b01157e2dd2655cadd1d92312a64dccdf177e2ab433ec4bd1bb516be26584bd0dba1ecc3e286f90cfa3cbc2d74abf82222afa638cfcf0b7616dc54e4c698986395a626d1050ea52f565ea85110b5d2f56622878a86572c944a18aa1175a0cac51f4bc18b9e2a8a5d8c1d511452b5e17d8ad719ae30bc22384e509c612e41e38017115e02f45cfc0a902e12b5e30b82fb0c56335c22384b923020f0c5ab8ad718112d5e32a8cbf174d2d0e3268e168237075c8e682450e061dfa04fc11b013e05ca580c4c314e529b626184bd16e129ae8a589e89473193c3268a88946f075c451d1a51a590cae25e832a9063454464182bc8faf07bc2af47b9839e28e23bdc35515b91dbe8a58a7a8eb732f448443d787620f5a35fc35f1b791a8e1d88361025e1d6c3928d9522391a465358a6c855f193488882ae8c7305bc0b881278096049a2d2c54900aa077a195c1970656196a1edc4130791031e20683c88117022c06383db1ac91276168869087b7022c06386811ada0f6c24e858b0b4a30bc26486390d4613147ff864d0dba1f143b78485083a1afa3b7cb9d1b822e42351c4c5083a3ffc5f58b950c96121435f46399ffe2d8c3268b6b167a2d7c6e084c30d45169624e86811ada072c2c582fb1ffe337c36e87c50c7216943bd84850edd1dee5ce90ab16e91dbe20e865b0e321b743b784f90ef60d6c6de80de8ef72e742658b748b4b2e542d28bb68c732d8c5b58b491ea62d7a1eec04f02e50f060888d0d0ef5037e5e08a8a818f022c24e82fb01be031c6178fa323021f5c2168607114620c2063c0df0116127406383dd0396148466f8fff0cb61c645a18bd4818f0f0466f83db093a031c0e58639173a2efc7ff84351abe2f9a31cccdf1ffe12740e586dd0f8a0bec31c8bb10b9e25d458b46398b66132c1d88dc10ea62c02063c0df018d0f0606f83c107b5147e81c846487bb022c314914f0fad0f0624e901919be031c7ff8a36818f440c2e282fb018d037e17d80df07ba30bc7cd8fa3085a184c25c8413078e005c1a487b90782153a1eec08b01be3ffc28f864d0b160f6c24e82df0396196c38c863900fa0f74556901714910f763268fff0dba1f145cf864d0cb61c648a28b5714de2a2c41d8625086a0f725abc2bb1782073c21a84cb21aa285231cc64d1ffe1b943988b570c722e725abc64d0dca1cc432d87190dba1f142c58b9f16ae31ac5e0d01714592e7e3f98975161918e65b58fc5177d037e04582fb0c3217146b68cef0c72037c6b58f9b15ae1ee42a78367088e42fa56bc09f02e110b688e842d05dd037e881808b1ada18fc31c85c519de127417d8f9b0f72153c1b38f8715ae184c604913301bd2b5e17d911d174e0a1c0138ad7226e3e448594b57898631ac5454a73897a2dd228fc3db093a147c7ff8a73185e13245cf8b570dba13142618b3a96af1f145ab4a738a3e3ffc1ed849d19be072c51bc6dd17d61f1451b8a72973f192c5f54b5797d629ce3a98b2a8a3f0f6c24e808b1ada18fc28f8b94946f132c5db451f85562a945958a43052e121481043db811612741ed86811ada2d4428f8b8516ae2f3c263864d0cb61c6451b82ba8a3f192c04583db0d0235b45a88a730cb6) (ReplayFast.packedGroup 6 0x184430982fb096a12e426483ad0962075c0b185110b6e1884866845b0aee2e145be8cb11af512c6275861309720eb430384b509920c5428885b70016184417d8a990c4235ec3aa8e2d22c617344438a9282c716dc3268dda801713ac30982450016058c2588471023a124424989488963058c00584eb096205cc27d84bd1a822a2227dc4eb02c612c40b9808b18e217ac38c82bb03ae28e465341738c260bec25a84b908261dbc0b944b1801609146228aa7115a12c40058245154e075c4678c4511a2058c27582b7056a184c17d84b50972138c0b9810d02422d6401684c507862d92258c67d1771058e00584eb0c260c540b18495090e24a450988831732220453d864b1bb6406426284b9013e2cea0b1c3150016188416f84fb0962337c29b8a89155220e441a8a7b086a132c55f86350a2614543d287a30eae1ca485e812f08ca31ac8ae8363021e058a29bccdf1bcd12c6275800b062a335c25844fb8986348453d44b18c2612d426484b90c420adc17d8d41155220dc31a87a3217a457418282f10c7205c404f86ba82c7060c841400b89d60adc15a86110c261d243d7800b0922058a21dc1d71951058e8a5853702c612f43d089010c3a1fd20b1c6e70a22187432682df157e18d43d287a30f561ca440390bd0e86317454584cb08761344210915d09f613e42ea817d01ce210441e883b24de46e40b184b1075a0ec44218a6e8dcf14442db89f48a6f14442db864d1e4a12f43d0861d0a6d002e3d787490a2216dc373848712122a0430e800b13d124262db864d14e6376a373c7af0e92350463486e690870db4016836506a50f6e1ed8ade8f5f13ac15a86070c260bec61784b909c61ebc0b98121232a303a3d7c4eb0c2612e461784e50992335c3a485b7056e184430387af090e461450d809f16691ebe17d816f0edf04343ef47558f4a1e8c40390bd13023cbc8ae46e78b6e044a163c6e7058d1d263a4831509d6184c1228aab0a2216dc32681d71e3a24dc36a4749862a13ac15a8613048a0bec18e84b909c605cc08681210e92210c607474983ae0afc38a8701187e1d52373c2fb19a60adc15a8613063a12e427291c9115e048406480bd005a0f0c5cf417388e605cc1f286e689d71d24275824501161dbc5e6843f0c4224ea3b7c749229610fc3b784eb0f5e240c31087f4920f04348a247f58b06125c6568eb31a891ebe38187488a67469429942538a4e094a3b7c4eb048a2f423a4c4eb0e922a540eb8315179e30ec2c28a328e931fd43b785110b6e0c5427587af0c3a002c4848907097e27b42db864d03ae1b5489d8749144d241e2db85111e511dbe3fa85110b6e0c5427589070c3a002c50e85b70c9a307425f876e9213002c50e49078fea0c5427587ae8feb070c275831518ee1f6e3d785b70a221874005864d1f022c8450e47af8b6e19345c28a990fea1b5489d874916f11dbe5b78a8303ae116a275c9eb09d612f452d8495090e1ebc6f4876f12111ebe4f58a5b090e125427584bd0b6e14443d7861d0016292c535875b05f641d432a87db11fe186c21f8c4b08de04841aa801b1d6e241a525c5b7204d1ebe4f58a5b092a13ac25e864f0f5e292c487d14b121d292e2db81d70daa44ec3a482c10eaa04345254a75a296242252dc4eb097a193c4f5808b18e2329a515c7a3217a310a3cdc61d190113ae27581c313d61e6c5448bbb03ae30ec2c28a2a8f3713ac0e182fb0f36186c21f8cdf011631c48a589eb0f42187429b890121be1e943d18807217a3214543862d16ad286e09a847e8f43337c54786210a6d1e6e27581c313d61ebc30e879b090e284c3d0479b93d613ac3d781c31436406454485bf0f35286e4f584eb0f5e18740e185b70a22002c50d84c30f3514de28885368f432dcc288800b143513ae4f5865517662bfc275914b0f42296c480887d861612540cb87dc8f4310fc30d861d0c96075c61d85770a6e143428886150c5a2eba275c4eb151229d42db84c31b7513ae32581d71bce130c43e8b0709d6313229bc1d70b7e1e84219853689db12542764aff85f62bfc6174bb38f5e2d3483e8a8f169a10fc5dd85110a6f075c15d87150e0214da5d0d1a50ea92d3617d8b4c93d727ac25e864f048a311436a89f321c1292e1aa847493d709144f581c3177927ae4f58315087e186c1228c4505f6447421691c916ae08647d1810d0c5a0c745d98bb90b9e2f524f5c31505f6292c4f58b4d863a2bfe272842c9497091417d82ef060a2abc5998d51149521f625e84ed160d070e17d907503851ebe18a87af19be2bfc5a68ba10b6e196c36b87190e0221f45bc8a8e969b2bfc5408b991afe36c23d7c31501162e7426184870f5e2aa45ee8b4c8f5f0c545ce848709860bec88e82190c9a16dc36a87af0eb20eb425c84330a3d0c5618a8c34996317346f64b219a96438a18ac24517a209145908aaa845718943a541c3a23a1db45d3823305f644740e1802b05de0c54617844709c612e4115915f078d2c865908245188a130c4568dda855f075c1574c9b875a3352163c2fb0c260adc25a84b919ae138c27288af019202f4163863898ef0bec88e82ef050e41d46178fa3115d31162df85b7154d30d60458ba9848a2f7a5bcc5bf03ae32c465c8c6290fb121c2618c630dba36f4297887c96cf10d455f4b4d83ae318a5a3c0e904de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55a3aac44f096a22ac25c474985761e2462c467d861619f2394ca01060e283a381c1cf05d117ae2f58df522a63e82373c1cf04291b5e0c884808d7f40847e08239202518e602787968bd718e42f546aba056391c1038ff48d470c2c18789f681971874065467d861e2b0233dc3092292495c17346778b722bf231cc20d040238222fac5f5161e121458e45f5891643222f5cfdd22a638822d7c2b9069916b61878ab28a6f10745b541098e3e1f1a083c10702121852275d10512e9117e0f7912c887719dc26188a088470c1c57a43db8c2a042c23f42b5883a0ad21dfc09702e10b1e0c8831e856b0d6c242908c855f0c4c4dc41c39b8e2d02064c00b01921a0c283850b02c6108c21282fb038617fc1638dca83870bec15a417387e230541df91088193022c0e180c9055e0f6c0b9849714e905ce30e858302e50f6e24b890e855f022c0e180c90e063f2427584972296252a0b9c43f1e3103260e18c7101920abc552864d0a2229f40b9861d15ae2a2a0b9ca8f0c422b5a064c1c3011631c406483db172a337c6388173176d0f6e245851107b618740eb8efe8193002c17d865502e203241f583e3097212dc2fe90f087b735fc51b436d8916125c47f41c398e2070c5558be90a2222b41ed836d08762ef45f78315165d0f6e456800b06562e6c5de8173897e376a064c2fb07b610b430984b9010e22bc064817287b7002c17d8fa30a09070e0e1845f0015070e1ed800b0cfe31c40e18a7b14c22aa4312830b06562a2425f867b0963132428341c3801619fc195862b0c8215d40e18a8b097e0d7c5a143db80160f6c22fd14b19450f6e005867f18e2022c195862b19be19042ba83db08be075c6578bb688bf002c33f862b0c8215d40eb8d2d0efe1c64160845d08be2d0a1edc1c317290ad61778ba707b64472045c00b05f61954045861b056a1a0c33784b10b95147e35582ba8963022c15a86550016186c17d8683096219ba28ac47f145211e215ac2b50b06022c15a86370a271e9427dc71109db015c15e44eb83ae30ea21dc00b05f60c741778ba7223a44dc0b184db07b7007464b42b589d6022c30d800b05f62fa42768c4b087e452c195810d0242046423782d709f6181c15a83db03ca416c7e0843b07622ef227dc35517d2195483a8bbd195222dc21d81d71d6e0ec42608aaf178230b2276cbe90c360bec32a836d20ea1d6c625843f22960434090846f05ae000c1aa8eb7195201840eb906517822aba1b6c2fb0c2611bc1b68365000641dc60444eb80160bec32a89a30b9619fc04584b195ba0f9c285449b817a02ec18f443b887629c222dc5110b59108626487528117022c63882af19be126c210845b17d637ec5db4421955a1874210445b83ae318c25f845b0c3a2efa24dcb9d172a29f430e81d70b062322210ca8b097e3072157c32b001509165ba84c11679044e18583268117022c089800b06561e1462282fb17362ef425f84350dca1cbc28f4173856e184c17d84b9013e18e2089c00b05f619544d185b50656044c66f81731729044e005832b05f619544d185b50cfe181c32085750386044c25f843506be1df2089c1131515070e2ba88a303ae36020b9c245176d044e0eb81728117002c08981c30656022c2108785055e2d945dc8361025e1d6434886d4855f002c08981c30656022c210800b06561a4417d82af0d462da221dc1d1142d0abe54682af1695108608981c317350cae26c8c2e8387002c17d86550b96268a089c113188a0cac0e18421172e2ee425f86be88430cac0e18b9b177a0d7c4f9842088631a0c28544218b5e04ba195cb9b115a31141958245897e10d4122432b95fe2ef218ac1d70c4a438c65e8c4d0e32126c2fa42c787d605c2122c35f199108ce25f8a8a82e70d7c5d0416385f63e8a089c00b0cfe0bec32a89a302e20fac285408b811612fc2608b3e81172ddc2638b4a8017002c089808b1789044e00582450116044c5ed8163090e12545c4914b127d058e04582450016044c5ed8a9b0f7234aa089c163092208cc25e81130c26058c005808b062a05cc5a2889311220db431082c6862b08cc261800b01162e2a163c43b181108ce0b184910465044e163800b0116070c18a808b022631c4326843f1d3508ce045800b02c612c430e8c710f1d044e163800b0116044c0e18a6c82270b1c0e181630c9a002c04582fb09d6044c2438b7114f2132c2dd86dd0dae222c3e287250aea3214210911d170e1734119856c8227193419581130b7610c453c432b8c9a0cac54244eb971e121c258c64d15420cae2dd8ca6858f058c005808b0656184c16384eb229613ec25e84b089d7193453684eb0b7629e45508a85090e10c621a87650b3e2afa195c1630016022c19584bd08622d348a584b1962a2eb4276892e8863002c0458aff14d90cae0b1800b011612c45a6914b065636ac2dd8aa1150a241430e84cb092a10c2195c64d09221e6419544fb8c9a3a6c6d585bb154221f448244b182c6002c04582fb15fe193427585bb14f22a845428487099612c2275c6dd194e1f142438b8f16163cec5b844b1945642e221dc36519b90c5625e8baa82c7022c5d4800b80162f2c00584eb0c26058c18a84b108e211bc086811d06aa10ec24b890289630c540058d41152d0c56122800b17a1058e18a800b0fb60c5400584eb056a) (ReplayFast.packedGroup 6 0xc7c3408640862b192c42088191066219c450831511290c8606180c10642214a2f3c0c30182021412782f510a5155606180c50bce1552426c2e110c621322aac0c3004607e40438e11010a2ebc70c85551171215e30380c3004607e40608085049e0bd442988b911aa215c2ac830f1c15214e01080c3004607e406280850bd22ea45d68baf0ab223141878852975f38142d48e18975b38742d48e489753030c01181f9010e39046e282c31c212e8606280c323052e5e5cb88dc973303140608a6b09cd2e5e2ba8629018a030c6aa9182916b0c2c7184819810a2062420c08505f20bc240cc2f705e11bbe42088cd0436217218dcd871be2090470d41a3834622d2139c2e11c7d068e2a987ff0186008c34d8e0f00222e5c0428e1f040a09cc37781a284e7021470f81ad1bae020c6c880c3018208fc40c827305be0c6a45acb99116a15ec40e4b9f9cc2155c7074b99902a030c008802303f2383c1028b9783c637e25c4c5c51879085e10b82be8fdf16140ea87ef22c52e1e2e2854891a70dac469894a96ff16dc5d847798b061de258ac58516292df608e8c7e96f30be47c14b7784c62dce07680a696e30d844dc4b6598422d946b746b5a4c61ad25b2c38f1ab92d6693a856a969b06a415d4b4b93a607544b44b338c424802447c055111e0de2548cf811d762a42473c6190c2e165c4738b3318420e4c6ae40e7a3961b8407348e791ce2ccc47b81511a5e2d1630c86170b2d2aee30c804703c606d40f0866b0cd2010c339826091ef17dc2fe847e91cf185c473814705b23272473c8e70c2e2532473cb4516662aec47387d711ed2aee0868aba968b043430c866b0c3605bc4d74b438bee17f423c4b4187c603bc206842a8a6716fc2994b3b835207d613581f486b3061c1ac4b3589c2141a484c621121126ce08889b296672ccc2458b350c2e291a59ac5871666186430b848b17bd2cce30c861b16662e2c30b861b0b0a2e6a599c61b14451f5e0ea8c3a8de7189c3eb46e7a4161b9a2afc62703de405c2af86f30e1d2ca618390b5064e08646524b218c36436a299c1d70a650f2e1d883cb210d0bce11482f28ff700543fd4b1d8516446258ac1d50a652c3e2e3854a96172c2c7378e0096172c2c10382031f6d2c2e7d3820d1fc91b66330865f04ba1b6200ec02b0046007400a82fb21112c1e329866e95f71dfc1a4800695ef10fc625846f00a62942071c48701c51de63bc848b1e2d2bd6625805308dd2bc618782e295bf105c90e4ad78482036c88f4ac18e120a7a2a8c5c50aa12aee335816e956741142ac8fe6955f2ca41878aba85130a2411a49b78c4e07bc4db4aa7a16a0c1c8aa4a9b95363f0c81182011fe12a6e54d820f040a3f7254dcfb104123e8200fc35d003d2a668ba8d66952739e41c28e7a8aef15dc5498a468aef2a6451d857714812a662bf858517ad2a56023904a95272f7c2bd8be4951f161c5ef416b807209040b58090951b354c069406d806601b2544c3e70b952a1e3cc812293ef2a1c0a589f6950f37fc0a08db6950b009c0914a83820e048a540d10d182129ee0a78a2894eb18bc2cb406d841a01b24e1c0bb019e10aa369c40d0da5213e009802906ed16be01580290b5d13ce079842f0086109c20683f281cf039c42744ef89de13ca4aec95d03de270a539c5210b16152a142c1bb050a1a6a538c28318ce43da27cc40b07fe13e2536c05b00ba0b3a12cc2cf14b6016c12c45ed85ee12d425c841306920abc7c14533a40217b429941e580aa0792535c67f0e9d22ae30784b509720d444554a5b85960b3c0c39212949733348a44a39889611fa51bd10908f10df61f1837c945719fc32047498c4a1d22513ca43143b16e450a4a1b8c4a33d43ae4a17991a2f6c2de8b648127100402f8081030249bc3578092942717241554a0f837e07ea500c0fb02f205924fbc13f1e2127d62618ca093db0c1c172446585f60bba080c10101f211924f5c975021244b24f4c7110ca2355c34b49b7860e0b2a116c037045916ae09c85aa88b716dc22d49ab936e26aa3ecc5c90fb126e62db8e9492971714623409181b602424a4c67f0a0d22062e388809073192c41c493f82f244a249dc4f918ea452249bc4c10da924a60298374921f089c1784909985618ca481c589148523fe245849116fd233e5f485b916d11f063e08d769193132c3ae47e3812e1f8a45bc04900e922be041808707e5228604384b8870f09dc72883871ce1224e17d80c101860c7c84e48918a460da42a4484390862bec2638b06910f0bfc0ba48838796001a440c52503b6152a3b2c765166521f67e88e710406401a424c11d02d9210e25f84c115f11e8621487a10769074e0e982ba907b08e4193483b89b2141a41cc6510c9a2bc241bc309216120d68058d5b1f551fd6809902104763aaa3cbc0870f2d1f6e3ed900f1d4a08fc7da47db8fb608e41208e9e8fb73a4c11d8fae8f730c2417246d98852001c36c83f6835f06bc25b47af84360b8a3d0d193244608ec20845a58c2206dc2d24799804e305a3cbc34900591e3e1e585230692153a0a2c1451da621246d74145827637240a28f0e827704e409d8dea8f130a1c11a46d9a31e1b623bfd28d000d1df671c9021040e3fba253c7270d52129c172476f8c4a31623b2c30715ed1d6e1848328870f0e1c72e47598262)) (q (ReplayFast.packedGroup 6 0xe14727484d909a29941cf83971cb5299683f83a51c952136426908094af048408c8252949b0a2c0fe48dd91ba1b1a4d2c9a50015282638f82ca934b17246e5493b8c4e450a409c4cb127501c631488131ac601c48b64483825a120a428c68305fe269442849218a42252a48ec5c918251bce28786f2803f15e428785bd2222007a426c84d2131140e21585028037006c1aa8c570f4a27a43d148ed97ca173c5f4407980f238c2475c20115ad1f060bf817d0f811a5603f869491cb136459686d30a09238e23f81050a29237621f8c4b08de014c1bb802908f229ec23f48d5a29a0b2a468c621249123360ea90e2918b194435448c383ae34c245fc495186d1d6e50d87c50f961c44393873b0eb60af23dcc4c9185d1d6e3ad910f0f7122e62618d0e91630d7c1ae8b3c915305ec0ce47a98d061ea21a1c40506850226044823b1069227e013802b1eda2e241bc48958d064402201c6670a0d0ede20183b6809705c4025816e90f3137c240486f80963222436c41d1691219e0ea8535058121962438c2490c7218c4328de304063d92432c20d04023782431cf5d1bbe081c7ad485f808e01d218ac31520123f541018e76862b0c5470c82111f512176180816e8a6b34e429a4857889211fa42ac1111361214e48c891d090e2482428c68319d1213636d839b1cb91d962e4842a80cb01943b248458b8e153a420d00705863cf2419c21b15e1209e2e4800a87e70fcc410c0ef0149207630d866e90330f9480243e385fe0cf21dcc3e318da005c630434386860ee240ac3e5198520360ab82d28fab02f434d476583661f5210fc42b043e10ba11ace7b046a1d92400c28510aa098a11ac80104691ede24c83cc846b1edc73d422f846a448c11748019cfe459454947b78f6e39f23fcc1c104691fde1ef842a80db038403646d7831a1b5a3f8c191236d1f561a68c8e83ff08e40ff47bd9b1643e23dbc38b1cfd1b4e1ef86d28ecb35f41c98e7e8ddf0c0404b81748dd742c464190168db71b6c728838f21191b6e1c183891cd11b0e47588ed090e23d2302c213041a3f422f4caaf060e2bb22f3cb25060e2b9a2f0c30b061e2ae22d2c30b155d168e2d18a4d061e29922d1c30b060e295a0a4c67d0ec9050e0a1814902963b022bfc487132115b666388e7189115662d186ea8aab014c09445318a623f0c7f882031c7514c6298820b040a37d2298cfa10422382224ec5a503c10c56102820b1c050ac627381a301a50596585831502ca0ac4585831502ca37ca200c0f30f0d0c8656a830716210c6e4f38a08862b2c2c1078211040a381a158c2091bdd0aa6078807683cb0de401581e484e700540158378849f10fc60d421d85f6334a00cc5750642006440e857f117d077e2e281de83f342e48a090b483bf0dac45741af95321d4a0d1c653018a030404381ae830308fc11d8ed8827f172486d40799eee04fc791401980f223740c087ff0fe23584086880d0032030406280b701862a342ba82bd0e1e42f438d882712ea44b42e685570ada20520c0c0190182031405b80c3151a1ffc0088023063e060442082a903be05920c0c1810aea2e6404384b9088e2e620c0c087096e1ffc00c80c1018a02dc0618a8d0416060418f8087010a068c7a18fd91fae12a4428830710c9068e00c80c1018a02dc0618a8d0416068c1ca8f4483471ffc06180c1063e084c1058019018a02dc546884d05623f7a0c0c0c301820c7c0428fdb1fe621347a341658416084c1088f9e80f31ffc67d81a30aea01e40b28181043a093c06180c1016e004462a831f004600440ef80c303f2031424e87bd11a2211447288c31042073c2e78da8830301e40c0821c849f020c04285c70bcd087606180c10ffe0c5a0c0c16500f2030c060831f0aaa0bdc66987f882cb01e406180230aea1a6c06180c1010a178412740938636024c6c182391b11024e11d823f1be501e60d18087010601e404285750ffe0c542f487d511a221bc2ac85310042217c13983071ba638746c68e411c4636fc10e821b01b610040c080ff01261d041d886db02c914c6061808505e214c433686048ab321bc06180850046230c0fc855910be0bc417d88008ab309cc18385591c1517a60d183150d8622fc2aac0c3018a17a401181f90aaa2e7a361c0c5018617944094273810a387c1398dd68aab15642aa46058d6245b218ac6050f6e15d43fb86c30e9e03140618083010a199433382610bca204c4718309010a1bbc45f831511991fde2ba885d0d87021417888410cda199c36147b78ffe21b2361c0110046077c63246058ffe21bc41086190aea0c8c361885f060e1812361c0190182031405b80c3151a1b0c04282f510820b543098607152a2a6a302c3230032030406280b701862a342ba832111860b545594321816e006406080c501862a342f2856c83470c840d145e785f20982190c32111b9178630385e08a6315b404282f50a623962190c6c3018a030c0608019016e020c2ba8a8d0c0a2e6419086290bce1edc0b687f90fee15ec3f843218aea2e645158ba106421902302c0c50182021c3158a2b035d179e0438605097618a42ba864721fe0c86190866519dd0c8603088bf10f2021c47188a9119a3e1444f43158b9e40520d1cb970346030c060857510ae15542ac88b11186231445c85b70a22179c3098321062a) (ReplayFast.packedGroup 6 0x4446a242038b7234920d2ce131bfa0804714419f9dc636841018ed8815b0694056819e9147171c590483d860e20f485a474582de1d140b648998c9e24da41dc3010146172413247dd8602171c4d143dd841a3852029c05307b91f56102907a8f971074566475f8cb21d7a3bac6190caa426c1d5470b8c36041c2368a648e1314940d9854a8e0f1b4469746ff800a1dfa368c6d10df7160c2c48a3a8da32a3c52346c784723a3a362c0470366114a361caad052e2cc235ec2f905d91a6614b8aaa84430884130444f889e1134016468f890e288a2efc9db0bbb16e44d341e3808e078a14acac901a20a522bfc67f107515562ef85550a9d158e02681e28a37125c48a42c5858a2f2a217c0bb019e10ba286c8990eea2622279cd330c6112c632590e288a71f5487c4309829a05d200fc64b003d0b9642a88f28303060411a429f8632302421641e780aa079a14ac0f5085d0886332850a840b23b45f740e38c0e18442b540b381c60c0405989de83a7235419440b3853e264411083010cce0be410286c70e9e15d44d8896513ae261c18384350c9e189c4db81ef0e3a1c84350871f0e221c9c354870d0f961cdc15d82bd03a61af485a851b0a32145c4648327021e322c14a86fb0dfe1a3c37880b300be17742b1429f86120c044de4269890a3b4a102c309060208144de425f82ae43e407880f32079081618084b1138e0c0407189df0cce0bf418089990e9e162c4b2830105f2261c1838301139e0c040ea82bb0e1e42f446489e081c7081407182210922474c2c482fd141908160718205046e0af438c87ad133a42e2110c4b10602271a102c2f909622b840718ab883ff4594279419d972a16e459e40fb9f8240841008fee81c7228c25882fd0602038c08680fb189615fc58640fb89620c2417e830101c63cd4328862101f6263c21a8d2b194e2afc31a81c70a5a14343d289930eae31cc42240fb85fa038c02b8b0c81c7188418380e321721f7467987a50f461eb42d587270e361cec36890b505960c9c34c827101ca07fc69540e3860e1944310810d09620c2418082fd046e312c4d589b30e221c9c36e90b505ca038c484832919b21cdc399813d04be1c7c36582cb23de09c40d682210b421a5c22980fb040a0aea07dc30112b1038e310830713661c9c172893f01f642d4388862f028e1b0c4e282cd0d421c7c3d687370c660c9c072826913960a7c38487070e161b148dc86e30f7628040ce80e3022a00f415d49cb841e0aea4e2c10d025a0b540ac49b3860e188438e87350f4a492c16582cd06520c9c2d580e5156526b64fd85aa933b18841838ceb057a1c3c38c87110e3648243d6873521d60b949258329064e09ac49f80ff028203944e2921288431c3c28390bd084112c6258830113c112c633384b1132208dc56a49978282365a4cac3292482458a363c43f0d8d264618082fd133122e60ea851e8f2b1e5437048a386020be44c348998eea22623cad1cb04bd1dd6183830f1339035e06b8d008beb03cc03b45ef887e11ea297cd0d1a3113d64d988f48613199c41d88a305fa0be418085f5088e12d4264830909ea278c33689cb131226744da86510986121c45c86dd21c61e546e185ef0f8a071c2ba89d9199245b429745e7860e20c227ac2fd060217d4451830913c6312c086899d06020be44e589890ca20af41838621228a1c446a284f519290c2618483011146277a184c2fd060226642f38ea70bce111c25a84c906021dd48ec83090f8a1c4415e810d08ba317c4d6477585f22b822f3c447096a17d4264830b0ee914be29785e6930b111c23e48a38c56199c32082fd05f20c042fa89950b1630bc19584c91072228c4cb8b23141a23340ea8cab1321228e2ba88a30932261457284990eb526164c28b7f12c926163ad898491472f844ee8b4b11452b0e0ea8caa932b18ac223849908f2132466a83ad158626744ca8e2d165526464c684c313212b0e4f0875b130d19f65ce84c317a5036e5618487158901a606d80688beb0c0417c89870cfa0be417e831915ce2cc4187832b088e17d4315847908fe13240968a1a8beb0b542fa904895db04c489c475b860e1d6c3a94ae7860230bc264823715aa278256bcbeb0b6e2f8256ac7530f8a1f1c3e587110e3e1cec15d830b0ede45e4194912d057a16ac0728201156709ac4e2d1df0da119f622383010cce1b1c33e47ef8b6e2caa382c9410b6e251a33ec2fd05aa2acc17e82f906021c143338cd50632312c41d8c19021a27142f085b70fde19f455cc6210922351233ec67d17d91fbe5e78a330fde2f324e2d049208e3ddc27b89c10b6e2712559c7051e163352363c62b0d8e2abe57b847e953718848f4479b86162c6a184c3090f35179e8ec89d28bc317842f34a998b06273a54ac30f0eb92a4e08b811f005921360bc884c849f186c12747d78b0a1f5a36cc6550db11f8e17f87e2819314ac064408b8a56022a115c64b04551ef607887bc8f4346d43d0473f81061cfa1bec40d06f900460128010951b10fc57a44a78ca2129a451c5b71145027e043809e87ff0ffc5a34a7b8cc205c2449c6671075046e2df811a827704f409d40118022224a532c05122ad213606c819c8fef054c20043e5809e0d241f28376866b10343fb42dd81b60b72197c32f06691e360a0878c8db7213436d83930716))) (q (q (ReplayFast.packedGroup 6 0x111631082d70c661eb439d87a30e361e9439387110eee1e9c18082bb057a21240e3810d178611c423a8c5f06aa26e44a085c706e22ca42228911122627be2dc8898888b11143098b9f045207a455b86bc892b128448b862105ae18cc3d287110f461c6c4c984950c9a0cac247862105ae18cc3d1871b0f4a1c4415e8849027a06743b781c311a1125624a848f057a04f43b78b8493270b5c4a7c6210a27144c3194917922e20f624b84a08d3b0aec16b869d0946405c4c9469d93de20f44fe44a189420b5c48b88fd0c4218c43d1871b0f4a1c444a7830b0947188415d869d040243aa250c4a10fbe0b5c31086310f461c6c3d28711156a128a250c7df0941235650388651405128631084a11619234e36690ed02e91bf6090811913f51a4e469894b024204640ef89fa80832c2c5bd400d8c4218c43d28777236626e440385b70f461c6c39387110c9a307465e80410019128e5ce8bcf1255128646a891688b716ec531443d8b722c0a020c5b721721e8c326862117323072006c04118ba14443268621057a073455f8a6d068a03f400686930dfa10f425084a308b626044f6827524bd2ffe1c48e3a97e716e448f4baf898a23425cfc445045244925c3c9cf118625ea5bcc999032e271a227cd59089d0efe17e83be913f008c44f49cb8a46272a3aac0290ea9148e2918b8691d709ac47548a180b2461a1d5c65507550f2e24c83ca8bdb22842f64a4b8c96292a46ec62b11b92196261886480e3162c03840898526022244fc015113d270632890e293270c1c52948ef932623bc0cb89c0925317142a5446d9a0e2de41e3434d8c2a0d34236892885bb01ec16e4a9985ae48ac54c4b998a2232b422a869696c70b5c4684b0590a2452c16c4ae58cca199c12e4acf897e2e7a54ccb95173a29f44198ad285670944159458591fa16144a04a45971616145114a0594fa201456949578cb625ec38c9016921706742438bcb0b722d4a481cbed136122ee3258a448da726c426189c68bd32cb426c86d3117615220adc15d020a056a071c6130c0e446407145a58b4a17a240ec6510c9a27f237dc4351a4518d621f88e31895160e5828307159d15f601484490a2912ce4ab895885af0b5c2be446181a21a6a16bc461003215d42c4858305ae2d8c24b8a3b0b8e220444884b311f9146e2e4881c85af0b5c2308019172e1bea16bc9030b06118430d862f003218d424b8a051732452c28d89171216251c10d862d087e312c5468add060e0b5c18c811906d2404468f81c1005928164a0914b153118d6481863493232f6454e8ae517ba2c8a481cb63092e240c341858308c200642ba8b99009e28144a08baf13212e662c48964972f1484316843f151a2b741b4877496c711843efc0570fbd26463418a8d1322142a481c58908c215d437d8521175e290c4819107142a188450e84911f2d18d62c48b99141a07e44ff44b394ae312a230c6fb0a4211842ba8b0f038e16245cb8d2a88c311842c48a2288c31bec2ba8b6309161bec2ba8621174218d432c8d2b1a8a071c230916d0b8a12ca31ac6350f4a1c4460e85b518fa45b25b1c48b1a56071c8b685b50b8a2fb4653864d13b529ee1f48a7b17592b3681c82bc89672e8431084b30c6a131c3d28b6b14de2d8c3938d45106604348e48acc97db131c4d34be38e1e1c6c8964bdd843607e25edc62111a92f561ad8b5a979f0af43b7813917e52f362e98008977745044194927892e122c4934bb98ca219345294bb3860234fa5c3c367170d2ec65f185b916bd2ebe1b58b86920719344814bad8d06435a5d4c5c721f52e86325864d17d52ce62228b38973f131c5a44b998b1247444f84957898e255a5cbc48b14451a3e3478a34948b19345224a41946a130c5114803a16e27c22bec5890afa2902196c32d10052d2e5a5800696a32d442438b829713070412e4b79863a104c683404582b2056c02290e89697062c3d04b4795ea00b2294c0b304c5149e2948526940b183c50284708a4f183c2938b3994ae11c22b1c25d0ac60982592c5890b0628fa590cc2f14592c660868c71162331fc27e4b0b898a130c59c487d8c964302302ce7110fa1814364904095cf0b648314897897e10d444b82bc95ab0b6442848d5891e2352564c4cb237d230681c88c0958b1a0c1f147698ed243aa55cc301014605c2559c4d90a01214669388510a012a4e31086328c3f186c86b401b8a1e187c00d4a8f817a2c624fbc9f71bbd26466368cec90930af43a3c10d18fd1d161aa87468e170c044c840b5816a0972027c849023a11d4285804f07d21d12001c0030e151dd6001877494cb000c5324a5780062a4a14fc003053d28160018a5690a3000c428489f8006227a129c00304a528060018b7893f7000c61842b180060ac21d5c003075517b600185ec8f2f000c3cb42af80060aba04fc003013d27760018c0893b3000c7c149cb80062e221e8c00307a127160018c9692fb000c4be49b780062812069c00301a500b6001802c888b000c22249b3923a03224d5c32704320a4c6b444b3896633224cec5c917fd20460ea850f1b0a20424c8c5c90146098a4c7d097211612a47a849898b2a152a27fd15909fd113e0018cb5096a08a4227493f8c9e434a1b2c36508dd24de07a9274922b04348f44909a0aa3fbc2ad906491db1a0c17f833e91ab) (ReplayFast.packedGroup 6 0x2282006c00d05ae2ccc08981cf039a258a089c00d022625e40e6c00d0226188416b81cd14c2188416b86330f4a1c440fc41cd8c661e943d187ad0e221c9c38d873b039a1a720fcd0171415073616b86210a3a47a209ec085010633f2089c00d01b6276a081c5f308d1036e31082d70c661e94388809f99b62172006c13d04f6027c0068d3501b604dc16b82cc81b7040c006813d013e34d40e6862104f60b5c31987a50e2204dc089889301b6427a089c4e903f2188416b86330f5a1cec3d1871b217a1e94388864d053212fc92485bb1fc220fc1858113132a25d43b785d509a2352415e42998c4218cc3d6873b0f4642f4545889d177e226c1858113132a25d43a985d5053210f20fcc2d70c4218cc3d6873b0f461c6c85e888914fa2e745ba8b33022625d43a985cf09a2134c89682990161040e006813d013e34d40e6827b026e1284005862105ae18cc3d1871b0f4a07e42dd854d14aa121c08144a18016188416b86330f4a1c9c502409f839a027c31082d70c662e1c3d244958a6629f20fcc62105ae18cc3d287270c9a28144328ae1100a2a5a04fc09f039a07e431087790916264204fc64d039a31c416b800d11a207e425f813d013e03245d541f9827a0734006914b0c422e2c0648a98839b0b5c09e813704f607e40068d35039a0b364d886210c661eb439d87a30e3642f43d28711057a043c3fe89e10616044c4ca89750ede17542e9803e83f3073416b81f9129e26c20fcc1cd05ae1f34310864d2492273c31086330f4619345cc41038e4e0c1c4f68bf502f21c9c31089ed03f20b3408184350f691176042808304c510f60bf8bcc868b1c8c2ce8af084f70b5c13d83450c4218cc3d287110f6225b21dcc8e515b90d1613d813d068a452c16b8b0d0c42116c3269249065612fc58b4345827a452c13d82d708b6193431086330f4a1c441a28865094229721a2c6210c661e94388845b0c9a128452c427b9332073600682d7022b18843a391e8813f111c25c809f15fd036e59684d907721412006c0db0c9a0b5c7ff800d11a2264c481400d81b63ffc006864d0c4204f409b82d72296073408a92490f7612fc1958b48839b003409e914b01b63ffc326862105ae03fc421924881ff188416b8893165a136428283b9122a05d206dc2d70c9a036c4c989030bba234206dc62101b60b5c31987ad0e761e8c85e800d09d204f409b914b022a1eec5b5830b12ea1d4c08989950baa174c439887701fd045631082d70c661eb439d87a3217a13a4326819d065623440e1830b12ea1d4c08989950baa174c0bf8889110a167a07fc0e50929036e06d85c71326003416b862f0d52210c26c84470a0a257c2ca85e881b7264c16b86210c661e943bb8b0d16462dc45814041821a188416b91e8801b193416b800d01fe01044c98b51133e2342020c0ff001a188409e82d70016452c02086330f4a1c9c08a81cd0f76036c53441cd94ee20141a241158c4218cc3d28727090e045453380db900a036a07fc0ff001a193416b8993133e242c46840ff827a452c006813705ae03fc0e6848b0c420b5c31987a70c5e2cdc2dc889904f62dba0e6c2d7027a04dc006914b01fe188431987a50c9a18bc243827b0396067436e41158c9a16e45d740ff8c4218cc3d287110c9a03fc64988d1039a0af422e8b7a81ff19342438e5f11a207345854041801a04f48a5862105ae193431988530f4a121c33b88c4801b0454006864d0c420b5c3ef899f100e30943dd85bb12dd003609e914b022a002c21e90b90f4a1c44326813705ae00342958041057a20f485c87a50e4e16ec5c18a4f060e27b45fa81f919e610d488740418c9a16e43dd88d1098a03fc568400d85ae1a440068040822b045431087df133e128a08ac2d7027a452c2d088d50f762ccc0e385c70c9a1884317827b08761e3c612811516ce2d2246ac2d70c9a067441ec43b11a1168609e914b016610f485c87ad0e761e94393871105ae01040068b33057a071c08685a10b6a2ca22d0d1c90b4100363dd864d0c4221940068b4e8f7719343dd40418c9a397c468800d008110f621e898b0c9a188416b883c887b04f48a5864d0c420b5c31887a510a610f4462c6dd10ca131c57e427b8b8e02cc30c865304f5214e3268b0915f216e42629248907b10f4612480785ae2e0c92445a18b6e16e456341f98c4207e42d088c48f7716e426388d08b3f03943df45598c5e1652251c64d0bba30720ecc04317e209920d5c595110104562cf82d520b503fe59986210c661e9438882bd007a1e8c38d872717ba0c1c4f681f909460b3407f81ab03b2156408a47b1a02e2552354c6210c9a10f492444af8b8a45842a844a18c42405c46a449582fe1efa09ec13d107a251a222c6210c9a492209ec83d132604f4310864d09420b5c31987a50e2224ac1b685bb11a2117415e434580162b4209ec345094204f44c9862f095d073631086330f4a1c4415e8b330f461c6c53681cc827b0d1425082d71326111424786210c661e8c38d91e9027a1dbc4da4445891e26321a2c2d70942245c24a84450c4218cc3d28711057a212442987a70c9a0cac1a2845d17e623421a2c919033a226449141cd807a18cc3d288070c9a144462e8cad039a1aa407e83450f621eea429c6210c661e94388864d0c5e0af442488530b72234422e84c51249)) (q (ReplayFast.packedGroup 6 0x34463347eb83de25da3f3c2091c551f96142827f04b515461b58550882f105c2b9427180ba09c23f1ca3b052e2a721f9c3f3084d09c60d682710d291f5e7b687768f4f220401681dd13951e3e1b88b608eef171c29281db0a9d14ce88685328a7b08fc80643758a7a0dd222dc45b16551da65e884c317351d1e0ea8c328e172c6c2618b0c8cef075c0ea89f0830308d40c082411dd917ce0eb81d511f111ce33b85f28243048402984728bdb2f442628b68888311045e845338382201a23ac0f307e90076114801c87cf184c57a437980920de2122c7111599045600d800c81170c040b8401b85ae17b42e081150035013e1f38a7a803718bc00d86830116170430d85ed1366013c16c82448037022c2e0852b001631c423a8a9306aa1e943bb89b90a72230c29981d50036294a23ac08b08ea043454d44958c021f92045c5c10bda022c0518cec8117022c24584948117170431b87a50f46022c41c88c30a5631c43108a5514fa2a945cc8cf68bdb17b407f44b380561f9a00dd1630f461c6c3d287270c3a0c3c259801b0ed20b8a346c68d02dd1bf60f080fe8de7143c6c245c185ae1702259c511096618ca2e0c5c11666075452445338a662aa22e0c6f30b6e1702379d1630f4a1c448ea8a428c63177c2f6c1c716650c0e05983028bbf03fc00644438af61bca0fcc4bd03f10d9622183648b7b193c56d43cb879e0f2a289c1cf153903fe16b80fe896732b43d287a306aa27a207fc4b301fe144c58a8a488a2716f45b544b381fe036c5f040ff81b612cc27e85df0a2603fc2f645df89fa2f1407f8b5a8a271f5c51a44b38966177c8b187a50c9618c437e85130bd91bf63eb8a228c63036c27e8b5b1116131c5c54513898e144a2f6c7d71429170630e89650fd6276a289c5bd0db912ce30e80db0a26273c27e8b150966222a241c4c90905167654882ba8aab2f842998aac890f1c2c3a3444585fe2c1a166c301059907c60f888d51bf10dd630786fd08e50d2e094815c8677041c2aa427b8f1e001a122c68305fe0cea07fc4c51115036e06d80ff048a188416b8cdf069509161228445001a03fc13d883905ae188406d834b8386289c924427b8b8e1f8c18088ab108a014c13d8375069617b2122c44501fe036c16b86211ffe002c40e9249038728d42628a1481ff111407f85c7001a1f8c280859d086103fe07f80db0c420b5c31987a50e220af40868c4b0c4218cc3d385c11226091444540db890e070c06d82d70c4218cc3d3849110b9036e243844505ae036c318485d97962e8c4f78b528387070c31082d7122a317a318c6210c621e9c492800b17723ffc54b8d1514dd121e222800d0bbe070e22280db0385072e086885c8387121c0e189030395070e243800d05ae219480b870f0e321d843d6850122c613240e148658a0213247ff8aa514de29f4545824507622282243c2d701fe219480b84871249219607f89031ffe188416b8bb914fa219454b40ff81fe11120e1cb6b173a070c5f586fb177d240e222800b001a195430c8bad00160bfc671804b18da10c2243c7190f5a458c24345df8c5e2c12222c5df1326240c4ed82d7088924963108c87202d1ad67e08e39041a408206bc6b501ad24660218bf104b5037613c80dc922f3eec7f382012039244e50c8899145d24460e78b32921b1a0c583490b84163f8a478ca97098629f234cc699148d16862d08a4291ab07c470782011c4d1a6634c8b2e895f0d9c25743e384fe0f8a159c04d05651a7e46a869e83973ffc0e5883916c523964df84c1135117064f885c11429235625e84c5142123165f485b717bd228621a893e9137060476b489392e212fc4b9488595c2130c569483d96022e8c25f8b808f371e6c41e48739336065c4e44853984644723dac7b51555210e187830b156121060688c048fe72e743f98b94907b2b8c1838b1e8cf3189433c8a090f8d20ee2de8b68900f2ddc12e47d58b1a15dc3ea45ad900e20ec5c6432186420c2c2d6483b86b60d7c5ae480786ba0d7c59f45858b0a2532402c67f0c851fe68398e45071e41ba3e6d27905dd121e5ce848717a51eee0a58f7e8f6b16fc5ef47b197aa2e2a3a3cb7b06b62d3a385c35d06be2cda268c6530cbe001c57d84d08bbb165c2ee46a982f20eca2eec6d106811676207842a8ae314540148a36873b25041af892a870f12a4733429d8bba16741d4839d0746393a13bc38704ee15c414e469d83de23c233bd1c51df20e2477e45f3a38236b22f4cd9d0402367a2eec59d0bba0e7c1cb8e6c8bbb39541d2909086db0db453f848d121916862db8a3a8b3b16742d08399073639c22d0ce69074242a21f0c84120f10bae17583e0867f1f3c19f459f9c1e0e1470643e1a0aa0f8471c459da12a42341d38e5087bb0f748d48dff040e3ed21eecfe307ba3e920f2c54503c915362a68e130716383a2a6c393074a3fea251c4a31c29147670a8ffd071e4002268c3f50791128e7fc83891ff90a3e1479220853b09dc14e44a18a1212941c184aa85d70bac71b846d871638d2175c39305d511a61b58426867f0cfc8274441883a2da221ec0d1240d0cfe71c838920a90cee19f833b23460a045894349887e312c31588e2859b194c69f4245959e091214cc95b097e256213dc44108da0d2425c41f9898226820e6c83b0e1609f43fc4113841a) (q (ReplayFast.packedGroup 6 0xcac51643d385fe04dc14885010bea103c270879f18de091c4d143cd8d0604dc59a88510f3e0b64315918c876f0edc51183d30ea613ec3e243b7876e065c1e68a3487a713241db8197146a0c8c31281370a0e312c56e867f0a0a04341698a470bde45946a29279029622d21dbc3d3076e28d21e9c30b079a288c625810d0e250f361958a2d026e12fc1e6846b148d0f361918ca2876f0edc51181af0992132c18e8a2c876f0c2c3128451146a00140cb84890b6613242658b20876b1eac523848f21710ece32980171105000632e80008407145c10143af8b72344a1c6c6c314910d9e29187a686a7201c4fc4347928212345c543438d9a01dc45b84748627330413143118d021e6a186c94b01b50bde2d78f0485db0a148b7825c85c304e44d6429980a22a1a141c14905050a26449891105310a0e8249045072638c213ac619183d09c66728a3f039e2a820edc5f303b5092e33785ff05d909261b28b4681430be41328ae5014208a4016424782e2012c034c0ef00d1088e30c8ba883d70bdc113831305e1076e48281cf11f5062e0ed818b03d628ec4888a9c83d7076c0c586771665076e16b818b85561a640f0818305aa3ec20c2cdcd1e7e081c7a041799db63bbc1068da282ef05dc0bc8e77041a3f520bcc213041e380a0bbd0431c5e08447dc416982923dda0afce150fce39c2057c0bd05062d62034c3eb0eca31b2033c0691fde019c70480af22ca3fa2057c0af1fdd03a607283fc81bb1e5442640af870a3faa055cbe3057901a67f68fef07163faa033c3931fd500a66298c510cdd0016014806900ce086c0028aa7052e2902034c6d3005208dc0058884800b1c2c00282d7005201a447f8d2b039e02aa034c6d3005208dc0058005110a19f45dd9162800b00143b486d3107a194c30c82ff0d020c4421d4005800a00a411b86d3001622140338029043620f403487150e4a326c4c040ab9466130c5104069997a00a2033cb9509862f2a01dc30705c500a6478843b15721b4a002cb8b09862f12000c6090fb2171c0008549000a0fa4021850906820e8c2ae40058cc2001487c8bf1017a05a4130400586822d2c1ef84ab071a1422000c655079e171c11b80050fa200040ed82470a8a092c3c4828907ea019c33884ab23ba12941d98429076a1744204803b015e01a2000c655000a1f4424f86610ca6183430486010c160f3c2e382370c2a0d9c0ec83b307ee101c02e802904ca0ed40c5803907be22f400085090ba2061406e40298caa1f44203805d010a194c1e782371032026c1f48249000e1354284842907f203a4100826b005217444be84ab0b360d1c1db8185044500a61ff8a2d02be27fa002c6090fb219843298ab90b8e001413180ab044a20645f8818a800b198430486010b8e15144578029000a09845fc83f522e6103407a86710ba212ac06989370766104414084070ae60ebc2ad82e11595001655c8237000a151402184a0800b47cc8c88671000e0ecc208842907aa1354917817901ca174400285a9080a09c420340298b8e15144578ab9093e194c1e780cd0176033c0bb81eb00521e043bf83cd23e6064455e83ef0ce248bc252841108520f541e9859b09aa174437f84d70686039402d9289044507ae06685c70a8a22bc30487d915721984300860b118609d48f9830d03d60cf490f89e4861b1824305919106a507ae2a291f3019e02ec06688af0caa142c0f586c9157a1b641d9841108520ebc2cd850907aa0c9418646d9817604cc62a46c9a1ea07ae300860b03d509d62a28661079e171c13083f522e619c42e883b5095612941d9841100be102401d82750ee20f521f3c36505f2448c1f389d88d5308a406442e398fe043415e870f0e22482439a89ab05c5040e3978102878b192c74b433587be0f1419a87fb06e6213c5fd8c5e8c2b18642a7865f0c29119e088875f08cd0a3e3fc828f10391536800903d040e39a20c0c1811135147600a8a84877701fc4dd428f874a0e4c83641ad8a9a14720c1c9f3147a073c54f4017802e134432a80290056060c14783bb000d060e00b84d1005200ac0c183bb0315060e00b84d10306101c2e8827900ba195401584290d92001c26a8789080a104436c83d5240606b42d491670d5208dc34a46c9802e00a401583bb8f2e12ac25283850ab9060e00b84d10ca600a4015926b0d9220bc34d841108520eec1d7800701a20a348e387970792174425584a1094a0ecc1e7805f08122d040c191ad0769134632a804321f202fc079917109a112be31784af01b5237e0c889c48ebb237c15e46b98b161ae2084c625059604243ae4831861620c248ac1ef0dcf405c14b86e69227162c5354903838e03fa47cc92901b523ae3f18b2291ab2a2c14b8a2c918707740ed802c85eb277417a46ab8d56230c109820b1fbd230e71182091c1522ae30a853f0d4d07d633283f4835306a4475820103e90c6e4f3831b039e297a256c47f0902111c88d427d84c6099413e84ac87a3199c33282ab250e0f44131447d8c4a45e492c84c90e6e340c23e48a18b162c3a445ca1f14f11f4e16b87d290cb0c64003485d83ae2752422c619062105162bd850f0ac1050e0838c9e827705140a188450276051c6da48458286265c6cd47298e523c7c1cb8f1a8e5305047b983971edd1a8e3518728903b38fc1c58e42900f) (ReplayFast.packedGroup 6 0x50c0cf801307fa067c6628337077a1a0432082d1026a033407685911a7e0ab2009c0ed198a0b443158127077a1a0430b801316e602942e48ae8819f18ac34086410b223314168862b024e050c1de81dd07560cc419b861707b6171c15382a504c608bc28a833d087e033c10f869d0276063c282895d04d21f0a117c0271472042c11743db998a0b44315812702860ef40ee86810c82185c8dd833d04c214ec42c43ab998a1ffc168862b024e15f434086410c2e164429f8261118646ec19ec13507f9098622583da83bb3314168862b024e050c0cf81dd090211e430983e283bb3314340862b0c82100c1688127083607743cc8a2907f90776340862b0c8214fc2a28cc505a215f430b80b319f21ddc0ee8261067a0eac3f8441b8d0218ac87344038a8616421fec13b0d390f8e30b862b0d02190466282d1024e0ef41ce843f035a112c23b813524360cf4201842f0db50e764558514835b15144bf4143855222dc03b807510be17d405d8013026a1a741fe82011d9a3b840a08ec2812b01a404a8cc505a222dc31581271b3e3bac1c98ee6812b331416880950835049e1ff8124812b43b42fa845080d301a4340862b0c82162c17f80950a0210c426f846b0a02138466282ff05a2234c21886810c5619042ba8617009e2ae456e81e1035a01ac0cb81430f3e0d1c0ea89f6812b1a0431586410b1615d417f8cc505a2185c04a839d15ba0d541f1812712810f8e30b862b0c8215d41ce806b0286124c5e28ac317950e760d6806b04d2050e469843b028604fc0f08a9d039e37fa0d6c941073a049e38288b8812b1a0431586410b16331416888dd084e0dcc04a8127123e0ad44954127884e18ac320858b11ba124c0d68b8b167a107409341ad89260dcc15a8b5b03aa22c42334095927a2f145c0848704d20754233406980d233141688095069225145c88b5f091a0d6c08884c71b250256340862b0c820bfc2c880950c1621120a1c8d3087604fc0f086771bfd049e31586410b160f3c1ae88dd084e0dcc84640698aa6331416886810c5619042c88127012a238c034409585fe1a044228653088901a6662862b05a201a43aa851480d311d403486170aa618ac23a8a0f198a0b4404a41278aa63314340862b0c82164417f860b108a112c309860f05a20d2430b81ad02860d340938ce30a9d06b63408cc50aa606b431586410b220bfc305884505a20254034c0690a0106b652683e280d3137c034409582da1b340d6406985fe10c44d188870856025403444758c1611120d6c42703de06b2235c42b01de05c2228cee91dce0e0c7724445998a180417f82d10ae2001c346847e8877234c2ae4407880e479426844299dba3b841cb8ede8837128c2cf839f07263fda00bc0170efd067e0cf85e9041a081c76a4185830a37441008dce882f03141298416882305940e1440d9e2a156c7984405852e2a5a1ffc43f11c50ff63948f751e4204e477a43f9989a0c2c8bc820102110f0608885f0860f143c8ea81d50af634f2160cda71df20e9477d410383aa0b0443381030e2d09a6249848d170108f62f581c2825b291c020c0410259070e4b2803b8076290c50e8a490c9600c40e189070259047601d8031038604b40868651144e451201dc12d021a00c451a826913fe00ec47e82bd0e1e1c6490487ad21be291c2f38a0d05fe0474511823d061e292211ec031146a04b408688fd0bce2834521868107f21ebc4f88add0a3622dc2ae411d807623f40188a3504d204b408682bd0e321eb486f8a470c2e130c1fe89ff078228b4329813f13e21c3c9048a431066292201dc031146a04b40868269023a288c4fa8a47000a27fc32882bd0e1e1c4490487350dd22834183803b216a4514193823d13e10ff613489ff0ca204b40868681141a00ec401914487f300c42498a3484d304b40868031146a09a45068a49057a0c2c38790bd0ea623242648b2084d300c441382fb0caa04ac5238a4907f21a3c1348c3687f300c4413865505f604ac523812d146a047447e88bf04d31e943888cdb025b312c0968a47001a25940cbc2ff02dd04b64b28a49032e1ba45068031146a288c2428005025a09a451684cb035d09a63748a0d0f7206ba096ca49006228d43748a0d0c56206c40b819503320c2c1348a2d088e47244ff83190eb611f426484bb09de2614213837d025a00ec7578749048227c2134c30b0c4a132c4098ac9189a45e4084841b048622920cbca23006228d42428617000a23f40888269032e28344b2868114920fe42978a2c87f3192c22285b5228909a647e8a23022200c41348a3487eb130437d43118cfe0c42074c17d01d10fbe2df885c87af1a1c3f243b589820ed21e9c4bf15b10f3629088a0822701843ea40338066044a1dbc15319e10ed62dc83d683cb01540f2403194920ed450683b7061613a40068a47129213243a99179143606bc3e2817b01ca1c44454803105790ed64b283b522960f321dac3b512c90f36511845107a6291c37483cd11f90f56168885087a725941e98a4305fe1a0c26384bf142a28b43298a49108a18743bc8a3a876b0ed447e43d387a622ec3e98a48879b0ed409283cc87a716841e9822310050f4e5218803000228721e6cc4b1446215415e87170e5e2acc516848d1a310ed617f816f021a0f3451183d3148e0ed4247872f1a32))))) (q (q (q (ReplayFast.packedGroup 6 0x20d404086c71d41087e0f781c282b7056c1a541e3800a0b5c63888d083bb094407f41cd9896249a0dbc5bb12f506b63178ae68313062408e415f92ea1d4c205830b0e761c64350832706520aec89680e502fe02c203fc07f02bd04660be826d01d21b8c08c40039122295c29285490006152a0d5c001044505ce30c833a829712445c0403180621b3a019c0310065050e01887be801300c4004413b80620962058c031016100fe018803e824300c4889411d8062324208dc0310d8104660188740822700c4937410b80621cf2083c0312311033e82685451f7d02be3e58ae0814b41445ff905880d31a1c034409b8b8e000413d408b91aa2c5a044c2fb1345020e11d82411f59020641a8089047e3ec203fc07f040e084c803407f9216410203ec3510ae501ee82c807b01e6417c1c5906280f741645da9051070a418a020c16903c500c6018804106460032020c0310082188431982d70061010643580410062006c45940418f4a1c44018807b107e405c020407b80620aec0e380db15721ff203bc1250c362a0a018c7fd11b601dc018807d00f6002a03ec07b107e216c04088e110d601f403f82e70e4e1cd441b811c81030204185830f1095020603d884710c201f403f8703104901ee045807b00fa0204453886b11c222743b984cb0f9101ee05188a710d621dc470841d0616020c04b809d00fa020403f8f551e923d34143807b089e104c0c882b081070df466a407b898a01f4040807b00fe21ac47088cb10b616e462d83d90e5a1caa018c0310602127c33f81ad010500c624f80770cfe00c44d1826714d6026c42285410afe2b7443b84c7098221ea04dca6b0aea00c44d182670cfe01ec03f809b079e131c46e887f105a0d7408d409b90ee19fc30b88b3136620fc04d885a80630bec4a484c900fa01fc018882b1052211c312867a806301f403f8031109621845d2880a813701f403f803185d2073c01840838c2e268c09f82671112131c43b40778026236a01ac55b0351007e03b850500ee007c69a8add001a0da45468c4b004a02cc43789c30bde00d43cf814f019e27641414077803e02cc69a8add0772401404283690b8e2a34012861b09921384878800d11ca22b446780b300ee033c4ec8bef0dba1f1409d4077801a020c1c0829f13b20524147401f803e0ee42e48add00ee0f941ef81730a0901de00f8c4b00ee029427080b3151a0d94041829f07ce137c04d80d315ba0fa4042851b0b9200340a48113015e149c16d8787209238c41d29046815f18b4625861b020e06dc89080ae814b007c56e83e90a0901de042801f0b9202cc30d83f121e2003403b40858caa219203bca8d15ba02cc2f785070d16197403b80850182030c6cc802080ef007c1b285c9087e186c124812b06320524089862d221a042a00fc2d51896009403b8add1e12007c0068a17165a0292067c0b31082126c36b842b138a2bac11040a58f0a2394483401f9896009421f80a5019e003475889e313a226a400f8be4819f34dc0a6842705d501de03b8f7b1ef20e2c7be40779ef2109c6258f7d006a0e4c6f240358802053407988790855009621f8471004a02cc8a5843f024208940d6803505b600344a6831902924124718814b028500d6012843f08de02cc8a58121044a077408c81ad0c360efc03b83650b5e0da4316858d006a270c10f8427026a21e203bc0251a4e20e421f846f03ba046408681ad0c3601dc53281cd05ee088c06d8095019d01de316843f0166048408c8d27005a11bc0d68ab903561fea012c43f023206b40598121229608bc1df80251a4e04aa012c43f08de452c0908225023200941b485150c0e18b43e680770b1a12042078034845f02cc28a860708ca1b5c21641b7816610fc30d862d049e0ae40db8b88844b3154075817083bb452c21f860111c506b68a58348833f1a1445140a5814a1704477418f8166146c69f88dc830307bc5e4417785b2417a0b4d27b04c9050e18c816882772a54579412b805a2774179412790be0d02085c1c10a51033e2f69144814f164432240a590e623d200ec01d001502564678ab920e101de15782ee80d70c5413f817680d30a1413f825c8027070c0098069198a0b4404a80a500d60aa445b807721da01d442f85f5017a0054214869b08a2080477a8ef1072e3bca035c629014e463405286810c5219042c58cc505a20494067806b068e36ba067ccc505a21a0431486410b162502053c0a50d0218a4320858b198a0b440538125077a033c4ce81e1128201ac0aa8d9c819f162c1b980cf084e1ec416040cf8c52162c30b80cf077a28a426f826108e61a9c215856501ea067a067c505138604d4225881e814f2bdc66240a58d0218a4320858b198a0b440868c4b135d02560098069198a0b4431486810c8218d404a857506be2dfc5ca4095998a0b4447981d513621234233404d8c921dac52686bc802701a40098cc505a2043462582e4802701a466282d1002619240fd868703fa09fc00a80270a3a02f40668075026a01341eb8181027623a2026c0a5014e02cc11240138d0218ac3208069198a0b4430b8095024e050c1de80cf0026100c026851508fe042c1ce404d809a3314168862b024e0ef434086410c2e184c21f81ad02560bf4410847282573314168862b024e0ef40954013819e3314168862b024e) (ReplayFast.packedGroup 6 0xbf40ba825701fd021601f82d700ae2ae434182fd010a04340ba86ef03ba2b14182843d10ea13242814085807e0b5c02b91630f4a1c4455c807b92060afa02bc01b17c100fe00d89d305ae006c4e691630f4a1e8c85e863100521c9c30e868305fa1724039890d130600243918a95061e2bc42d384a6807718bc022803f026e010c53a807b02a200ea022c1530da2165c03d403f8036124401f810d02a6053402284311462162454d403f9896122c00d8b8a80770c8c75e8f3d1e0e3e7401b80d902f6003c0cd82370dbe1bf435782628013002400980de80132c5c063803f00762efc00489bd0116021402b914b024a08ba02bc03b177e00fc045808500ae0022063c03f01be00ec5df80090cfe022c042805780ae0012045c5bf151500fe06f803b177e00244de808b0196031c01f830b026e13a44a4842109920aec8ea81af22f2286c08480e5115246ac59d40cb8116037c01d8bbf0616189400489bd0a1e094406380cb129210848a584c9057a292c22b8b748197001461490dd0d3d031e33f803e811700ec5df808501ae00ea042c64b0195015e8a589bc807f452c002403b937a00248a58bbf1756015c00280850616002409b8323137a2dd4242803b0dd62a2c55c87d71692109c436835b007e0ad48398d93093620bc0878bb52002046c7348207064d02165d1805781be0c8c4de894900ae1324045917880af2ae414887dd018e0212004cbbf022213a400489350222015c5df411182222efc06f8ba30cfe10842764111830604445ba418380122efa088c0df0cfe24d40888bbe824b108465e41218616428a088c4211569015e02b8830807f107426284fe807b1bac0e14009800a0c2c0048111124600f438e87350f8a1dbc896832706521d4c13584cd09e200fc08080f91a1900f6185864b137a1c4436e82bb057a00f4086810f02360c9c121890118fe246c2dc8932823706640ca87370e661ce438f90bd0e861dbc89689750ea61e3427c8279023900f615e810f057600f40e385b50fc20c2c31280df035e074c19484cf169a1cdc38f876f006210dc115852d0a3224bc5398930822320c40888b7480130c2c4468b81125a2ad4088870f0e2202ac85e873512ea1d4c193832904f205fc20580e5001103f6205818881bf2ef40068bbd00362ef45df82d722c61e943888bab01be26f45de8ab901b6071c5df82d71875035e2db8bb6819703f40af407380522472031c6f10dda046c090805d059101560bf81068053186430b8b450da2035c02a80290fee018c33586630cd201ca014c02900c6186430b8b451b4a15dc6ae838b1add018e014806300aa18642fd85f70cd6185c33480cb0b1e070c2b986c5198e0a140e781d504ba2a72065c6171ae618642bb802900c634446b980550bf617dc2b586c5198e083c0e1402980aa035c0c1802901ae015403186190cd6185c30d866910be1b34469826509ea049412c402980522d0c26485cd0c32239c0ed80cb1649076e01488e700aa018c30c86171a2235cc2c980431576154c2b38c41198e06a4670402981ae015430c866b0cc6185c33481db02a6313c245820b0b2e00a2105c6190c3629120edc0550cd2217c1a185de8307054447b412580aa186c0a98124822b16ac606876281af186430b85970c2e186438340558c2e04b402a86190c2e04540ed8c010306035a0edc6190c2e084c103859719cd0456031861900aa185c66881830b2e345a02ac0630c3219ac30b866900aa163c2bb86491842345c0ed81151996097410689f0822b018c30c866b0cd206cc08a41db8c3208dc0f080631a2e332c11c8cfe82c319dc28940d78b2e308202ac0d700aa05842b38b6482c318642fd85f70c2e165c2b440d780c61864335866902c2018c06b8c070c2e32dc108812c81af076c10980d683b7018c30c866b0cd2070c107816117f9035e30b812c80ab099c02a86190c2e165c6108ccb1ae6018c30c866b0c2e186c334839f0726350c684837307d208341e782651872090406b813706d901ce473802880ab0154039418380c6082c1048c0682c306cc14281158ac60782039cb4504ce308408a807280ab015403186190cd6186c33481e10966302c1bd83e902d104561d4839f1a9901ce6a383a11ae5018e0ed861900c6078403981150c2e186c0b081830036092c445416182c232ea133c6190c2e1b42125c6190c2e165c368848b1ae5076e30c806303c201cc30b861b05b232ec0c181db0036222c2478d2880c701cc15286190c2e165c36881150bf617dc2b78063245a1ef45b241618bfa34dc0a7856c80e7058413386690cd604542fd85fd050201cc40089510ea2257a0b0c807022a185c16a8d1d0bf619ac2fc86630cd200340a4824b050a05844a84267a50e185c16a861903c232ec18d8aeb04e20c2c68e4263879e1d8a08ac6190c2e163c30c86170aee045430b8061040a35e2130cbd90b9e2f8208ac2d700c235e41308619022a2f5a130c61904c2173c08a8be084c3186408a8bd884b3060c624415f8dba196c3e2815e827316fc73240fd8cb61c6436e87c50e3a188c28790cf12ea0af4185876f0f220f1407e85d90bae04e401f40898caa0222128c659060d08fe0ea91a4846700145b1409b83561a0c1668bb3158a0acc04d414b8916052a117c23314f908964088657060d08862068f388103)) (q (ReplayFast.packedGroup 6 0x1ecc89d86f90b62086415d81c705e2497405a41658c9a080c2608c2681a705940d18623097e21f203ec2fb058e0bc2029c08d002204bc04a82fb0caa014c69f84c90d0a094412a804b02e2025c069822704164474178812b0c26181c56f828b04b20eb403e81e31c5a05d2046c00f011a014c0f583bf048f091c12582b084230d6c1e9876707690236012800f1572023431681e303820184108408d95721f5c55c800f03ba02340f1812f04c20d5413d426183ba109c097819b02960ec41ad908704fe11841304211884e07742a9859504d242ba046c5530382003c0978ab9012a066c0ba83b104220234716427f87620f2c8438261082a01f213dc19b07620ed43a6876102ea060c3f6814a84e332640a5405385f609740568009010e183c1a785c70256230c029854e849f0b8c0d641cd91b2054a0cbc197002606220cbc10d032d038e73983871bb9023e754901f04823efa00cc57504e200643148a2b08d2023c2078575003209c43148a2b085e0cd4111408f8aea006413886291456191421f8c4b08f610bc047401980320dc436840198da20dac4e1827b003245940e68501081e10ac05e80e3136e03bc3d083b281c71b441b581cd04f61404207842b017a09c42908575049e2fdc07141cd85aa1b441b5835322ca0da413d80190aea064c59c8881039a40841d48e2084f711a436842798c3e0b6a138c27108d209a40e1858717ad09c6138867f0026141c264826903862f9c1fc8b2684e3078c134c5810385064e0c9826704d238e41ca905484d3064c13383a9072238d2133c647040e099c0c98e3b0f76418a133d05f20c60e2c82c4199897a13040cc42638932139a130c4990791002625a800884bb12dc00442598972002212bc3c30011095626d800884a31374004424b89c60022123c4e50011091626c800884871134004423b888e002211cc653001108ce33f88dc845f19b412340d981b20b82115c62d10ad082e17d820a84473354273403180b600c2019c0e10065038e30680e28427003c00f42118a2e188c3258203086a1d2c3c540838422020c74e82391d45020e041853c84233eb4748823b1f650836021830911a5082e15b911c801b00345ef4207801a2532102c00d0bd9078e0068be483bf00344f941dd801a11020edc00d107507660068a16839f00343da41cd801a1a620e0c00d040905260068148837f003446241b7801a235a0d6c00d165d068e0068b3e833700345b44199801a2d520cac00d12cd062600689de830700345e84175801a2fba0b2c00d16d9054e0068af2829700345cd40c9801a03246b68bde827f243c0694095801a0252097c00d17d104660068aaa815b31ec004409b84c22f5a01dc0e504de00ea046c4cb1701022e07281188083010c339804080db2a8c14b8b26801b00340e382d71665013e18e80088073210c2c1402f972607bc512400f8026003c17f88d319da0b64476806f04aa022a007c3d52296026c55c802f001e16b2017c09b22962ae41b9868307aa04dc274823705fe0c8c36885971f1e353c056808b0dc21b7c34486af009e221c75a80d9011a00e40178fc7076e3952027cd4f0086013c12a8e551f8e01b4819409b8b8e088c55c80df19da026c04b843d085643ca092c7eb052e266208dcdd509523932014c0290a650446014834c81c700a4071410f80522eb2083c02914c903fe01489a481bf00a444a40658052019206dc0291501035e0148b1c819700a450740c780522d5a051c0291825022e01490fa810b00a40df407b8052446202bc0290381013e0148256808b00a4886403f805219ba006c00f01b600fc006830d0aa2077c1ba400d801e00fc16b8045029618dc3d2800d05fe0912022c029001a036c2e28bad0c161804304860d0c2a013c218403f801e036c01f89210ab2154201fc00f01b60114245862f0b8a2d841aa82d7095e0dbc01f89db0c6e1e943ab812f0012015c00281a308c610cc326848b0c6e1e94393800f0a4208cc4f083450c5a1dd44c3405781b60b5c24586370f4a1c4400681ab0386405c4bd4045838600a400782d7095e18bc06d85c516c20dbc4ed864d0c4218cc3d287270e2200345ce901714fa06ac17e81d9000208cc1a28ad314020cbc19682ed0bd500fe4ed803f001e036c3178595001a0bf42e281ab02960b5c5b0889f03f623e430481c3008a09945f88604808b0bf402181650a620ce469f403f85ae188431987a50c9a06dc36e800506560a2201dc40b0285006e0728106801f0034007803b003600fc4a18bdb171d00fe00d892721721e94388803f05fe0b5c460403f935e0af201dc00f003618bc3ef8497039a04342c28a9a801f006c4e7914b001e00fc31786d100761774014855505fe2a6c0868175008a2eb41f58430808b192c0f1403f8dfa003e007801b139d003e01f801b001e2f1c51f90bb0f4a1c444248a3f178e1624248862101fe071c279400f807e006c317800f01fe011416c893910be00941b984270fd101168a5803f001e0dcc31786d1084e165c01d829c801f00a401f8237064618bc2e480a300ae04dc5be8c7f0296011436885970bba04fc00788590666053c6b4828507c1003e71d8ead1efe00bc3e0800e80af00fc00d862f12721b442cb81ac807f00fc55c82d700ae458c3d28711010a022c086807a811700a432a8ab90d06) (q (ReplayFast.packedGroup 6 0x3e00780110032007c1d0807d1bb1007e84384a91e9d00661d383990235004600883a70732394a008ce6b0742423a007c0e3131e0e6c00c400d801a003c71f839f20dd003e1c283891c8900368358e3d0726419a003c003003e0624028801102a6001c0028ab90ca2012a003c0110296003c0cb8683001a06ac2e2811901be054c0c482ff108a140489a90d9025e125430682390436225c3ae8355060a137c30a800722ce1eda006c00d001e065c0a58501048a0d7c44b40118022003c17e814b0336131c02881750c96196c38c8acd031100460a5819b098e01440ba864b0095003e0c4806b001e0042035c14b029201ac0d6803d023101ae0a4815300a2093c0cd84c703962362028c0950311012e36a913b0232405c0e1402980060012012c56303662b9200fc011001e0622008c00302960624008801f00160084097864d0b8a199404a84bf0dca1cc428384c907ea066a010c23b048a002200bc62503a5000e00180170da2000c0108025031100860018017039e1dec00681df0a3d00667ac90ad0952428200bcc4b1a6a2b740148003002e00842a28547003e012c02884690032064c3d4812704f101460bb90ed05b238dc1d4905c8097000c20c81dd08620b6c18c814904ce0e8c8244029804200a400b82988053000c00b82070042014421f802501661adc03990ed05b201bc13a81e30b2a09a405282670051005e00180168043000c01081888053109c0ee806a8043000c04a802900421a4c086804a80d73c9c82e81411ef500868a5800315aa000c010914b0052081c18c82db029243b403c4029804a002c10e8003003e2b742a0914b172e078c16c826904cd008600180211a6a00a4012914b003e02343cf402180d60084316802922960ffa035c06b0cda000c3c74021800601ac3368021020a27ec4c4406b800610fc56e836b06e201dc03d807322960534099808304ea16540e0806100d60652041d19b076501ce082879f024602ec039407b8006053c16c407780062b741b5802106e204144fd8077002e1e7a03bc6070c1a02ec099807700e700946b840298006062200bd14b0311000e625862b07fe000c009802900f619fc119850700e6063c26f8319002d01ee01480b3022e047c21f8c29000618ac041895f1a6e29440998ccf0cca197406d807b15ba088c3cb83e50625020e08f843f1852000c315847f14a2029a03ece63095239aa014c029038501ee068807b082d013e3ed80930726020a014c43f0c56013c01486f6809f000c086843f1852055403e804f010e18ac01440878006078400986451f6215d4475874515b901f600982aa809f18ac21f81ed0006078408b862b087e0fdc03e804f010e01ec04280c304922a3a043c62b087e00a42f5407d8006078403e83dd10c613dc54b407d87ee047c21f8c290c56032c03d80850186295c1158a511f7a0e2c35a404f887e18ac7df8029829e11fa001c3490c56004c01486b30b161484332865d0cce312c001854b027a3412014c43f185234d43158add18962bd41b4811708fe294466786450cca197433385450052013c21f8c290c562abc37b404f80260aac027843f185234d40fc807c809f312c08b8add06d210fc57a8c290c56004c11c8259009e032c04387970992041c84d847f06321434528891712aa254c3ad896880fb193c21f8c291a6a3ffc4ab81c280531174014802c80a72c0c2dc8b2a809708140e6401f8caa007c0878052803f06b4025817506161bac0964011801e002c00f807d002205d2046c0bb1ae9007e32a810f003d0046007808d0b960042046c04b001a0234097864b0b7e075c87184bf1956068a046c12f09820034025809d011a07440e1409d86aa0d8456e814a811b144432585bf0f3901f6332800f0191012e0078118802319540258087016e030406180c50022097408782b08097003c17d804b0c1e184430180c68097012c11d82588097014c0468655021e0bec007809d0012058c0b8804b013e447403e89dd017a095c054409f85f61aec89b8257138a276204ec053011a003c17d8613048644743b68ba7078e1aa489b800d02e220542a7408d84aa025a029c00f0015007e0c5800f803e003417d808d001e0bc410c812f0a222ae4051878b2276027a007cab900a6007c007809d037e064456f8305011a0bec056842d063e181c308828b0ae604bc0f181c102ca034a056c21300a5028e1d7819a813b014c17d80a3013a003c216860708f1028e0c68480813b1124029800f00220bec0b8809d218a04aa04bc23b0011023617d817100a6003c00882fb013a025c0518255011a094409f408d80a6003c008809d0146025c04640a3815a0024121812a811b014c007801f1572076412a88df028605d2029cab9011a014c17d8685014606640c182f08333007c00681db011a05d417d8143030709340b84143860a04bc17d911d0c26181c308825900120eb403e875110120a2c2b981e2811b04bc55c819902ea060c265801f001a1444312819b076216f421a80250295014e0f583bf0476091c004401f8caa2ae40468053003e067c0ba819b025e052c1d881dd0422132c0c1401f80a60234097864d1572025417d84e90406066c260865b0dca1cec39681750baa174c0db81ad003e052c138835b0cea134c1e083b50652107c0a142038b8e066c260864d1132) (ReplayFast.packedGroup 6 0x3d9a018c00d01e601ec00a8075026e00dc0be800d01e203cc0d38085079e3db4045835901f200c48e583570dc203a4817408b9e6e3cc41c28f2c810b05f408a80b91e6e3c7c2428325018d015e846908120623e34027c05f00970fec045403f807e41bc839838320d500fe01f906d070a41a201cc00d002a01d401c8151003e03440798073095900fe1cb838b20cd00e6071801f0006003407580f101e600ac332866701a6036c0b48005006a00fc0a5837903ea1a4405786510cb61c642ce841d03860314537803902722d6a01fc00d01e6007c06d80350006034c00280f10cce03ac3328169017602f4056859103fa00fc04381c301f605dc48b403f802a008c01389fb01a619942a781f5038e02bc7ff89c0803f01bc006801500ea054403e80d3019e12b2007c9c7083a269a006c003007e003c2c8801f002a008c01389fb0096153c02b800c809700ac00a800d036a008c08382f4803f00540118027007e012c006802b1eda15142a0801f084a013c06d80a1001604a40ad81c305ca05e2027c0bd001e012c01f8545031e009c00a800d1eda007c21280ff025200fc2a2802313f6012c01589dd017e003c05e815d02ae034484d81fd08ee07144e382a10386218c1ee81f10726121427887f31ce9007e01f85450096003c05e81fd003d012e01f800d01ea03b436d800304e615142a080a305f23b3a022c3a508d900fe13b803f00063db201fc07d004e00fc00a800d1102008c05e89cb005627743338852807f063413b400d805602fc00691710efe09dc01380230006032c44f8273036606e402288c30222028c0e1812d0d55003602580bf005600fc36d8541001a005401380bb017a02b43bf8003019612b47b68135009e050405a404f9572026405180f6807f012c0068015004e02ec0778003019612b409a803f0cce036c0b8815a807f012c00684270b8a00ac05f80bb017a02b43bf804f028200fa027c0270176032c025800d095a04d4071814f01de05b2006c00301a6142c05d80bd015a03d421287d71eda00340a6811b024600e41ad816f052e0622025c591001f003c0de8023004e005412980bf017a17944a8400f8166012c2e4800f014a0784059804b0b9202f40428231001e043c08380a50046009c00a8253038a013c07b83ed0db5013e05e80ef1512013c091800c810b02cc02bc1070cda005401589d88097041c059800f014a00ac011801500ae012c2e54057801e0294015801506ee03240598665013a02fc36d84270a0e015c1178027002a11dc046817480af003c052802b002a0ddc36d80ef01ea041c00680b30cbe03240428057008a11bc092814d04b605bc4318195064a047a059c00f014a063436d80f501de04ac059816882571b6c07780f5001e029405e8107001a064c0a6812b0246074402781e1032b07c41ee8393070a37da027c2850d62013a0c9c1070046009c00a825300562fdc4a8828505e905be7128c03205902d60ad80db007d003e06480df0cca1974333800f010a015c02280bd016a028c208400f8192008c013801504a6003c0dd856e801f03240118027002a094c2b780bf0176032406f80d30476098c00186670cca05bc05e802b002a1c243588273016a1edc1f9800e82df03240118027002a094c088c61301be199c32e816f02e203bc04c81110db505de0bb84850235064629b8bd2803f007c0e1418f83fa027c11e418d800609ca00fc18d003e0f720c6c54d03e20e4c0d2412582360d7c0954011802210b2029c01100a502d600880b481130044092406d802201b201cc0110071001e04480068317244c0034189802206820c1c011071905de188800682eb00444064165879a001a0b1c01107a1055600888ea82a70044403414d80221a8a0a5c6b9000d052600882948287004422d414180220c0a09fc0110fdd04f6008813c826700445bc412f8fba001a096c0110a1901c60388006825700442f0412780221692091c0110b45047e008831a823700441904119802229c208bca2b000d043e0088a12820f004424d410590d2001a081c949000d038e667800681bf190400340db8c7e001a069c67f000d034631e8006819f18ec00340cb8c56001a064c629000d031e0088b0c818b004458140c380222662060c011063102de0088b22815b004418b40a980222caa053c011164d02962c5800681470044155409f80220b4a04ec643000d02560088a628127004458d408f80222cc2046c003025101f63a7800680f7000c01a807b1e063c0477e83931b5a01f445b81511d8e3b440bd8043046a2fc4779805f01063ba413580871dbe08040d4837f05b9021e2a2888e8107001c5da80bd0092114c0fe858b04e501f67808ef9070a3bf203dcefd07223c0203cc64b0f661c6c185893b02bd01de535800680e70a44003406f8c8a001a01ac007002200d431486b90c861994333806f0086010413e8007002200d435c806f0c52190c332866700823efc021880520ba0aac548808f090a000c53e404180820782037d05d1c6e0e4c8294035a0ba414c1c98e37008641741c883931c6e0e148268ea9176a004482f904d17e2407c0fb859120c2033c2a28241006a019c3248919071a2f04552406b8006223a028c58117cd012e4ee82290d79007e1c581f080330d7c08140138dee001a004c4c909960022008c013000d)))) (q (q (ReplayFast.packedGroup 6 0x32c01d803d1102004c0fd802f1572171c06f8667027a0d9c576800c805f000c5e98191084e42a48018485005d0036001803b161e071c2e38013000a05cc15d87190cb6003400185c701be199c09e8bd306ce064421390a9090a0672006c759239e0034256403d8b8e01c201dc003038601dc0028aad1fc243f201cc08f17ce2454556403781ca1c743e2876f225a25d43a9826b01f900d60018b9c8067062418584228033161c00c402b81961dbc241875280230044049402583aa13ac185801723aa07541fc870f024238cc205871b02fe09bc072912d00c608245bf85da802f087c00b401b8a6a0aea00bc035004a175c2ec8033061644b400d80170e3a1c7c2bd87110e6e0aec0158326806b00943258cbd0b7e075c38a870f22761c0438d86f307de31e421983550aae44b436a845508de031a012c0250067173c0544025861600f42e785d70bb2154c0e181ef002604dc054830b07f2117c00b871d0e3e05fc38887270e6e0aec19381c7039200cc04d829b05260fe4185801702fe02ac01285c7006a0b7c02682f9118e099408991b90546010c0c24035918e2bbc34a8af0806304dc009401b8a1e0c2c3118017059604240bf871d0e421c7c388870d0e6e47542b0832700be006a006c151001900b606d800c802b031c00a8a7c8057143c01580e5005a075c312803100ba017c53687210e1a15e42b0403181ca0154015402d82fe102c26689750f8a1f1c388871f057a0b843b7402b861631343a98109143606bc0eb87c503e605ec0728711057a49143c98ac0804f0484626874909d638cc0bf805b0075009600a801d152e008e1fc84c9020500761fc84c90996025a00ac2970385004e04f800c80231074062400f80da070a005d1cf1a0a459c3cc8047001600b2006c0e30cca199c007800d050a0044034814b004a054c39f88008023003c142806f0026000c0518011002a1214011801d01022a5a00ec043067e011400e40238d8a07943e74015801e028c14280150fea470c35f4015812a004c0078a9701c61974065802303860fe418584cb209208ec06b4011800629f400180c7001e07a403785750dce070a006c0bb019a003c009800303fa1a6c0a5801504e610bc006400f80220cfc00880e30cce1994009804303fe00d40fa8171001d004607186670cca004c0658011008607fc5da88b7009200d400584ad041a04c43cb83f1001d004603780030022021c11e401181c6004c0a480350022054c0134023838600fc0018b9d0046052c5f081d506be3f04035904e8047004c0118149006a00fc08c801117ce1ef44844023806e032404e80d30006199c332814b03862f840118b9d00560d7c018904e806f2f9c0e1803700720a3402580130081012e343864903062b940714041a04a40840208bd2807307f401c4041800612143f9403f8006004c0114039838600de0f7806680631df40f386b48057408402180411f82099433b8154804f03c4339804302c5008e5e984851739007e1858092803b18e401a4011808a38e41c79054801b43e436d400b803e000c00680f101e6069c015800b007e00447cc8f931ee60e147c583791eda1514041852b079e3d8402b8f6880230034079800300720074005807b007e00dc00a8075026e02f405d801105be03540d38031004641cc12f8f370d4a406c0da8fcd1eae059c1164023807e0034079800300720074005807b006e005400f8075026e02f405d801101e202fc011808b02f603e42d580d90d9612144b54023806a036c01580150046277401383791eda151404189fb014a0f3c6b681c5022a178c11482211e2a3c7c0448960807f0034079800b01d63a2c01c82df0006007403d80bb00223a0c2d586cb23720a8c743400b81760034075803900060074008803f001608d4027838b028e3a040bd80e70b55004601580150046277401381350196054404e866700210076013800d01e600540398129020e007201fc00b001a03cc01c802b002a01cc001804f09ee2e04246838b072e007c01f83791eda02941e780750106056406d8d6d00962574789404b81ba0454765403f9e563bdc0bd80d88017012c00680f30016041c01f400b8096013c01380bb001a03cc01c802b002a008c4ee8073003e000c07580f101aa02fc05e83791eda15144fd80a5079e01d40418137038a178c114800b025202440468eb9010a3f2a048cef520523a94790876302ce3d2a046c3fb011a3afc7498e991d0a156c0bd80b0811b02147e98fa50ab6275a042c24112f5013e00f8003001a03ac07881a70056013c7ca8f751d1a0e0c7c683791eda1514041852b079e3d8c7b58057840205aa027c1a700560e5c1c58f891ee23a241bc8f6d0a8a14ac1e78f5f010605ac1008f668097003400f80030096013c1cb838b1f12020c042404f803e000c00680eb01e203540158f951eea3c3c746805f07060fec13681871f1a042c1bc8f6d0a8a1ab41e780911ec5012e001800d00720c140798073003a007c07580f1009e03c4046838301e604cc02b80830095023681b83250185013e1cb838b09ee05f41828027002a2e04246801d0252013c04c808d01063bda04cc17d009e02341618ee6811b05f406c83591d464954074404f9e563a047628f6d079e02e2025c04b1e66013c790404b80b60b0c7f1804b1ff902161c58f0d0586) (ReplayFast.packedGroup 5 0x944f04009816e070c000857516fe02a2003c009000e02dc001800d00260c0400380c70386154c2e38ab900d207bc203812f0022109c00b80928027030c003c1c3000e2784005800d0602004c0e185c70aa601a40f784071a7d005e2429000802b000c5c54013802600245f0400d801a070c00085750aa600e2006c1c3002e07bc4f580010aea00342af85170151003600b81ef13d60252004c0030012031c0068013800e070a006c0090069002e01680008013004c09b81c30a1e15ec0ea801b044a10dc21c81ef03aa15ec313850f06c6116415f8217101e1c3c02c86f50e3a1e0c10a893b14b60b3c09d8443028a03848e58187036210241dd4007802e07bc4f54005897e0082000c003000a00340e18001000e00940634007800e001400681c30002009403b8092800f001400684c30002070c32580250075001600181c30012028c0038077003a00142da801f170500160018077000a00240e384b10001001e00481e10146070c2e28027002a001c0c580c100661a1c00586aa802b000c00481c7000200bc06380151c6500be00481e10b8a0074051801f0385009e001800903c2171405181c3136201dc00e801f893a34143cc81e1019601f432e800b090a01fc03281050d0d00760e18009038e000400f8093080a21c2006c003001a00240e38001006200bc00e80b716b62e2c15d8e330e9204846268027098e1c5c388803709e21cbc080401d803a045c300812e803b00f400180050012071c000864b05761c3c38c871b0cb60074029402f805e00f44e7402f800600240e382bb0e1e1c6c00689b117da030c00ec1c3000201e422f8bb0801b2ae40618003157226c400483cf046e070c0e380010062192c31283f909d60aec7198749024213240bf840b04de1c3c89d80e500b600fc08986d50b86166434b8439023900260208009001a002406481170386000405b801d17890026004802f04d2029a017c001038600bc00483f909921bac01f80790086208c10784ea8087000400b8aa317622ae44eb403f8006040c002402f801200fc02080030002192c0e180b704d2029c0c58165000a00ba020c0090b0e070a01fc30b000100368b6866500f9002603b800d001200fc000801d038500fe00181c3000a000432580b7007704fc46640098006070c00280010c96002401781651102029c03081fb03de005c804402f828643f404a4009800600340e18005000201e41fc85b50a96183c004400d83860004018801f0126009c37581d5152e2f140b282c5030219e2000cba1000601dc002800103862f840ea8ad721c5000603b803b038600f4028803b110200f40fd802f0002)) (q (ReplayFast.packedGroup 3 0x12145e4400d8006000405281c310460c2c1fc83270e6e1ccc38f90bd005608ec26582c48013001432580030052000405280070012004c5d8815f014d00260018001014a001c4eb400580060004052800717cd000e5d081c3001a002400a8005000604345f0807906161bac5888a9c800700540028003001a002400c87e3002d006655c8b5b079e0d6c27e85f0802f2f840e1800902c238ca002c003000a00a200ac1c300060034000857506be075400a8659047e14e200ac01916322332001c035002a070c0048023000215d401487470005002e0058bb28027002c6b6400380062e52008c003172100364e780090386) (q (ReplayFast.packedGroup 1 0x8c5f34005802200240608003000202940038127000a000c0008d3b014a001c053800300020294003800d001e002c4eb40118006000405280070022) (ReplayFast.packedGroup 0 0x380030002070c0528005014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32051 : (runProg 6 (evenMask 217) (s32051,get4 s32051 0) p32051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h26 h27 h28 h30 h36 h56 h64 h77 h80 h84 h90 h91 h99 h107 h108 h110 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u100 := (R u36 Z1818 36)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32051 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4116 u14 14),(R Z7623 u108 108),(R u1 Z5 1)⟩,⟨Z971,(R (R Z5114 u84 84) u127 127),Z971,Z971⟩,⟨(R u7 Z1990 7),Z5978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),Z6804,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4574 u117 117),(R (R Z7799 u99 99) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5276 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R Z6256 u28 28) u77 77),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨(R u126 Z3303 126),(R Z6910 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4776,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1546 126),Z5603,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2488,Z6488,Z2488,Z2488⟩,⟨Z3531,(R Z7163 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),(R Z4971 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),(R (R Z5771 u56 56) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u36 Z2676 36),(R Z6716 u80 80),(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z3784,(R (R Z7454 u80 80) u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4184 u84 84),(R (R Z7693 u28 28) u108 108),(R u65 Z28 65)⟩,⟨Z1046,(R (R Z5153 u84 84) u117 117),Z1046,Z1046⟩,⟨(R u36 Z2048 36),Z6022,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z6829 u28 28),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z292,Z4641,Z7835,Z292⟩,⟨(R Z1206 u56 56),(R Z5302 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2300,(R Z6316 u80 80),Z2300,Z2300⟩,⟨Z3339,(R Z6982 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z484,Z4857,Z484,Z484⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5639 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2535 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3577,(R Z7244 u108 108),Z3577,Z3577⟩⟩,⟨⟨(R Z782 u14 14),(R Z5005 u14 14),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u36 Z1834 36),(R Z5819 u117 117),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2726,Z6737,Z2726,Z2726⟩,⟨Z3854,(R Z7491 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4244 u56 56) u120 120),(R Z7728 u108 108),(R u1 Z45 1)⟩,⟨Z1088,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R Z6086 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3118 u108 108),Z6850,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z324 71),Z4702,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5519,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2356 62),(R Z6376 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,(R Z7038 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z553,(R (R Z4891 u56 56) u120 120),Z553,Z553⟩,⟨Z1659,(R Z5716 u127 127),Z1659,Z1659⟩,⟨Z2598,Z6600,Z2598,Z2598⟩,⟨Z3644,(R Z7309 u77 77),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R Z5036 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R Z5837 u127 127),Z1899,Z1899⟩,⟨(R u62 Z2792 62),Z6756,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3880,(R (R Z7527 u28 28) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4419 u127 127),(R Z7762 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1126,(R Z5243 u117 117),Z1126,Z1126⟩,⟨Z2154,Z6192,Z2154,Z2154⟩,⟨(R u126 Z3199 126),(R Z6868 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,(R (R Z5569 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u107 Z2434 107),(R Z6434 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3471,(R Z7091 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z618,(R (R Z4916 u14 14) u84 84),Z618,Z618⟩,⟨Z1729,(R Z5746 u127 127),Z1729,Z1729⟩,⟨Z2637,(R Z6652 u99 99),Z2637,Z2637⟩,⟨Z3733,(R Z7406 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5055 u14 14) u56 56) u120 120) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1953,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1953,Z1953⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6780 u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4017,(R Z7581 u99 99),Z4017,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4124 u84 84),Z7632,(R u1 Z16 1)⟩,⟨Z977,(R Z5121 u84 84),Z977,Z977⟩,⟨(R u7 Z1996 7),Z5988,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),(R Z6808 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,(R (R Z4579 u56 56) u120 120),(R Z7804 u108 108),Z247⟩,⟨(R u71 Z1171 71),(R Z5288 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2255,(R Z6272 u77 77),Z2255,Z2255⟩,⟨Z3318,(R (R Z6939 u80 80) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R Z4780 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1557,Z5610,Z1557,Z1557⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6506 u99 99),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3547,(R (R Z7181 u77 77) u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4978 u14 14) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1822 36),(R Z5775 u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2686 36),Z6720,(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z3803,(R (R Z7461 u80 80) u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4199,(R Z7701 u108 108),(R u65 Z32 65)⟩,⟨Z1054,(R Z5167 u84 84),Z1054,Z1054⟩,⟨(R Z2078 u100 100),(R Z6040 u77 77),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3046 121),Z6834,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z296,(R (R Z4664 u56 56) u120 120),(R Z7844 u108 108),Z296⟩,⟨(R Z1229 u84 84),(R (R Z5309 u117 117) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,(R Z6328 u80 80),Z2310,Z2310⟩,⟨Z3353,(R Z6996 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z491 u90 90),(R Z4864 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5646 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R (R Z7253 u28 28) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R Z5010 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1838 36),(R Z5824 u117 117),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2735,(R Z6741 u99 99),Z2735,Z2735⟩,⟨Z3861,Z7500,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4369,(R (R Z7737 u28 28) u108 108),(R u65 Z65 65)⟩,⟨Z1105,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6114,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3124,Z6855,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),Z5537,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨Z2401,Z6392,Z2401,Z2401⟩,⟨Z3422,(R Z7049 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z561,(R Z4899 u117 117),Z561,Z561⟩,⟨(R u65 Z1692 65),(R (R Z5729 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R Z6616 u108 108),Z2607,Z2607⟩,⟨Z3663,(R Z7338 u77 77),Z3663,Z3663⟩⟩,⟨⟨(R u26 Z866 26),(R Z5040 u14 14),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1921 u117 117),(R (R Z5844 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2818 126),(R Z6760 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3885,(R Z7547 u99 99),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4458 u56 56) u120 120),Z7771,(R u36 Z160 36)⟩,⟨(R u7 Z1132 7),Z5261,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u58 58),(R Z6208 u99 99),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3204 126),(R Z6874 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4734 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1472 u25 25) u30 30),(R Z5577 u117 117),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨Z2454,Z6444,Z2454,Z2454⟩,⟨Z3491,Z7102,Z3491,Z3491⟩⟩,⟨⟨Z625,(R (R (R Z4920 u14 14) u84 84) u127 127),Z625,Z625⟩,⟨Z1746,(R (R Z5750 u56 56) u120 120),Z1746,Z1746⟩,⟨(R Z2660 u99 99),Z6672,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3739,(R Z7418 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z917,(R Z5063 u84 84),Z917,Z917⟩,⟨Z1963,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1963,Z1963⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6786 u80 80) u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4038 u56 56) u120 120),(R Z7589 u28 28),(R (R Z4038 u56 56) u120 120),(R (R Z4038 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4150 u84 84),(R Z7643 u28 28),(R u65 Z20 65)⟩,⟨Z986,(R Z5140 u84 84),Z986,Z986⟩,⟨(R u71 Z2013 71),Z6000,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z6812,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z270,Z4626,Z7810,Z270⟩,⟨Z1177,Z5292,Z1177,Z1177⟩,⟨(R u36 Z2259 36),(R Z6288 u77 77),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3322,(R Z6952 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u26 Z456 26),Z4815,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1577,(R Z5616 u127 127),Z1577,Z1577⟩,⟨(R u57 Z2512 57),(R Z6518 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z7211 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R Z4984 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1826 36),(R (R Z5780 u56 56) u120 120),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6724 u99 99),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3823,(R (R Z7468 u80 80) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4226,(R Z7708 u108 108),(R u1 Z37 1)⟩,⟨(R Z1073 u117 117),(R Z5172 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6056,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6839 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4676,(R Z7849 u108 108),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5510,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2319,(R Z6348 u80 80),Z2319,Z2319⟩,⟨Z3375,(R Z7009 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u107 Z523 107),Z4878,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1637,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1637,Z1637⟩,⟨(R Z2581 u58 58),(R Z6568 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3613,(R Z7273 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R Z833 u25 25),(R (R (R Z5018 u14 14) u56 56) u120 120),(R Z833 u25 25),(R Z833 u25 25)⟩,⟨Z1879,(R (R Z5829 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2743,Z6745,Z2743,Z2743⟩,⟨Z3868,(R Z7512 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4392,(R Z7746 u28 28),(R u65 Z69 65)⟩,⟨Z1114,Z5227,Z1114,Z1114⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6859 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4716 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1439,Z5544,Z1439,Z1439⟩,⟨Z2415,Z6406,Z2415,Z2415⟩,⟨Z3428,(R Z7077 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z580,(R (R Z4904 u14 14) u84 84),Z580,Z580⟩,⟨(R u65 Z1704 65),(R Z5734 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2612,Z6628,Z2612,Z2612⟩,⟨Z3677,(R Z7375 u77 77),Z3677,Z3677⟩⟩,⟨⟨Z877,(R Z5045 u14 14),Z877,Z877⟩,⟨Z1925,(R (R Z5850 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2837,(R Z6768 u77 77),Z2837,Z2837⟩,⟨Z3931,(R Z7562 u108 108),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4467 u127 127),(R Z7780 u99 99),(R Z189 u100 100)⟩,⟨(R u7 Z1141 7),Z5266,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6224,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3229,(R Z6879 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z366 71),(R Z4746 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1497 u77 77),(R (R Z5583 u117 117) u127 127),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2461,Z6460,Z2461,Z2461⟩,⟨Z3501,Z7120,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u110 110),(R Z4927 u14 14),(R (R (R Z702 u77 77) u80 80) u110 110),(R (R (R Z702 u77 77) u80 80) u110 110)⟩,⟨Z1758,Z5762,Z1758,Z1758⟩,⟨(R Z2664 u99 99),Z6688,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3760,(R (R Z7437 u80 80) u99 99),Z3760,Z3760⟩⟩,⟨⟨(R u27 Z928 27),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R Z1974 u110 110),Z5956,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2943 57),Z6794,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4052 u14 14) u84 84),(R Z7595 u28 28),(R (R Z4052 u14 14) u84 84),(R (R Z4052 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7663 u108 108),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5147 u84 84) u127 127),Z1023,Z1023⟩,⟨Z2030,Z6012,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6817,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z288,(R Z4636 u117 117),(R (R Z7823 u99 99) u108 108),Z288⟩,⟨Z1196,(R Z5297 u127 127),Z1196,Z1196⟩,⟨Z2295,(R Z6304 u80 80),Z2295,Z2295⟩,⟨Z3326,(R Z6967 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z473,Z4849,Z473,Z473⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5631 u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u57 Z2521 57),Z6528,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,(R Z7231 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z778,(R (R (R Z4988 u14 14) u56 56) u120 120),Z778,Z778⟩,⟨(R u36 Z1830 36),(R (R Z5785 u117 117) u127 127),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2720,(R Z6732 u77 77),Z2720,Z2720⟩,⟨Z3833,(R (R Z7479 u80 80) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4239 u117 117),(R Z7715 u99 99),(R u1 Z41 1)⟩,⟨Z1077,(R (R Z5179 u84 84) u117 117),Z1077,Z1077⟩,⟨(R u57 Z2093 57),(R Z6074 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3102,(R (R Z6844 u28 28) u108 108),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z319 71),(R Z4696 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5515,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6360,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3384,(R (R Z7018 u99 99) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z547,Z4883,Z547,Z547⟩,⟨Z1650,Z5711,Z1650,Z1650⟩,⟨(R Z2586 u58 58),Z6584,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3618,Z7286,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z847 65),(R Z5031 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R Z5833 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2780 62),Z6751,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3876,Z7521,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4410 u56 56) u120 120),(R (R Z7752 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,Z5237,Z1121,Z1121⟩,⟨Z2145,(R Z6176 u80 80),Z2145,Z2145⟩,⟨(R u62 Z3191 62),(R Z6863 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4722 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5561,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2428 107),Z6420,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3445,Z7084,Z3445,Z3445⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4911 u14 14) u84 84),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u36 Z1714 36),(R Z5739 u117 117),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2623,(R (R Z6640 u99 99) u108 108),Z2623,Z2623⟩,⟨Z3710,(R Z7390 u77 77),Z3710,Z3710⟩⟩,⟨⟨Z887,(R (R Z5050 u14 14) u127 127),Z887,Z887⟩,⟨Z1948,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1948,Z1948⟩,⟨Z2843,(R Z6774 u77 77),Z2843,Z2843⟩,⟨(R Z3978 u84 84),Z7572,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4544 u56 56) u120 120),(R Z7792 u108 108),Z194⟩,⟨(R u7 Z1148 7),Z5271,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z6240 u77 77),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨(R Z3233 u64 64),Z6893,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4751 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1535 126),Z5598,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2475 u64 64),Z6476,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3519,Z7147,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4933 u14 14) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u100 100),(R Z5767 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2669 36),Z6710,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3778,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3778,Z3778⟩⟩,⟨⟨(R Z966 u84 84),(R Z5107 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5968 u77 77),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),(R Z6799 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4104 u14 14),(R Z7608 u108 108),(R Z4104 u14 14),(R Z4104 u14 14)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4121 u84 84),Z7625,(R u1 Z7 1)⟩,⟨Z973,(R Z5117 u84 84),Z973,Z973⟩,⟨(R u7 Z1992 7),Z5980,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6805,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4576 u117 117),(R Z7801 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5285,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6260 u77 77),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3306 126),Z6912,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4777,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1547 u90 90),(R (R Z5605 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6492,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3534,Z7165,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),(R Z4973 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1819 36),Z5772,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2680 36),Z6717,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3786,(R Z7456 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4186 u84 84) u127 127),(R Z7695 u28 28),(R u65 Z29 65)⟩,⟨Z1047,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1047,Z1047⟩,⟨Z2058,Z6024,Z2058,Z2058⟩,⟨(R u57 Z3029 57),Z6830,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z293,Z4643,(R Z7837 u108 108),Z293⟩,⟨(R Z1207 u56 56),(R (R Z5304 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2302,(R Z6320 u80 80),Z2302,Z2302⟩,⟨Z3341,(R Z6985 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z487 u90 90),Z4860,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1606,(R (R Z5640 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7248 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z783,(R Z5007 u14 14),Z783,Z783⟩,⟨(R u36 Z1835 36),(R (R Z5820 u56 56) u120 120),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2729,(R Z6738 u28 28),Z2729,Z2729⟩,⟨Z3858,(R Z7494 u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4246,Z7732,(R u65 Z62 65)⟩,⟨Z1089,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1089,Z1089⟩,⟨(R u121 Z2117 121),Z6092,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u108 108),Z6851,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z325 71),Z4704,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u27 Z1358 27),Z5532,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u62 Z2360 62),Z6380,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3413,Z7039,Z3413,Z3413⟩⟩,⟨⟨Z555,(R Z4893 u127 127),Z555,Z555⟩,⟨(R u1 Z1666 1),Z5725,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2599,(R Z6602 u99 99),Z2599,Z2599⟩,⟨Z3645,(R Z7320 u77 77),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R Z5037 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,(R Z5839 u117 117),Z1902,Z1902⟩,⟨(R Z2795 u56 56),(R Z6757 u99 99),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3881,(R Z7529 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4420 u127 127),(R (R Z7764 u28 28) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,(R (R Z5244 u56 56) u120 120),Z1127,Z1127⟩,⟨(R Z2157 u58 58),(R Z6196 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3200 126),Z6869,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1469 u25 25) u30 30),(R Z5571 u127 127),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R u107 Z2438 107),(R Z6436 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3472,Z7096,Z3472,Z3472⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4917 u14 14) u84 84) u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1732,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1732,Z1732⟩,⟨Z2638,Z6656,Z2638,Z2638⟩,⟨Z3735,(R (R Z7407 u80 80) u108 108),Z3735,Z3735⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5056 u14 14) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1954,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1954,Z1954⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6782 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z4018,(R Z7584 u108 108),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4135 u84 84),(R Z7633 u28 28),(R u1 Z17 1)⟩,⟨Z980,(R (R Z5123 u84 84) u117 117),Z980,Z980⟩,⟨(R u7 Z1997 7),(R Z5992 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),Z6809,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z263,Z4582,Z7806,Z263⟩,⟨(R u71 Z1172 71),(R (R Z5289 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2256 36),(R Z6276 u77 77),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3319,(R Z6941 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4781 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1560 27),Z5611,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6508 u99 99),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3548,(R (R Z7184 u77 77) u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),(R Z4980 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1823 36),(R (R Z5776 u56 56) u120 120),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2694,(R Z6721 u28 28),Z2694,Z2694⟩,⟨Z3805,(R Z7463 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4203,Z7703,(R u65 Z33 65)⟩,⟨Z1060,(R (R Z5168 u84 84) u117 117),Z1060,Z1060⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6044 u80 80),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6835 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z298,Z4665,(R Z7845 u108 108),Z298⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5310 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2313,(R Z6332 u80 80),Z2313,Z2313⟩,⟨Z3355,(R (R Z6997 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4865 u56 56) u120 120),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R (R Z6556 u28 28) u108 108),Z2560,Z2560⟩,⟨Z3595,(R Z7265 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R Z5013 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1839 36),(R (R Z5825 u56 56) u120 120),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2738,Z6742,Z2738,Z2738⟩,⟨Z3863,(R Z7502 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4371,(R (R Z7741 u28 28) u99 99),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z5192 u84 84) u127 127),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6124,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6856 u99 99),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z5538 u117 117),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2404,Z6394,Z2404,Z2404⟩,⟨Z3424,(R (R Z7061 u77 77) u99 99),Z3424,Z3424⟩⟩,⟨⟨Z564,(R (R Z4900 u117 117) u127 127),Z564,Z564⟩,⟨(R u65 Z1694 65),Z5730,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,Z6620,Z2608,Z2608⟩,⟨Z3666,(R (R Z7349 u77 77) u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z5041 u14 14) u127 127),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1922 u117 117),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6762,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3886,(R (R Z7548 u99 99) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4459 u56 56) u120 120),(R Z7772 u108 108),(R u36 Z161 36)⟩,⟨(R u7 Z1135 7),Z5262,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2162 u58 58),Z6212,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3206 126),Z6875,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4741 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1475,(R (R Z5578 u56 56) u120 120),Z1475,Z1475⟩,⟨Z2455,Z6448,Z2455,Z2455⟩,⟨Z3493,(R Z7103 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z695,(R Z4923 u14 14),Z695,Z695⟩,⟨Z1755,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1755,Z1755⟩,⟨Z2661,(R Z6674 u108 108),Z2661,Z2661⟩,⟨Z3754,(R (R Z7419 u80 80) u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u27 Z919 27),(R Z5065 u84 84),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1966,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1966,Z1966⟩,⟨(R u57 Z2938 57),(R (R Z6789 u80 80) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4042,(R (R Z7590 u28 28) u99 99),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4162 u84 84),(R (R Z7648 u28 28) u108 108),(R u65 Z21 65)⟩,⟨Z989,(R Z5141 u84 84),Z989,Z989⟩,⟨(R u71 Z2018 71),(R Z6002 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z6813,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z271 u14 14),Z4628,(R Z7812 u108 108),(R Z271 u14 14)⟩,⟨Z1182,Z5293,Z1182,Z1182⟩,⟨(R u36 Z2260 36),(R Z6292 u77 77),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3323,(R Z6955 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u26 Z460 26),Z4818,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1581,Z5625,Z1581,Z1581⟩,⟨(R u57 Z2515 57),(R Z6520 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3566,(R Z7220 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R Z4985 u14 14),(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨(R u36 Z1827 36),(R Z5782 u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6725,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3824,(R (R Z7469 u80 80) u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4236,Z7710,(R u1 Z38 1)⟩,⟨(R Z1074 u117 117),(R (R Z5174 u84 84) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6840 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4683 u56 56) u120 120),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5511,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2320,Z6352,Z2320,Z2320⟩,⟨Z3376,(R Z7012 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u107 Z526 107),(R Z4879 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1639,(R Z5652 u127 127),Z1639,Z1639⟩,⟨(R Z2582 u58 58),Z6572,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3614,(R (R Z7274 u99 99) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z840 65),(R Z5019 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z5830,Z1885,Z1885⟩,⟨Z2744,Z6746,Z2744,Z2744⟩,⟨Z3873,(R Z7515 u99 99),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4404,(R (R Z7749 u28 28) u99 99),(R u65 Z70 65)⟩,⟨Z1116,(R Z5231 u117 117),Z1116,Z1116⟩,⟨Z2140,Z6164,Z2140,Z2140⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6860,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4718 u117 117) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5548 u56 56) u120 120),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2417,Z6408,Z2417,Z2417⟩,⟨Z3430,(R (R Z7078 u80 80) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z586,(R (R Z4907 u14 14) u84 84),Z586,Z586⟩,⟨(R Z1706 u99 99),(R (R Z5735 u56 56) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2613,(R Z6632 u99 99),Z2613,Z2613⟩,⟨Z3703,(R (R (R Z7379 u77 77) u99 99) u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z5046 u14 14) u127 127),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1926,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1926,Z1926⟩,⟨Z2839,(R Z6770 u77 77),Z2839,Z2839⟩,⟨(R (R Z3963 u56 56) u120 120),(R Z7563 u108 108),(R (R Z3963 u56 56) u120 120),(R (R Z3963 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4541 u56 56) u120 120),(R Z7787 u108 108),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1143 7),(R Z5267 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2187 u110 110),Z6228,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3230,Z6881,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4748 u14 14) u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1498 u77 77),(R (R Z5584 u56 56) u120 120),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2463,Z6464,Z2463,Z2463⟩,⟨Z3505,Z7123,Z3505,Z3505⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R Z4929 u14 14),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R Z1759 u100 100),(R Z5764 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2665 u99 99),(R Z6694 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3762,(R Z7439 u80 80),Z3762,Z3762⟩⟩,⟨⟨(R u27 Z935 27),(R Z5071 u84 84),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1975 u110 110),Z5960,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2945 57),Z6795,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4069 u14 14),Z7602,(R Z4069 u14 14),(R Z4069 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7678 u108 108),(R u65 Z25 65)⟩,⟨Z1032,(R Z5149 u84 84),Z1032,Z1032⟩,⟨(R u36 Z2035 36),(R Z6014 u108 108),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6818,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z289,(R (R Z4637 u56 56) u120 120),(R Z7825 u99 99),Z289⟩,⟨Z1199,(R Z5299 u117 117),Z1199,Z1199⟩,⟨Z2296,(R Z6308 u80 80),Z2296,Z2296⟩,⟨Z3331,(R Z6972 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z477,Z4851,Z477,Z477⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5635 u56 56) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u57 Z2522 57),Z6532,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3572,Z7240,Z3572,Z3572⟩⟩,⟨⟨(R Z779 u14 14),(R Z4989 u14 14),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u36 Z1831 36),(R (R Z5786 u56 56) u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2722,(R Z6733 u80 80),Z2722,Z2722⟩,⟨Z3835,(R (R Z7483 u80 80) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4241 u56 56) u120 120),(R Z7716 u99 99),(R u1 Z42 1)⟩,⟨Z1079,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1079,Z1079⟩,⟨(R u57 Z2102 57),(R Z6076 u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3104,(R Z6846 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4698 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5516,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u77 77),(R Z6362 u28 28),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3385,(R Z7031 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z548,(R Z4885 u117 117),Z548,Z548⟩,⟨(R Z1655 u80 80),(R Z5713 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2587,(R Z6588 u108 108),Z2587,Z2587⟩,⟨Z3619,(R Z7287 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5032 u14 14) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,(R (R Z5834 u117 117) u127 127),Z1895,Z1895⟩,⟨(R u62 Z2781 62),Z6753,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3877,(R Z7522 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4411 u56 56) u120 120),(R (R Z7755 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,Z5239,Z1123,Z1123⟩,⟨Z2147,Z6180,Z2147,Z2147⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6864 u99 99),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4723 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5562 u117 117),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2429,(R Z6424 u99 99),Z2429,Z2429⟩,⟨Z3446,(R Z7085 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4913 u14 14) u84 84),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u36 Z1723 36),(R (R Z5740 u56 56) u120 120),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2632,(R Z6644 u99 99),Z2632,Z2632⟩,⟨Z3712,(R Z7398 u80 80),Z3712,Z3712⟩⟩,⟨⟨Z897,(R (R (R (R Z5051 u14 14) u56 56) u117 117) u120 120),Z897,Z897⟩,⟨Z1949,(R Z5858 u117 117),Z1949,Z1949⟩,⟨(R Z2848 u56 56),(R (R Z6775 u77 77) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3982,Z7575,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4559,Z7796,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5273 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z6244 u77 77),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨(R Z3234 u64 64),(R Z6894 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4762 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1536 126),Z5600,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2477 u64 64),(R Z6480 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3521,(R Z7148 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4934 u14 14) u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,Z5768,Z1763,Z1763⟩,⟨Z2670,Z6712,Z2670,Z2670⟩,⟨Z3780,(R (R Z7448 u28 28) u80 80),Z3780,Z3780⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5110 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),(R Z5972 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),Z6800,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4105 u14 14) u117 117),(R Z7613 u99 99),(R (R Z4105 u14 14) u117 117),(R (R Z4105 u14 14) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4122 u84 84),(R Z7627 u108 108),(R u1 Z11 1)⟩,⟨Z974,(R Z5119 u84 84),Z974,Z974⟩,⟨(R u7 Z1993 7),Z5984,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6806,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4577 u56 56) u120 120),(R Z7802 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5286,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2253 36),(R Z6264 u77 77),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6913 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4778,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R Z5607 u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6496 u28 28),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3545,(R Z7167 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4975 u14 14) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1820 36),(R Z5773 u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2681,Z6718,Z2681,Z2681⟩,⟨Z3789,(R (R Z7457 u80 80) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4187 u84 84) u127 127),(R Z7696 u28 28),(R u65 Z30 65)⟩,⟨Z1049,(R (R Z5156 u84 84) u127 127),Z1049,Z1049⟩,⟨Z2071,Z6028,Z2071,Z2071⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6831,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z294,(R (R Z4662 u56 56) u120 120),Z7841,Z294⟩,⟨Z1210,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1210,Z1210⟩,⟨Z2304,(R (R Z6322 u80 80) u99 99),Z2304,Z2304⟩,⟨Z3351,(R Z6988 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z489 u90 90),Z4861,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1614,(R Z5642 u127 127),Z1614,Z1614⟩,⟨(R u121 Z2542 121),(R Z6548 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R (R Z7250 u28 28) u99 99),Z3589,Z3589⟩⟩,⟨⟨(R Z784 u14 14),(R (R Z5008 u14 14) u117 117),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u36 Z1836 36),Z5821,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2731,Z6739,Z2731,Z2731⟩,⟨Z3859,(R Z7497 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R (R Z7734 u28 28) u99 99),(R u65 Z63 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),Z6100,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3121 u108 108),(R Z6852 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4708 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u27 Z1359 27),Z5535,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨(R u62 Z2362 62),Z6384,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3415,(R Z7046 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z557,(R (R Z4895 u56 56) u120 120),Z557,Z557⟩,⟨(R u1 Z1668 1),Z5726,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2602,(R Z6604 u99 99),Z2602,Z2602⟩,⟨Z3651,(R (R Z7325 u77 77) u99 99),Z3651,Z3651⟩⟩,⟨⟨Z859,(R (R Z5038 u14 14) u117 117),Z859,Z859⟩,⟨Z1919,(R (R Z5840 u56 56) u120 120),Z1919,Z1919⟩,⟨(R u126 Z2815 126),Z6758,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3882,(R Z7532 u99 99),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4440,(R (R Z7765 u28 28) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,(R Z5246 u127 127),Z1128,Z1128⟩,⟨(R Z2159 u58 58),Z6200,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3201 126),(R Z6870 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4732 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z5574 u56 56) u120 120),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R u107 Z2440 107),Z6440,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3477,Z7099,Z3477,Z3477⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R (R Z4918 u14 14) u56 56) u84 84) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1743,(R Z5748 u117 117),Z1743,Z1743⟩,⟨Z2643,(R Z6660 u108 108),Z2643,Z2643⟩,⟨Z3737,(R Z7412 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R Z915 u90 90),(R Z5059 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,(R (R Z5866 u56 56) u120 120),Z1957,Z1957⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6783 u28 28) u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4022,Z7586,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4140 u84 84),(R Z7636 u99 99),(R u1 Z18 1)⟩,⟨Z982,(R (R (R Z5124 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨(R u71 Z2007 71),Z5996,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2960 121),Z6810,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4621,(R Z7808 u108 108),(R Z268 u14 14)⟩,⟨(R u71 Z1174 71),Z5290,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2257 36),(R (R Z6280 u77 77) u108 108),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3320,(R (R Z6942 u80 80) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z440,Z4782,Z440,Z440⟩,⟨(R u27 Z1564 27),(R (R Z5614 u56 56) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2507,Z6512,Z2507,Z2507⟩,⟨Z3550,(R (R Z7195 u80 80) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),(R Z4981 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1824 36),Z5777,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6722,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3806,(R (R Z7464 u80 80) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4215,(R Z7705 u99 99),(R u65 Z34 65)⟩,⟨Z1070,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1070,Z1070⟩,⟨(R Z2080 u120 120),Z6048,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6837,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4666,Z7846,(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2316,(R (R Z6336 u80 80) u108 108),Z2316,Z2316⟩,⟨Z3372,(R Z6999 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z493,Z4876,Z493,Z493⟩,⟨Z1633,(R (R Z5649 u117 117) u127 127),Z1633,Z1633⟩,⟨Z2567,(R Z6560 u28 28),Z2567,Z2567⟩,⟨Z3609,Z7267,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z823 1),(R Z5014 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5827 u127 127),Z1871,Z1871⟩,⟨Z2740,Z6743,Z2740,Z2740⟩,⟨Z3864,(R Z7505 u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4372,(R Z7743 u28 28),(R u65 Z67 65)⟩,⟨Z1112,Z5222,Z1112,Z1112⟩,⟨(R u121 Z2126 121),Z6148,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6857,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R Z5539 u56 56) u120 120),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2409,Z6400,Z2409,Z2409⟩,⟨Z3425,(R Z7068 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z574,(R (R Z4901 u56 56) u120 120),Z574,Z574⟩,⟨(R u65 Z1695 65),(R Z5731 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,Z6622,Z2610,Z2610⟩,⟨Z3671,(R Z7365 u77 77),Z3671,Z3671⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5043 u14 14) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1923 u117 117),(R Z5848 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2825,(R Z6765 u77 77),Z2825,Z2825⟩,⟨Z3895,(R Z7557 u108 108),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4460 u56 56) u120 120),(R Z7777 u99 99),Z162⟩,⟨(R u7 Z1137 7),(R Z5264 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,Z6216,Z2171,Z2171⟩,⟨(R u126 Z3208 126),Z6876,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4744 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1495,(R Z5580 u127 127),Z1495,Z1495⟩,⟨Z2458,Z6452,Z2458,Z2458⟩,⟨Z3498,Z7107,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z700 u77 77) u80 80) u110 110),(R Z4924 u14 14),(R (R (R Z700 u77 77) u80 80) u110 110),(R (R (R Z700 u77 77) u80 80) u110 110)⟩,⟨Z1756,(R Z5752 u127 127),Z1756,Z1756⟩,⟨(R Z2662 u99 99),Z6680,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3756,(R (R Z7427 u80 80) u99 99),Z3756,Z3756⟩⟩,⟨⟨(R u27 Z922 27),(R Z5066 u84 84),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1969,(R (R Z5871 u117 117) u127 127),Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R Z6791 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4046 u127 127),(R Z7592 u28 28),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4172 u84 84),Z7659,(R u65 Z22 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2019 71),(R Z6004 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),(R Z6814 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z284,Z4632,(R Z7813 u108 108),Z284⟩,⟨Z1187,(R Z5294 u117 117),Z1187,Z1187⟩,⟨Z2261,(R Z6296 u80 80),Z2261,Z2261⟩,⟨Z3324,Z6959,Z3324,Z3324⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4823 u56 56) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1582,Z5626,Z1582,Z1582⟩,⟨(R u57 Z2516 57),Z6524,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3568,Z7222,Z3568,Z3568⟩⟩,⟨⟨Z768,(R Z4986 u14 14),Z768,Z768⟩,⟨(R u36 Z1828 36),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6727 u108 108),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3825,(R (R (R Z7470 u80 80) u99 99) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4237 u117 117),(R Z7713 u99 99),(R u1 Z39 1)⟩,⟨(R Z1075 u117 117),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2089 57),Z6068,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6841 u28 28) u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4684 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),Z5513,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6356,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3378,Z7014,Z3378,Z3378⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4880 u56 56) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1641,Z5709,Z1641,Z1641⟩,⟨(R Z2584 u58 58),(R Z6576 u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3615,(R Z7276 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5020 u14 14) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R Z5831 u127 127),Z1888,Z1888⟩,⟨Z2772,(R Z6749 u80 80),Z2772,Z2772⟩,⟨Z3874,(R Z7518 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4406 u117 117),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u65 Z71 65)⟩,⟨Z1118,(R (R Z5232 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2141,Z6168,Z2141,Z2141⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6861,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4720 u117 117) u127 127),Z334,Z334⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5550 u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2423 u43 43),(R Z6412 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,Z7082,Z3441,Z3441⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4908 u14 14) u84 84),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1712,Z5736,Z1712,Z1712⟩,⟨Z2619,(R Z6636 u99 99),Z2619,Z2619⟩,⟨Z3707,(R Z7383 u77 77),Z3707,Z3707⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5047 u14 14) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1928,(R Z5852 u127 127),Z1928,Z1928⟩,⟨Z2840,(R Z6771 u77 77),Z2840,Z2840⟩,⟨Z3966,Z7566,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4542 u56 56) u120 120),Z7788,(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),Z5269,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6232,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3231,Z6882,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z370 71),(R Z4749 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1499 u77 77),(R (R (R Z5585 u56 56) u120 120) u127 127),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2467,(R Z6468 u99 99),Z2467,Z2467⟩,⟨Z3509,(R Z7124 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4931 u14 14),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1760 u100 100),(R (R Z5765 u56 56) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2666,(R Z6700 u108 108),Z2666,Z2666⟩,⟨Z3763,(R (R Z7440 u80 80) u108 108),Z3763,Z3763⟩⟩,⟨⟨Z940,(R (R Z5072 u84 84) u127 127),Z940,Z940⟩,⟨(R Z1976 u110 110),Z5962,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z6796 u28 28),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩,⟨(R Z4094 u14 14),Z7603,(R Z4094 u14 14),(R Z4094 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7688 u28 28),(R u65 Z26 65)⟩,⟨Z1038,(R Z5150 u84 84),Z1038,Z1038⟩,⟨(R u36 Z2041 36),(R Z6016 u108 108),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3019 57),Z6820,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z290,(R (R Z4639 u56 56) u120 120),(R (R Z7828 u99 99) u108 108),Z290⟩,⟨Z1203,(R (R Z5300 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2297,(R (R Z6310 u28 28) u80 80),Z2297,Z2297⟩,⟨Z3333,(R Z6975 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z479,Z4852,Z479,Z479⟩,⟨(R Z1603 u127 127),Z5636,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2524 57),(R Z6534 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3574,(R Z7241 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4990 u14 14) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u36 Z1832 36),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2723,Z6734,Z2723,Z2723⟩,⟨Z3837,(R (R Z7484 u80 80) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4242 u56 56) u120 120),(R Z7723 u108 108),(R u1 Z43 1)⟩,⟨Z1080,(R Z5181 u84 84),Z1080,Z1080⟩,⟨(R Z2105 u43 43),Z6080,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3106,Z6848,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4699 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5517 u117 117),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2351 62),(R Z6364 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,(R Z7032 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z550,(R (R Z4886 u56 56) u120 120),Z550,Z550⟩,⟨(R Z1656 u80 80),(R (R Z5714 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2589,Z6592,Z2589,Z2589⟩,⟨Z3620,(R Z7288 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5033 u14 14) u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R (R Z5835 u56 56) u120 120),Z1897,Z1897⟩,⟨(R u62 Z2789 62),(R Z6754 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3878,(R (R Z7524 u28 28) u99 99),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4412 u56 56) u120 120),(R (R Z7759 u28 28) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,Z5240,Z1124,Z1124⟩,⟨Z2149,Z6184,Z2149,Z2149⟩,⟨(R u126 Z3195 126),(R (R Z6865 u99 99) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4724 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5563 u56 56) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2431,Z6428,Z2431,Z2431⟩,⟨Z3469,Z7087,Z3469,Z3469⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4914 u14 14) u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u36 Z1724 36),Z5741,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2633,(R Z6646 u99 99),Z2633,Z2633⟩,⟨Z3713,(R Z7400 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z909,(R (R (R Z5053 u14 14) u117 117) u127 127),Z909,Z909⟩,⟨Z1950,(R (R Z5859 u117 117) u127 127),Z1950,Z1950⟩,⟨(R Z2849 u56 56),(R Z6777 u77 77),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z4006,(R Z7578 u28 28),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4562,(R Z7797 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6248 u77 77),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R Z3235 u64 64),Z6896,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1541 126),Z5601,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2479 u64 64),Z6484,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3524,(R Z7153 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R Z4966 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u100 100),Z5769,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u36 Z2674 36),Z6713,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3782,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3782,Z3782⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5111 u84 84) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1986 7),Z5974,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z6801,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R (R Z4111 u14 14) u56 56) u120 120),(R (R Z7614 u99 99) u108 108),(R (R (R Z4111 u14 14) u56 56) u120 120),(R (R (R Z4111 u14 14) u56 56) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4123 u84 84),(R Z7628 u108 108),(R u1 Z15 1)⟩,⟨Z976,(R Z5120 u84 84),Z976,Z976⟩,⟨(R u7 Z1995 7),Z5986,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6807,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4578 u56 56) u120 120),Z7803,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z5287,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,(R (R Z6268 u77 77) u99 99),Z2254,Z2254⟩,⟨Z3317,(R Z6927 u77 77),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),Z4779,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1554 27),Z5609,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6500,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3546,(R Z7168 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4976 u14 14) u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1821 36),Z5774,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2682 36),Z6719,(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3801,(R Z7458 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4188 u84 84) u127 127),(R Z7698 u99 99),(R u65 Z31 65)⟩,⟨Z1051,(R Z5165 u84 84),Z1051,Z1051⟩,⟨(R (R Z2077 u100 100) u120 120),Z6036,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z6832 u99 99),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z295,(R (R Z4663 u56 56) u120 120),(R Z7843 u108 108),Z295⟩,⟨Z1222,(R Z5308 u117 117),Z1222,Z1222⟩,⟨Z2308,(R (R Z6324 u80 80) u99 99),Z2308,Z2308⟩,⟨Z3352,(R (R Z6994 u28 28) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R Z490 u90 90),Z4862,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5644 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6552 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R Z7252 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z811,(R (R (R Z5009 u14 14) u56 56) u120 120),Z811,Z811⟩,⟨(R u36 Z1837 36),(R Z5822 u127 127),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2732,Z6740,Z2732,Z2732⟩,⟨Z3860,Z7499,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4251 u127 127),(R Z7736 u28 28),(R u65 Z64 65)⟩,⟨Z1103,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6112 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3123 u108 108),Z6854,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u27 Z1360 27),Z5536,(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨(R u62 Z2365 62),(R Z6386 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3417,Z7048,Z3417,Z3417⟩⟩,⟨⟨Z559,(R (R (R Z4898 u56 56) u117 117) u120 120),Z559,Z559⟩,⟨(R u1 Z1672 1),(R Z5728 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,(R Z6614 u108 108),Z2605,Z2605⟩,⟨Z3653,(R Z7329 u77 77),Z3653,Z3653⟩⟩,⟨⟨Z864,(R (R (R Z5039 u14 14) u56 56) u120 120),Z864,Z864⟩,⟨(R Z1920 u117 117),(R Z5842 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2816 126),Z6759,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3883,Z7544,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4452,(R Z7769 u99 99),(R u36 Z157 36)⟩,⟨Z1129,Z5258,Z1129,Z1129⟩,⟨(R Z2160 u58 58),Z6204,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3203 126),Z6872,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4733 u14 14) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1471 u30 30),(R Z5576 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2451 u127 127),Z6442,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3489,(R Z7100 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4919 u14 14) u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1744,(R (R Z5749 u117 117) u127 127),Z1744,Z1744⟩,⟨Z2646,Z6664,Z2646,Z2646⟩,⟨Z3738,(R (R Z7416 u80 80) u99 99),Z3738,Z3738⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5060 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1962,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1962,Z1962⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6785 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4030,(R Z7588 u28 28),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u84 84),(R Z7639 u108 108),(R u65 Z19 65)⟩,⟨Z983,(R (R Z5126 u84 84) u127 127),Z983,Z983⟩,⟨(R u71 Z2012 71),Z5998,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z6811 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4624,Z7809,(R Z269 u14 14)⟩,⟨(R u71 Z1175 71),(R Z5291 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,(R Z6284 u77 77),Z2258,Z2258⟩,⟨Z3321,(R Z6949 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u26 Z450 26),(R Z4783 u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u27 Z1566 27),Z5615,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2509 57),Z6516,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R (R Z7198 u80 80) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z749 71),(R Z4983 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1825 36),(R Z5778 u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6723,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3811,(R Z7466 u80 80),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4221,Z7707,(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R (R Z5171 u84 84) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6052,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3071,Z6838,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z305 7),Z4667,Z7848,(R u7 Z305 7)⟩,⟨(R Z1232 u120 120),(R Z5312 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2318,(R Z6340 u80 80),Z2318,Z2318⟩,⟨Z3373,(R Z7005 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z515 u43 43),Z4877,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1634,(R (R Z5650 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2576,(R Z6562 u28 28),Z2576,Z2576⟩,⟨Z3610,(R Z7268 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z830 1),(R Z5015 u14 14),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1876,(R Z5828 u117 117),Z1876,Z1876⟩,⟨Z2741,(R Z6744 u108 108),Z2741,Z2741⟩,⟨Z3866,(R Z7508 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4390,(R (R Z7744 u28 28) u108 108),(R u65 Z68 65)⟩,⟨Z1113,Z5224,Z1113,Z1113⟩,⟨(R u121 Z2128 121),(R Z6154 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6858,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4714 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R Z5541 u127 127),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2411,Z6404,Z2411,Z2411⟩,⟨Z3427,(R (R Z7075 u80 80) u99 99),Z3427,Z3427⟩⟩,⟨⟨Z575,(R (R (R Z4902 u56 56) u120 120) u127 127),Z575,Z575⟩,⟨(R u65 Z1703 65),Z5732,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6624,Z2611,Z2611⟩,⟨Z3675,(R Z7372 u77 77),Z3675,Z3675⟩⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5044 u14 14) u56 56) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1924,(R (R Z5849 u117 117) u127 127),Z1924,Z1924⟩,⟨Z2836,(R Z6766 u77 77),Z2836,Z2836⟩,⟨Z3907,(R Z7561 u108 108),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4464,(R (R Z7778 u99 99) u108 108),(R Z188 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5265 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6220 u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6877,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4745 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1496 u77 77),(R (R (R Z5581 u56 56) u117 117) u120 120),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2459,(R Z6456 u28 28),Z2459,Z2459⟩,⟨Z3500,(R Z7118 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u110 110),(R Z4926 u14 14),(R (R (R Z701 u77 77) u80 80) u110 110),(R (R (R Z701 u77 77) u80 80) u110 110)⟩,⟨Z1757,Z5761,Z1757,Z1757⟩,⟨(R Z2663 u99 99),Z6682,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3759,(R Z7436 u80 80),Z3759,Z3759⟩⟩,⟨⟨(R u27 Z926 27),(R (R Z5069 u84 84) u117 117),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R Z1971 u110 110),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2940 57),Z6793,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4050 u14 14) u84 84),(R (R Z7593 u28 28) u108 108),(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7660 u99 99),(R u65 Z23 65)⟩,⟨(R Z994 u28 28),(R Z5146 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2023 71),Z6008,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6816,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,(R Z4634 u117 117),Z7815,Z287⟩,⟨Z1193,(R (R Z5295 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u36 Z2262 36),(R Z6300 u80 80),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3325,(R Z6964 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z470,(R (R Z4835 u56 56) u120 120),Z470,Z470⟩,⟨(R Z1600 u91 91),(R (R Z5629 u56 56) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2518 57),Z6526,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z7223 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z777,(R (R Z4987 u14 14) u117 117),Z777,Z777⟩,⟨(R u36 Z1829 36),(R Z5784 u117 117),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6731,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3830,(R (R Z7472 u80 80) u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4238 u117 117),(R (R Z7714 u99 99) u108 108),(R u1 Z40 1)⟩,⟨Z1076,(R (R Z5177 u84 84) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2091 57),Z6072,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6843 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4686,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),Z5514,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6358,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3382,(R Z7017 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z546,Z4881,Z546,Z546⟩,⟨Z1643,Z5710,Z1643,Z1643⟩,⟨(R Z2585 u58 58),Z6580,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3616,(R Z7283 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z845 65),(R Z5029 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1893,Z1893⟩,⟨(R u62 Z2777 62),Z6750,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3875,Z7520,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,(R Z4408 u117 117),(R (R Z7751 u28 28) u99 99),Z88⟩,⟨Z1119,(R Z5234 u127 127),Z1119,Z1119⟩,⟨Z2143,(R Z6172 u77 77),Z2143,Z2143⟩,⟨(R u62 Z3181 62),Z6862,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4721 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5559,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2427 u43 43),Z6416,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3443,Z7083,Z3443,Z3443⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4910 u14 14) u84 84),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u36 Z1713 36),(R Z5737 u127 127),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2620,(R (R Z6638 u99 99) u108 108),Z2620,Z2620⟩,⟨Z3708,(R (R Z7388 u77 77) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5048 u14 14) u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1945,(R (R Z5854 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2842,(R (R Z6772 u77 77) u99 99),Z2842,Z2842⟩,⟨(R Z3974 u14 14),Z7569,(R Z3974 u14 14),(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4543 u56 56) u120 120),(R Z7791 u108 108),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1146 7),Z5270,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2228 107),(R (R Z6236 u77 77) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3232 u64 64),Z6883,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4750 u14 14) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1530 126),(R Z5586 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2472,Z6472,Z2472,Z2472⟩,⟨Z3512,(R Z7145 u99 99),Z3512,Z3512⟩⟩,⟨⟨Z705,(R Z4932 u14 14),Z705,Z705⟩,⟨(R Z1761 u100 100),Z5766,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2668,Z6708,Z2668,Z2668⟩,⟨Z3776,(R (R Z7444 u28 28) u80 80),Z3776,Z3776⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5102 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1977,Z5964,Z1977,Z1977⟩,⟨(R u121 Z2949 121),Z6798,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4100 u14 14),(R Z7605 u99 99),(R Z4100 u14 14),(R Z4100 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4182 u84 84),(R Z7692 u28 28),(R u65 Z27 65)⟩,⟨Z1044,(R Z5151 u84 84),Z1044,Z1044⟩,⟨(R u36 Z2043 36),Z6020,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u57 Z3020 57),(R Z6822 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z291,(R (R Z4640 u56 56) u120 120),(R (R Z7829 u99 99) u108 108),Z291⟩,⟨(R Z1205 u56 56),Z5301,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2299,(R (R Z6312 u28 28) u80 80),Z2299,Z2299⟩,⟨Z3337,(R Z6978 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z481,(R (R Z4856 u56 56) u120 120),Z481,Z481⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5637 u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2525 57),(R Z6536 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3575,Z7243,Z3575,Z3575⟩⟩,⟨⟨(R Z781 u14 14),(R Z5002 u14 14),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u36 Z1833 36),(R Z5788 u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2725,Z6735,Z2725,Z2725⟩,⟨Z3841,Z7490,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4243 u56 56) u120 120),(R Z7727 u108 108),(R u1 Z44 1)⟩,⟨Z1082,(R (R Z5182 u84 84) u127 127),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6084,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3115,(R Z6849 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4700 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z5518 u56 56) u120 120),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u62 Z2354 62),Z6368,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,(R Z7033 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z551,(R Z4890 u117 117),Z551,Z551⟩,⟨(R Z1658 u80 80),Z5715,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2590,Z6596,Z2590,Z2590⟩,⟨Z3642,(R Z7307 u77 77),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R Z5034 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1898,Z1898⟩,⟨(R u62 Z2790 62),Z6755,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3879,(R Z7526 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4416,(R Z7761 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,Z5241,Z1125,Z1125⟩,⟨Z2151,Z6188,Z2151,Z2151⟩,⟨(R u126 Z3197 126),(R Z6867 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,(R Z5565 u127 127),Z1447,Z1447⟩,⟨(R u107 Z2432 107),Z6432,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3470,Z7090,Z3470,Z3470⟩⟩,⟨⟨Z615,(R (R Z4915 u14 14) u84 84),Z615,Z615⟩,⟨(R u36 Z1726 36),(R (R Z5744 u56 56) u120 120),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2635,(R Z6648 u99 99),Z2635,Z2635⟩,⟨Z3715,(R (R Z7404 u80 80) u99 99),Z3715,Z3715⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5054 u14 14) u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1951,(R (R Z5860 u56 56) u120 120),Z1951,Z1951⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6779 u80 80),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4010,Z7579,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4567,(R Z7798 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),Z5275,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z6252 u77 77),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨(R u126 Z3302 126),(R Z6897 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4774,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1542 126),Z5602,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2480 u64 64),Z6486,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3525,(R (R Z7154 u99 99) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z714 7),(R Z4968 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1771 36),(R Z5770 u117 117),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2675,Z6714,Z2675,Z2675⟩,⟨Z3783,(R (R Z7451 u28 28) u80 80),Z3783,Z3783⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1987 7),Z5976,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),(R Z6802 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z4112 u14 14) u56 56) u120 120),(R Z7616 u99 99),(R (R (R Z4112 u14 14) u56 56) u120 120),(R (R (R Z4112 u14 14) u56 56) u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32051 ok32051)
