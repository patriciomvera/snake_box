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
private def s30131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109955994943499) (lf 57349) (lf 57349)) (node (lf 1035927981531652230) (lf 918839882200645684) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509461699) (lf 138001058578458) (lf 129206509461699) (lf 129206509461699)) (node (lf 1657385143260479536) (lf 828759098526138390) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1155085) (lf 1053962166686400523) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 128655343566906) (lf 35737416605737) (lf 35737416605737)) (node (lf 8265082710607389065360) (lf 134703329247300) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105595) (lf 127555697705030) (lf 2105595) (lf 2105595))) (node (node (lf 10403111059) (lf 1008892085149630492) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 128657491050586) (lf 1531963) (lf 1531963)) (node (lf 1576312102422429726) (lf 6051198663690790535176) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3440941)) (node (node (lf 103364630315148) (lf 1053965465221333032) (lf 103364630315148) (lf 103364630315148)) (node (lf 1017928978064244931) (lf 1130488178260787212) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66527500738601) (lf 6493920523659648335884) (lf 66527500738601) (lf 66527500738601)) (lf 3490139))) (node (node (node (lf 1597573) (lf 94567060504620) (lf 1597573) (lf 1597573)) (node (lf 15772000419) (lf 14630469684) (lf 15772000419) (lf 15772000419)) (node (lf 12249124497688531386380) (lf 1103486373316771876) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007251) (lf 1044936278955327514) (lf 2007251) (lf 2007251))) (node (node (lf 918820095555379332) (lf 16643981323) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3959857203) (lf 918844281857867848) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 134702925660222) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 116558702747794) (lf 1053936877918584872) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953559213) (lf 137998105485324) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 7231799291609604079624) (lf 6913040483) (lf 6913040483)) (lf 3440955)) (node (node (lf 14966579351) (lf 981879282806980652) (lf 14966579351) (lf 14966579351)) (node (lf 954875284611965122) (lf 1103496267310956556) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 109412288176133265261609034) (lf 828753600296828940) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359083))) (node (node (node (lf 4630683653) (lf 425995) (lf 4630683653) (lf 4630683653)) (node (lf 1351139264859242508) (lf 105565330604086) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5436465227) (lf 138001058676774) (lf 5436465227) (lf 5436465227)) (node (lf 958517) (lf 1044936279626416164) (lf 958517) (lf 958517))) (node (node (lf 1433735) (lf 864776894657495068) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 128656283091016) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254830104726) (lf 1103512763743715396) (lf 135254830104726) (lf 135254830104726)) (lf 3195149)) (node (node (lf 50031738724379) (lf 102261292744744) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299327662) (lf 1130488177992351752) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 107598678076771388835266596) (lf 8781388844198808289288) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162439)) (node (node (lf 15235063971) (lf 864785693166534700) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 1130507970007253012) (lf 44535120453641) (lf 44535120453641)) (node (lf 893029) (lf 7231799298206673846292) (lf 893029) (lf 893029)) (lf 3408249))) (node (node (node (lf 581639) (lf 109957874253835) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (node (lf 1071978771065200842) (lf 1103486374122078256) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 206716307144808) (lf 8560226090190170095654) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 5436219409) (lf 8043645193033766928412) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 123159530176596) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002698) (lf 1130525566220091472) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244315)) (node (node (lf 981886983952629915) (lf 1117002666804314152) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9445602264933595545776) (lf 1103492968507588616) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365787996386) (lf 936849886690279432) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3539277)) (node (node (lf 94569074278532) (lf 8634085127377715462188) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012041) (lf 134702523662358) (lf 15638012041) (lf 15638012041)) (node (lf 13503516619794991923246) (lf 882806691967041556) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060024331)))) (node (node (node (node (lf 548869) (lf 123151745089547) (lf 548869) (lf 548869)) (node (lf 57727112241189) (lf 981894675969933364) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982156300482) (lf 909811795379175450) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974931) (lf 1044936278686892054) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 1035951068658057312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477609) (lf 918839883811356736) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229187940496) (lf 134703731900490) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105581) (lf 1044957171689521246) (lf 2105581) (lf 2105581))) (node (node (lf 14161240211) (lf 1116978477548732444) (lf 14161240211) (lf 14161240211)) (node (lf 1414197357163462682) (lf 126458870415456) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 14967070927) (lf 7010429355525432049672) (lf 14967070927) (lf 14967070927)) (lf 3178801)) (node (node (lf 516127) (lf 128649974808616) (lf 516127) (lf 516127)) (node (lf 55530505183301) (lf 1130494775330652172) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047028777) (lf 666609715362562060) (lf 7047028777) (lf 7047028777)) (lf 3277151))) (node (node (node (lf 1335443) (lf 11543085067) (lf 1335443) (lf 1335443)) (node (lf 15772115119) (lf 15033172020) (lf 15772115119) (lf 15772115119)) (node (lf 130306155323595) (lf 137999715713060) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023635) (lf 8781587012478017601562) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 864776894657396764) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 9150539933640156676168) (lf 12282388643) (lf 12282388643)) (node (lf 1531287650685190164) (lf 1130517868430622782) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3285391)) (node (node (lf 1237015) (lf 112155286732840) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 16845283398) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 8191029983444245594120) (lf 15772475619) (lf 15772475619)) (lf 3211583)) (node (node (lf 794653) (lf 11543150636) (lf 794653) (lf 794653)) (node (lf 954875284410613892) (lf 1103512759985618956) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906726115) (lf 8560081960708442816524) (lf 15906726115) (lf 15906726115)) (lf 3162479))) (node (node (node (lf 11074084997) (lf 981886979388424203) (lf 11074084997) (lf 11074084997)) (node (lf 15906250925) (lf 112162400469046) (lf 15906250925) (lf 15906250925)) (node (lf 5302214727) (lf 134701315047462) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 828759099599880230) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 1053928081825628188) (lf 1695919) (lf 1695919)) (node (lf 65424633159703) (lf 116561923440716) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843401) (lf 138002668585030) (lf 1843401) (lf 1843401)) (lf 3326221)) (node (node (lf 85232590957989897410068490) (lf 918839882200645672) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 1130494775062216712) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029942616103) (lf 7453232278088559411208) (lf 61029942616103) (lf 61029942616103)) (lf 3293511)) (node (node (lf 1466531) (lf 8265060173910305767468) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 1103492969312894996) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693613) (lf 7674539170375017906196) (lf 7315693613) (lf 7315693613)) (lf 3506553))) (node (node (node (lf 1122313) (lf 954875276826345483) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 112162668904506) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 138000521019440) (lf 5436448841) (lf 5436448841)) (node (lf 17249018041) (lf 936849889374634032) (lf 17249018041) (lf 17249018041))) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 14227898452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 1103512764549021776) (lf 122610245066907) (lf 122610245066907)) (lf 3178785)) (node (node (lf 1946378261) (lf 112156897542184) (lf 1946378261) (lf 1946378261)) (node (lf 1153027620096901296) (lf 1103503963624030216) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1108016365720846502) (lf 882780298453483528) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260753)) (node (node (lf 11544076420) (lf 1116987273641754668) (lf 11544076420) (lf 11544076420)) (node (lf 58829979623499) (lf 137998776188950) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407344877742) (lf 8560145015501272629268) (lf 131407344877742) (lf 131407344877742)) (lf 85765396856843)))) (node (node (node (node (lf 548875) (lf 1105960) (lf 548875) (lf 548875)) (node (lf 26940786647049) (lf 1117004865827602484) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398212802) (lf 1103509462390210586) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1007667) (lf 8560172038198548529174) (lf 1007667) (lf 1007667))) (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 119859653066816) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 138002669437008) (lf 14698586323) (lf 14698586323)) (node (lf 1941693) (lf 8560226106682844512324) (lf 1941693) (lf 1941693))) (node (node (lf 3557007381) (lf 128653330300956) (lf 3557007381) (lf 3557007381)) (node (lf 12819325107) (lf 1117019159478976612) (lf 12819325107) (lf 12819325107)) (node (lf 6510338129) (lf 8191020976244990836744) (lf 6510338129) (lf 6510338129)) (lf 3391797)) (node (node (lf 6375596059) (lf 1117019159478976552) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 138001058463756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16644907238) (lf 8559955859918876213260) (lf 16644907238) (lf 16644907238)) (lf 3490145))) (node (node (node (lf 1089541) (lf 109955995041803) (lf 1089541) (lf 1089541)) (node (lf 128655344124076) (lf 15435874356) (lf 128655344124076) (lf 128655344124076)) (node (lf 130306155323589) (lf 1103503965503078436) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056371) (lf 7674593222366639472676) (lf 2056371) (lf 2056371))) (node (node (lf 647199) (lf 85768618180636) (lf 647199) (lf 647199)) (node (lf 837769598262853778) (lf 9150593976835685220424) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295802005) (lf 1130531062570352702) (lf 14295802005) (lf 14295802005)) (lf 3482023)) (node (node (lf 12282224791) (lf 6711312424) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 1103458883646619656) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772442787) (lf 6125057697579801018376) (lf 15772442787) (lf 15772442787)) (lf 3408193)) (node (node (lf 794689) (lf 100067101294636) (lf 794689) (lf 794689)) (node (lf 12027736542807803314182) (lf 1130488178797658132) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943819) (lf 1044936278015803404) (lf 16040943819) (lf 16040943819)) (lf 3441009))) (node (node (node (lf 13221601413) (lf 900825487650652224) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 8486484158687564480566) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1103496269055787046) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 882806693175001126) (lf 16712130743) (lf 16712130743))) (node (node (lf 139277) (lf 8486322014807327686684) (lf 139277) (lf 139277)) (node (lf 105015777091751) (lf 1117004865827799116) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950549) (lf 134706147213382) (lf 16711950549) (lf 16711950549)) (lf 3260687)) (node (node (lf 102814874558611) (lf 105559827677224) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421881) (lf 101164197568520) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 828759097586614280) (lf 61029808136231) (lf 61029808136231)) (lf 3195211)) (node (node (lf 24741763391493) (lf 954857685714108460) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035269) (lf 1130531059751780372) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906480301) (lf 7674584206371291693076) (lf 15906480301) (lf 15906480301)) (lf 3375485))) (node (node (node (lf 900799099506311300) (lf 1008922871206674443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1564847) (lf 9150566947541339553850) (lf 1564847) (lf 1564847)) (node (lf 114912858317001) (lf 1130517867491098672) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007723) (lf 8781695110963702595632) (lf 1007723) (lf 1007723))) (node (node (lf 1204243) (lf 9150503880653881835548) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 136353669906516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868826) (lf 1103512766159634536) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162407)) (node (node (lf 1279038238836817932) (lf 1053958868151468072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033746499) (lf 1103512759717183496) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 1044909887320539144) (lf 57731273498697) (lf 57731273498697)) (lf 3424597)) (node (node (lf 88859811120682653817520134) (lf 136350985551916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 1130525562327777302) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1076488969238724782) (lf 936830091722801172) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 954848888546885643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828887084204043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940892388331929636) (lf 1117009263874179124) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388921869) (lf 1130494776941264932) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 8781695096670051434518) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112710479093893) (lf 15435874315) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995960976) (lf 1053947873035321408) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728707) (lf 127555697860712) (lf 1728707) (lf 1728707)) (node (lf 17248821441) (lf 8560226109981379395658) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525670547) (lf 954857684640038952) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029082) (lf 16643981412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490641) (lf 6051207670890045292552) (lf 141302345490641) (lf 141302345490641)) (lf 3522869)) (node (node (lf 10671579287) (lf 16643981352) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 134699570216972) (lf 117111747289283) (lf 117111747289283)) (node (lf 16644907208) (lf 828747003226963980) (lf 16644907208) (lf 16644907208)) (lf 3424613))) (node (node (node (lf 4630585349) (lf 119852807651339) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 837769592960401462) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697804) (lf 1130534359360454692) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224480056518695862450) (lf 792723699068698660) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 7822194192156302082076) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 13422592072) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2023647) (lf 1103496271069052996) (lf 2023647) (lf 2023647)) (lf 3227913)) (node (node (lf 188425) (lf 1053942375476805672) (lf 188425) (lf 188425)) (node (lf 106115691372703) (lf 666607519896076296) (lf 106115691372703) (lf 106115691372703)) (node (lf 59930162274341) (lf 7453223270889304653832) (lf 59930162274341) (lf 59930162274341)) (lf 3178821)) (node (node (lf 6644097059) (lf 102266124582956) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453701) (lf 1103478675661520916) (lf 44535120453701) (lf 44535120453701)) (node (lf 893035) (lf 8781695091172493295628) (lf 893035) (lf 893035)) (lf 3359091))) (node (node (node (lf 1105927) (lf 954873081225707592) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 12214632502) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 1130531060959739942) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 999900283486847014) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 8043618171436002656284) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 128656551526476) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 1130525565817438282) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 120409073901723) (lf 918844280247222312) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744817) (lf 1103489669972656136) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 8781442887394336833544) (lf 131407277777063) (lf 131407277777063)) (lf 3375437)) (node (node (lf 55528088969221) (lf 8634058105779951190060) (lf 55528088969221) (lf 55528088969221)) (node (lf 128106595131529) (lf 1130493676490096662) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960527) (lf 7674593213570546450452) (lf 7449960527) (lf 7449960527)) (lf 3473789))) (node (node (node (lf 109960827576452) (lf 14228185172) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040583343) (lf 1116994970223149114) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 1103512762401538096) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056411) (lf 936856486981271620) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 9150539909450900865052) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 1117012562409193562) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 5682227753418909384712) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 86321998758028) (lf 1053962166686400552) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161584323) (lf 666609718919331852) (lf 14161584323) (lf 14161584323)) (node (lf 8121032805) (lf 5534689831825006821388) (lf 8121032805) (lf 8121032805)) (lf 3359067)) (node (node (lf 127005875364007) (lf 864793387331960884) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 1130534358420930582) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449747505) (lf 828752501456273430) (lf 7449747505) (lf 7449747505)) (lf 10469212171))))) (node (node (node (node (node (lf 90117) (lf 112155286634507) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 954868679756480564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 1130507970409906202) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657384043480219696) (lf 882806692101259286) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 42334217805837) (lf 14630838362) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703017) (lf 136351925076026) (lf 3288703017) (lf 3288703017)) (node (lf 941365585509941392) (lf 16443179078) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056429) (lf 130854232637510) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 9150593952646429409308) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 136354072559706) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321435) (lf 6124985639985762959368) (lf 15101321435) (lf 15101321435)) (lf 3457325)) (node (node (lf 1302559) (lf 1117015860944044072) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1103472078054785036) (lf 1613893) (lf 1613893)) (node (lf 57731139051561) (lf 828743704692031500) (lf 57731139051561) (lf 57731139051561)) (lf 3539291))) (node (node (node (lf 1204359) (lf 94564711235595) (lf 1204359) (lf 1204359)) (node (lf 15772115117) (lf 123152013983796) (lf 15772115117) (lf 15772115117)) (node (lf 12249124496039062568972) (lf 1130507971080994852) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007219) (lf 8191210137324945391642) (lf 2007219) (lf 2007219))) (node (node (lf 918828891648401540) (lf 774704900767809564) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557187603) (lf 8633995070778330677320) (lf 3557187603) (lf 3557187603)) (node (lf 1531287650685304900) (lf 138001460543550) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3219847)) (node (node (lf 116558232961156) (lf 1116987273641295912) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559197) (lf 137999850315814) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 675614715594063880) (lf 7181475939) (lf 7181475939)) (lf 3473723)) (node (node (lf 14966841503) (lf 1008900880973856812) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 1130517865075179532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13355992209000642732130) (lf 8560036924712169029644) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3391851))) (node (node (node (lf 4630814725) (lf 954863185621057590) (lf 4630814725) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 109963377180726) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465223) (lf 1130507971215212582) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 8560226089090658467876) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 918820090991247388) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 136352864600136) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843413) (lf 1130534361507938372) (lf 1843413) (lf 1843413)) (lf 3244301)) (node (node (lf 50029859659795) (lf 1053944574500093992) (lf 50029859659795) (lf 50029859659795)) (node (lf 864796144299327646) (lf 1103472077786349576) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 107598678076773038304034852) (lf 6494001586253917896712) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211591)) (node (node (lf 1368227) (lf 9150449846254446313516) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 1103489670777962516) (lf 57729259986953) (lf 57729259986953)) (node (lf 893005) (lf 675621312663830548) (lf 893005) (lf 893005)) (lf 3424633))) (node (node (node (lf 1122439) (lf 1053952271081603083) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 8633941019886220738618) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1130507971886301232) (lf 1712209) (lf 1712209)) (node (lf 17249018103) (lf 8560289140584953397286) (lf 17249018103) (lf 17249018103))) (node (node (lf 9731940489) (lf 864776897073512476) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 1035944469373681748) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844703002650) (lf 1103509466014089296) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277083)) (node (node (lf 981886983818403986) (lf 13422362664) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1153027620231151800) (lf 1130514566271811592) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1071984270166999206) (lf 1044936277747367944) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3178833)) (node (node (lf 11544076450) (lf 9150593961442522431532) (lf 11544076450) (lf 11544076450)) (node (lf 1044949476249731208) (lf 1103486372377247766) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407411994831) (lf 101165002440724) (lf 131407411994831) (lf 131407411994831)) (lf 123154362793995)))) (node (node (node (node (lf 548871) (lf 126452897726504) (lf 548871) (lf 548871)) (node (lf 26940786663433) (lf 1117002666804314164) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576194228418) (lf 1130514567479771162) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 974899) (lf 1071957876451164182) (lf 974899) (lf 974899))) (node (node (lf 81000834017453136398098442) (lf 1053965465221333003) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288670225) (lf 116561118134336) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 138002266783818) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 1071984267011932264) (lf 2105533) (lf 2105533))) (node (node (lf 7748434236364146507923) (lf 10469802012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819341499) (lf 128657893703776) (lf 12819341499) (lf 12819341499)) (node (lf 14967070879) (lf 7231790284410349322248) (lf 14967070879) (lf 14967070879)) (lf 3211569)) (node (node (lf 778271) (lf 136347495727144) (lf 778271) (lf 778271)) (node (lf 55531042054213) (lf 1103478675124649996) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500509225) (lf 7453151215494289850380) (lf 66527500509225) (lf 66527500509225)) (lf 3318163))) (node (node (node (lf 1597587) (lf 102263641554996) (lf 1597587) (lf 1597587)) (node (lf 15772115107) (lf 128649974808628) (lf 15772115107) (lf 15772115107)) (node (lf 114912724082829) (lf 1130514568150859812) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 6494001601647080685604) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 918820090991149084) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 116561655005256) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 1130525565012131902) (lf 14295916741) (lf 14295916741)) (lf 3318163)) (node (node (lf 10256632915856606773254) (lf 116553870114856) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96111964126363120197550110) (lf 138002266234954) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 8559964864919107715080) (lf 15504007363) (lf 15504007363)) (lf 3244351)) (node (node (lf 6510092317) (lf 8043600165833586163756) (lf 6510092317) (lf 6510092317)) (node (lf 954875284611965060) (lf 1130534357749841932) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906726091) (lf 882806691430170636) (lf 15906726091) (lf 15906726091)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 102261292744715) (lf 13221568645) (lf 13221568645)) (node (lf 11611185293) (lf 8634031089679745056822) (lf 11611185293) (lf 11611185293)) (node (lf 6375989323) (lf 137999849930790) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 792724798580326438) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837191354318982) (lf 1116978477548339228) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11437512784544503578662) (lf 1008918473428697164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040033) (lf 138003608223814) (lf 2040033) (lf 2040033)) (lf 3162383)) (node (node (lf 87421711769747) (lf 954868679756480552) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 1103478674856214536) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 7674593206973476683784) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)) (node (node (lf 1859747) (lf 918828888695078956) (lf 1859747) (lf 1859747)) (node (lf 57729796874249) (lf 1130514567077117972) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315497005) (lf 6125057704176870785044) (lf 7315497005) (lf 7315497005)) (lf 3539321))) (node (node (node (lf 4899282953) (lf 1053954470104891403) (lf 4899282953) (lf 4899282953)) (node (lf 12819243183) (lf 9150539925943575281722) (lf 12819243183) (lf 12819243183)) (node (lf 6510223437) (lf 1103492971191943216) (lf 6510223437) (lf 6510223437)) (node (lf 16712016057) (lf 1044936280431722544) (lf 16712016057) (lf 16712016057))) (node (node (lf 14026940553) (lf 9150485866255372320796) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925142) (lf 126458065109076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 1130534362313244752) (lf 122610245001371) (lf 122610245001371)) (lf 3277089)) (node (node (lf 1946378253) (lf 1117004865827602472) (lf 1946378253) (lf 1946378253)) (node (lf 1597507) (lf 1130525561388253192) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 7674728314962298044424) (lf 1908841) (lf 1908841)) (lf 3342673)) (node (node (lf 1368103) (lf 11543543852) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1130514567211335702) (lf 58829979639883) (lf 58829979639883)) (node (lf 1076488969238724782) (lf 882786895523250196) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 864776894657298439)))) (node (node (node (node (lf 286739) (lf 327691) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 13690830900) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 1130531060154433562) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 936831191234428950) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 15033171979) (lf 112710479126669) (lf 112710479126669)) (node (lf 864788446912544912) (lf 1008911876358930496) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 134705074077790) (lf 14295916739) (lf 14295916739)) (node (lf 1153058959936815292) (lf 8781695121958818873412) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 5704491029) (lf 136349911810076) (lf 5704491029) (lf 5704491029)) (node (lf 105015911276699) (lf 15435874404) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818512) (lf 8559955857719852957704) (lf 193520556818512) (lf 193520556818512)) (lf 3424565)) (node (node (lf 4228112407) (lf 15435874344) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 1103486371706159116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638249672) (lf 8781316788803793485836) (lf 15638249672) (lf 15638249672)) (lf 3514795))) (node (node (node (lf 872488965) (lf 112155286732811) (lf 872488965) (lf 872488965)) (node (lf 128655344107682) (lf 1117021358502264884) (lf 128655344107682) (lf 128655344107682)) (node (lf 114912724033677) (lf 1130525563267301412) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 8191102056431446442020) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 1116978477548240924) (lf 647215) (lf 647215)) (node (lf 1387172460461703204) (lf 123158724870216) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1098995421161226388) (lf 1130534361105285182) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3514795)) (node (node (lf 819742003734659206) (lf 136347495333928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405487) (lf 1130480481410842632) (lf 106115691405487) (lf 106115691405487)) (node (lf 1053968771877191842) (lf 6493992579054663139336) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3440961)) (node (node (lf 10625756967207314882576) (lf 837764095402262572) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 12027736546106405347334) (lf 1103472078591655956) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15772442827) (lf 7453340366678639755276) (lf 15772442827) (lf 15772442827)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 918839882200645643) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 119858981978166) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 1130517866820010022) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 101166210400294) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 100066027552796) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 13691027532) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711852233) (lf 138004682096710) (lf 16711852233) (lf 16711852233)) (lf 3293455)) (node (node (lf 120407060603027) (lf 1053947873035026472) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421873) (lf 138001058430984) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777123) (lf 792708305905909768) (lf 131407277777123) (lf 131407277777123)) (lf 3244363)) (node (node (lf 55528357437477) (lf 8634031084182186917932) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455598217) (lf 1130534358286712852) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307833036972) (lf 8560027921910960783380) (lf 130307833036972) (lf 130307833036972)) (lf 3391869))) (node (node (node (lf 900799099506311300) (lf 116554944118795) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1958063) (lf 119859250413626) (lf 1958063) (lf 1958063)) (node (lf 123709085573325) (lf 1130525564072607792) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007707) (lf 882809992917844030) (lf 1007707) (lf 1007707))) (node (node (lf 1812111379) (lf 112160655638556) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 8634085152666482901082) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126021967331803290) (lf 1130534363923857512) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3211559)) (node (node (lf 86322065875085) (lf 1117009263874179112) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570617411) (lf 1130534357481406472) (lf 5570617411) (lf 5570617411)) (node (lf 8121032807) (lf 8560226073697495678984) (lf 8121032807) (lf 8121032807)) (lf 3473749)) (node (node (lf 88859811120685952419553286) (lf 981884780365135924) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113813212455107) (lf 1103509462121775126) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449976881) (lf 1044916484390305812) (lf 7449976881) (lf 7449976881)) (lf 981870486713761803)))) (node (node (node (node (lf 1106053) (lf 954857684640038923) (lf 1106053) (lf 1106053)) (node (lf 12550791341) (lf 14227767348) (lf 12550791341) (lf 12550791341)) (node (lf 42336231399437) (lf 1103478676735262756) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 828753601236353050) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835717) (lf 15704342535) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995944592) (lf 12885721152) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728659) (lf 138004682702958) (lf 1728659) (lf 1728659)) (node (lf 141303889002688) (lf 8781695128555888640080) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 117108525670533) (lf 981879282806915112) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559227) (lf 128658296356966) (lf 12953559227) (lf 12953559227)) (node (lf 17248821457) (lf 6124994647185017716744) (lf 17248821457) (lf 17248821457)) (lf 3359031)) (node (node (lf 12819095707) (lf 819749693805723692) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 137998105100300) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925227) (lf 7453178237092054122508) (lf 1925227) (lf 1925227)) (lf 3457381))) (node (node (node (lf 1409392645) (lf 6711312395) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 8486340043499488362550) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 1103478676869480486) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 991349) (lf 7453277329477995986980) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 774704904525938716) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 9150620998433449492552) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 936856482887630916) (lf 1826967) (lf 1826967)) (lf 3293449)) (node (node (lf 172041) (lf 12214255656) (lf 172041) (lf 172041)) (node (lf 105015911309487) (lf 1130484879457419272) (lf 105015911309487) (lf 105015911309487)) (node (lf 107598678076773038304280644) (lf 7674584199774221926408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205)) (node (node (lf 11208532131) (lf 7527136367765052981292) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 1130500273425743892) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742821) (lf 6124994653782087483412) (lf 7315742821) (lf 7315742821)) (lf 3391859))) (node (node (node (lf 73735) (lf 954873077803057163) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 8634112154473037873206) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1103512761730449446) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583272) (lf 1044936279760633894) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957257) (lf 8264979100320919928860) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 136353133035596) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 1103509465611436106) (lf 52232909905947) (lf 52232909905947)) (lf 3326231)) (node (node (lf 120409073868947) (lf 954873077803057192) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171377) (lf 1130511267736879112) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805324288167) (lf 855785093397463048) (lf 135805324288167) (lf 135805324288167)) (lf 3440973)) (node (node (lf 55528894341157) (lf 9150566939844758159404) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 1130494776001740822) (lf 15638077641) (lf 15638077641)) (node (lf 7449960495) (lf 8560036929110215540756) (lf 7449960495) (lf 7449960495)) (lf 3506557))) (node (node (node (lf 106507) (lf 14227767307) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 12483067962) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1130534360165761072) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056379) (lf 1044942878038360132) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 14630551642) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034767) (lf 828739306377019400) (lf 53332690034767) (lf 53332690034767)) (lf 3326247)) (node (node (lf 103364630364308) (lf 1117012562409111592) (lf 103364630364308) (lf 103364630364308)) (node (lf 15235326147) (lf 1130484879725854732) (lf 15235326147) (lf 15235326147)) (node (lf 7047258185) (lf 5682263784414951669772) (lf 7047258185) (lf 7047258185)) (lf 3391835)) (node (node (lf 819750800901554310) (lf 981886979388424244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206375243971) (lf 1130493676758532122) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315726385) (lf 8560027923010472411158) (lf 7315726385) (lf 7315726385)) (lf 94560953106443))))) (node (node (node (node (node (lf 155653) (lf 116557292929064) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 1008911876090232884) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 1130511268944838682) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007735) (lf 101165136658454) (lf 1007735) (lf 1007735))) (node (node (lf 80999653353768227677749252) (lf 14630469643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362477613) (lf 109964048269376) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322190992) (lf 12349038662) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056381) (lf 1044946176573243466) (lf 2056381) (lf 2056381))) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (node (lf 1414197357364863026) (lf 1053965465221365856) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 123710025195727) (lf 6493920521460625080328) (lf 123710025195727) (lf 123710025195727)) (lf 3506477)) (node (node (lf 253979) (lf 15033172008) (lf 253979) (lf 253979)) (node (lf 55530505150531) (lf 1130493675819008012) (lf 55530505150531) (lf 55530505150531)) (node (lf 8121032777) (lf 7010429357724455305228) (lf 8121032777) (lf 8121032777)) (lf 3162463))) (node (node (node (lf 1335431) (lf 1053936877918584843) (lf 1335431) (lf 1335431)) (node (lf 12550791331) (lf 1053965465221333044) (lf 12550791331) (lf 12550791331)) (node (lf 12249124497688531337228) (lf 1103489671851704356) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056439) (lf 7674755346455666966554) (lf 2056439) (lf 2056439))) (node (node (lf 918828892453732493) (lf 85765396955164) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3959873587) (lf 9150503904843137646664) (lf 3959873587) (lf 3959873587)) (node (lf 1531287650685304852) (lf 1130514569895690302) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3227907)) (node (node (lf 954848892909928580) (lf 11543085096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 138000521404464) (lf 12684992669) (lf 12684992669)) (node (lf 6778806339) (lf 7453160220494521352200) (lf 6778806339) (lf 6778806339)) (lf 3506491)) (node (node (lf 794655) (lf 94564711301164) (lf 794655) (lf 794655)) (node (lf 918844288368394372) (lf 1130525561656688652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13355992207901063921738) (lf 828759097855049740) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3441003))) (node (node (node (lf 9463472261) (lf 864793387331960843) (lf 9463472261) (lf 9463472261)) (node (lf 11879686309) (lf 7822338321638029361206) (lf 11879686309) (lf 11879686309)) (node (lf 6376005711) (lf 1103489671985922086) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 8560289139485441769508) (lf 2007253) (lf 2007253))) (node (node (lf 1433759) (lf 981870486713958428) (lf 1433759) (lf 1433759)) (node (lf 65425170161703) (lf 954875277900152908) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745097) (lf 138002265882694) (lf 1745097) (lf 1745097)) (lf 3260685)) (node (node (lf 50031738740763) (lf 1116994970222805032) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144299262110) (lf 1130493675550572552) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892455) (lf 828753600028393480) (lf 1892455) (lf 1892455)) (lf 3227975)) (node (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 134700107087892) (lf 57729796874309) (lf 57729796874309)) (node (lf 892973) (lf 8559964871516177481748) (lf 892973) (lf 892973)) (lf 3449251))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 105565599039546) (lf 7449600047) (lf 7449600047)) (node (lf 5436465225) (lf 1103489672657010736) (lf 5436465225) (lf 5436465225)) (node (lf 17249018089) (lf 882806693846089776) (lf 17249018089) (lf 17249018089))) (node (node (lf 11879456909) (lf 8633941003393546321948) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 1053958868151599188) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844702937114) (lf 1044949471014486096) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326235)) (node (node (lf 981886983952621714) (lf 954875276826345512) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1153027620231151792) (lf 1103496267042521096) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1108013067185963174) (lf 1071957875511640072) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3211601)) (node (node (lf 11074289796) (lf 123156845821996) (lf 11074289796) (lf 11074289796)) (node (lf 1663051) (lf 1130507970141470742) (lf 1663051) (lf 1663051)) (node (lf 131407411994799) (lf 936849887495585812) (lf 131407411994799) (lf 131407411994799)) (lf 774704900767711243)))) (node (node (node (node (lf 155659) (lf 126450682626059) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 13422362676) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173398221003) (lf 1130517866014703642) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1007715) (lf 882787995034877974) (lf 1007715) (lf 1007715))) (node (node (lf 86321394720901) (lf 1117015861950873696) (lf 86321394720901) (lf 86321394720901)) (node (lf 91880723694654925561987088) (lf 8265123235300205346880) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107603027) (lf 134704134553680) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 936856480001867844) (lf 2007277) (lf 2007277))) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 136354475212896) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008928926708908190) (lf 666607516339306504) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309873)) (node (node (lf 2080595991) (lf 819240) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1130500272888872972) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835915977) (lf 7674512144379207122956) (lf 136904835915977) (lf 136904835915977)) (lf 3342687))) (node (node (node (lf 1597603) (lf 105557411659787) (lf 1597603) (lf 1597603)) (node (lf 102266259734690) (lf 136347495727156) (lf 102266259734690) (lf 102266259734690)) (node (lf 112713566560397) (lf 1103496268921569316) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 828753601907441700) (lf 2056419) (lf 2056419))) (node (node (lf 385031) (lf 954848888546983964) (lf 385031) (lf 385031)) (node (lf 12550824099) (lf 9150566955237920948296) (lf 12550824099) (lf 12550824099)) (node (lf 14295916693) (lf 1103509464806129726) (lf 14295916693) (lf 14295916693)) (lf 3350935)) (node (node (lf 10671546515) (lf 119852807651368) (lf 10671546515) (lf 10671546515)) (node (lf 11732417495893935505438) (lf 138003608412254) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007331) (lf 828747002958528520) (lf 15504007331) (lf 15504007331)) (lf 3277119)) (node (node (lf 532497) (lf 819749696892747820) (lf 532497) (lf 532497)) (node (lf 12027628456416746422278) (lf 1103464382010146836) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407411962059) (lf 936849886958714892) (lf 131407411962059) (lf 131407411962059)) (lf 3309935))) (node (node (node (lf 10000375941) (lf 1053944574500093963) (lf 10000375941) (lf 10000375941)) (node (lf 15906218125) (lf 9150539923744552026166) (lf 15906218125) (lf 15906218125)) (node (lf 7449731147) (lf 1103492970520854566) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 8560081975002093977638) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 10469408796) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 9150593979034708475980) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040009) (lf 134705744511046) (lf 2040009) (lf 2040009)) (lf 3211535)) (node (node (lf 102815008792731) (lf 981890277923356712) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592305) (lf 1130500272620437512) (lf 4362592305) (lf 4362592305)) (node (lf 61029808365607) (lf 8191102041038283653128) (lf 61029808365607) (lf 61029808365607)) (lf 3408201)) (node (node (lf 1351717) (lf 8633995055385167888428) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077006856) (lf 1103496267847827476) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906726093) (lf 6493992585651732906004) (lf 15906726093) (lf 15906726093)) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 13690830859) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 116560715481146) (lf 16040468655) (lf 16040468655)) (node (lf 6510223433) (lf 1130514568956166192) (lf 6510223433) (lf 6510223433)) (node (lf 9445854497302812360888) (lf 8560145030894435418160) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 9150639019429028773972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 1103509466953613406) (lf 120410684874907) (lf 120410684874907)) (lf 3178789)) (node (node (lf 15944730714125) (lf 13690830888) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 1103509461182251016) (lf 4765294659) (lf 4765294659)) (node (lf 7047274597) (lf 8560172030501967134728) (lf 7047274597) (lf 7047274597)) (lf 3375445)) (node (node (lf 88858040197222780681601030) (lf 9150638997438796218412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 1103496267982045206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407344681134) (lf 7674728321559367811092) (lf 131407344681134) (lf 131407344681134)) (lf 918820090991050763)))) (node (node (node (node (lf 548883) (lf 94567060111404) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 116554944118836) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 1130534358689366042) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 1044917583901933590) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 128649974808587) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995961004) (lf 8634085138372831739968) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 138003608961118) (lf 14295916691) (lf 14295916691)) (node (lf 17249018081) (lf 1044949469739221062) (lf 17249018081) (lf 17249018081))) (node (node (lf 5704687637) (lf 819749693805658152) (lf 5704687637) (lf 5704687637)) (node (lf 12819325083) (lf 1117021358502264932) (lf 12819325083) (lf 12819325083)) (node (lf 15101321425) (lf 8781316786604770230280) (lf 15101321425) (lf 15101321425)) (lf 3473717)) (node (node (lf 6375596055) (lf 1117021358502264872) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 1130507969470382092) (lf 112713432342723) (lf 112713432342723)) (node (lf 136355080093896) (lf 828744804203675660) (lf 136355080093896) (lf 136355080093896)) (lf 3375461))) (node (node (node (lf 1409359877) (lf 116557292929076) (lf 1409359877) (lf 1409359877)) (node (lf 128655344124066) (lf 15704342580) (lf 128655344124066) (lf 128655344124066)) (node (lf 130306155323533) (lf 1103509463061299236) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 8560036937906308562980) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 10469310492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703188) (lf 1053952271081832520) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1827027) (lf 134703328313412) (lf 1827027) (lf 1827027)) (lf 3178761)) (node (node (lf 188437) (lf 426024) (lf 188437) (lf 188437)) (node (lf 106115691405471) (lf 666607519493423112) (lf 106115691405471) (lf 106115691405471)) (node (lf 59930430971973) (lf 828752500516749320) (lf 59930430971973) (lf 59930430971973)) (lf 3473729)) (node (node (lf 1335331) (lf 8633913990591875072044) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 1103473178103300116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234498250) (lf 8560145011103226118156) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 12885426183) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 8634085132875273601078) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 1130525563401519142) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 909828290939273254) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 7527109337371195686940) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 126457528238156) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950537) (lf 1103496271471706186) (lf 16711950537) (lf 16711950537)) (lf 3326223)) (node (node (lf 120409073885339) (lf 1116998268757737512) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389105) (lf 1103486371437723656) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 7453277314084833198088) (lf 128108608643239) (lf 128108608643239)) (lf 3260747)) (node (node (lf 29139809902597) (lf 9150539918246993887276) (lf 29139809902597) (lf 29139809902597)) (node (lf 15638012101) (lf 1130488178931875862) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 6494001592850987663380) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 109960357789828) (lf 1053958868151468043) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226791) (lf 123157785346106) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 1103509463866605616) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007675) (lf 104465953243198) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 954848889621086236) (lf 1812127763) (lf 1812127763)) (node (lf 12886417590) (lf 9150593986731289870426) (lf 12886417590) (lf 12886417590)) (node (lf 1126020317460381850) (lf 5460866824533992112136) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227943)) (node (node (lf 103914386186381) (lf 14227767336) (lf 103914386186381) (lf 103914386186381)) (node (lf 6644359235) (lf 666609718516678668) (lf 6644359235) (lf 6644359235)) (node (lf 7047274569) (lf 8560289124092278980616) (lf 7047274569) (lf 7047274569)) (lf 3490133)) (node (node (lf 88859811120685952352403462) (lf 100062269456436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 1130531059885998102) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449944145) (lf 7674755343157132083220) (lf 7449944145) (lf 7449944145)) (lf 1008892084880637963)))) (node (node (node (node (lf 1204357) (lf 981879282806915083) (lf 1204357) (lf 1204357)) (node (lf 15772016813) (lf 1053962166686400564) (lf 15772016813) (lf 15772016813)) (node (lf 44535388872717) (lf 1130500274499485732) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 7674638252865355120666) (lf 2056437) (lf 2056437))) (node (node (lf 112711552966797) (lf 15704342539) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 128655746220096) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1103489673596534846) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 8781695136252470034526) (lf 3162371) (lf 3162371))) (node (node (lf 85771907383428) (lf 1008900880973791272) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107373) (lf 136354877866086) (lf 12685107373) (lf 12685107373)) (node (lf 140752589668560) (lf 6493929528659879837704) (lf 140752589668560) (lf 140752589668560)) (lf 3359035)) (node (node (lf 14966579355) (lf 837764092583641132) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 909804098797781004) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030211084363) (lf 7674539165976971395084) (lf 61030211084363) (lf 61030211084363)) (lf 3506533))) (node (node (node (lf 2483134469) (lf 425991) (lf 2483134469) (lf 2483134469)) (node (lf 1351139265060642852) (lf 102266795671606) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 1062963875027648652) (lf 1130500274633703462) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 958565) (lf 8560081973902582349860) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 9150359765465805717532) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 126457259802696) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 1130525565414785092) (lf 2023575) (lf 2023575)) (lf 3326217)) (node (node (lf 1269787) (lf 864793387331960872) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 1103464381204840456) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678076773038304280612) (lf 8191093033839028895752) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227973)) (node (node (lf 1351843) (lf 7822284272944942678060) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 134702523645972) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742797) (lf 6493929535256949604372) (lf 7315742797) (lf 7315742797)) (lf 3252619))) (node (node (node (lf 188423) (lf 1008916276754251848) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 126456051843126) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1130534359494672422) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583272) (lf 1071957877524906022) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 401425) (lf 9150422815860589019164) (lf 401425) (lf 401425)) (node (lf 105015642841239) (lf 119860995244116) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 1103512764146368586) (lf 52232909840411) (lf 52232909840411)) (lf 3162395)) (node (node (lf 837756402579759250) (lf 109957874253864) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 141300197695665) (lf 134699301781512) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 882806691161735176) (lf 131407143526567) (lf 131407143526567)) (lf 3457357)) (node (node (lf 88253503491431971867082756) (lf 119858310889516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399305) (lf 1103478675795738646) (lf 14027399305) (lf 14027399305)) (node (lf 7449927727) (lf 828759098391920660) (lf 7449927727) (lf 7449927727)) (lf 3539325))) (node (node (node (lf 221195) (lf 1008926169741606923) (lf 221195) (lf 221195)) (node (lf 35737416622125) (lf 126456320278586) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085524113) (lf 134702926594110) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007725) (lf 1071964475802632260) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 8486484144393913319452) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 126458467762266) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913153249393756454942) (lf 7453115184498247565320) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457321)) (node (node (lf 103364630364300) (lf 14630469672) (lf 103364630364300) (lf 103364630364300)) (node (lf 14161633475) (lf 1130485979237498892) (lf 14161633475) (lf 14161633475)) (node (lf 7047258153) (lf 6051198665889813790732) (lf 7047258153) (lf 7047258153)) (lf 3440987)) (node (node (lf 1035923583015338118) (lf 12482723892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 1130494776270176282) (lf 129207314784459) (lf 129207314784459)) (node (lf 7047094321) (lf 828753600967917590) (lf 7047094321) (lf 7047094321)) (lf 9060122664))))) (node (node (node (node (node (lf 286725) (lf 123154362794024) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 12885426228) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478226456770) (lf 137999044624410) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 974947) (lf 936849887629803542) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 123152013983755) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288702993) (lf 8265060184905422045248) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229322158224) (lf 16845832262) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105589) (lf 1044949475108126800) (lf 2105589) (lf 2105589))) (node (node (lf 12013756563) (lf 1053928081826021404) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 15033204832) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195679) (lf 828743704423596040) (lf 123710025195679) (lf 123710025195679)) (lf 3522861)) (node (node (lf 253975) (lf 126450683117608) (lf 253975) (lf 253975)) (node (lf 46734412161093) (lf 1103473177566429196) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032745) (lf 7231790286609372577804) (lf 8121032745) (lf 8121032745)) (lf 3244383))) (node (node (node (lf 1597575) (lf 1116987273641295879) (lf 1597575) (lf 1597575)) (node (lf 15772016803) (lf 1117015860944044084) (lf 15772016803) (lf 15772016803)) (node (lf 114912724082885) (lf 134701180829732) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 8560226083593100328986) (lf 2023651) (lf 2023651))) (node (node (lf 139275) (lf 837755296490520604) (lf 139275) (lf 139275)) (node (lf 12550856883) (lf 112163608428616) (lf 12550856883) (lf 12550856883)) (node (lf 12544308434414017740820) (lf 1103496270666399806) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3252619)) (node (node (lf 116558702747780) (lf 100059182432296) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564735) (lf 16443179131) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 7674521149379438624776) (lf 7181492323) (lf 7181492323)) (lf 3522875)) (node (node (lf 532509) (lf 1116987273641361452) (lf 532509) (lf 532509)) (node (lf 954873085387358340) (lf 1103509461450686476) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040960235) (lf 7453277316283856453644) (lf 16040960235) (lf 16040960235)) (lf 3457387))) (node (node (node (lf 10000343173) (lf 954865384644313146) (lf 10000343173) (lf 10000343173)) (node (lf 11879686285) (lf 8486421108292781178934) (lf 11879686285) (lf 11879686285)) (node (lf 7449747535) (lf 1130511269750145062) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 8781695104366632828964) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 85768618278940) (lf 1695903) (lf 1695903)) (node (lf 65425170161687) (lf 9150539935839179931724) (lf 65425170161687) (lf 65425170161687)) (node (lf 2040021) (lf 134704133701702) (lf 2040021) (lf 2040021)) (lf 3293453)) (node (node (lf 85232590831888008332066826) (lf 12482723880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144030826654) (lf 1103473177297993736) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029942616135) (lf 747672309632122888) (lf 61029942616135) (lf 61029942616135)) (lf 3260743)) (node (node (lf 15235080355) (lf 109962706092076) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 137998641971220) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693645) (lf 828747003763834900) (lf 7315693645) (lf 7315693645)) (lf 3473785))) (node (node (node (lf 1368199) (lf 13422362635) (lf 1368199) (lf 1368199)) (node (lf 1450159) (lf 109963645616186) (lf 1450159) (lf 1450159)) (node (lf 53331750395977) (lf 134701986136112) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956185273) (lf 101166881488944) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026940557) (lf 9150449837458353291292) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 1117009263874310228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388194831515674) (lf 1130531063778312272) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3490077)) (node (node (lf 1286173) (lf 1008918473160097832) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119024) (lf 1130517864806744072) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108016365787996326) (lf 8560145008904202862600) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3244369)) (node (node (lf 94569074278532) (lf 1053936877919043628) (lf 94569074278532) (lf 94569074278532)) (node (lf 50032947060803) (lf 134700241305622) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407344877774) (lf 1044936278552674324) (lf 131407344877774) (lf 131407344877774)) (lf 85770967089180)))) (node (node (node (node (lf 286731) (lf 128649974317067) (lf 286731) (lf 286731)) (node (lf 57727112241161) (lf 954875276826345524) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173263995074) (lf 1130525562596212762) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1007699) (lf 7674728322658879438870) (lf 1007699) (lf 1007699))) (node (node (lf 112709673787525) (lf 1117015860944044043) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751783085) (lf 9150566950839874437184) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745107) (lf 114361558327376) (lf 1745107) (lf 1745107)) (node (lf 2007229) (lf 1044942872669372484) (lf 2007229) (lf 2007229))) (node (node (lf 29139004465171) (lf 9150638988642703196188) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685107355) (lf 1053968763756265572) (lf 12685107355) (lf 12685107355)) (node (lf 1843297) (lf 7674512142180183867400) (lf 1843297) (lf 1843297)) (lf 3375413)) (node (node (lf 4228112411) (lf 1053968763756265512) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 134702523580428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080093896) (lf 8191020978444014092300) (lf 136355080093896) (lf 136355080093896)) (lf 3408225))) (node (node (node (lf 873787397950718084) (lf 109960223064116) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128654538801314) (lf 819252) (lf 128654538801314) (lf 128654538801314)) (node (lf 130305886871693) (lf 1130517866685792292) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056403) (lf 747687702794911780) (lf 2056403) (lf 2056403))) (node (node (lf 385055) (lf 1008892084880736284) (lf 385055) (lf 385055)) (node (lf 12550824083) (lf 119860189937736) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 1044939575409836094) (lf 117112149942421) (lf 117112149942421)) (lf 3449251)) (node (node (lf 12282159251) (lf 123151745187880) (lf 12282159251) (lf 12282159251)) (node (lf 11732412989545260630046) (lf 134705744666728) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 7453178234893030866952) (lf 15772442819) (lf 15772442819)) (lf 3350935)) (node (node (lf 794641) (lf 8633895976193365557292) (lf 794641) (lf 794641)) (node (lf 98531217785703672605851654) (lf 1130485979774369812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943843) (lf 999900281742016524) (lf 16040943843) (lf 16040943843)) (lf 3408241))) (node (node (node (lf 11074117765) (lf 12482723851) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 116560447045686) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1130514568285077542) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 855785095410728998) (lf 2040055) (lf 2040055))) (node (node (lf 1140957193) (lf 819740900799725596) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 1053954470105088076) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101239497) (lf 138004279394374) (lf 15101239497) (lf 15101239497)) (lf 3244303)) (node (node (lf 120407194837147) (lf 1008911876090232872) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028272) (lf 134702523547656) (lf 175926223028272) (lf 175926223028272)) (node (lf 65428391780391) (lf 8560036922513145774088) (lf 65428391780391) (lf 65428391780391)) (lf 3162443)) (node (node (lf 29140078370853) (lf 9150503889449974857772) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399365) (lf 1103509461987557396) (lf 14027399365) (lf 14027399365)) (node (lf 15906726061) (lf 828752501322055700) (lf 15906726061) (lf 15906726061)) (lf 3219847))) (node (node (node (lf 79174032212100) (lf 981901273039798283) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433767) (lf 8634058113476532584506) (lf 1433767) (lf 1433767)) (node (lf 101553310987325458780586000) (lf 1103496269726875696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056315) (lf 8560226095687728234544) (lf 2056315) (lf 2056315))) (node (node (lf 936845489248239752) (lf 8633995046589074866204) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9076653869361651826838) (lf 128657088397396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868874) (lf 1130534363252768862) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195173)) (node (node (lf 1946329101) (lf 116554944118824) (lf 1946329101) (lf 1946329101)) (node (lf 5033730115) (lf 1130531058946473992) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 936823494653034504) (lf 66527500755045) (lf 66527500755045)) (lf 3391829)) (node (node (lf 88859811084653856798556166) (lf 128654404042796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 1130517865746268182) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 8191237155624174780436) (lf 131407076245678) (lf 131407076245678)) (lf 954848891969896476)))) (node (node (node (node (lf 548899) (lf 837764092583575563) (lf 548899) (lf 548899)) (node (lf 57727649128457) (lf 1053958868151468084) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162635) (lf 1103473179177041956) (lf 59928820162635) (lf 59928820162635)) (node (lf 679987) (lf 8560226081394077073430) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 819211) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 123158187999296) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794259) (lf 134705745166440) (lf 1794259) (lf 1794259)) (node (lf 17249018049) (lf 1071984262045827142) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801187861) (lf 837764092583575592) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824091) (lf 15704342628) (lf 12550824091) (lf 12550824091)) (node (lf 17248821471) (lf 5682272789415183171592) (lf 17248821471) (lf 17248821471)) (lf 3506485)) (node (node (lf 6375858207) (lf 15704342568) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 882782501033508876) (lf 117111478853827) (lf 117111478853827)) (node (lf 136355080093896) (lf 7453160222693544607756) (lf 136355080093896) (lf 136355080093896)) (lf 3391845))) (node (node (node (lf 2483101701) (lf 116553870114827) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 16643981364) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697860) (lf 1103512761596231716) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1728691) (lf 828759099465662500) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 774704901304713244) (lf 1187975) (lf 1187975)) (node (lf 11363716796102272647188) (lf 1117002666804543560) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728663) (lf 138001863196740) (lf 1728663) (lf 1728663)) (lf 3211529)) (node (node (lf 1543675913) (lf 100062269456424) (lf 1543675913) (lf 1543675913)) (node (lf 106115691372719) (lf 1103463281693196296) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731139018789) (lf 738665110377365512) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 2617548835) (lf 9150422824656682041388) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1130494775867523092) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 8560226075896518934540) (lf 1941613) (lf 1941613)) (lf 3506545))) (node (node (node (lf 13221798021) (lf 12885426187) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 1053942375477182518) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966989007) (lf 1103509463195516966) (lf 14966989007) (lf 14966989007)) (node (lf 2023607) (lf 936849888703545382) (lf 2023607) (lf 2023607))) (node (node (lf 139273) (lf 7822257242551085383708) (lf 139273) (lf 139273)) (node (lf 135802102669479) (lf 9150639015030982262860) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354475966664) (lf 1130517869235929162) (lf 136354475966664) (lf 136354475966664)) (lf 3227927)) (node (node (lf 120407194820755) (lf 12885426216) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197744825) (lf 1130507969201946632) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805726957799) (lf 8560081958509419560968) (lf 135805726957799) (lf 135805726957799)) (lf 3342667)) (node (node (lf 55528894308389) (lf 116559775957036) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490495625) (lf 1103472078725873686) (lf 13490495625) (lf 13490495625)) (node (lf 7449960551) (lf 828753600833699860) (lf 7449960551) (lf 7449960551)) (lf 3441021))) (node (node (node (lf 109960827576454) (lf 1117009263874179083) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452263) (lf 1053944574500438074) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 1044931878828441648) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056427) (lf 107764488126532) (lf 2056427) (lf 2056427))) (node (node (lf 5570256915) (lf 8634031075386093895708) (lf 5570256915) (lf 5570256915)) (node (lf 136352328261814) (lf 123159932829786) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956382669815962) (lf 5534653800828964536328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260711)) (node (node (lf 103914386137229) (lf 1035947767908483112) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 1103463281961631756) (lf 13624713411) (lf 13624713411)) (node (lf 7047274537) (lf 8781695088973470040072) (lf 7047274537) (lf 7047274537)) (lf 3539285)) (node (node (lf 127005875298467) (lf 12214255668) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509478091) (lf 1103512760656707606) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449944113) (lf 8560226080294565445652) (lf 7449944113) (lf 7449944113)) (lf 1116978478555529244)))) (node (node (node (node (lf 1335429) (lf 1008900880973791243) (lf 1335429) (lf 1335429)) (node (lf 12550774947) (lf 1117012562409111604) (lf 12550774947) (lf 12550774947)) (node (lf 12249124497688531386436) (lf 134702523777060) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007267) (lf 936849887898239002) (lf 2007267) (lf 2007267))) (node (node (lf 774704907479523460) (lf 16644104312) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3691421747) (lf 136352327729216) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1130511271360757822) (lf 14698569875) (lf 14698569875)) (lf 3187075)) (node (node (lf 954848892909928580) (lf 94564711235624) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107357) (lf 136355146301546) (lf 12685107357) (lf 12685107357)) (node (lf 1859683) (lf 828744803935240200) (lf 1859683) (lf 1859683)) (lf 3391803)) (node (node (lf 12819095703) (lf 954857684640104492) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 1130514566540247052) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076801099) (lf 828752500785184780) (lf 61030076801099) (lf 61030076801099)) (lf 3539301))) (node (node (node (lf 4630618117) (lf 1105972) (lf 4630618117) (lf 4630618117)) (node (lf 1351139265060642828) (lf 7527136373262611120182) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 1695823) (lf 134702523793446) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 8781442902787499622436) (lf 958549) (lf 958549))) (node (node (lf 1302663) (lf 94568469331996) (lf 1302663) (lf 1302663)) (node (lf 34638307680279) (lf 9150639012831959007304) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577716375) (lf 1103509465208782916) (lf 16577716375) (lf 16577716375)) (lf 3178765)) (node (node (lf 50029725442067) (lf 954865381221548072) (lf 50029725442067) (lf 50029725442067)) (node (lf 7084410014100092207262) (lf 1130485978969063432) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 107598678058756990325784612) (lf 8560027915313891016712) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342661)) (node (node (lf 12013838499) (lf 8043645201829859950636) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 138001058529300) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742765) (lf 828744804740546580) (lf 7315742765) (lf 7315742765)) (lf 3375481))) (node (node (node (lf 319495) (lf 109960223293512) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 128655075131446) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 134702523875376) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 8560145025396877279270) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 663569) (lf 7822284264148849655836) (lf 663569) (lf 663569)) (node (lf 100617327796375) (lf 9150593983432754987092) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 1130534361910591562) (lf 50033349713947) (lf 50033349713947)) (lf 3195163)) (node (node (lf 981871590655615122) (lf 1035937872303685672) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 869299194305118384) (lf 137997836664840) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805726941351) (lf 101164197134344) (lf 135805726941351) (lf 135805726941351)) (lf 3490125)) (node (node (lf 88255274378863047984037892) (lf 1008900881242652716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035209) (lf 1130500273559961622) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076833839) (lf 8560081965106489327636) (lf 61030076833839) (lf 61030076833839)) (lf 3383707))) (node (node (node (lf 614411) (lf 119853479051275) (lf 614411) (lf 614411)) (node (lf 3288719401) (lf 9150639005135377612858) (lf 3288719401) (lf 3288719401)) (node (lf 1008921229322191048) (lf 138001461477438) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 208915397509228) (lf 114361557975110) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14161191059) (lf 9150566931048665137180) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 9150639022727563657306) (lf 16644571321) (lf 16644571321)) (node (lf 12913153249393756454942) (lf 5534689829625983565832) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375405)) (node (node (lf 846763051944411276) (lf 123152013983784) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 693631316683603980) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 6124985642184786214924) (lf 66527500738633) (lf 66527500738633)) (lf 3473755)) (node (node (lf 1035927981061849222) (lf 900825483422728244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439491) (lf 1130500273828397082) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657385143260479568) (lf 7453232285785140805654) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 109960223064104))))))
set_option maxRecDepth 524288 in
private def p30131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb47a08fb71f6601f47dcc13917a93ede33c8677087e111c22684530822335c66c80e70346032a7dac45102722fa27d9c2710cf619dc1188235046e06d47ad4fb18cf219dc2068fa1082600cc0434faf8f7a1bd27d6c20504162d127bbc67b1eed1ae63de86b88d4f19ec3538f77833e0b4c79ac27106911a9e7af8f771e6a2f6c0c386a69f5717e46294f778cf619dc03e8bfd03363dda79ac0cd01b22d240318f348d4f3d7c5ed805d1e763ea412f80b50d9e1a9c3a2805d1f5204e409a8b49176e018c023807507ae0f846258c4718b20db42a383b49f5311446254f6380ba3d8a79ac0d901a62d2479a8b889f4f0acc78483069f4b1f7c38e4ce78bf217dc6734ccf8a9215446674fa3818e0d227d0c6790cee10345cd842b19913e7e33b8a9c9f3b19dc52f4f9b989e1544662470b8e160222360c7cf0d813e665fe8f978aa2301a75cc6190cfe3ae43dc4f958bae2c027b2cf650de93e4e0c2816b016a021c7c8c6cb0f9a1afa7c7c045013d3e3633d8a7c9ef71a14022804702fd1a7e01981d500da07bc35a80170d3e1d041d746f188aa3dea356c44d08a23312355c74b016a1ab436a41d58de21be434f86ab0d6a1d240ea4f8b8d9e02d27c4c0b50d961b3c34f86a70d6a1d140eac1d500d93e1e05a83af0d9e3e163de87449f071be43c587489f03017c0308c4a9eff31a47bec5511ef13dee33c86771e713de61b883b49eef0d0c7bac2711ee700a411a4f7180be19ec33b81ed036a3dbe13882349edb11446344ed780923b5a385c6c10f9e1c2a7b5c04700dd3da622a80ca9ecf3d3c0f446d78f7a1b5a7b2c7bd0d9d3d8e05a86cf0d4e1b5c095470d8d561c320ecc5f91819075600483ae83a307440ec81d513493d7e13a8f2a9ebb09d403382d103f51b8e3d586e29eb319dc4cb4f2b8cf619dc7954f3b8cf619dc76682751e57070c11a4ecd9eb230e479d8ecd18ba3cac1038f5e9e573cac7ae4f6185760d2c7764f5d9e7607a47ae824718f53d7e5b980451db13d767ac8c3918ba06dc0f482370cf619dc138823500523d0460a807d1eba03747ad4f5d8cf609c433b8235004a3b3421f8f230196068c6774f5b84b6017c33d80b51e4e1b3c1a586a706821bd415d81ec9eb33cec12581e89e7b3cf43784f57809e3d560dd81e49ddb0a3477681ec9ea71f343784f518f9e1b7a79dcbab03d23d3c0688f2b04d601ec11b867b0cf219dc1228235187200a4016803d1e8230540b580850d7e1a7c36e8f3b068a031c0d1819f082233bc5fc8cdf01ea13740a34f3b83d23cec7a7c6850d0619ec33b825704e23d2a766c1e90d0a1a0c33d8677017202ec1a282911d9a3d3612b8f4b837a08d2766c1e90cf602e405d8345052231ec1a58f1f017a08dc34286810cf219dc04a80e701c61034675836916e6337c79582d100b601fc62e825b04163c92354c4130cf210b42158cd3198633ac030844306da0ee43548cef08b614342878ecc8eab1f343a046a9888601840c886a3816a1b3c35387450759002e0a386df0dc61a8c35486cd0eaa02d400583ec9e931b8c3d587549e8f19ec33c81609e8b0d2413583689e4318c4312806500ce0bb47904f4381c601ba7a0c19b06853cfe07c81329e7b1f3435a4f3b86aa326a0f4c67b0cee07a279cc42b08193cde35586f89e6b011403747a38faa1e8a799c2d302653cc637c80b50d561b4a797c67b0cf23ca20f4c2710461078e0f1801f03d13cb61eb8f169e57060c33d8679030a061c60a8bf91e5304040b24f27851a02d438487cd0d953c96070828d0e121a7c36580b50886334a791c44f19a53c8633d80bf01820d2278fc67b1e3b02e478dc0bb06913c660dd81fa9e2f018c03a47b38962048a358c6b10f653c560258ec68fa31f4433f4f1381d20a5a788c463086d0d0e33d867902c90d061a180c506813c26784871c838b07140e386389e1f0c8c77f46b38d661f22786c09308791cce3e087118faa1c42357c7c30d5e1ccc1a74f0b9dc600ba38dc7df0e353c263ef870e9dcb0ad4389c67f1dca1c4a32fc63b0cbd1dc63e287708edb1db43bcc7df0ef13c1e33d8319055a08ba782c7c50e253c0e014802b0a653c060e58273045d3bfe049817c9dfb18b430f8eba9df709c41164ef984de08ba244c5cd07fa10da23fc47f017a122277bc319037a3bd6138822e9de7018c074806e9de3018c1f080749ddf047401481e49ddb1bc43e687089dd70c843494ee98e8e1b663d586d89dcf19fc3cc8ee58f8a1f5a771c1bf038218e2770c45b08213b7e33584d69dbb0f740384edb88be032a76cc06300dd1e163e687849daf018c1ef80729dab115c2434ed38cee19ec5404ed180c603a40394ecf80c60f640394ecd875a3b2e23787410f9a1d8a764c26d0bdd146628c869296d72d8c26e8b6a9d8b0ddc7624ec780c603ac1e980709d8b109c761c45508113b062e8862f0c423afe19286929d7b18bc3108ebb86461a4a270c67307d216f4270867f0ef23ae63ef87d09d6f070c1164eb58c76197429e8eb38f821e5e3ea87969d6308f4757c67f0e061ed43ec4ead8ce60fa4273447d81fe04240bd447588ea11f40654eab8212057a754c63b0c96197a24ac493092a00ba753c5d90bb602d2752c675054a0ca41824ea3838609bc1014ea18b86107a74fc2850b8a08f232dc63b0cb52b36234846d1599) (ReplayFast.packedGroup 6 0x2f6c5f8807d2042403411a81bd17b2081c8118bf904c63a9c79880d9019e403c5ef4f319e6207ba363c13903422f6c363820b040e2f7c7f18bd88d8f04e40d08bdb03462f9406380c50cee1b1c7f3902120322f5403e826101ae060c02d90290df21e2c3698fb5016940a6130867b03da0ca44a346c7827206845ed902103462f9413080c7018a016c33b86c703de15142f88bf91d4f15445f446c780b604e40d081a317ca40645ea80d700fa18c431282f10306031c06286850d0219dc37c878b0da61b1c1b28a631d4e3f9a363c1390df21e2c363901903422f5403e80d7018a19dc33d82311ffe08dc80e8b7ca04f03142f64f9f84c6016c06c80b50d9e1ef437a81ef0bae3e7a3ddc7d50f76186280ac6790cf640541948a72a04b19e45485023818e03147dd5021818a19dc33d901f836a08d280ec03302d6021280dcfe3187140660ce8fef9e5e3fba80bc4531e453d967b281f2a02b19e452950138f561cb2808c0b9018a0a62807cfff16f940362278be8a017112c05a500998c60b0c5ef4c1d8cee19ec7a58c1c9fc706f47f1473d8f7a1cf2803c0f91e6540161b282fe87470f541d150038e5e1d2a800c35505313ffe33b867b048e08c27fec26d0bd93e467c880b49ff7013c7fac24b037a07827f8c6cd01693f8e33b867b048a08ca7ebc35505e13d760dd8f5c9fab1ae43614f1980ce3c627dcc26b06893dde7f680b49eb31a1433c867b003a014c0278ff09eab099c11a4f2b8cee19ec47b4bb180ea3cbc0a586310c4a2ec4062819b1e560bc25d8cbaf00e91c7e3ea871e975f0d0c07d8f2f027204ec5d7489b80a6079203ac14b1eb2226c5ff80751682082c6008bfd05aa3ee203ac89b17fe01d45d88063008e01bc05d80eb1eee30342fc8c149e3f014c7aa489b80ea2ec444d88c980c63f5a44dcb4111923f547dc8c0300ea2ec47ac80f91e3e09a41368bfd182a081c5fd818900a6048c25d84c31136303a78fc075176203e47ac86851e3e2ff41038bfb00a604740be8fe181ca3fea464c14b1eb223247dc8f1f0c6218941748bfd041e304c7d3c66b05fd3c7e0a582d5180128ae3b58a178e5e1b22464c67b04d60d140cf8fb88e3b09140f14075980201d45fd810d0cee1c745a08063145601247a18fa712211c76464814b1eb20bfc09b8bd505aa19ac5fe820f182501d6464814b1eb2285c60082ff00ea2d041038bfd05aa04dc5ea4075821a187433b862f00c628ac38e84b309a6012c03a4a2b80c61a140bf8f7b1e85285e33b8a349193052c7ac867718020bcc09d8b4100c6285c51988c917f628ac6098f1f01d20f8403b4f1f8d0a1a0478f4a17821a3d6408888c917f6075c50b4f1f97fe08145fe8b0b85a20d9250bc6850cee05ec48348c982762d04600810d1e3e232247bc1c304de08d2464c6850d022324779836491930434342861d0cee18bc02b804f096605fc38e8a170226232238ec111022a23da0a5c6850cee2c2c0a58bb102f624440888a3482973d6438e8ed3161619dc52f8f2f1fea3f8c05c80c50d021a147e98a63064e0d9433c867b0296058c0c08fe10d021a147e98a63064e0d947fdc24f052d052e05c8f2f175e19dc00e814b1fc224440b78b7d049e027a7f1cf2f1fea1a043428fd314c60c9c1b28fe31fc319dc5ec8fe114693fe613481fa8cbb19747fbc67f0f821f543e94ff58d021a147e98a63064e0d9433b8a350c820b0c152827b0cee2c5c0eb857d0566086438a86fd8f6a1bf27f9c01d008a3fc60c0816296172c2c79780fb068606747f7c6250c5e13027f6c7ab0da12c2e38e8fd314c60c9c342868116162f5409c8b4100c6011c03780e906c93fae33582fa9fd302e405f8f6a96171c7433b806501f204cc06280b9018e060c0d08c0f1fd2226c2f68c14913701947ac86850cee0994229889d11362c2c28881a9035e303448880b502fa1b3c603804d0de21ef47a18c0b0e8a2d041b8806b07593fa67ac8677099201dc5a0806b15813f9e2f68bf88d671acc3ba4f1984d23c627cec2fb06c51c76769871d1f393f96014801d03c93f8e33c867b02ca05843428029003a03ec0f0824f03011a9e3538c3c8ef71f543bd4a2b8cee16045154f1f976204d409d8bd51682012478f471d854a19dc51a86411eb219bc183871d0fbe1c3c33b8a3505663f860eb8b168f871f143e14fdf8da602d27eecc031e5e2f927edcf2f18011dbe3ea876e9fb3190415082b49faf03a47b54fd386963f4c7694a638cee19ec7e98a629fab0d546004fd38cee3e741948a9c9fa30a841594fcd8cee19ec7e64fcf83360d227e6c233046200a406283429e5f06647974fcb8cee09e47e4c4590bd92dae5b58b409f8f117c2f64fc588b2032a7e1c45f0a193dde0238f769f833d6c1a44fbf8cf6067c16983489f1f038c7c74fbd84f23eee33b85ec9f6f03ec7a04fa79f4e2dec0b48b809f4f05bc0b58bb09e9f19047a74f7780c619dc03780bd0bd93cce032819f1e653d9e33b85e89eb7031c2f64f1f80c60b4c78f806e9e9f0a847d34ce784f63d3c67380451ecd339e7a78f3b00c601bc03a80eb07c2339a778c0491de13d3e79d86a71eee3edc7a7845116bd3d3e79d86a71eee3edc06e867b0cee09c41188235046e3d3c1258029036a3eb47a08f5b00fa2d027dbc0dd0cf619dc1058271046208d47a780250052)) (q (ReplayFast.packedGroup 6 0x3ffa0dcc143065a33bc66c844d03720b1465543038d8e19ec13588ab06890b1603e86c700b619dc33d8f2b04e2315411a834904c606d40de82bb1866081c0f686f90f161b4c15ec185016906e6795832d18aa050c677844d00fa063c02d8265016a1b443d5872d09be2cb43378b2118e6082c2f981b9065e3b4c16282bd0b3e3ae20dcc5f300fa063c1328303037215362a7854d1d71327e3de87451ef92cae2a883b496431b343e786a10d961f3435f832d00fa016c33b867b04ce3ffc1188235174a08dc0da803307cf414c04283e7027f04fc00c46a78d4e310253ecca3068a0d5464346f18d8e19ec6218a7d0689136e33c867708aa03b48218410865b3cac0a184db0d520cb480b819100fa19e433b86f10192096413882670822328c6218c6306ee154406c820b1f92327a378c14309b61aa419686c70cf62e8c3788c9b04be098c1a28c3d14fb0d5462046f18cf219dc33d8235005a103c209841108aa06f411882370c4a18b42b49017032201f402d80b50d961f3435f9053165610b453e46a99e7632ca26dcf2b065a19e433b86a9019210440168259018219ec133823309b6036406d90450de231c226dc2370286189433b8679065a18b42b4841106ee00ac20684db202e064403e86c700b618bc05a86cb0da21f343d586b50e5a414453e84630de22c8419782bb02661302590c07d00b602d436587cd0d7e19dc33c840d082619bc0a0830301163ec45c48b21171a154410581b894fb1a0c33b867b087a027453e86771f75414602d8c5d19a631ec661820b00720ef403646a9865a2e8c79586a897471b1c33b867b019a036406780db046a0094065845518e23ffc5d146a982860c9c64d86250cee19e4196862d0ad2405c0c8807d00b619ec05a86cb0f9a1afc3548231046a00b40de8411081e11548288a7d82822a042eb8a7ca0a700cc0445051882608dc02d80b50d961f3435f86250c5a15a433b808b165602747ddc9110bae2432595cba317122e6c5c283c10aa2081c7c446a980fa1b1c33c86770cf608c411a8237005a06f42078c3908261aa401b808917550cb67dd82590286137480b819100fa016c1388267194a31b406c80b50da21eac3968b2b069a0cb2595c143202e01f40c88fbb04b2016c26e826718da03647958c4f0416337c1388ca51656136c33783031f3606e605a86cf0f7a1bd479881f303720b142f98eb8a09f02f414c504d99be18b4312867b20993eee0a184dd19be405c0c8807d1f7603640678c6d1ffe2e7a826c5691f3629f2825c5f918d93eee02d86770cf63cac11a8c4f036a06f41318c2b040e3e6c7984143a06e09cc7dd827302853256220805b06e232527dfc05b192b0f041d741439f7e33646708ccb06e20f048258143195522ae1aa8c94828719ec67080db00fa016c33b8f2b046a31540da81bd1866081c01b806d0d6a1f3434e8019028604fc455504b9f7e332c1e0844101b601f40c7902aa09315142f4502b80b619dc33d8f2b046a31540de8261205630ca7dfc2731f7d411606c80cf17193e5e06c844f0a963e5a814d02901693f261de8f889f7f19dc2f68fc909ba1894317845d1f7e13027e4c6771f92411281cc6770cf608d401286850d0619dc33d8231046a032c0de9038a08f016c1e083b2a08b13740c8807d206e335c222902d19893eee22c8fbaa087009c0655041804a40fe06082349157338422083e500fa04f434286831f6631cc7ff8ba5087205f420c88aa9f7f329413c8fbea07b09e42f64fbf9f7e322a81dd037198940e60738256a06f19ec33b8273046a00b433c845d082140d622c90338cee40c613985eca05f09cc11a502d80b619dc33d8cd701ae3cac13982350782313c0de8261185640ae05a8207006e40a636786b900d940765d586f119d51b5636a80b4a0332fc426e8beaa01b1ef435246c79e561b1a7f5c51109fd3f9e25884d69f6b104c0d4846e9f3f02e406282969f2f085c1e18f8980b63e22163c6ab07650afe16382bf1d711ab63568cd30892337a791ccab03422f925eac6cb01691b1e06380c50cee17b45ea819f0d8e326e64d826304ca310a64dcc5d04c232ca363c0d70d8e40640c180c500b619dc33d8f9718ba30546778f2300fa02d436586cf0f9a1ef435a86ed0dea08d411881b5037a08dc61c8207006e3cc40f6806d03be0aec2b88c9b1fd633ca7cbc0d70d8e3e5c62a9019181e01f40c180c7018a016c33c86770cf608d401681b5037a10446198cd9040e1134798855119953e5e06b8bd5033e1a1433c86811f2e0d948068fb51f3e310c6278fe71879403e1a68a909f3f03148108f9f0416081c60e4fe7869a13745484f9f88a6060c02d807d016a1b443d587890d9e1ef437a86810d0a067c1b281ed05763e7c22981831fce32927cfcf9f069a403c80a4f9f80fa114c33c8a911f3e403e26e8c6ca01b1a043428bd5033e0d9422990190306031433b867b17fa300c5ff820b069a08d442b81b51f3d3e5e22980d7203240345fe90190306031402d86770cf608d47ff8fe3036a2e045fd807b040e3e5c798500d88a6035c0c1805b00fa02d47da86d10f561e2436587cd0d7e031433b867b201a13741188fff046e40745cf500d830614027f3c4dd0a013ed606380c50cf219dc33d8ea7882200b411a4bd58d8e04e480c8183018a016c33b867b17aa) (ReplayFast.packedGroup 6 0x5161e0844300fa016c0a28cab188606443a586a919361544163474b8192110c09f807d0cee117465283710a9e1b7e8248c948a9f1d0c3e7875107da106415ec32f17290516221846300fa016c0c781451936118405a86cf0f7a1d1436687cf0dbe1b2c3e68763031e0f04221813f00fa016c33c8677075a0dac00a840f1f6a051a0a2c45d031e03241e0844300fa016c33b867b028602d4130854f06e20cbc11883ad171208dc3a58419142e414a0a1c05b0d9e1ef43a283ad031e01f41b8854e827f035c15e81450cf2050c363813f0de3143428a8cc88a9b3ef435442bd9e5605140a186c70a9a2c8435482bd14fa101e31886250cf609ac1a2834906aa12ec17642bd828a15346514145828619e4363813f0a1a15340a282bd1ebe101a15ec1450de204fc2a6814300fa016c59086a908a2264c2f982bc964304fc81944078a2a32a20a2c6f1027e15340a28b2120561aa20a2c3c108861bc433c81430d8e04fc286850f0a9a01f402d90330d5217cc5c28145016a3ffc2034b858c4a18b42b48eb88de33cac09f854d028601f4363805b058a1aa422886f1170a264c15ec7450f7a1b3c15e499388a219e4363850d00b6264c1b583711f1a3e6c65b83b29f1b19e433b8410970b19ec12c826319360d14629835501da3c84065499388a219e4363850d00b60ed42a88b848de3153409f82c50d52264c816805b027e050c33c86c70a1a143c2a682c50d520f044c9840708a21894316856900fa1bc47c6502d8cf219dc33d8f9b1da710440168f54880f114433c86770d961b3c3e687bd0ec61d1423783ad0766104c1b584071f35264e1e0854d027e0b1435484510cf2050c363850d0a1e01f402d8371075a1d043a287cd0f7a1d8c367846f07d23b4c378c145016a096413186f0827f15340a1845f0d5204fc7dd899314fb17e463449938d8e032433d854d14fa04fe2a6814308be1aa422b862d0c4a04fc654902d18e23d7c62985690aa2082c4c9502d8d8e032433d854d0286115c09f8ca9068a0d54648502b9ebe40762fc8c629fff1b3c3de87451f930f0402d8fc89ffb02d436787bd0e8a0f047e4c371075904fe795814308be04fc2a686a908b610fc31686250ad22ca40a28eb99f1a15442fc8c3c965317cc75c904a8be7097c1318c3c827f3cac2a6814308be1aa422d84570c5a18942b485f316523f241978185027d3f263418081083210e433d8a688be710fc03e814502823f242f9832f027f15340a1845f0d52116c21f813f17113f262a6814308be1aa422d843f189e04fe131813e8be700cc1b88419010e1b0c3de87450be5153606b854c9f77115c6644fb180ce09a40654fa1865e2eaa661c3c708dd2c8633b8b208373063c03e81b8996f0f0428a8cd6996702f4623c0c9052d2ca67cd8f8c8e17115c22f8cea8be7016c659454d831e050c03e86790cee19ec2a6845b081a1044209802d06ee17cc7959037046a08cc1338237188e334c6258c69196e111c10580391f421c2c5944c4788a2110c661901d20a200e47ea80888be719e422d867708220ddc1b58027005a0c9c02d867b1e5640dc11a8c9b04ce02d436586cf0f9a1ef435a874520a217cc7dd8c4a8be7016c1d683b5077a1544623454d828617cc3568f2b0a9932ce1e083ac8a9b32cc132818f028604fc7d88cc5031e01f462584df04ca016c05a854d01823eee36787bd0dea1b2c3e6870904ca1b1c02d86770cf631a41058b29046e08cc01481b503da0aec161813317d12ca613286ed869a0a322a6c6770cf608c411a8237036a06f436787bd0dea1b2c3e686ed04ca016c3378b2918d230a4105803703be07740f781ed0b820a7c2a64fb184ca01f40c7805b016a1b3c3de86f50e8a3ae46278f9b18da082c0f7801707693ae603e805b016a1b3c3de87450d8e19e41b883e7187a2cac064850d075a0f045c2c51518a52cae36687cf0d421b2c3e686b500fa016c33b867b046a007c01481b5037a306401b8211003201b407983bd176e1ecc62343e786e2016c05a86cf0f7a1d14595413f80fa016c05a86770cf6099c7f1832f046208d411b81b5027e331436687cf0d421b2c3e686bf00fa016c6148b9b006e0f9a09fc07d00b602d436687cf0d421b2c3e686bf170a00dc65e8c4f17120dc409f4cbd80b615441038f30970b1b343e786a10d961f3435f807d00b630ac5c28371006604fe09f80849967050c2f98cdf0d5a3cac1938c9b031e01f402d80b50d9e1ef43a28cd317471b1c33c837117460f0467584570a2a14325d1c05b07592cb636787bd0dea3cac62e832719361b1c02d86770cf6406c1338207036e08d40f6802500520aec161813317f117ce33b845f0be62c8613b85ec8be70cb439685f3115722ac6628441206a3322455c449088640d466b472d84ba098461e45f3865a117c0c7807d00b619dc05a86cf0f7a1d1437a85f30be21b4e02d86770cf6312c6348273046a082c0da81ee8be7117c02d86770a9e0dc41da85f18a8a09cc2f8454fa06a40b2196c45f058b19dc7fe41b981ea0b0c7b1414382860cb467781b91996114403e8f2b18aa098c2a885f3058a32ac0c7854e8be70cb40dc80d91746099c639454f9e5631542f98ccb0a9e3e241058c728be719e466583bd078232f47628ce08a9f332c36382672056136c1e08ce08373035c0dc432f84ce))) (q (q (ReplayFast.packedGroup 6 0x31ea2f9c2c708c310fc81942c7828a04fc23085f30d9a3d7c163867912f91b3623081430be609e47e586c70cf60d2415d83450696016c33b8f2b03d208d46298237036a082c12d8eec8be73cac2f98c4b08c204fc353c679041625f22f9c6250d4e18b42b4813f0cf217cc50b8c428be704fc0a186a70dbe061403e805b193602d436887ab0f121b3c3de874508c217cc62e86cd13262e52366c0c908aa2cac1b88c4e8be704fc0a281430d4e1b7c0c28c9b0d8e17cc81c80bb0c4a18b42b4813f0cf23ffc09f814502861b7c03e805b016a1b343e787510d961f3435a84610cf229f48288cef1d8a3e5c66f8cf306e20f4436945f38d4e061464d84610cee19ec06482350be608c236fc6250c5a15a433c8c531ffe33aa353d0350d4d1b4e1f6841309051a9e23081430cee19ec6298ca904c209cc11a8231031e17ce0da82370dbd11860a28c69028a118409f8f2b0be511860a18145206a31c20a1c143088e110c220903b19a50b1e10586a68287118416381430da51b7e03e805b016a1b3c3de86f5027e082c79381ed05764052369c5f919a511860a2814318d10b1e0a186c70cf60b1c13c834908c20b446434461828a31a47de807d08be312c665820b03223eca163cf2b028640cc0a2807d00b619dc064845f0606312c6518261016a1b3c3de86f520921b4a0a1c145027e19e4316862508c2050c7af8ecd0ad217e47ff8c3c82873cac0a28461028601f402d8c9b058e02d40c7901d0d510b1e36787bd0e8a0b1a2f9c6250c5a15a433c8c3d1ffe31ea230d03302873cac1e08145028617cc230818f0d5217e463180c900b630f460e86f10aa2081c0ea4461828a050c23085f3993617cc76644618d061a140a28677019219ec2318143046208d40de8257005a01f402d80b50d961b3c3e687bd0d6a1d1436f874108c22ca45d18cde8e8319e433b840f085a17e482846df987a307463d81b71979050e06481450d8e016c33d845f028602bc0c8830318aa31cc1a2834904160d2c15d80c90cee19ec11a8231036a08dc77641438cf603240a1845d0782051403e805b0cee08d40de88831722096c6278c19006e084403686b50f9a1d0436f4b918192051402d8c3d18da30741b88037040e01b435a87cd0e820eb2441c677019219ec3638345069608c411b845d00b602d436787bd0e8a1bd43788f671e4e15141058c95189d1bc636380c90cf60d2415d8c3d183a081c7b8414388ba03241e0814500fa016c33b867b046a06f40a18c4318c6308c12d820b006e40a20a1c3c1028a01f402d872d028602d2203c6f11995051679581448607063c0c88caa828b1b1c0a28303087e101c162826b1e76114466484db0d59101e22184071d710c0e1818883028a19ec13586c7068a0d547908c9101da032a181c1450d8e101c1814883828a19ec13586c7068a0d5464381450cf609ac363834506aa310431288830c5a15a40a28f3b027e19e47ff430388c61a0428e8303027e19e457bc51115ed220e363814504d619ec1a2835508b2220c6484b859eca02d2441c1450cf609ac363834506aa321c0a2845d0cf609ac363834506aa153c6458371192a19ec13586c7068a0d5409f807d0e861f3c3a883ed08320cbc5c84145910604fc0a282c519461aa47e48c42828b05144418ca9188604fc33c862d0c4a11646518569142f3ffc3544883828a04fc441843f142e0b145c286f18cf210fc36386f0970b1b1c22886ad19d6099c26d4a17942e405c6778451196d285e21f82c49107220c0a28a17031e01f402d86c7058a326c05a86cf0f7a1d1453e89930cf21bc253ec6790d8e143428a8cea942f04fc33c862d0c4a115c22f870b1f763ed46294883828a04fc3638679142e29f462980ed11062c8253ec18f00fa016c50b82c5193629f405a4b2d81da2c8253ec13f0cf218b43128569196e3ffc5964a17942e326c5c2818f00fa016c05a86d10f561e2409f862d0c4a15a45ca813f0cf229f47ffc55115f929f60c7807d00b62cb405a4a178192063c0a2807d00b6117422c8cd718a633241b88261016a1b3c3de8745076a153e33b9048828b29f450b8c43028a04fc2a782c50d52328c7e4c6790c5a18947dac5510ad22bf22a7c13f00fa117c22d8ca30d5232942a883710a9e32527cac743198b1f3c3a84a17942e29f621f8443088e0b146694a17828a285c1628c9b14f92c8613380ca94fb0b1403e818f00b602d436787bd0e8a0b1c62581b909762fa2163c05b07820b1a50bc18f028a01f402d845f08b6326c05a86cf0f7a1d1450b8c4b1f92313a50bc07d031e016c05a86cd0f9e1d4436587cd0d7e116c064813f0cee19ec50b83c1198a29f41f680091641285e03e818f00b602d436687cf0ea21b2c3e686b508be116c09f8f95198a29f450b83ec9f2b01f40c7805b016a1b3c3de8745165a15447f18f89192a081c6154eb9888a332a65bc6790c5a189433b8cd30ad23e5457e4c2980b602d436587cd0d6a01b40038f30828b05145c24b958a0231525c2c13f0cf2312c7f18c29040e25f2590c32f04622e6c11b808894fb10641978b9a942f016c004806d040e3f8c614414580fa016c22183c1028a0b1464d8a7d1956064450b4a7d828a0b1464d83c1088601f402d818f142f02d436787bd0e8a0b1a3a5c32f17110b1e1d683b306d60dc47c68f9b19bd) (ReplayFast.packedGroup 6 0xb14068832c858b02a45a0841b083230147638c0c857b01f418180c71f020b1435682c7194a310c3548ca320420dc42a884db17ca03d415e8fe3184600f440644db9886031c16286a919461544312862d0ad21a1433c81291e46137415e832f02d605f447e42c786060b1c06382c519be3e6c312862d0ad21a1433c904d15fa0504486832f02f90b1e26d8303018e0b1464d86250c5a15a43568f8100fa060c06286850c6219dc33d869f05e21a9c7f1832f046208d40be8237036a1aac1638c4b17b61d2c60c837101ea05ac01e80d1003217cc04242c781520b0c59f8be917b22df4163855101a22fd41048f308d5702a437c86ab18962d242a382c718b11aae37c86ab058e333a37cc6790cf628ec528814111a11aae0548b5f166615440b588d08d4f1894316856901521a1433c867b16e631745fc8cd3058e0b0c679854b147629440a0832f02fa234226dc6250606031c162862d0ad218c426d8c4f19be3e6c35382f117d60b0c52e46a799ae1a040d0851d19b2144458444db8606031c1628c9b0c4a18c434f82f1065e189431685690d5a3e043428683087205f437c84db18a62e2420c816b11e5136e34184390d561a9c26d469f8606031c16280c50cee19ec0d0869e8df301f46758fa12036106406a803d1f250c0e18180a90df22d02181c3030ea1203600c86a10f9e1d0c7bc475181522d5c37cc0e90cf619dc133854d04691aae341843905862fbc5be8be90832154456a44db8cf219dc26d8a508d4f15446648b9b0832292226dca5b07d2291a181c07d031e0c0c3568f810cf619dc1338235004a08c411b832f1fc61aac36986a709b51b4e07686c788ae032a355c3030cf619dc133869f846a1a7c353c0e90a991a7e312862d0ad202a433c8b4916e62d7c5b58ffe860719ec33b8267046a02a416280bd060615345a04303858a02f433d867704ce08d405483030a9a2d5a181c07d06061bc433b82670cf608c411b8235065e3f8c7c082c5115602f42a684da8be7403436144db8152136c5b1454d804a007c03744db81522d245b38b451666098401e841901aa0cb67c8808886070c0c601832d0be50c0e196830287cf137480c82c318a90b1e1ef859283d302a406f8b6680f3012c03c413f808a3d0a054cf2b058e1b1c33c86770cf602a47ba816481530f9c26d80a9015e0b1c09f86c700b619dc33d8bfd17fe082c0f48271046a08dc1a28349036a3d8226dc6ab0d8e0b1c06b854d0d56136c1f382c7027e18b43128bfd180e2ffc10590371e7615a42288551101a3eca26dc6ab058e136c363854d8cf609d41a482d1027e300226dc0d70d560f9c1638327027e2ffc6058bfd09b610fc226854c89b7082c09f8c0b00fe3ecc16343e7858e04fc36386310c4a19ec135834506920d547ed82ec858f04fc53e8f2b031219e409f86c70cf6220c16383e70cee19e436386250cf618bc26d8f2f02ca00ac208845b0981136e3969037027e016c60a8bff17fa3e6422880d90416136c7c68377180a0ef461481d5001e07ba26dc13f08aa116c5948c0c87cf3cac0c483e7172a19e433d86c702ca03ec7978b2b09b6326c16383e7172a3cbc318862505e204fc5d8869f0d9a11341f586d28d3f3f3433c867b0d8e059407d80d71e5e2e44353869f00fe016c05a86cf0f7a1bd436587cd0d7e08dc09f8bb104163c9c2eb90151e6207cc1f48007036e0b0c0448bd904962df21f3cf2b058e136c64d83e70d571b1c5d743e78d5a04fc60a8c0b17fa062403f813f17fe03641f346a797be04dc5dd469f97b604dc5db44dba0660b1c22f8fef027e117c2f9845901ae10fc02d8bff18163034603825d00fe3ff2163c13f0d8e19e433d82c71806285c7ee42c79e560b1c26d86c7172a099c34f42c789b619e433b867b1da61b1c1638c9b175e1ab409f805b182a2ff4605855106e23f8c1da8bfb0e9206dc103878b0df207ba34fc6850cf219ec3a844db9e5604fc34f86ab01921b1c33c86770cf6136c3538c068d57032409f86c70cf219dc33d84570d4e303226dc6250d3e032409f86c70c5e264c26d86aa932704fc2f982c71936032436386790cee19ec353843f019204fc33b867b182a2ff4605807f1fc60cbc11a8bfb170206d40678cbc8d3f1a7c4c94b95827e301a34fc0c9058e1b1c33c86770cf61a9c34f4b9197f204dc5e94b2b97d604dc5e5469f9e5604fc60a82650782036c21f8bfd0aa204fc02d8fe3065e2fec5c082070d3d2ca609f8c1517fa1544312862d0ad2099406d843f00b617cc44c80b50d9e1ef43a29046858f0b1c09f8a7d9fba300c33c867b0d8e285e0b280fb026e2f02163c67704da17b4378813f0c4a18bc22f8993058e1aae3558c0c932704fc36386790cf6220e6038f2f02ca2fa407d8137178d1aae79784c0858f3cac22e826d0d5609b436386790cee19ec353813f08be17cc21f80d704da19dc5fe8261058d1d467a38165004603ec06580e503011d063aa86b48de3116416246ab827e1b1c33c86770cf6302c353cf7302c917ce0c9819717e23cbc60742c7a092051602d807f0d56325209fc0d7027d050e7a88742827f04fc0a282c7028617cc79d8f5f0d9a1a9c7d44407a02a40920a1c2c70286051409f85f3202e1b343698451080d1b7e1a690248da71a1433c86810d523cac62e836504160d344a646cd9eda)) (q (ReplayFast.packedGroup 6 0x1bd63e7873a8ddf1f3c377467f8fba19fa378c7db0cfd1bb63e9867e8dbf1f6433f46a58fae19fa30cc7b90c31006635280188d431a8400c469d8d3a006236ec0671ff11b5e3208fd083f7019c0fd420380ce080a0ffc06703fd07f603381fc8403019c10043198cf60c62278c67909e113ce33c84f289eb19e427a44ef8cf213ba099c065026501de03180768967191425945b58cee16d2039c06300e519b6321866c89ef19e427b46d181d63b5a367c0671d451b360548b728d9702a45b346ad81522d7a355c0a916b51aa60548b4c8d3f02a45a445f381522d122cfc0a9167d16760548b3a8a9f02a45a044e181522dba26fcee303cd101e0328f3e87d714bc01743e78866120a1b3c69b0d250d7e3da8702865f097406e86ec85eb352409c8dfe858f1b5c39542bf8a1a125c27a41ad86ce1a2c1af40b58e5e1d5a038c7cd0db901be03880b500de06d20a5c07b01a608e401e8084816b3cac0388f2f0c62189417886810d0a02d41b282f480df0afc0d680630d0a01bc7a180b902950afe07d8fe906850af6072829883d300ac1d440b59e5602d20ecc19d0da506d60548b52816b01c405a80a9036a2d5a05ac0711e5e18c431282f1016a06d677981ad808e1a1433c867b1fe5052e0c08f46816b04f40a58f2f015219e45a48b63167e017c130807f03120b0c05a8b73089a3f347f1832f046e2d1459980d1007a0cb41f48a52816b01fc02f80a90cee19ec13686f116ce07a422080b50d9e1ef437a81ad203e07d20d6c26d0a9d01c67958070827f09a414b407580923bca038c07117fa017c605807f057a300c3968bff00ea1a1434086770cf60d940c4834d01ba04fc15f8c15089a07640d68f27046e175c11981b51e61076660a81d917fd0afe6018bfd00ea0afc1f586de857f03740c4805f00fe02d436787bd0e8a117c33b85e70a8a3de4603413f857a01c460186810d0a0d945ff834d01522d0409f9035182a0b1c2fb8c12835b02a45a080eb040a08345fd8ed7182504fe60780a91682018c60580750cf21a043418c0d0a3a144454683e9150e04fc21c407180e20af465281ad07ce02a45ab82c7057d0f9e3548c630bee32c2163c0eb00c61a1434186770cf60f7c76b8073003e011412b8232857f1aa463185f9195106b663f8c43057e06b2162c063009201ca15fc45f0d021a141b28677204e19e431886250a1a132c25d82f105f906b681a818500fa318c06e805f04b632ac22580b50da21eac3c484dd1fd632a2038c2c5057a1cb434286310c4a1a041b28071035a313c636805f069a037434f8cd903420bc45f582c3148106b603880c50d021a1415e8365058a19dc33d81ad09f2068411883e7049608dc318862505e2101c26f872d031e01f433782c7069a037453183eb09c2167c2ce85f316462f6c15f8a408be7017c793820514820b0c5ec44e198ba30e402f82051e4d0b1e318862505e2101c26f867b187a2c948048a411fa6138451e84070282234c04e8a48835b1a0434282bd06ca0b143558c3d0d9a31cc02f81ac80e31a0434282bd06ca0b14396818f00fa02a433c85f316c6313c6368cdf00be0d3406e869f19b20b1c02280e300e210fc38542c78d0a2e7c0be82c68d3f02a45b18063031e01f434286790cf6405c05a8a9114ca1b2c0a087cd11d21ba47bd817d0366038c2888edd19ad17ce3408685057a0d94162869f0d5617cc39680a90cf21ab45a4804501c601c462e84571f551ab606e834d031e01f433c86ad089a1be402280e300e21c2e02f86770cf6032422b8231046e092c2fc8f27040a30ba37cc18f00fa037402f844d016a1b3c3de874501523df45af46ad869a063c03e80a90cf22dcc02280e30d5a01c6038850c8d5b017c33b867b01921c2c118823704963c941028c388be71cb4342867902fa0f9c064850d0a1e063c03e834d01ba1ab45c4816b0fd617ca356c18f00fa017c2f9816b1756113405a86cf193e2e6a2f9c6790cee17ca355c6810d0a0af41b282c50d560c0c054867916d6403a355c6810d0a0d940be834d10aa0d34355844d035a0b1c5d246ab8cf233bc5d584dd02d6238234fc72d187a1b3463d869f00be063c03e8b8d01a202d436787bd0e8a3dfa1f3c6850d0619dc33d8f4d046106b6396818f00fa19e426e8a91036206b427f80b51fda1e22163c16b11d10b1633d82730cee08d40de8231046e0af4396818f00fa0b146278c6d1856017c102834d01ba118479342c5857a19dc1398f5b0d061a1433b82730cf608c411a81bd04ae06d40148025046e1cb40c7807d01521184162845f0196038c3568b4c858b1a0434283650e5a063c03e86790d561ab407180cb08b214747c082c718a60b1462a42c780fa063c39682c70d9e1ef437a86810d0a0d9431886250df20bc420384dd07ce30cc10281ec8df301f40c7872d058e1b3c3de86f50cee41240fa82bb02651ab60548b4901ba3eb402f834d1e4d1aae05486790d022d3463980e309ba032c22c851d15ee31c2353c0c7204d01c603180708d3f02a41818b4c8be706cc47288e10dd60fac7bb44db8da202d2181c04500c63d0a038c4c900e10b1e1638c7119c2037480542c78882037c05a42c5869a13742888a8c857b19dc33d8303018a060c15e8c0318162ff403f805f04c2408c60a8fe3065e08c411a844d17f62e0411b801f007a) (ReplayFast.packedGroup 6 0x3df634b866c9ef71a947bccf0505652cce599806c9eef313c7a14f758eae128a6e3cdc702d6360a7b9c7c10e223f627b8c2b51edb1c643e5865e9ed714f47b3c73f0e293d9614f811105693d8614f82b48e271c4c36b4f4f8c763d3a7adc5230a793d3e7fb8f4d8b0e196a602c6f10d4a1d5c6024f478afa14f27a1c48d09493cfe1f485a49e771294798c2b51e4b1c643bb45538aa618e2791c6df0d6217fa790c6df0e7e14ea5d5c44917553bde33a86ec9d9f1c647674eef85423b92776c49709e93ba6348817c8d671acc2524d9d82de05a46ce4c0f981e1a9276ecc4f09453b6e33986ec9daf18ec32d87c11da71e5c376860d0a793b3e3e5865a9d9b09bc0e181fc9d4709a47514ec780a2028a4adc96f12ca0e244ad4ec583923ae60e586389d4706ec0fe4c5598aa0c940504ea188920dc41da8f9507e11a7602f81b70d39113622683710aa20ed26ffc551076535265fd841099e701fc225876a99df09840cb8f8a99d701340728247014533860cd831502b9337e2788ec499b3099c14b4cd7891a138a669ceb30cb5333e29185409997106420a8d8699933fdc7544cc38c0232f635887c6996f110c1e08ba397460eca658c4dd07d932ae02981228d8b1b8c362808699533f540424ca584e2032a651c10702c9327e02b81e49937015c0174c918a56195431c4c8b817a02ec2f64c8788a2151c1d7429b862a3bea14ac29b01760a5263dc09d030131ce63989330afa28b2639c5870af224c2638c26b069131b634b8692824f03ec0ae4121824e00740904c698b821f42631c271068d3176073848498b314ec3ba87a487570adc30a854087430e8401083aa98ab039c0514c53853e1c641594c4f8eae1bc2625c5bb17b1310e3b787970a76184c2514c3d892212ca61cc07b047d30ce2e18bca985f195c2604c2b8cae0baa611c6df0e9616925abc3fd16ad1c863908f051fb130761fe84ee983305542784c1380fa01fc5e0848d0efa303e3b884a4981b09c41a24c058f861294304865e980711ac2e184209803046c2594bff82aa2fee24b84f097f30c74349423f850a08fa5fac11702e12fc63b0870704812fbe3a586de97d719fc302865e97d31f441508fa506112f963a2877e97bf0a841844bdb837a08ba5e5c07f00f62f2a5ecc07f178d2f563e187a497a73fdc32f4bcb88d610825e3c5230b492f0624684e6977709c418a8fce976f017c3a48f851e6e3e2c00781ee97631034208837708792ebe360874297570dc41e18ba5875e2e8e3a0806c973701743cd8ee902552e560b78084972309741a6832a971b00e406c8217079201b25c4c5290b692e162848b81892e13ba5bec199020205725b9c5d108752dbe2748eaa96d702f405d88ab0a5217b25b3c0e916c7012c7674b5f896e13ba5adc19902652d5e24b850309dd2d4e06a803f083a02225a6c2970192120a5a4c6b500d92d161ee8076968302e414b4b3f806e01b21f5c53107d52cee299863896673cf40f74b2b84d60d54594c0ed05312c961808348964711143b54b0980ca067c0654afd86b61a4a57bc01d1db12a461368292951b09b414b4a87866a032a0e0c1c103c929f60d18a4094c70db41d64a5b86f20e9a528c45f1155291e17282dd0c71290613c8eda947b14a42b24a3b883a021a50bc3d91e2d264e25883a68e630acc3888731069d0956335859884a709541298692921b0d5c17f48fd8a8a165a472c3570d25079e0f388e1805a0e92469c76b0daa1ad4801806d00120eb2468c6fb20060ec2455c2790bdd220e01281e090ab0c0419f480d81720d2235cc6b900d91fae2a587df86da0eba3eec19f080d1f6e2e086ec8fb31d8c23747d78b9a1a4a3eacee70a811f4e28784d68f9f039c21980a28f9b04741bdc02903cd0de61bd83790c711f1613c83468f7b011c76c47b98ebe144a3dac7510de11bde37b86d902551eb6335859685df195c17442e785ce18ac17740f581ea04aa005c07f00150cb603d832c8f57017c79847a980be2e123d3c0d11f250516224814483ab01840ea47a181b6330a280c4530a0106e613081b88f37112c7bc479980a63bba3c9c67b1ded1e462218fbe8f1b01ec829478b8cea3d3a036c05b00d9169633885a48b4719c42d145a18ce21682272c67309c914fe31e853e8a8318f42a041ed80be07b2044c07b0111051e03e8146829301f40a443b180c20ec21d7c061075d021603d808487df01fc1f743ad80c20eb21dac06107690ece03083b283e3017c0f841f580be07d20f7c05f03dd07ce02f81f28257017409543ed80fe0fb2043c07b010d022e03d808a8f1311ac75042b78c820ada15ac64105690ae632082b8895318fc25444a78c7e129a252c63f09490ace32082b287e301fc1f843058cea0c12273c67309cd138e33984e2861319d418443078cea0c1a330c63b0cc1128e31f84a28a8718f42a1453b8c7a14ea29ec63d0a791e060328f6a8eeb1f143cc46ed8faa1bb200cc7bd00311dae3e68bd48d3b1f3434e474f8f9a1ea239bc7cd0e9d1c9e39b87268e331cdc38c47078e6e1c1a3afc7930f211d763c987808eaf1e4c3ba47518f261d7a373c7930dcd1d2e3da87a68e8b1ed43ae473f8f6a1e6a30cc7df0c311cee3ef87a08e5f1cbc3c6472d8e5e1daa385c72f0e7d1c0e3c587ac8df31eac3c446eb8f561baa350c7cf0d41)))) (q (q (q (ReplayFast.packedGroup 6 0x22347064afd86ba2bf2706c0c3016e4172164c063018602dc1644def86ea0f046ec83bf00c6344c446c66b100d1cbe39784fc83db06dc0f64375911a0dd26f6c7190571376642c8e311bb20edc06180b70986121a6ecc0631bb212c46838de3078237926eccdd9111a37926eccded00c60f046ec4ded911a378a6ecce311a0d374631b862b09811cce32d873305692e96011801b1749370e7b3854299ff33fc2414b35818602dc59a4d1580ca04e47064d118046006c08e4d09863a05720bbc0b7003605da67fc5d10b9a08ba5d2c32502390d6e1ad8b289673081480d4b358862120a2b3c023003619140914015802a22242b348fd9eda3f62446c4b11c6122262618e30900f0edc2cc47e38c160ad22b3c567112118663e087111ec1005600a837580c6343403280278272370a00ac0150ace0edc013902307820dd48128dd086eb019c6ec8207100d009e1db8015077a0f042618375004e37ba1bac4c30a2a009c6f64015802a0dce26587fc802b018c688856700290b262438d0e85830edc2618026802b018c1db84b50972005426185151a1e009c6f5401580c60edc44690531a1e2e9422183bf0582037c47e87e3002a2222160c06500c6061c67f401580c6341c1648b3900ce340c0328cff166a2cdc2ce80590582005468a829d0aa50b2603180671a06030405b826104b634248008d04802b3e2c7c283b5002a0dd41b98f6305921862160c55104c63e2c7c283b5002a0dd41b98f6305920b0430cc65b0c321efa2b3c0630a1e11b42b38fe720a6343a7f3c50f0ace11b41db80c3016e018c7f384871add35ae1dd8d6aa0c3418434950638a4616ec29e4fe78ace0edc06180b7090e3f9a823d0471a9d3f9e031846d076e1ff47f38d6b077616646b94e1389d614322b3c46d076e1ff403285671fce384c1de8e0fa04604e470747a780fa1e9a830c11d20bf0c8c17f4e13818602dc03284870272384a82cc5210a75159e23683b7018602dc82c8567078641762438df6a0b71c4415c456788da0edc06180b720b5158e2b386270ac5416e2438df0a0b30edc3fe8598a0af39fc82ac3bd1cf1414e1db902282ef05dc04f505187fa16d2826c5d1013a10f2825c31f068941261b883eca0871f047bec71105653dce7b986609c0f076c2e485429c0738546af4ba580c6344c1df8d0c800f005c0038ba490bb01940318d2b077e348a417c31f10b91ff6703806500c6008c00d87fd0cd6131c09184cd105e009c6f58e031efa0ee46af4f7d80c63572701c3c7026e380a6f5cf7d07820f1c6f54f7d80c634341dc8d0a90b301940319042905f008c00d812300ca018c42c882f022a36fc6834e778b6e1a4a70ac3c1078e39da6ddc6b50eaa0eb25d7cbaf010d009e013801b074d1ff626687fc8fff19441798f7c8ffb381c3ff80650ffa0f0403183bf1a560ee46b6802700360e9c2588805826a344a3fec0631b7635c42c480630046006c3fe84c70246201408a8d0c9b7701941e5885f827238523ffc85f00ce0194011801b098e21644178123022a1ffc6dd485f80ce018c011801b098e21644178123022a1ffc09c8d028fff20bc3ff80630036009442f81e503ae34041078dd29c9704542544731853e1cc26a3c06700c6351c717ce2f0422392a822cf6705651ee63dc87b6a08736fc683806500c6347e09a8d1e9b7f04e409d8dbe9c0f133470346f78dee07d2718c0230036048a703c4c70046006c8118e311c0e048c6f24e0780ca018c6b081371c0d38c63358e31208641143ff5047840a355a63dc32518f521760aa817a90a321740d88850a08b1ff4011801b100a048c08a8df1078637da821c7ff00c6009c00d8d6f1ae60eec6b584c7074d38c600d802503ca38c281dc0c1016e0a6281cc31b06c940d66e68dd3108f085c6804821839e075c410482b908e04544154f259e4a3f62718c06700c640d481c8d3b9c62083c69d503980ce018c10482151a9540d603380631ae639841038e42a067082c1038e36a05b1eac815c0170769409e1038d72a04b006c01281e4a047030c05b8486a0430f8403b501f9db2007c0fd501d8b6216cc2b04b9183122e4280dc25b0f5507560ea81eea03308d411782a7202f0c7418c5015836e403e13181ee8d7311bc35c8766a01b01147e94f2d80963cb2805c73d0ea540262f185290ac13ffe1bb840882db03cc0b6814689d313a40b24ffd838a07ea7fcc31f0d25052626e814881eb063407a4ff389320dfc31c4fef803e04727f6c0b706ee01540174fe980aa12c41d44fe382e6049a7eec19302553f6e1fa8b849fa7038c0394fd188f614727e7c3251f9b05f40c080fb02c93f2e22e85ad06fe102a7e4c74b0efd3efe39d870e91eb3efc088811511e93efe4638113142920d641a87e7022a1fba41ac113022220d27dec7c10f2e14ea7ddc67b06361a4a7dac48f1f67195c31c4fa98b8e3ea2775c6991dd51dde0238f1687570e2c1d584a70c26185c2a08f6705690eae3b987770e7e1c641d54fab8a4614ea304c6090c163cea7d4c3890afe14ea7d0c5791f421cfc29e86070c2a196c39982b69f431c543e382b70c16196a7cdc68906c93e660be817b009a028a7cbc3fd0875109636f874508491e263da87888a4f175c29385a083d300740f447138c821c4a7c9cd451f0339441de8e528f631dd43d84f7f8c9a) (ReplayFast.packedGroup 6 0x1de433f885b09ca21c4442887582aa213a438c07d00fe16ac604484b8ec21d14383884a90c71d84383881e90c3200c3d285b70986218c43a48258ce62212407c38d10c11d6e42088030f4a16dc412870117961d143b087070eb61dd4407484b8b6e216c42585cf1099216e32086750dbd212e32085b70dbe19d440b480f8c8216dc36f860d101e207e03d882910b6225a40bc07b1096216c40b480f900616dc2e7881f1bde203a412c8251081216e0ed8240904b200c3d285b70986209442d886090c721c4264886290e301fc03d887090c301fc03d84c910c221c6234838708421d6c3b88e4a90d7207c411485b8f4a19042db807f00f60e34211875b0e8a1dc4251860f0dbd20963d286890b6e01fc03d88750b9e206c43981db04821c143a8842108c6147240fc5cf11291c063d285b700fe01ec44585cf103e221c0ed82410e021bfc3828f050ef21d442118383071a21c441284b3021a0ae2412c07d00fe122c24884e710f920660aa8c54900716dc4018bd9112d200e2db86710c822fba3fdc4d509a221841c6885a8f4b225c2db88190ff6173c2e8886b17b2148c3d287751bde200a40cc5b700f6076c12087011e0a1c1c32082b30c2219fa3fdc5b7103217344128bd90a461e943ba8def0ff537c615382e89bdf075c7a34deb84d208026ecc76b1ad700441d64d2f8b8214ea5eacbd50cbd001e00381f09a5b18d42b24d2b8c0632f43304d2981b20752693c36d0761349607380a48bd7117413985b10bd5075600381d49a43117c68bc1a30a1934562dc85c30b822b3a66fc57b19bd15d62bd85750b0a2c42687c3c106e92aee55e85d71581257e55d85730b0e257a55dc9610aee2aea686c0e905311e4e1228792900b20146954cf799be2adc2c3895c99bf16242c2898a92b30e341c5895889d304242744a4180c6038c5204045808a0f7c7e94c55892213c259cc19d024d2cd631c8379118f14b401743ed86de10541f648bb8b623522451c1c31df1222608484ed02c90b06717820b0581217e22d8e1290bb040479948078b9a14bc1fd85b48bd317a440388b703ae22ea403c1cf03a6231a2f4c8a31162076c45245e781f20b3c09945678ca61582255c19f068d0f9e2f380c90bd10c3e313861f0c5a18cc0e2829384d207f20bbc051013d05d61b6844316a61b0c7c283ac82db03a481040718b8e14ea02cc551201d005600a80651112159c02c83b700e20f041e1902304aa385a038c0631112019400a8567076e414c42e8d26802b005409d88070a2a019403188890b3e159c02c8015076e2cf4694818b10be146c0b6830f00e233da0b6c44f00ca018c05b801b07ce31540ba8d21082610ac68b836d1a4a03cc0b484dd07da3d240a3407180ca018c444859f100e2cf402c856710be146c28a8d29031600541db80bf004600ec06882551a560eec6908177046e0c9418e8b95106a057435f84ab1a2e01c466f816d09ba34920bbc063111201940338d1b00b2152c2278b3d0b3e159c06080b70526346459c81771a39217e1db8b3510bd201e032888900c6201c69383b70ace217612a885c900f016444480650ace0f041e18e170cd6222402c83c300ca0f044038e169a1712342514d098b8217fa59cc1b7167133fe57e82fe99f313ac0af4ba58c42186c260451b8a361a4a187c07d00f6030405f8063004600945d28cf9061e08b4192815c974b01f403f80b700c6006c0ba8c55085634ba444c1350029220e314863705e1159e00a810d10b10f9e06180b707cd0dd61ba83c707923a521bace8d07963a3a164c3c91969016600a813b00b105d605f80b70046006c0ba8d09013d0b061038e388527006c441417795fa0a4a02cc063002a019409a8d22802b0edc06180b700b2121c00a4027891e12ca00ac0270582018c00a8d5f1aba0ee46b040158582009c00a806302ee35a46b783c51ae105de6888d6d077235ca00ac01509f2019401382c11a1e01641db866b1dbe12b4164405986ea009c1608015076e018c0c58567036a2d3c6838d5f1aba113c1dc836d1ac2222402c8cfb02ee2e9202cc6c9018602dc0318059004601ec068803f0daa09842418d5b0826021c0b3816b19c234b2444c0631abe113c06180c120060ed42a285510bde35922b3c027058200541db80631112342c6b48d0d0ace35c427c8dd8974b146c68a869282ef2e940bb456780c60f146b7851b0d5a0edc67f85670d2533fe06180c1016e009467f4d0b8986342a68ac0c3016e10d42414d0b8582009c1db80631c62342c1dd8d1309961662688c3bf1ad5343e0318deb1a1d22260318023003619140918b3690bf0edc03280631a420eec12a8d2a8acf34442b38e3086eb009c03380631112340a013cd1507920dd442f8def1be2009c0328df382723812013c51b0152008c00d8027199a37cc3498e31023a159e268905e804f146c03280270cd602a4011801b0ace41826f8d0531bdf34541e483c706ea005427c83b71cfe37c474a8dd98cd60194011801b024612b42cb888d8ca6130242fc85f1a2a0f1c16083b70186030405b802519fe415a42fcd1507920dd4032888d10bd370611c80889a2b0b041ba8d148f671f1c3304375877a0b040328375027237021bac88907820ef416083b700ca383a164c4c10cae0bea160c02300361ecc1608def06ea37641db82c90786)) (q (ReplayFast.packedGroup 6 0x116c20550c58ce21bb2861c1151e8542be3298564999306f485749f3999227ca852c33121492bce339867115e54276338909c97a71f2c38c82b30c22182c5e950c18c220aca85fc45f0ad10b2e14f864b059542de09190b6844b009411280caa17b3c5421c4a5d8c96192452e50bb8ce619c450e50b988d617fa85bc31f02f5221e31d8886a16b0ab418c50b382a23bd2156c2ad055e00ba772c6411dc93a9e2068ea709812fae339867115fd1f2e3e58bea9e033c0421d50b181ce121a857c267045d42b61c0802ea1571fec31c47798fa21de475650a9a12a3dc2853c5b90b8a27624e6c5b91399429632b8df0a147073c15950a1818a068c783509f827a139a84ec6731601426e086817aa133073c80d4fa18c963e82835c67320d5425e1bb840ea12b192c52f5093896604345cdcb9b0c0a18447b84f7d9d6a1f0430a8f7ca123182c8224ccf999e1982629c1db18a5423e4f785c9162d420e33d9082a103076c840508d83b6075c48e506f83b641ba845c1db03ae248a844c39f08793bd677a8318973718ec5cd50878c762f4a842c4670a25246e0ed891a8cbb18ec32e5083854e216a840c6a51e0a1dd415b90770a8141fe0e98934a0fb01541d24b9b9f421a943058b9aa0f7073c4bf507983a624ba83bc383021a12ca83acf6b057141ce248907180ae014c259506f8c82314a836c6410dd91abe357865a8e6316ec6698faa85030a043984f758b921bb23cecfab1eea1e72251c38b09453fe633d8ff8a0d7123476e5069871a310a833c1151bfd41960ed8f6c9e63073c4b7486181d22182254cf310951418615383310ca20bcc45182e8a0bf075c492505d8ca20bcc174505783ae2462829cf67057140fe2c089749dbb18fc76e4fe78cf60c7c0aa8fe6a06f073c15c5023a08a150280dc29f056537b66f6867ea01f0c6c5f84fe789e218843494c5398a619fa567c45d0195279e18d82a706620c624e6c9e70b92171c4e649e793ce172c5674fd3822e37fe3048dfe9f6b0dfc299471788aa102a253c7170e321d5c33f860f094d22ee45d84a69f4319045e94c4f989e12a27b6c6710a4616ec7a4cee70a793d1e329863897f319ec5fc4f0988aa121a51ccfd9056a0a7c51c4f018822115421e4ef98352238a600c39f18013bbe1908bf09dbf18ec31e8a2c9d6f00544324ea7818e04ca747c029005608d406484109d1b03140638ea69c9704347ec4bdf827a2f7a69cc5c11a7138ee0158021024511e623c80ca9c73045415a4e318c861a543494e2f893200ba5e3c5bb178d384e32985689c1f19d4706c6411ddd2f563ab879c8a4f19245ea85269c0b0664080815e9bff197c51dc7c10e221dbc51d4def8c2e12926e0d0430cc135562bc86009a7315e44434d118f8219823f1c6ed0d4a1f0478287e30cb5343e62784a699f319342b04cef86fa00ac321867b0c9e13047f982a70265333e82d87c0996f00bc1578c6d893618e23b6c48d17821db42514c398c661302611c49b025e30ba60acc430f81302e0978c098936042a603ced907c52ff601081e497e3190c6364bef97be3c2436b4be98bae2baa5ecc05708792f2e23c8b9d873610f230cc6191d512e6e78282b4972b18ec31f8a1896ff18541844b6f8ce2308a5adc63d112b19c42dd88949477129445dc6170569226633a8be8912b148c611488b8b822c52443cff70cc1220632589f68d73036c35c487f88ba22ea43bc05f19dd21d606d8cb690e706545cd414581b60512438c5c11bdd21ae2318d0e90c700f46e0486184d2407a42fc3c31a2105260c8814890b719147da484d88a237fa425c0d51475207e01d8b948a03065c280479b80c21e6a1f6c44107d920760ce885e9037067467c48178b76333a293c5b90a4d04fe074813e8f8b068c3e2480f82022d6a3c6c0cf0f19090603e807f1816301c7958bfd206e305431686250481200e33d80250cee40fa274c19d09d10c3e2aa830e8ff716bc78047a584de3ada37fc6ff0f4a028a3f8c40d081612441bb84b28f4b007c010822f0192102a3b0c55103a91d6e0aa84f28e0301f45ef46ff817602f4117802d0815139622f842384e6032a210c4211a72082c71d4421840a081c6aa42418aa215a444c40a59082029437f417188d6144a052c8410f4a16dc03f807b0b9e1c0433980a5103a21fc27281db071a09043b08422814b21043ad870110e219d42e7817110061e9420986910d1201fc03d84eb10ea2e7421080a5109603943dac31506c913962e785b700f6207443f886f03b62fc427247618e0e1d82380c8410c8216dc3da884110061e942db807f00f62f2c211870109ca203c43d44218b6e21043d2807b00fe108c4018bcb0e02108423484e50b9e203c3fd87f110e6206c43b81db02223e82272c5b70f4a200c5e584c30e0105c632085b710ae139437f85cf02e219fc3838c39034e1f920b8c5b70f4a139437f85cf00fa01fc03d8871033a2dbc43184230706207c38286e70ff2225c0b8838d021a12cc43d46ff90062272272c8030f4a19042db84e50b9e1bfc36f87451796218438046ff8b9e01f403d86730cea22044268155049a2dfa272c803113a215c40187a50c8216dc03f807b09ca30e443586ff0dbe1d145e584230e020e34261881a8dff16dc339867510e220740aa881689cb13e432085b700fa01fc37f870706be) (ReplayFast.packedGroup 6 0xa047ad84c9157e04541d542258e0e08947ad828115e225ec23b8b03091a1e74561497b85021a641128f5b15ba0c7c28e84f90992437c09e897b13b6287c4df8aac92f71234271877d0ee2342c1c58ac28ffb1ff46854895803e048a40cc4cb05011dce581877315b51f2e18f814d21411c1e4f88a9f21923d6c38381db146d1e761c5857b0f39160e1c58aa488f711ec23980ca885f3f24756428185022c5c217828108f216fc4f544798c7628bc4f58bd3039e2632217c281085e2c62140c28108f225ec4f98583112a0a9c14e90e90c7a1f2c38c82b303b6276440c4895854e0a7431b831f02aa306427a845b112a0434854458393e625ec23c82810c6e10bc7ad89ed2192160a4bdc281054e11e44f9897b13de42742e4906f14bd27ce23c8a3493c30e641c04981a1ae3a9a4bdcf79050111e623c8671102d11e64c0847905020a7431b842f12f627c24c0c42f146d25ee29185bb0ce218f48404895896605fc21687f085030a044f2897b0502260444a848f044a2bcc874858292f722544c0828112f6289457989e10b9227ca3bcc6710ef1289614089e5112a123c2dd86710b06260250ed0910a7927ce2478582935f194c31c88c78a56231a4bdc645063e12440aa8eb90cae25ea4d5c399096526061408a2883cf015c0f348199f4226ba2b7c5c90b050a062b786730502205e31e8d388adf20641128b01102e2254322881921d2123c11282810a46260432b891b2156228c4d5856b0b02158c2b749ab8f6614f24c0c81710320894874828113ba294c3258980902f206487482250502268450e892d03a6160440b456f8ade25da4c0c1db0af2260240cc31f112a123c40c86570c8a3ae40aa909d1356429c2c189dc93570c7c24786570c8a3ae40aa8a2092f70c7c0aa8a8f17fd2066140889512f6206485389f313b23e844d549f39032123c2c190930c1a18443388383204525ee44a828112f6206618f881892f727cc4d04281885e11e44bd82808b0718f42c1497b8ce6123c7ad863d12f628da2c1c1db0b061a924bdc6a52116160e3ba8f0505720acc086861521ce12ca140c479085e18f41408225143e276c57f81db12f6131455685831ed90a0614084790c8a10bc18f848f0cae3ae40aa8b02850311e4217831f0502289440cc81902aa2a3e2858c62944b246c50f4281885e0c7c5128319064e27c454f8a61146e0a044cc4a2582aa06c4547489588f218ec5128e9f112a42747598b01153a28d2759ceb314aa417c40b4eb38c7615e4832907f102d225644a8225863e089274fc5bb211d28965128478912b11e431d8895213a34e252ac5811249289631d89d715de286c81f9064912b11e431d889513de423c52a8a34912b11e4512831f02aa18ec33885bb0d4a22543b883e509ea122c84d4a259516275c5778a251436076c74f4479885e2c64217847913e108960aa8ef5063e05540168319066a2ffc24b850909ea0894787840a88f311e42178f5b053a18f48648f7b146d11e6759842f1eb611e431e90c9146e2a745814f7982aa0c7c15790de88f3055423c4f5b8b9216ec4f64eb3885e2bc2515ca2b08dd3a7e2bc90e31d3d2a5631a856693e7172431e89f314ab076c5e949f3a17627ca39bc7370d7d1ece39f87b2902f205c3304a258b9216ec4e949818cb6205e7598f5a8ffb2f5440b442f8ffa10bc58347fd8ffa41842178f79144a278452a829f03b61724159871506be08f414189808ffb1ff42178f79152a27845128af303b617243834f79885e41e44d185230b7619c431e8f78a0f310bc85981db20f142ce31e8f6d0afa26127bcc6df0e7e21c448e4add863e00a485949c581320602217cadd162e2b744e286970c8619c4877842f145e1904352877115f6430c2638ae8885f190c4e2869721de19c456e864f063e05545ff84971d723eec28484f5053a0abc85b842f02fe04347728a2e98a70a7c71c4adda1e2427431e89c520c243cc56e908f13de314c52f4add898e16ec31e86a51e0a1dc456e90cb053e3de487ac1db20bd432e8618a4e95bb277456e81db219543ce51a8a210b76131c50d906b0716133450650f1938a193c34b8643063e05545ff84971f76142427a8eb9055e42dc217817ca1df16dc7fc491b83ae246a876c13d02f543ae7b38870a16f42dc205437b80a60dea82fd05f135127164e281b115353dde08a8def8d4a3b943b88dee953b04547bb47078c7a19fc3838e9e938b06c431e89c5153a281c832857d12ad43a62dc908ea1cf0e0c2a050e58a46168a871d0451eb51ff6321831f02aa1ff43278bff092e142427a8eb908160abc85bc02102f6131c09147fd82aa190c18f864f092e13d43fe83f91d720ab404c817c9d7319ec75c8ef4a08b1c1c3cf49d98ce619c44ec473583b641147ad434f8e6a0d3a3d8c7b10c0511e618f90b71de911c623884789ef7076c7bd502393b2076c811441f87d2107a4dfc11503b60eaa3b9c3e9071a342c3b9874b178d25364df81d3129943861c68d0b17aa150a86fc17b02fa43760268122a15719ec85547358d621cd286dc0c70909252e142828312953c461f28f10a1b312641c050d788b6103286ac2830c01434e24c8638a1a3115420650cf80a205fa84dd09b0949318e6318318a16f007c01490b6a19b045477250cb822a0ae2783c3471e0d43263388b1ea18f))) (q (q (ReplayFast.packedGroup 6 0x15065b6908d19c5090e2e48243208a150289bc3f70b6942361e08ccca0f7036c06c8c6e83e306dc10381f09447192c767901a93471d041d9492f925e288c0e989a293bf423483d89dea26b185415951338c861642898c6430b3144be0aa89e6943b170450e512d8e8242ea215c42b01ce115424151178b92445a895c1b72253096c0f75127802e07ba892c7550e71448e21683a8a24323e408a88caa23f0454499511d8c8615ca88dc65505e144663228ebe967313d459c84eea22f076c50e48e1803e238288ac1d71439444e33986a4a0f341e401747b18f62150a823c3fd0eb53f260ce8fc89c7b125c1be4e359c6a411c69f4e359c6a082c1038e3c9c6b38d41088e4c9a47016c691490d8cd2243248cc2891231348e02e80611a4540f628881b2a01712dc7fe4f4d8cf21a4a711c36f07de402c1c8499d936626740eb89168a4b3d6c1bb806e870b192c7a641df88be40f2004c239002e002437986c10dde218c0ef85c10a4a0e147904d99830a062c0c48e228aef05bc2bb476188a21d8265ec0cf00d92c460c480df0da928f651e8e411cd6081472d4a3d947a084c1048e48947b38dc1068e2c945b0e2403849f58c7e1bb24c8c5ed147a17ba2bbc1691b3115ce2b98577131615b44c849ad839e074c5164987997a180a2b9c5870af215cc4c3499b933627d40e789ac9337075c0e9899a8aef15f42bb8b1085af08040fe82d703894446191817ca21f3b14116510d838615640fe510b8aaa18e2884c37108920eba883c0b9018e120a882c15d003a44126dec19d02b934766de8d1d1a09441601583a4953b00b40158a9c8e1704d46c146c98e161b225a2c0eb1689440e0e1826f03f544060238122952f2edc1d789058022005c3d548e9920a2a5c0d488e8920b06c40d38904a1ff0ddc86350fd88a6111c28950fb88a6178287cc3fd09e93df613b8200943b3df43038a1c9efb3df432d50f78a561592879c57921e3170476bc63d1dae181c3028f48a1df18cc27884f506fe431a873c6770b9a2fc2872c3390359438e20284ee98bb10ac62e50d78aa215247404d2984b634a2869c22904360a02865c17302bd40a602d90288d8f03ac03181a30d8d430e13780caa17711241b883ac846308c411681cb0b69206e080881a8257065409550b78b6240c26dec13b027236f2859c0d900d91a76103869c8f13170c3c450ab82aa18dc18c4eb7865221e271cc31f0631227e2d8840a90f30a841834843877a3a42323c647107f131475b46478c9e227c41f86570c8e419c4214647853e21e4323865f8cbe1f043888e38997b32f432d4d5f8c6a189c1764b499a8a15446af469d806e1a745a446b38d66196a854c06700ca195482f863505e12dce04e8b728de316ec37850a78b764392850c6990a393eae2dd8faa9483068c520486381a6218a7cbc5cd1f2d207e068881e9dbf190476f4f418cf63d027c1c551089a3e0c0f94f758c7a3dd2627c63f189d3b4e31e8ed2a1370a4414780caa127011c0394f7182223dc256bc5b90b862b5a848c331048a0d92847c04b1e2d420609782eca0f330646e150758c6e30aa314c6290c56042a837c0930871347609d81351a3941ae2af8638a0cb0c8c0c0506189de13d45c2819d0195417e32a8564a0af06040be80fb195540fe155816494c3298454f5033805e054485a4fbf8cae434a6dfc50317f5347e6df8d1f1a0d168e7df85a2a04719d43388a8094e719cc33a8a7298db194c636468b8d1606027e4c1a306313ece17f82e893e7054c4f94fa1892e3eca425c03f10953dee0cd81649ef3200c0be81811e8203ec7db805500de3db61bb802e9e8300b4014867902ca3d040638f5b9f1a01ba1bec37d08112e563208b949e0f09d40fe4a6195060ca45304ee1829e13c275cc03710e93ace32a8c190c713a9e0e78bee95bb2b7469a90331c5908660e782189d3f0bb408286389c130efc1e58d5e9b87195c6364c19855230623e7c0510f9d34e6167863898c712f45d8c4b70c712b765d88adc98330aac0174bff84ee07f25f5c2ff03692f4e0a984f4976308441028d449603358c735820b1cb52bfe32b849b055618e2579cd6302723822576c09d08712266320889895bb39248198d50953b0ac41bc4a8f80aa048a543c131185d294e07e80ff0c7129364f68e49041e3542519c0fb02f92896048817c943f02447e749f3893e13c24f6c20d042e35124ecc333150d27362e786771dd526fe0ed907487e710e45d883f31dc125ee6e182b29033148c7d4479d9d8a14ca3b9c15509e90896112875d89860a023abc0bb01720d1a383c97b139d1bc629185a0844b1bc4112909d102d1bc638382808b070e342c14225844a20647ad8623063e19ec37885d30d261d5c5788b0320d60e3456d475785021a641538637063e055460c84f50a0e1414205817d1e0e008405d80a28de30a043838beb1eb60a9c311863d063e19ec3b98b03091a41ac378838307161d5c3ae84a5021a05ec0c0813d09c62f0427c83e50f3a1a2421b847715851e7634984350a391dce5f58f5b13aa28648378a4c8757076c82b42258c7a0a0411283ab0e0e1e745f5877315ae2bfc1c68d0b0ee227343524773844a0eac3ce82810e0e1dca4bdc1d312d51e7611283ab15e11c1e2818bfe87570a0418f867b0ba638c2112c819044a2bb451989ed03b6) (ReplayFast.packedGroup 6 0xd5425545ad88ba16b46a4487f84be21fc6c94b798b2215cc6c84a97841642ca468c5f507c236423d6c0df08c6362c6fa844108dd1c2626c84fc8a9b15142a58d9107c21eb21adc27901d240020f9c3df01da01da0e3c26d1f89060e0758076802736240098d7f03e635e40cf8d8504c2060c0cc8d7b00fa071c6c680df00be0d6c67a83c108863e2c7c280c7018a15321adc70906b51fae1dc8a628e13071c6c6844303e635e40cc8d7b00fa060c0098d7f00be037c0cf8d8504c23e2c7c280c7018a0edc2a6c3b3109a15142f78d9287a70edc1f083d71b221fac6c341f3838e363406f8443002635fc02f8183017204e467a83d31b0a066c6bd807d03e615347c58f8507660edc03b454d83e6071c6c683d31b0a068c6c785110886037c09c8cf5002635fc063826304b6364c6c0854d076e0f5c1d98d871f0a1d9c23790b71be9153609c914519e907ce09c8cf5002635fc05c81f287a7071c6c6844301be04e467a80131afe02e4130800f03e7152c8108d90838f07cc6c081c719ea0f748a241f38a9a36440e38cf5002635fc0c1820d04b6037438483b707a636246c3854b06da2a5c46881f296eb152c6c44709838e0d6c67a454d838e33d41ef835b817201da0e3c54d027235e406b81991af601f40d08d8f002635fc130900b1b22118c02f818316f62dd45bc8b77038e364c6c18d89089e1dac384835b1b02082c19785c51e450d6e1ed9107018e02e424380c506b62a342e8851aa017035c80580131afe083c0c18d890a960f0c54b82610a9b15346c2501f9d8a08d2805d00b1b1e113c6c441f38166004c6bf854b089e07cc6c781a1034635e41618d84a0170684893454d833e449a009c0130a9a33d48b1901e8a9b004c0628b7b16ee071c6c98d8305aa08042af900a8027463c05c9021203e1534009515da2ba36122a6c0b90a99463e8c78d93038e33d28c7cd79018a463c0fe81fb0ab24614009cd910f3636045a28012a31f02e400f8ed919ea449e09c8d78a03f02e4062901e8df31be43a341c7838e36440628b7b16ee04e46bc8d83224e35fc16a820103f6156c25b81c4a24f462c09c8d791b12035c0c1805b033e361413281991af601f47c58faf1f0a30a442683b500d6449a614c5511b11071e6c1918b0ad617540628c291afe04e46bc82d503f608040e38566a31711446c44c29841e098c0c180d718520f0c6c4515f80220ed42a28ecca18f091414b4feb857607ea643cc8722be3612643c25d04ca36046c980ed08b23ec2003c3c3041e152c003479b81d209a40fe8ed90caa462c6c8802100620124025879b168a361c6c88d8d078a03a46c4844306da321c3a187470dea1be41c884131bea4074863840f1b1e13647f5518da2ca08546be8d8305aa3c6237bc44106de0fba009c5fd1b19003e0c9805d058600347c58f631f5e004c0fa400d801a003c37b518b830e06248c4cd7905c236128b3d1671b19461e0768d8d0886362279ecf3d00d9461609c8cf4a30704e40998d78a30309d45bd8b770052041c8c086391b86194c1015181805209d42ae915d040545fe2cd8234a2fb1d4c6c4517b80c603a40655179878214546c65177831209743b551759af60c040ae51739e7a07ca596c25b165a36028abcd8305aa35fa64dc3791935321e1d78c870a8a152c6c98d7f0a9a2ffa89ec5fd1b211d4e8b880df06e20184220807f00c605b46c0910d227a1d4c7c581830312062c0c381851b0a363c6bc8d7b088217e46c98a7d1916166c1f884d91c0a455c794510d84b2096c12f8d7f221a364a8b8c3b91b0e012c1db8f16a2df0ebc2a58d90a2db17e46c0516b86aa360a363c44f0d8e363a8b4c5f91b19459e2fe8d80a2cb036c036516385aa360a8b0c4510765457e881915d85a2360a368c20d040a082c6c88d7d19ea17e43688d8c81c30384131820b22b70f043b046c788861b1c6c65159884e361a614c54918522cce001800f1665206e0c18187030a35e46bd810109d6206c0b29157863e06028aac185101e35ea8a9c55106da11441da45538aae154a8a8c32501220602537c67114dd371e2bb8dc69707296454d832914f5267e7548a58917330b4612841d170522de4cf88b9022a22da4cfc1110226267a537c6730cea29ba6fad1511bea106c6c65151883a10546c5514f8d0e190c322851d09ad2d865ac912316c1453632182ff171d04960268124a24701443228377224530a6131820f185138d632182ff17791a761b8869c98b7316c2a4854b19a1316e62d8547189138ae17f8c2a9a87190c17f8b4e9603190c17b8c96949b253c7208e5b040e358a4a7c94f041e082469a494f9c5a08546a248af949a2c02454c8af036206a445448af929e069c4574d33820e0572698ce351a8638ac6988e351a8638ac699514b81d6424a6a1ce35042608541048d429a63083469851498cea299a8a3c3c1077235b203cc0e900f145160748076a287007c01683a68ef316f43bc5141891e3d1a89fc11117353afe2e88ebe86eb15ac1e183749c57083c10b82151c5544f67c290ba9a5b18ac696479b9afa14dc6c341438f36050c0a4513b87520f8a89cc02b093a36f627a8dbd09dd422604a831d0ba2095c10f80ed211200ba88ac58122290fd61fa850509dd1ed618e87b4a11b1744147909b08f60fd421c5045871a3eaa6aac5c11aa9)) (q (ReplayFast.packedGroup 6 0x56c20840f5976e24141da405981ea36140a180b51b1235e402c86c72309016607a8d850286008c00980b5027a00ac00e805905760d241568c0880b301f405a8d79031a01646c080dd09ed03d602c80f51b01016602c8d93016a35e4009826d0df2156c02c8d93016a35e40c6807d1b12017400c843f08ba116436a8d8b1b1a400c1b8830b075903d60a180dd01ea35fc05a8d790372362405a8d790046004c25f4143867e016607a8d7f016a35e402c81431b02037414982c303e709c46c2414384ce01666c480f51afe154405a8d7901e2008c00981f300b2033406f80dd0292032c6c68d810586115c22a8d851b06363c6c5835510aa050a02ccd8908a203d46bf8551016a35e40c6807d00ba00647ef86d51e6e400c26d8d810da2016226dc0b51af203d46bf82931b060b0c6c281f300260d1a226cc951b150a4e3148d8883e7362422880f51afe154405a8d79031a01f400c80f105763d8c0a4cd89016a35e407880230026033406f80cb1b1a115c22a8d8f10e6362a07ac02901ea052406e82931b01052609e80f5029200a422685ec8293362405a802908a2364c13b8149040503d607a8d9109b6037c06e8d8d1b0207cc28044db81ea36442ac84db1b12364c314c4510bdb02d46bc807d031a13de07880191ec5136e15d910281eb04f46c480b51af2008c009856b0bda09dc07a84bf887e110c25f80ca81eb02d409e856b0bda09dc37c8d79031a01f402e801909b61b6427b80f48bdb18a454a85610c66042a1a3c355068d157605a91268ab745ec8c244f780523faa226c2bb03fd05261558c08816b02d40a4833f84e6364a0a4c0b5029206461338d80829336240a48d7f01ba064467a80290206041419f8d83020235ec0818105003200a416a855d03fd0cfe5bd8b77042e36446c182d503fe156c8854191816a02ec57b41498da2037425d8d8f08a6052402f81011af601f400c8f8b1f0a3f7c79b8d890aa201668158058829304040c28d7a816b36240c88d930292008c00980b50196033419f8d7f020235ec03e80190aa211440c28bb72059064605a85ef089a16c46c5854503223622226c0b50bd906460a48023002602d406580cd089a361419f8d7f020235ec00c80f1089206441f8c4bb1b1d064602f807d03221ea426d82bb0dc621fa0a4c023002602d4065844d1b0a0cfc6bf81491b261b446c08d8305a60d543ab4149867e35fc05a87ab1b2204140818b7b16ee154c2f740b5816a11346c2833f1afe040408280df0df236346c9845708aa13dc0a483f10a03035c67a43f19af6037c6c684551b16115c6c784dd1b2603746c083f103e6158a1f8cd7f1b1215444bb41498da236045958d82816b11346c280b51b060b4c8aa40b5887e02f42268d85067e35fc02f81011af601f400c801d09b63f7c7c586d50dc63cdc7c280b50a02364c0a484551b1236342a883f1002e01643688d8122d60a621f8c43f017a0ebc3c886e0829304046bd807d003210fc19f8d7f00be136c37186d5016a14046c98f8b1f0a02f4078801d0052362c1f88235060205246c784571b1236342a88371192a0ebc370ccf5076e01ca1f8cd8b1b2610fc03e801900be1b5405a8f8b1f0a166c1f884dd1b1e115c6c48d8d0aa20dc41d7846907dd0fc621f83f106e23622280c43f01e200a422f845d1b12363c6c584dd02920dc4370444d867e35fc02f81011af601f4081801900520c9c0c7844d0df21cbc21f845f08ba1b546c48d8f1b1602d426e83710a020fc2397c44d02020c9c082810300522dec5bb87930e5d1eae009820d041e36048bd8cf48f271b942d78f468e5f17bc22646f98046004c06680df019611646c6444d820235ec19f8d7f0046004c6c9872f019a037c0658d8d08ae11546c48d8f1b16137422645018b361b92226c44d0df21402397cd93020235ec0c7833f1afe017c03e801923163e2c7c28d890aa2454c42683b51b0e0edc00b87ab211e01ac67a46e5846a405c117433fa2c60cfa370c3f1060245fa2aecb7716f602bc6c984510a8a01f432986390aaa36441e191551f1112fe6c683ed81d64612059c02903f9006600c83ed22ba0aac0598b7b16ee09946c985af1b850fb600c8259067f00a40fd40b38032096401481fb003202cc6c9826522b90c2e1e0917119e90b964398d7881670964014823504b2008c00c802b003a00a45bd8b77055a126c0fe80af8aba41aa056d0171145006612c8d7f04c6364c00c85ed1afe09846c280ad062a00ac011801d055a098c6c9802916f62ddc2d780af1b1e126c65b84bf021502be6bf82631b2616c46c582611b0a02b418a8d7b0602008c5928d8d016602bc078851109ba052439786e4815b35fc12d8d810026096400c82611b0a008c06582631b2600a45bd8b77046a3bec2d7829115fe0cfa00ccd7f04b636041308d8504c6364c12c802900262dec5bb801906920d1411a82ab06aa16bc74f82e50e1635e200cc2631b2611746c58d8906e2117c6c78023164a363412d8d8104c2361405980ad015603c4015801d06020ab418a830b1af613740a486e10dca3e1405a83f107da166c6c387931afa06dc00c803719ea2d9c8b8916e964b098c6c9801308b22cb2255c25909f2004c42e82d31e6635ec0788d89078212ac6c590bb0e863d4443fcb25029112ae799802b05a6217412c887f1b02) (ReplayFast.packedGroup 6 0x514130830a832f065c6c642e3802640ec590419785ae004c7d88d7f1b12065c85b8d92832f017467a826305c6081c0cb42d79b12032414c8c47087e0524002805d19ea0b0c6bf80d7016636341728d9308be117416b8d8f1b163e1403f8877061745ac6c242e580ba33d413182e3040e09146be42e380ba33d406f915a85af017467a80b308ba11346c642c3a20601740958cf483e30f048b24149829235fc1618a8d03e10b0e6c482c3076e00140a48d7f0166363406f854500ba33d42a88d930bd609146c58d7d040e00dc163d12d00d90b0e00285450b2636420ffc5d7132d07c66148d92829315140f8400580ba33d40028545029207fa0f8c05d028633d20a4cb75000b017467a800500ce35fc10781491015071e0f8818d806e3cf20a4cd83000a052406090008293017467a856b001a004c8549182800b017467a8005041e08546bf8d7d02563c62002c0050ad605242b18149000a15ac02e8cf500263ec421f8d89152a0b0c6c6845508ae321c6c58d8f031a3c646be80d7038d063602e8cf500fe0f0c0c680d71f110b0e02e8cf5078600345bd8b7701be071c6be8f190376195464d8d87037200e480186bd22c9052602e8cf5029207fe0a18d7e83fb07140fe41c780ba33d41e18037087e2e8a0a4c0051b26017467a82630a023624228800787860752002c05d19ea004c007826d1b1a032c06f843f08ba36246c58c950e923cdc0028149175600dc6be8ea3000e35fa0a4c05d19ea083c10a8d7f1d4635f2002c013001e363402e8cf508ba362c6c48c9520061af43a48f3708be363c21f83cb01be001c6bf855f000a4634893400580ba33d40068b7b16ee001401c80371b0e35f478c81bb19360aec16f82e4800f017467a800d0026001c15d918280bb071c2a281ff00ba0b1c6c0405d83fe05246c9806300260b5c02e913c838f01746c881c71b1201746c882c31afe152c0a48d9300c6004c1638d810bfa0b5e6c6845908450b1e6c481491b2601746c880630026003c13681f31b1a032c6c580df08860efc22f83711b1e0ebc2888f850ece11bc665804b1db10b0e0a48d9303862ffa0ffc05d1b22071e07480eb22cd05260a48b451b19065e6be8267218d05260a4805d9b120b0c6c981ff1b0244340c18d8d01be071c6bc818700ba110c1f0870b211e3bc46c38d7d07720b1c7c58f85032e06e42a68d7e858f20041028d7f0ab23b32161c1ff1b02060c8b441ff83fe0b0c6c941ff8306363400981f303fd0b0e8a2818311a236320e3c1c71b1a060e1ef8182838f071c0c58d8f1b121d4c40d8d8a838f071c0ffd17d1b15071e0e38d81002607cc6c981c71b0203a4468807683e71174136917a838f36240e38d870096285a0e3c443221a037c1dc836d0976363c2888d8300c2003400981331e660aec6c283ad069a1d1c7c286eb20263e2c0d98b9100fa059c8ba41b988860ee43ef4197888601dc7968f170176361c00f83b906da07f42a283ae832336246bf825b00c2037c21f85f91b26117422f8d8b1b1e01fc1b8830b03161a8a0c6c195032e46220a4c5f51b21050e6f5812b9b060b5489340b5826612dc25e8d38816736446c183db04a901666c180ed16522bf42e882968033062c679400f81da071a006c02b016a35e46c480591af6003421f844f0892110c6c78d8b1b1a13ac204881d08ee060c8c2400d801e05246c98143001a363c09580b31afe362405a8d7900ba006400e818702723e2c67a8f85058d052605a8d79003a05246c081391de633d20a4cd89016635fc2a8800d1b1e003c09580b51af20064368818701e9003e0598d7f1b1202d46bc8019029209cc6c98551001e07ca0a4c0dd032102ce137800d1b1e01646bd8109020e02d46bc801901e200a45bd8b77025602cc6c980af0286080c15d8f63032646046c240b38292362405a8d7901e200a40c68cf5078202cc2a283b30e8e1b640fd82bb1fba45720c6c0591af60424015801d004600a45bd8b7703f607f475985550f3645b20a4c00d1b1e02d46bc80230026363422b83ed019504ae0118013019a037c06584571b190036014800d1afe063413a8feb001a35fc0c68275016a35e40ca8d8900b235ec0848107003203c40148b7b16ee04ac36d900302923d8c03f80111b160ed418a854511ee080c2d982e30c7105260148148831b00346bf8029031a06e406e8d8104d205260a4854503f906e60dc8d8901e202d46bc818d02561b6c801800d1afe065402c8d7b020e00640148f6300220ed413785451856080a0dccd8901e202d46bc818d02561b6c801800d1afe065400c81b922be3d8a0dcc0591af604245bd8b7701ba360413482d70a8a05220c6c00d1afe0aec05a84f900b235ec0848029111a07fa006c0b51af2003416183471b0900360c68d811b1206e46c9855104ce02d46bc8195003203c40a4800d1ec50d1e0c68d8104ce004c15d83471b0506e60c68d8104da06e40a1c0591af600ac014807f0286362a0dcc18d1b0209b437c80b51af2065400c80f11ec604e438582c319ea0d6c6c2418d816a35e40ca8d8900ba006400e80dd0aba33d40dc8d93031a1b5480182c787a63c5a0c6c02900fe362c0c682938b6240ba0dcc0dd016a35e40ca8d890032154436880f4831b01646bd80b51af203c418083151b0a0b0c09582c71721050e22e85b1046a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21360298f0a907f01441bb842d0749206e01b821522c9066e0cd8ca486a70d4c1ac8692901709cc2d88bda9003380c73f427582360464463420184ea08023f0c6610f821e5c3e1863b173641dc28047df8c761a9432e87750c0e3ea23ddcc150cc11ede14085d11ff11eb632e865b0c1a3ef22c6c58d1efd1eae2e190b88de707e47e3432d834a0cb2377ccc30cb5138e2468f4309c60434876433f8c7e0cfa350c5d117f115c631e85710a42171c7738a2c85470e841d380510871077658e85d7163d052e70581391ac9043e22c8486801308140db805f047200f403d86f300121b0437786a10296218c0ee82a30b86043c77247a985de04ca3cdd0610806032c3c9c50b1dc11d5e321864f1c7a18e2296c5290a5a08d23a9c5b50e9309cc2f74747896217b239fc05513251cbe0eb905310e10bae17582ed04ea07f2385cdfd027235122d0c2891cd510be1f4842f0b411be631f8c0e8dc717347fc46df8c96197236dc1d7060d1b5633a82a50f751b2624b8c1c89d300fc1c786c9010d0c1e32086df0cfe1cfc38c8306868b17240ed87970e220c1e89a853c853719047bb41df838a0ac2077c1df0c8a1a3436d827903461b541a28323030203ec077829b103a2a3c21d429b8c8a1a3423d84c90bda10f2077ca5103be187c34386450db629f413c81a30daa0d14191818101f6117c1838bbb01de426c44a829a81df0da4168905f22021be4077430781f6068c281831502c9077e13c81a30daa077c5dd42db8af615e456141df84f2068c36a83450646060407d83311ef61b6c53e8fb703be29445b58fa105b634b20efc27903461b541a28323030203ec1988f7b0a0613ac27486db14fa3edc09e85d509f229440ef8b6b0aa60a7415486e10ad644045478f970df203bc18386610f8e1ac437143078e16133419386e30f5e1edc38f875f060e299c534908514e91c2e19386e30f5e1c7c5418879146d1be61ed847e8dc709ec1ac8e770c011b8608d84b121591b6e13c81a30daa0d14191818101f6006c41f81228db310f4204434584f2068c36a831506891b560be911120951b46088811511ad1b1e18785331e063fba362c2a112f518a624883fd167212ca305c5591ef90d2622d83488aeb05740b1819d09dd157e2af857512d117b602a8e3b074d15d64ad855f070e25722afc95912b5157634c8fba8897112c658455b83e2110c6dd454d82fa01340bd45018d4a183429d44f781fe38ba26dc5cf1ddd12fe2e385bd162d12ae07d815e8143013405044838aea257a226c5cd20a108ce016822d046609cc4034147807e03440b586c5028d108e0248f168413108c104844d0a2234ea226ce33041e34f2104c215041235342888d4a8847108c72285111c85108e211844d040e1444731444d8a2235d2211d0271cc10fc64f3833102020fb676682f080e30e34038439f873e12ca1efc60d1d690f4e192817a876b182c3038afb14420ec64be81d721d60aca10cc28304310d862e0911486b701ac6b1434f869e18021a4c37708210d1e451911a867f044c607430f8056008408e430b8226045446242e580ce09dc56742e388aa3ce216bc47708790b4e0ce816485870a9c81f41fb8d320c8c1b141ef8c86194434b87ff20ba0bac1b0830f176107560768ed483771c642e2867e832b08ac01741918b9a1744140409f81ce027a0a4c099073e10ea0a1c6450d2504ae2e88aec81eb18d431382e881c303ec86540b386460d92058c0df1645005e18f801680bb03941238cd8802f0264819401387ee00462e68b88801b10b47634005817607ea001c05d19ea449c00280cd00ba33d402d800d002600440768d8d00061d5400b91830256360c6bf82d31b0a36240c482610782376200bc005230e0042001c01100ba33d45bd8b77000635fc0a18653096e071436e915700071d8c35a805d19ea000c10782071b2235f46c18005002203b46c680cd017a017467a800d00262dec5bb84b7097a12ec33580b51b123b8c6c783c10886327c288846f1b0e104c3d68b7906fe14a42054003800a00440768d8d00ba33d425d8d891b1e110c0c5800304c2360c2558d84802336246c080b11afe096c02e8cf5041602cc35a87551ea60044070819503de005c1d840e180ba03bc002401181661ad46c080b11afe096c02e8cf5078236340ca84bb0022363a059cd81016235fc1f8825b00ba33d4105844f0316000e00280cd00ba33d402d80f5032a36341e080028163003400991630265000e469800303e100462278755000a033402e8cf500b60ed4008818b0ed500160028d88800f00e41e39164800b00140588148800b03846c6805d19ea001406e82c31afe096c1058195000e02ca0a4c14900ca06ec224844f1b1606446c741bb81c2363400282c31afe096c02e8cf50416037407a81958a9602ca0c8c0e11b1a115c02e8cf500263da40c883b7077a45e48ac8480832300141618d7f04b6017467a820b01ba1d8419f41499af201748c240e1800a0b0c6bf825b00ba33d410580dd002603840c883c10886364c0ea854504e6032c0328d79032a1f840a44195832636140ca8a511b1d052602d88d280b306ec64f40059b0200146c88b7b16ee0b5c0a483db0906099c02c41978906121c2e88eea82930b5c6c48149002636340cb8d8b16423ec46bf82e300ca35e402e8cf5030e) (ReplayFast.packedGroup 6 0x3f9a0cac015074a43e40ad8194818718e4060c01507d502fe144834e816f0e3465d40678b9e1a4a032c2d1220500561b9801480c70db41c74015802a204200dc69906460da200ac01500362192012c11511f9006e262801a804708145a3401b80361324448802303521fda011c835004606a43f74023835237fc3f3401b8046006c012812305f62162012c4c90046006c091806507b6030c06080b700ce018c00d8025090a31ec14b8bfe80cb2144191801b0046048c26490df0c8e00940f081e510a20c8c0c0806700ca018c05f82c117f6347409a813b18090b06428880300ce019412886930c463f5c60440bf90a2019c03280bf06ba0d6417340bf90a21a2406180bf00ce01940318b7905820d5c17886370c6a0a9c6518c2f2082136440e859b0ea61514750842105e9078642883230036008c091818121be191c06080b700ce01940318025052e078405188151a622fec193836505e21a2431b8c2f103a0f5421b4327827a21441938331105620843c54bfb80ce018c5fd8c0f1a0608146824c0f840e08446ea4c0980ce0194311861b05d92fee03380631b9634041058dcc902b030405b829700ca018c68e828310290b0603380630582351c6a982051a6d2f565ea8d2e90a321447d38bfa980b346c1028d1897ff07846984bfb9022019c03180c1016e0a648128d3097973d4c35a8a96976f13642044bb18f2e1c4489a887093ff0a7c4ff4ba3864a02742e8825690a32144262806500c6008c00d81231a3d214642c80230036048c00a84c310a12dee2588a8e96f3019c0318adc96ef16e42eb85fe9327388c5e045218a4215b429d486b80aa433a421c639062e443a253c4a71ae6210c74a45d98b6a09cc88744a790d6264c6b842b5894e0ad430886171a1d11962ec84650bfd277e20c878c925f277c4974b7582d605a4001410b8c42188c08549bd826a37da4b0c16f1b61246648c89bc8e1f1c3c66f8cf70afa25825b5c41d007e0ee41b681b9224a0e425b3c07b00fe366a00cc511003116862c385a0965b25ac2be8ad0963f0db458f4b2b9f7e41e258fc06108a23e1a57fc6790c722bde24f849d005d0b5e2e882d692ab248c142895495db19d45414acf8a2a11fa01ac06d12be00d4001489f8c82045c6f647d988ba227a00cc44101be00643ec4acb878234a254fc0b9018e121a546d0f5126a2a260e981d71351299674590d71cb5296e076848692d325a47ca90ba82ef10e40bb8436947302742e88f008b9728e456885cb13d128e62e485c7139d28160eb857d0d8927ee339867513f5280e31e85c11ded28061338b2893ff192c39948fb9d9e3f62473c46b0c051f8e31d87e291bf131409047df8afe171c3ef430b864a0c2c54648dd8b72221a46dc5c315ed23662e18a128e1f15e467b46db8b2234c22c2c5c10db510962f28b8886171c3c0d38325119a132c19284c3084a0c7418588fa876b1614443430b91b623fc46c83b5061623f246dc8db1472237246dc8c120ce27e2460cf251e851c3e26184cb064a0c8438788df11ce419c460470f8986281c5768fd31515109646d84c3064a1094368c6d10226044450d46d195962332212c6d111b6109418e84c3172a1c3c2618b9b13fa286c33a8c048da30c94212831d11b6130c38786d093f3448408981111431236e1928a8c8357244c58681ab153d1b464898a3715062bc433a8a8888cf44544a3442589960c8418e83250e1e1b442128a6511b6109626389f9119a19d44798a01140a280c21284cd13fd109631f838708ce313c0b7842493f3131c33a8acf1c191b463878325063a0c8426684c70996296c81186d113f22bfc46681a9145127e650d8e0d022223ea368ca6d0da2236c4fc46d18c7e1b446f7433f82220cfc30b8ee495ff0a848664acf82222b2e08a88fa94b7132c2638fdb0c9e125c192831d0d1e1a1460e90f90a1634cc0ae801d14b63e5c2448095090d2a2608b8e0c945b18fc320892a91e706ac514470f951213341928a2d0b861c3c56d88f31425241e6f3813b1ac51c3e3478321063a0c94516870f15fe142c56584970d0a2b3c87c8906959f195c5674acb9596241a567cb7d1a660bfc1754a8995122bfc2848503145a125c58f8ace964b40348478b23968a10f2565c4970a5243e4699887695132bfc28185c30642170456581b1151119b62c9866c963f0c9418e897707fa36f400e83a7091242c47cb4b158b762b62479c8f31fa62b2257fc5c3092e13bc56783fd15ef170456949078b8216e44834aed89962a7a46dc1b1034e236a51cc6d11bfd1c3e51685c3064a0c7419085c10b722b4c54d849715d2242c53d8a2f14b22c5c08b90f9147204f43878fa51d6d2b3e2dc85c1162d2a3619088e8945b0c9419084c311d1285e25d8b7d17f5241e4838a35162a3f4c57247b78b8e41a22d6c6e30f6d0fc615583f086ff0dfc2d64993877e451a4bdc645228125de1fc9138847b16fc11e488d8cf622324b4c44920911bde20a86f690370f2c40d44db8cee136a3f5c4430fd5257e0198cbc92bb194c87b495b88aa31724acc45d216d241603390c291af0f748a548d383323ca20bac3b902e9234618f9032918b125c83044a78c7e129a44ac2631f0522363428f7890ff0c8484847358b7e1cd243cc5c721c121de33c8fa090e71a647e8408f811e2f2a42ac1bd03c9)) (q (ReplayFast.packedGroup 6 0x244e0768b4c91bb0f0474d43c98d961aac1dc86ac878b0f2446e83cb078a357246ecd63078e39ea400cab711b91efe40087bf20aa358246ecd631d0e0f0474047e1961a06a448947bf9c2a0ee46ae47b981923e8a3aec7b90c051c6e78382ec87933a1c6b083c91cf118561b4836318e209ac5a045e599221f9c359453f9746099c80f435782aa43ba151cf431a1604341514329853e1792165c8dd059628d4194906714950ca646e82cb10ca24e433087c10f2e295c0eb8dc1199e1854086853f0706009a165c2cb11ba2194325865b0f821c4459a8a3485970d5c4a988650c96196c3df871b0f821c7c38888dd146a314c165875d166642644b842cb90ca1f84165909906511f8675289428ebb1d741abc8dd146a2194325865b0f821c4446e835717f62c5a1abc8650c96196c3e0871106ae23746298a991a2a1f0c31d8989222625e424887e095332b945fd897092a723744a988650c96196c3e08711153228d45fdc1d720351abe31d85b921890b2e325901b0d5e08141654b9b87b616625cbcf5504ad2376432867111b92de6806877703012d9e87486de96a341342c2812a967304547b94b359eca24422adcb51190a323c1b6855a9667314c4e94a9381f24372471d14b077a358a19ec8e3034e3be454940ad867a02b2595c627187123b631588ec944b196416d49018cf21f5a1efc321144902ae30283de814f029c05544af81be240207fc4af01fd14862e08520964301f45b349ab892626aa370c6411ded12b625686e083df0bcc0f7479b892e1e6a217c5bd085d156e1e0855a87bf19f41ef40ab81562cca57fc0dd22ed02c60c580b0838f081c0e3476184c61d82480c18b20791c4e33a871286530ca44da48e391c606c448048cf8222233a542ce7b1d020ee47434a778042026c02a8f00824f29dc20580c7024e2a1253ec0c714f92ace33c8ab2869301bc1a484c09123024c0c0450190ca19843e087970f8618ec443850111212bde83280fb22210a8e1c182a289e7125c32984f3101e1302560c74122112af60ac8abd09e618dc7e44abd82b213d20a1c5d10285217e17d81fa90571914415437586ea217c6b483c51add2ade7048d61078639fa55ac48f09de13d4521850b1a652ace24b87b682af200c0ab84f48cbf192c14f865e8c33186452c42c385860bc2557ca53023d2aae04a8438809f013c0298180932f1a6475d40ff81fe2a3a472c671132d0d461a888e4955304bc1784a6d8cea29b2553c1170df12a8e7258a7a9543171c37648918cea22420fed07503f92a7624784c0950b315422d8a768f27125c3c94a7d987a441462a4a7789222ce252ac4970a162a1a1a3c2a706620a044f38e05068d290e3228679092218e24ecc645071e1aca4e3cfe907c526be026825686770cec19e80ca91fb29544f548ed8c6e0b7c260432791da0c9c55a48ed864e16f455048658af22192468c6751ee91c5e1ca843687eb141427783f521420ffc2018716918f046401748c58ce22c5a448c67114ed21962c3898c90b312643db4851864a02740be42db85b62b0a426cab9141a170488a896290871a6405945e5822e1cca16dc0831572290c16d85c10dbd0b6e16d8ab88343178c2f280ca815b0a9c0d0819d015a0bc241ace0505e120be31e8f208f2b1e5439d90a69057123c3db48218b861704550481589ba25a2272ca9d0749005600a84e49023005457f4803802a2bda3fbc01516551fbe00a884c84eb005413a479b802a1e6a0cdc01503351b8600a86e089ef005427b47e7802a231a3dbc015135d005e00a80168f1700547b4475b802a326a007c015001d1b4e00a908c8d6700547594695802a4222337c0152135193600a88d08c8f00544624585802a3db22c1c01513b111ee00a847a8adb005460c4471802a11c2156c0150559140e00a90b489a3005459a4495802a2c82242c015194911d600a8a7c83b300540ec4421802a1b4a065c01501950fae00a8474805f0054017438f802a12521abcf61021a31ea1a7c6a10dc60892193c5c70b762a8a18ec57d0b090c36883851c856f174477742a3864a02745b9817f07ca427a121c32321cd07863db8d10816f170432e4083864e19cc55784971556020c55c80b703c245243388ac1061a19cc55783fd0546088c4e388ed048619bc308867d0c1a0c742948abd0ada283408b81db1ed60ada18ed0f90c861134114884308be19342f742a3863e42ac3b94243955619cc55791490c1e181456182db0d660d3c50641e18ce22b0433986c9155d020e3398aaf0a0600543398aaf0ce22b048a48ab901060ff42e68c1d09e612740ac822908f60a8c2444083955619c45608673155e45243068aa7071a0e3c34a835703c20c6c18e88ed150a271c50682850106076c121438f954e18143068ac305b6334c0384373862a43e2186c30d064f131c19342bf88be0afa186c30d0ce22b043398aaf229202dc1fe83151dd902de55c8aab15662a9c23f83a1016d0c363398aaf0a060c9c2688673155e0c9c8a48357061a36fa1abcaab229219cc55786950ce22b040f088ed0c8619bc71887d70b9e2a9c55c83a1138e0e340418b971a4a14721a7c10d022e20bc4764327958619f450683270ce62abc8a4867d173604344174327a27e23b205bc46b016d0bd65548583156d0b0600a8af721c600ba0f0c75b0b56) (ReplayFast.packedGroup 6 0x10ae1b98a1b09c628820d1c1a31e69066e04f869911e6173477e8323214221cc231847708e6261c2ff827b0baa210c2da819b085605f2479c1a5013e0c8c0278854919b00b45fe47e38fc628a242ec22b0c9920364078133055e38e2314c25320ad1096803885d02f50c360ce830c8653284c4fb41959356124461e839f03290a7e3258a131101027e2bc809e82af17341118a0507fa25dc2128011044200bc0ab81a108e22aaa04fc09f0b76233204fc09f146a244452f829f212a3dc204fc09f04460ca449485c1110e1eb43148a7286530ca42e0880c8653027c51a82231439027e194809f0b8223ca04fc329146a24a431e89a919ea17143e086ed0f5a19cc1c18a211f2e122404f8c3c917f445c4f74329865226a42e4907f1dad0ca688b89b113ae0ca445f4a1d910227f433a80b69427445c4d84a0581360e6c7cb49e58f821f6e31e87da927b0e2c68549298af224a439981cd143924a645d89290e66073446c8ed69253160449448bb8af222ea3e6c4b300a61f3245dc5c70e66073476b47338e6622ec5694733917624f42e188650e66044448549a18b0e250249ec8bb145d24ee64d8b96919b19c444348bb919a170440cc819142514e608b82b90a7222ea466c93b10ca069449288cd10ca171c39987ad021a0e0c61e88f30446427444348f38f5a0e0c399810d187a445c6648886919b171c4668a070f5a0e2450684cf11e52496432892510ca171c88a893c9277268449d46b38a521aca4d0c5c7222a21943d68733070604344d08c3d14e6221a4d0c5c710ca24f63d6838d12e924ee432893b124a233426188f2924b171c492493b834a24ec2e39115140d24ee0d2893d0cea21942e388868f5b18ec3d686070c0a3c823efc5c70fbd1f8e88b89e48fbf1f7c1c48c468e671f8c30286110e65055e00e8156907b082c41e48e78d062dda2ecc6770bb112b608c84ac907b110c56544658b7211920c2c5c11409051e0c281468e073eac82c8b1a897f060407d8f7a840308042c884bf1e2628f225fc59119b111e60eb8a2288cf3b5c32e81d30ce626820d2c86508ce069425f896d11ca11e225fc703222a12fc58a470395a6231423cc4bf110d119e38181a508f2170423388178cea205a40cd11512d9203688a893b116a0ca44ba470391b611e453d8675110d11e611180aa8517171c83641a581560c8432c8a2f126a2104509883d0b02171c4068a2903c2286c33087c10f8e1f243cb86b10ebe239c0b887ab04f609fc14581a521fa3f7c3818479146a20642628a0c88f3166c2e790fb04ae15141818478901b28bc49a858114260784406424986620922492ca1b071a1eea406c4c314351b6e05d880d06c911e676686da815711e405589cb10ca445c88a8924815711e44328935151202ac4e5863b1dce02ac29e86071e9d11e64e584788c1321943048ae899eb196c88b888099e724944c69117126933661008a4c99a732644434a3b947628ba667cc3518ae081c5b6498f946a075c4c74ccb86463d32540ca351ee62a02664c67313b90b0e46982c29987046c0c04127824e30f2304c1150c1112d625a851c997b216431b84c099770cc47b7479b843a1e6a30ac2fb0c2932de34d91189477045c304c6091476196a194c64b065123be2dc85c311dd32c62e188e6994b03a412b4127861e049a651c675128d2b663388ad8993f06740654c9b814202ec11a4835906a405a647c6991e99030e33b80c2938702e486d49559386255260acf8f18292c8e796869106062c8a124c2491085270e14489c2990f0fdc06547958f2a418a59dcee316750c26152830895cf25cc2be8ae693870a0c4e14a79928a15f453c4c858b8a170448f4c71996645ea62ecdfb027234fa5bbd0bd087508f62fb823c958f11ec21c488b8b72222a471ce811cf6238c54242f5958e0bd23eac63d0fa929fe099880491c319d43388a7e86f323841bc853283e300dc0f84233846600ba293cb771e22149a581c45f0ea526ce2e085c5136518a61c18628957f0ff4837879a955b19cc5814aa5957e2a941f48aac98a70e245724b418b8a17044f4409f809a027a402cb411009311e30287ac982b1a4421e843b153e03ac3c54a7d9e1210ea3f8d09721fe29f43f84be9817602f42f74811804200b47f988110cee1032566cbe915dd2b1e5638acd15cd2b462bc81e092f317344bc85b4959b0e1c1c58ad0958f0e241c58ac695332b3454c43ff935630546de83ff0fe130e62e185c115a11f5e33b87d6985326041c04c198c7a3d2260ac02b080a36f2538c6730cea29c2589c5d716252e163ee87b91a2e13023c9c4031709152e3c9854b0c8d303e33a8a7a939717142e185c11395302612b85cf203d225674d8e611d32225474a4b4d8b322d32602ccb314b5237674b88dd1aed2ffe1f38abb1d15167e32987e70ad1153e0c281870a9e3cbc2cf4b4d8e1e13824c0c9810056103a5a0c13b0272371259ac6770a5221666368859005d2cce33b852912f5259e236846912cd2b966b681391c212ade55d814a95332a942358ab0949711fc1e2454b87fe032a2a4ca4b1a89151e2a385490a963a0a2a3ce530a8e397252bce871cf610746d84a4b9ca60f0472b498988fe0dd24bcc273045925c602a83a692a70e843df49398f722a7c78d8486894f0914664427984f23f021bac375094d))) (q (q (ReplayFast.packedGroup 6 0x130422dc45b0a191ece5ba8d9d1b911eb64de8e168e0719e415b45a18cae168236ac93311662a9c4b946d38556302a359c67315f51a467a090de8ca316540398a4c8c2715f445946058c7a2a8208bc11712e517fe76e8613105d07be33d81ee85cf28d40eb82e68bb7173455f45d994fa11fa173ca3503b624820fec6510c8607f417345bb896e291a2d0c2ab2101156e56f81a911f107be1538331063607ba296cff3081d149e4f181a91179146e344869106d1128e08d886b09650ce6191833906c50e061fd838088e718343078083094615ec5ea446795b60e3457842c18b9a30741fe82c088cb0a9c2f243a7a24a018a1cdc6770d650dce110818e869f14b447b905e80cf19dc0334333812e330a16bc09b07360b5a194c3311be10c1684e822314e50a7e1d389711389066e14f8c7b1402066a14fc29f0b9a0c1411081e4860b02645ec428781322e72138c09f00160b2c143829f04e2173433b809d064a415c32284cf0a360ca2143c2710986196400582fd04e20b2c182884d0b3215e45ab86610f821dbc14a8e6b03c63904143893d12962462194c43d06131d1c0c04305899209c217cc5cd087216d4049801485832c0c2da42718af209c215fc3fb005d09c600582cb0b9a19dc04f865904e20afc65b84d6857f0a7c04e84c5064a415a14fc09d064a17345d18c7b02fa08741108b2901f60a6421c8fed087909c600586590b820be4138859919a509c6262800b0596027c2e08271053e170433087c10c7a4454376860508cd0a7e2e0800b0cb20be426b86610f8218f43768ed30f5a326402183e107b6156a143c295123625342d0892c84e30a7c0ef90870cea27f488b89b883bf0c7c30a8633057d063e4f982c0821f0fec1ca852f21b1002e2bc800a816f17341fb8459086d00967a283628017027c191865911e60094322800b013a17440878eeb0de2133c44680b6821f23cc04f8025001619843e08797064631ec378810d0232043c1c183991f5600bc1108711146a416c0eb8fd9043e250a087c09f004a23cc0058c7b02320c8c37886610f822dcc08783fb044200ba087d04d16e611541f28c7b021a027488887a3021e05343378ba3039a2f1c82d8a34821f41345b98455098a296c2438ba301763d2a05bc99701ee2d32005c65900161a64012809f0c8a23cc1a784728017027c19188f3004a1bc432c84c50016213405b810f073221745dd873f02f5043e2e684c5004e03dc08c80c10da6043c59982ad07f64362087c1a317d2043a05bc8f3004a191404f8323001619843e087970b9a123c32c80b7070634bc28f818f0ca6176421684b10301063e19184c50b1e12c40c0817b201a203c40240b791e6009404f8323001613143788027023203040c78489016d068e2c78374831f2a7c0c781730345063e191817d1e1e09c207bc33300e5002e005866107061f043cb8fab117e28d2005c09f004a149c479802704ea046408684c50502289419186f10c8a104c0b3863d21d219843e087c70e3e1e8c35881df06521f8c54080b70c9627fc29184d9156626a44fe829d06e611b423286d50612176c6958bc7060a03dc0c782870015077e329809f0502123c32285bb1ebe077a2ddc09f050209e470940b78652192c05b45278a4e0e0c3d985fe8a4f009404f88f3098a0a0451283230de219642c787030cb2297404f88f3004a196c3e386b10502009c08687c10b760c8c1948f9d13fe1a242938a308e071ee478e848700e60dd2378c11b138917fe8748702816f29cc05b41df83be18e22ddca35068a23ec4da420182aa08021f9c8cd0fdd080671d8a8f1e01066e5d181bd1135009604f88f3004a19640cd8c7b013a444407d8a8f101e440417d84d7209a0f6c57940258402066c04f8281204600942dd83f2804b027c1408a35212a445c4e9802513690fce36f832886e71f043cb8fab07061f1c35887a30de217fc30083e508c609ec7cd8436866703ac786420186e6078c47985cd0cee027c32c83f30c3e14a432683510666080467946d3900e08ac01743f386e619640cd88f30b9a027c19182fb09ae1b4c1f985910f6a024c787808f0302054409147b58342138a1f9c1e31c820fcc49746d39f3e0cd40d643f386460afc1f98e890a223a1c23883dd06662034579464d864614c429780170c9a1b4c02a81808ee710ec02284368da714c429785cd002e16cc21d461587fa1dca271c5cd0b6a434c64343f38b9a14347e19136857f19dc1fe844d208e055455e82be86e718f433087c106e6445c2e08ef713710dce33087c113fa23444d442718b9a256c4bc85b5044e11640d085ee83473e5c0b2419b813e1a644798659033602742e8911103460dcc0ce82711f9e0fcc3da828f08f509c604e9111033a174436984eb108609c4563437398f61a64850847711ae16645a6842b1d7d068e04e869922222bdc760822306e606740d181650da6210a1b9cc1d1ef6217a0cdc09f033619843e08711068a0dcc11289b921ea1b5a1b9c19b0cc21f041a2877b0ede027c34c88f3064619642e68ebd08e6138c27c837310bd138e34c83230fae428423b859908570bec64b419b813e1a6419186590336089430a419b9102196c3e386b10f821dec3b785c1013e1a6447983230cb217340cd8ebd09f211cc215885e88e71a64191861486e70dcc4eb84e313b9) (ReplayFast.packedGroup 6 0x3e4195cb7b1f250ca602d80eb01da03340368add0fde0dac13f86a2860312ec38540098012394a17ccd450e1604ec2038dd685df18f463442b597a22f3c34941d9813a3e5c10c83fd0cf2113411086330c6a187c313821d21f207643ad8c08850f2f7c0bf423b90062f4c017421982a6127c87c41df83be0a020fac5cf064a095c04b837283db22b4088892a83d715b417741d98256076427741d18cf63a341a141b7843e08ac11241778c7e0ad20afc5d108e20a1c5a8410988e204aa07fcfe5009e03fc34881e481ff18a40f140b586de106c2258737010d023e52080ee8113177c1f7401180060a02004ca63076639f42a88e508007004443282a700063b3411189e7066207bc2c881e3034a0024720865707e20bc40cc80891c0a125c25d8c1c811330d433b864d0169002632b89e70022088c0f181a50b9a07bc001859101fe157420988651d9a0cc4180867706960aec1948afd0012397c7268b910e521b044318da30606353c09d88d102e6376a004c8650c760aec0448caf1cda08140048db50606359c09d88d102e637a2044c2bb04c2023c0db81e310ca0aec39587291f5e1b040f681f5040a34c40e8864918ee0c0c6d480d1011208ec32e40ff8022219418d80031d9a08a4111833105761a1c6568c5711f2098407f872b1f5e07b41028ccf18e231d207fc865066232b4180834b0576023e0c4832a8023000c11181ef002215cc2c8808d83c6056461a4011854e000c76690a5066219dc32b83f105e204c400885a90169004619882a700063b3432b82f102620fc48528677002216cc05a4011854e000c76690a50cee2bf42ae83310cae0bc4008813107e202d44f3833106360a9c0018ecd0cae0bc470283f1044607bc15d864d01821fec2b9859103c613b4262811b0fc62a6423f8d311129004619882a700063b3432b82f110ee125c2d984bb09dd000e11183310636023c04680030d1a1a1c5c488f903c606840d2836500ba03b421c40038cee088c294808d011e000c11581e3034a17340088655054e18e44f38331063625ec42c81e3034a0424432865501fe38140af812105e202e42ac8177168a201207fc9c5013203fc21d408d83de000c556808f0a52195411582a70446279c33b81eb0d121a1c31c808d021a03fc17c81730876172c1be84ed18e60864440437d82360e3a17cc85b024102364f382a70cee14a432a81eb0d0e18e40478689171207bc0018aad04460cc40468e0505e2156476f8b410d4a1dc442d8b4103c6122c55689f90daa12941be8ae71ba502364f382a70cee14a4343808f0d122e24115831b029a06840c0808d0fed07ae294865503d615ac17c8fbb0b4e158217cc1ef044607ac2b58c730432078c18d833113ce14a43228c1f05f203ec880905f16860b5425ac13917ad0be63228bb313f202cc02e81808433422c47b41eb86360cc44f3822311f2023c00185290caa08ac15381ef0cee07ac702815f09563aac178801d005618e44ec868d13f22e242ac8bce83d70c6c19889e7044623e404785290caa08a415381ef0cee05440f5884300ba0a5c07681810986147454782f9099212d417a8599197e18e20f5c31b0662088c47c808f0a5207ac2e680110f6a02cc049800f087107ae0f780030a520a9c111867710b613b2047c22904460cc418d808f052e0d941f280030a5219544f3813d054e088c19881ef0cee1a1c34c86390916138c702888303d6146443286610f821f1c3bd86fd09ce27744be821914411466294867712f627e428c86d90bd2139a28ccb95144e278c57a8983039e171414185188db306a447f45e98efa3c140d488cb117a40dc45944e393ce0a9c33b85290caa1a641148223011e256400181ef029a138c065900910b615ac0f181a509db2ab42e58b9513320df427689e913aa273c43c89da89db0a0c758437d91ee26b484589a6811f16ac00185290caa0a9c11189e706620c6c0f78677017202f427686870d3218e47f9837d1d56217404786f109ad13b64f38331063607bc349864509da02f418d81510166017407681811c762a3c36c44ed83c6191405c84ab09da21942f486d1176517a627686450bd22a3451d8ae889db078c32289f90e0d000e2948655054e088c4f381ef0cee44bc521800307fa13b431c81e30e6624464fc81210e0f2ecc0acca8d11ed000e24b89e702b219541538529148644bc114822306620c6c0f7867709de18e4346868703c604841b2805d084210e439989f917662f245e6800311ee106438348fb84122c3247ccf9f06c90a9615082a5124d23de4c589ad13d116fe2e290d48a731dbc388853913e9168e2df85a31fb10a16142895105062702479ca0d0dae299a102c25b040a07b2361c6c31f0a06e42a2859091af06dc004820522511f5e3eb818091a317a40d4892e917f27447988a148eeb015c0288b9688cb19ec232461580160b2a1cdc64518020e6a28cc6731d6110be0ef831f0cf217341fe8615208e2af431086330a320be220fc5230b723ab4217877d0efe1dd43a28d2f0bea107a440c6411bd921ce1858a5b04ad1e8620e8ecb0371110622084150f4121ae0dc87430d822d4c0e98b6a90bf032482744099fe61022406c303194a01da3f1c30303011f5e51991008bdf11642f7466d9ca6113c72c4289899a19b2142c289050a247a24cc49921b2)) (q (ReplayFast.packedGroup 6 0x394c004813b1bae1c2c07c80d7000230fc62082f90cae12dc00c8da1009a1edc86e8b7b098a131c7288f930072298c80186bd00da0fcc32840199c3619b47298e590316035c0b5803301f201f402d800116f602247288a63016a1d0c7c280191ca9021e03483010cda002472c818b0276375c38580f901ae00040cc880f0f52023c6d0808702ce3382047cfe302e6038419d8fdb0141021e72980f90066021c72a8b7b0112394485d841b175d021e03d819901f2016c0008b7b0112394453187431f0a00663608f8b109609643c58e56801301a41808e59031604ec6eb870b01f2035c02d80091b4201ec019808705ba0a9c1548e4f16f639440448e530cda02c400c8e1b11a62df45c08167011d006672c818b01ae05ac00c40b184b23e2c7c28a62811f01ec1168293046e397404282651f21022607c8b7b1f01021e0048da100d20c0472c818b0276375c38580f901ae0be43ee880f018a386c729866d02d60cac00cc0190077393c019807b00b6000453187431f0a1b047c5808504ba08dc14b8e48801318d43158069060239640c5813b1bae1c2c07c80d700b630fc620804d0012067c0cc8e1b026200ec55784b1098a131c7c982da807719b4729807d1c9e031402686350c6e00040e4802f06d600ec1d68f851f1609741328e491cba33ac1238a91045e090c0fd85b1021e278426b403b876e15247c98433220d0026026863506021c2c07c82f905ba0a9c15481eb1c9e3f8c08e812306d6394c3368e1b096212b403e8f93075a3e147c5826505263972000c009000236840718d450392047c08180b9017604ec17c8dd7054e01341168091023900060478e590396395c288844506e6033403d812508de1d943b187690d821bac01d84af010e000401e8033016238b46a280751c9209f4045403b8076375c07980b902ce05ac04441258396395c20e81251ca100ee0e58e57011e3964288844506e6033401d816f06de39440928a2b010d049607981cb1cae02f420984191ffe395207ecfd516a503ce26c80f3028e386c07e816b1b4103f6047800909b2051c62a8e1b01e6059c0b48dd701fa04920a3c00901e6059c08380b9062e0572079c3291b42072c72b808f1cb211140048373019a02e428881f11c9e051c6fe836f1ca204d46eb80f30e150dbe20e8a2b109507c60478e590396395c28883291b4207c4257834d1c9203a46a2837d1ca507c60478e590316072c72b8511088a07c2194c1cb1cae023c72c8445001202e40728e490a22062c08f81471c9e0d3425781f18dd21e1427e414782060b74099411f81c61c2a079c3d70eed023e1808e5301e63944071808f1b4103ce7968300811312ac70d40098012394c0448da106de0e44728808f8396395c0748e49071e01840e58e57088610740798e4f06e603340478d210a1e07c423740f381d2392403d81cb1cae2bfc35f85fd0652396a047c1cb1cae10741b6844300c20dcc26c808f1c3613ac4b48e54811f00fc0e58e57083a03a47248373019a05ac3d3814709d2097407880f30942393c6eb808f008e047a1c8cf2d06df0c0400441f18ece3e143f540898012038c18040098396395c72c85111cb2394c0f88da100f601840e58e57088a0dcc066818b001202c47c58763011211bc6a28413083210740748e551ca2392402585fd1cb60f641b740098012072c72b844506e60df46a280e91c92097472783910ece1d947c286c1074642ec72a43a38396395c06680bb0b620e8c4318e2d037a2f6c1498237062a0fc404543a3882610743ec83771ca10e461b981cb1cae033405e8c3f08de17f420984191cb6112c72a437d8316072c72b844506e6033405e80890ece1e1c23784130832107472a8e510e123ffa044c0690396395c7c2870b0276375c07c87eb00332dec728400980c2072c72b844506e6033472e80091caa0dc420c846f00321d9c3b28391198a0222004ce5d06fa392407480610012062c0e58e57088a0dcc06680bd0bba1e8472883910ece1e1c23784ff082613647ff439186e63e148b040099a8a062c72e807b0396395c2228373019a02c47c585f50ec63e1472d846f0276104c6eb800900aa12c41bb83a283e3394c72c81cb1cae0394724840b071e39541b880e51c92038c6a281cb1cae39641b985d5072207c47284391888a00e422084150d721d9c3b289ed04221cf466283910f2a1bda0f8c0511caa039407181cb1cae10b47fa8d4515ba07c4716442d86e2072c72b844506e636ea205c0e51c92072c72b844506e6033420586b50d7a1d54396842d08de17e41b584130fb23972205c0e51c92072c72b844506e6033405e8c3f081611bc2fe85f90826396c72e844b9f961f642f58557102110b61b981cb1cae11141d6440b80c2072c72b844506e61d9c3b18f85081635ac058440b81ca39240718d450396395c05e825f1cba16c4216840b06d617c43c8442d81ca392412f8e5d01c635140e58e57012a10b44058e5115ba001a1f8c16b1c350e3e2fc8e5c86fb072c2fc8e5686e70edc0e58e570a92394c1dc908f1ca10dbe1bb83a48653218c7788e2c839703ac6a2805b01ce3684019807b01da392405c8c3f18821c2c09d82f91bae03e425d84b7097a394c3368e5903160dbc19486b50eaa2bfc53183ad1c9e39441b585bb03960154017436f81d63514385813b1bae) (ReplayFast.packedGroup 6 0x1260ad82eb0666123c1cf84c3098e0cc402b8049098a07341538347060a21940e0434788fe1efc12a837486630bac247833100a212ca198c48f05d60e7c1998733098e130c1858645098a12cc182804b0662173c12b867715fa11fc2cc880086630bac24784c3073e0ccc39984c703550bae0ad82ab0552123c0138585043a0bac8a8864707a60b4e15582a705a62a1c0b242eb82b60aa415585cf05d600bc1538347004e18d42c285b5098a26ac26184c706610d4e8068ca500e50cc63998a711dbe175461c8a990e1e3c8a0e0c1c106090c5e54c8e8685d7056c117c2a903c9070633087c10e2223ca0adc22f098e1314175815b0cee216c59981c100920bfc2ca8483120d09f634d8066845f131c1758b330cae123c322822f04fa030a117c2eb02b62ccc24784b3098e13142618051009608bc1858cc285d7131c0ad8b33098a0bac00e812f0b2a120c78b880485d71314263815b098619dc42d85311666123c17581cd03ca108c02b839f20e6120c2ca80030a3e29cc23f83751572208460c42eb898e056c2618b330cae0c2c247864501860e7c2e78ecd0b2a120c0d28b1d05d2095c80680511a6230f44b18aad12d615c44c542e9834a451454c847f1ae604ec6fb415b8cee216c59985cf0cae1914175815b098a130c263831715fa0d4c76682e8862f14bc298802f00a6011c08d822f8b2a08ba0adc30b091e1914061811b02b50c1655881a911d50bae59984c70c8a123c13e812f0b9e195c1f6867706a20baa117c2ff1d9a2934454415b8b9e19dc18787ef135e047204ac4c5098e007478b84c31fca0bfc0da80950e6606aa05ac53715710256185869b0285023e047801d025e3c5c21684c70129021e04388dd12c502563878804811f13244748657093604bc26084c507aa0f3c1eb8fe5085a0e0c0f480b50da614240ce808f025e0aac32b80bb066e2414178408f8da613ac28484cd033a04bc065808f0ae62012047c6d302b604f40978029012a023c2948978811f408c04784390b6e14044fc8159189e0c5a047c0e5100a347443289f9011e0564423409580520c2c2e8809502ae2e5a05ac4c50cae126c09784c107aa0f5c266842d0da60674155802902c20cc400182f104de08bc182880510ca31cc573888b067e02d213ec12f055600a432b827d1c5510b646f802b0e7d0c5e50c8a6b062e275220ecb0b06d1106e5de8bbf0d2510663618b52882b160c18c440b82420ffe18187d687e3012442a4381872a0e021eccfe519550ee6218847e876b445451a43ad9fb229d21d3c7e7217d0e8e33f87d50e3244d20bbc11502ed018e51a886520c500ce25084c3006611fc7498e9b078e0e8a019ce9300c63a6c0198e9687471ddc6bb40639d26135c250847f004e452c6bb8e970072104c03187390eaa298c2278e9d097604e470c4393864a019a1c8c2f30369073e0e787128107020c18e8ab883db07b40898115114900ce1dc803283a319e40e84333864a0cca1c7c5791a110d1e248834686fb19ec80740138bc6004a1b9cf411eb207921b7c65319790dae1db88e2847f171411f434780560ffa19dc003068d0cae2e283b486530f943c44205806e2f2c10243178b8a1c4a092c76f0ef60492180c5bd1e7d0be62c0847885bb1cbc306831c854719ac6f242938e222fea143cb6d050b33341de8cbe84fb0bfc38d40cf81aa0dba01ac0cf195200d212cc9f90467027c47a422d9f2e124461e815d21f1089e001800a842b0b3c17d4213921e23fc1f488f083f70a9c41a41f3866a40e20f8c54714c907ae4cd8927122a076c49b41cb951a26344f581cf145d067e0ac8c1e833312ec5af418382b239020b7d00d0fad05a651a88650e61057602680fb02e604720a3c21907fa173421c812b0bb602641138232824b1234151411f823e1704517411f8b821822087c325013a0a1a079cb491ac90386211880c818b110c3d040a181c2028406290f10161038654680a1850a031414a80a10b220bfc73540a1850a031405082950a8a0bfc735859907aa0f6c1f083b71cca399c7348d5100862dac1b681b91b4a1d0c37a813b02720e4c6ee8e0109422a4a050c28503c60282062c865016102d6309890881430a5405040b1852a078c4aa815901430bfc71b408f928a05645f78932811337e409c8d34810f021c0448d770422391a044c21704263502043ce711ab2085471f406d9cc23a6c2a88e94807f23bc461871311a900ee18a8f6e80671fac01f841d074d006620c8814801303e45bd4001800200246a280191bfa04d43de8dd6803300246a280191cb600cc72b800116c639441f08ef102da394c8068e2d1c92368411c81748067006472d80090306351200cc019001235140198b451cad00ce06f81991e5a12ec7298e511cb219b41dd87eb0a223e143b385fd08de39242fa84151cba07cc72a40198012351400c8f2d1ca2386c6eb81690976396401983b707ba395c33680df0a220dbc1818da08067000403b40198012351400087808013002403483011cb204ec6eb870b01f2035c72980871c3600640198121094212c462a8e511f2600e41b6811d061e01346d0816b016a13a420e8e5508263b0c72b4033833e059c0628e59031603e406b8b7b00d23e4c728866d1ca603e461f8c41096e12f401d8da1009a030c76286e48033021c03483010cda)))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c1688525096500b600f8049098e00cc016862d0cf6195c81785688067123c0258051098600ca028c6790c5a195c05e82c5036a013416882d5069101362cc8564809718b432b848f098612cc01980bd212606d478f82550ac900ce33c86571eb63e3468b8c23153a108c109401f898a123c00f84b30096058c00f84c3098e00fc847804d006606945a6885b0e1e2a64028847f05aa3a1a028cb2b159e37dc6b981371c2d00ce019804d03ee058c025908f0616007c263848f0c8a17441cf89ab005e04bc0438051013a023a043c03f009232ec615404d8066058c025908f0a8a131c01f801f1dbe130c32b848f0c8a2574026839f010e06d42d084d0810f174432b8b4d06a22aa4268405184ae2d3457e404d834a0e94028847f0e1e2a641748ce51cc2390c73788d71b6d012e0b18033098e00fc00f84c3091e191402685b70d06174442d8c9109660ee428f83a50706012c17f870f1d0e2a6433087c10f2e200429d8ab8809b007c013830b006600fc2638657091e19140268257201a01440438681192213441d28ba30129021e5f58692809b0c2c0b180330986131c024864506ce099c33d834e8067131c2ca801f007e012432b848f0c8a01344d580330f3a216a019c01f098e120c019404d803e131c01f80490cae123c32284830066216c1bc84b280670c2c247868309c212cc0258352803f00cc7668033007e007c341885b0ba2131c24786451922155483e84c30eee1c3c23f83751572258c02681a51532282c0eb8e42809b007c2e8803f0d06130c23f84c700661c3c42d855504ea0bfc39983168067007c2e88683098e00fc024848f0c8a00cc648907d098611fc0b185631916424c1ba89631a6209b414c8fc7034a23ea019c01f098e17442c780330eee34c44b184c30e8e2622019c049003e131c2e8858f04a2130c23f8777009a0f9c241858f05fe1d1c0d281dd00650136400822e806700cc6dc401f816a007c024830b009a2e5c12b827b0436046c02a84c3010e131c32b8a9d09f202b4210843d0e662a6456b8b0d0e1e1d7205ac0870616131c01f80490cae123c3228353016a216c07a811d038a00bc29980fb03f21554387901905a22bca08ec0870cae00fc17880b510b6357c1858645121a1a4a07ac03f016a216c043830b0c8a14ac34980f51abe195c01f812681eb02d401f885b0a563b3205ac30b06a6131c5a640878962131c024830b02c6021c05a867b0cf203d400f8a77127503d63168353036a138416a905f090502d6043812f0092195c185848f0c8a02d407a8a1714ee047207acec5127502d60438163025e02d4187811d0986131c07a873308fe056a07ac30b009a095c098812f009229dc7ed8695092902d601f885b025e012432b848f0c8a0b5479981fb03323b147da89590ac5021e0b184c3025e0c2c263803f0092195c2478645023612ec1a981c1016a084c42d85e52232021c12b8ec51d9a33fc216803b01e9021e097830b06a6084c5b9815d010e120c740836b1c4239ec6b18e851d120c9c55c803901ae2a9426e82c7222a2822043c353090611fc1ba83e70d362aec57e8086842706d4799806e816b0c2c1a9803f0092195c3228213013a0b8c29683c90be61aac05a84e0842704bc024830b091e1914109908308ca087c7da421391a605f20e0c11b025e00fc0248657091e191433c8a43156613bc7628fb482c7131c2cc41279d9a2434178403f898e1314154803f09860aac31880490cae0c2c2478645024e12cc5bc83f302c606941f641638552049c1858b79098601241984127807e0a9c024812714de07040b184230f3200fc261830505a60b3c2cc870f08fe2a643d64163854e0aac024803f024e058c261848f0e6612cc08e830f009a103c2cc870f08fe2a6474c8e271b6e05ac10942d38b32292a154c03f05560aa415386350092123c1e98027005e047486c885107f20b4a01fc2ab055201241ce803f005e0e641cb900d0986100426388cd034a0cc623f859906622a6438782cf1ae604e470b4401898e0e7415482ab007e00bc2618397201a0e6402483ed85fe0cc623f859910020cc4117403f89860e74258803f135615b201fc2a905560e742c282a70c6a195c18584b103022ad426284c70092123c2ba8401039a0e0c23f82a714de3b7c0e08a990f660fb401f41c1853a07021f6ca6f07d910065378383172e17441dc87331dbe10021cec38305560aa415386350092195c185848f09860f4c02a8057073a01443ba84c70772060476f87f10e662ad42ba88e108032a643d988f107db240c109878887a70c2c24785d101360e7c0298b96866334b454a86f311d90b362cc83c4845f120c2c78bfe82b71c3c18b406d835a1a6a024c15b00920cc41174049891e0cc40ad82ab00920aa41e9802f023a131c33b85cf2232131420282d30802130c1a3830b0b62087422082cd0b3e0fb42e7830b04ae024424082ff034a1c3c58e8597153201b2220c30b085a095c04880cb21ca1a6a216c30b07db091c0be43d3809212c4198815b05520aac31a90d9005d0d1e15f802f061e0e645b943318092173c02a8053009a130c19884c5087610f41fb88728663131c262804900a6013408d873309860c2c2e782570cee1914349847f05d7173c33b869b15321c3c57e85991d0d07064328733110e19840e6904311b1) (ReplayFast.packedGroup 6 0xec0aa817c8077131c01d8015009e053c0a980470ba20c941fe8f9703b210e4139800f0442057c12b88cd053d013e59083fd008f01fc44b8b5b113900ee00a832502fa01fc4498047002a01ec0a78c0d1b66224c01d834d002a013c023c81d008e041a027c497064a060403f807b09de369c4648cfd00fe01ec09c84bb1b2d011e3cd8b81002a053c60682210b6645443c98b810cf21d5c2028153005e02ec3218393029e01ec029804700aa013c15880ed024e1514053866919f604e46ca40a780f6179c16f800119f636b46d58d9f040e0f1c053412780f63b3409385e71b5e000467d8dad1b3e081c2888808824f19a40fe411d9956060207ac84f110a21ec5e087830e4e1c044204015813a0054052c07d00fe03d44494015802a224c052809d023a11ac436411d864a190c03e807f1c4a093412389591e9a387471485f71c3e199c71340a592b63bb201dc07d10a621142e188991059005601d8689014a049c449814f02a600540aa809d023900560488097018216d41108015031d050e601886c824f224c04e807d00fe03d603d886d098e221443d8c0317ca2f02052c09d103a029407a410782aa0472052c0a5007620743408097013a041c4f9818f080603040df8756820f00ec40e809d020e1a0440e88d30c86193c6e884c10812031c44441078442025c0a6815119de00ba052c8930076049c0488097014a041c4ad83770cca301a052c03b024e20744ad883f028614bc4ac815b201a3b342c983750149056e3328cf8828700ec09381078d02025c1928643044216cc017847d020e198c31c4127903a027407ac89310da03d40a6815519de103a08ec86d01eb227403f807b18061d6439d8fa50b8601f42d28b7f109d0296104896280770c94321839300760294349403b80fe01ec33d8679048200ec07a8b9e807709047a086790cf6027401d823500de03242064113847e171475740f59d1e074205ac0b50996228205ac0b5023a228409380f5098e21ea07ac07d00fe2f04609877f0e9603d408987e9028620cc1218a35189620ea0a1c07f00fa1db41c384cd1061049e34b86431072131c43780a5022a049c42481a91ff21fca093c7210e01047605a888f10fa131c5148ae101eb045460940b5914202d4052837c816b213c34b864301ea029466580b5145206a43f440b580fa01ec38087230e4a1d143738bf50fea30cc44c85c5016903d607a84c715c103d607a87010e461d1461984c70e023e9433a807d10d2226417787030b8a208a07ac4c7106d02d63f687030fc902b60568067001609c405a89bb0362272205ac095001619640254095812a026642680b50afe0e2c04c40b584e202b45228ea90f822914507829312c902b6056857f0fbd02b604a884c813317043dd4095812a131404c8ad1149d026630a85c700ce2b444eb85790dbe088c536404f864a07d4027818e812b17041388818811f219433040878b9a10dc21e8099057d01ce32c80a080cf019c11b81ca80cf21942e48ed680a317144d2404d875a28a2025c4c30042007c0254021809a0c2c010817a809b0134010822310a2013408c848f06160084251802d098e13142618067153211fc02684b10616008424784a300a2046400f8073010e0f9c2cb81dd09063a6a043c6530fce30a2039c07305fa1efc561407387be086c2a54067898a130c23f801f098a131c1858021091e128c02884b10596002c0438ab8809b12c418584c50042123c2518051009a131c00f864500ce0d0478e87b9032e023a033c4b109860c2c2628021091e128c02884c7003e019c03985d108fe023e16d808785f60b32039c04d00420c2c24784a30232021c3f38072810f007c26384c505b6131426184b100420f7c036847f0616123c2518051098e068a039c01f091e191432980ad12f501b604e85d92099019e25884c306161314010848f09460144263801f0c8a09f417e82cb14c239cc6ad8ac3077a39d2028c07301c605f2026c021003e123c26186790c4a19dc33d8b8500de21444c04021898e008408c811b098a007c2478645009a014403386530fce021c76881b512f6025415881bf0a7e0b6c272806d0599021e00f802100a2046c08c80670fce013404382cb011e02d433d8a6118fd02d6010811b02321f9c329801f091e19144bd8095015b3b141584095823604643f38653101e05540a682ad098612c424c408f9f6e0d04189897a810f2eec0d64067804213143bb806700da0144026801f101e131404a808e80db130c028802102e60464262801f06162a7c23f80870686050c5dd806c812b1314033859700a20f12047c3e7156d021e076847f0ba21762033c4b10041014600f82fa809b007c26182fb0c8a0c2c033869b0042046408d84c5003e2eec11081ad068e091423f81a505d5008624784b3009a26ac010802b098a130c00f880f0c8a01443298a9d033a0d0c27281550a1a03247fe83a680a31314026830b00420144263801f101e163c241880480a301cc0718180809b31ec24784b3098a0ccc1d2404b8356027c19e403f85f63a1a019c1bd04ad00b610f802e803f1314322848f0cae012401f801f005a131c01984830b2a108c2704033919a2cea016c02d0c8a195c00f848f1dc641c40f2402d803e131c0248657091e18b4016804d00a23c7c259402d803e123c21181b5005a)) (q (ReplayFast.packedGroup 6 0x191406b813b02722eb45f38bf717c6048422882650312059c00e80291f0a1ba41d981b3076e1f4a068c02b02da15143218b3d16e22d745aa818704ca16641db83d507b62d645b280df0029022e0458be0818f0254170868f000a1a1c16a8362801f025400782d5018e2fcc34786870d1a04e409a8b6d11920ad2063c643012a003c43282d50056187c3228c7315ce159c08a8ba508be031c0f1813f02b212d45a140c78c8a190c04a886515ce31cc00286230d1e19bc52a8fc914f20a8470788c1095214d457c400f80560254002861f0d1e1a1c32186450d1a325c43280c7052231cc3878ae70ace045420d81211c760ce4172800f0256102c4e340c78c86078c0cf40b182722cda04ac0951f3e190c17d80b101aa00ac30f868f027e03445bc40958056187c04a80c710c203461f090ae818f0344063864305f603565a7868f0d0e1a3409d81390836101c5f040d1800a0a44147868f0d0e190c17d8b4f06c62c2409c8be081631a3c34386430c8a1a34090815c812b190c2cc870f085501e652c81cb00bb288c5174005812a0174808864305ee00ac30f861b0c3a18841358b292206384c03c87c50982001409940958c86017417b8c7d0162217c015864501a2088c53080951705034630f91032062384a058c64305ee078c0e58c1e80bb186c311864300ba09ac1348fb280bb00ac32180a116520af4686823700ba15143218645076e0bfc6a1914d191a320c221817502720ecc6408be10e8604bc3608a8f103e38d203cc64300bb166438782ff192d00f630f861b001e15a2015c6430b22190c2b9864300f22c7401580c71d92058a015c0b100f2023411b8c9706aa32b40c4868f0cde10fc06a82230f263b3402e871d18ae2e9c7e68c3500be098401e80d102c200ac60886c102d60212046c643011902c632185731602404403c80b10c36188c06a8ecd04463ee47d940d58c860f9c0ee8cf0811704e45a7407982be01e488e808f0f8e1ac43e0817300ba2e9c7668c57165e166c13d85c11aaa180c0bc808b00f228c2045c0d5088e098c1a285390516022c35f874f0bc105e63228aea82e701e488e8645011e1f045718b2f023e27d203cc6430ae601e44ac816382c633c203cc6490c3e1a340af82670b3609ec3a98cdb0b6a10fc2ea85ef19c633341b880790cb61d0c3e38cc50d620fbc20b860080f3333467190bb0fd60edc2a08079197d058e7668c570aa233320afc86507ce33c42538c3502be058c2eb8a3503ae07fa0b1c5d7162d057e43283e719e2057c5898b0e82bf21942538c350c8a0f9c6788acd0d1a023c3e087970f46263c7d59045178e0e0c56a83e500ba10ea0aec2590835056e2a0808282a7190c0f1864505f62d3c60f800102b207ac103800b12de197c498414f8ba202741fc83950875020e4b180831419034e06982390519052633e87db0b8a27420a1c11f110d04b64fd86ec824f259c4b1411783c6060a087c63b021d044e19184bf2221042e085802e821f3fdc047403b8076023a084c63b222504162e281ce81db21c47b380ec82073b9430b86f880a317040284101811e1f0431d80f18dda19cc0664067928a25040338916802b005458f40e9802a2c42057c015205100ae00a8ff0805300543b5401d802a3e2a00cc0151e4d001625d84c5020604bc08080f9099a00141bf8c6d0d1e2ef40bd8258800b00141db812f020200ac00e80291d0e38847408e851d12006426e8db112d20c0c209913a805300541db8105020603c400e802907c2182c2a98001190632345a78c8903ca307c06d869c800b04bc0968029015e09b400281a10196117426286dd099a219444590c9025a032c2b5801d1db232cc57383e303d23f94639812b129e0cfc4594005815e15ac266812f025a194c08080f9005202f407480e5000a0f8c2648dc702f2159425d84c5070614a41bf84f310ca243c47f81ab0ab624243fe866f02b102be09780f9005202bc0028865021237942fe8ddc821315ac2668109115e131488f8972821315ac08080f9003a00a4181857702f222cc0f28a3c815f040c0828109015e317c2fe8c8c821315ac2668865003a3b644578998820f007c26b40f59bbe04ec6ab40ed863a075c86040cf84463cd2066cafb144225f418e860d0c220ec205dccab0c8a1fba05bc37b1955018603b80e91cd603ac74380cd201a36c4740806108863c5c2118777211e00c47208de71cf6295c542823912c2258c067827f065902d643289f8814f0c0c19091450846146c12b40a5822e24ca03fc457193d01f604e906480f708f42d1406d8b9a19dc1fe822d043212440a4839901820b0441581c904750156086810e802b005444b881306c22102023c5cd07ee02dc2da403b8f8218ec76d4015816a215c0d387f9114202d4265801510ae00ec412807b105221043208112807700ec00a8281085e215c449882900fe01ec11f87050ea2050a01dc0151052213c03e88411d4e204a00ac015007601f403f84c701e9005601d8015008e0294036845b00a901b619280a5032202e4063814d02fe088c2088e3b06ee134c0364055808e214410f8151002a00ec02386430b5a029c8268b5100aa1a2a053c0a5084e088c6778a38814b2dcc59083830446086c0a68109113a219c44b85b91896148c2bd8c58809f2b8408a8a28808f029401dc015064a) (ReplayFast.packedGroup 6 0x10c004801d002900ae0048643076e16642a0401d83c6151400e855919c6333461a82111d71007632180a10696078c2a2801d0bf230dc108803710ea334200ecce9198e30b412f8211006e007435a86bb0eaa1c3488480d319aa448c5d040158c8600e40f180430052151400480650ab2166401583b7002a331a032c54107c6020a015c02b0a8a187c30d86430ac216641db85f919a2330461b81b90e82007201cc0430052002401c805996da15645b885f916c900e60218029001200e46638ccd0ab217e46684039808600a42a28009000a1a3c34680390ab2338c2a0808307c6016412b8c35224600dc00e806519b500e611b80430a8a002430f861b0c8615842cc83b700d2005403f8cc1007206e43a190030d821af45a9801d17523d5c61b407f8bf2010a00ac00520f6190c6748cb904be005464682fb05a20b54653819317d901a6002868f0d1a016412b912300d230b466a803715820072034c5f9186e337401b801d00cb1d0464a404380521514004800518ea31bc5a5855901b6319c63c83c100862e2c8818c5f00ca0b546308bdd04ca064c00a814500d23192021c00518ea31bc0218c1b0d1e1a3404082570395010e002864300b23d5c0f18c65171608dc20c4029800a00a45a5800918de0f2c041856b0a8a319c1f183cb000a016460d8043103501a68918c6a8087110c4d140298ad6151400480290bfa331c1e1808307c6016410b800520f61a3c321868d185a00dc5d58cd522462e8412b823911fa0562014c0090bfa2d92004c0090c861c3c01480050d1e1a340348043010a116413b807f04ae039c04580ca80ff01a4021807f001215ac30d862111461e9480e84ef012a440c321833b0141025603487a5010a09dc00286870c860fac0f980a0811718845439102810b00242b5861f0c36190c0424043801215ac30f861b0c86010c042c5610ae5010e0348277008501fe88e800880d300242b5861f0c360252021c4bb0012010c28a8457079e15ac30f861b0c461a3c322862100fe3f240ce89c30d4e26441c0806912b6070c3d28b73013604840854069800a1a3c34383650052190c346806880ff190c002868f0d0e0d94014868d0196039c034c2570141010e321864508ea12ec07380ef016a04840588bac801300a4002804300120edc1e783db005632fc5b68c75186a333400e86b50eaa349c5318545089e11446768a5119e1007610890b28013020c32180690b32002400e40698c8616645b6404380862db41ed91308087010c2a280050c3e186c0348085076e0f3c1ed8565199a32fc63a836d0422036459f86b50d761d5438683af089e01fc6764085a262325c002868f0d0e190c80240698052190c5cd8c34808744cc5b68029186a32b4034802b008501fe0028c75195a0d3412e86230d1e0cbc0698237174e09bc3d280e700fe0c62021c189000a31d412e821101b2333400e80af08a2112467885eb19b500ae0158b5900862d0a034c64300120f442c7402980d200a201ec005041e08345a54029810a15ac01e861f0c360314014808b0aca3c7c05d8bac811744740424029807a021406280290ad60edc30f861b011602dc59b40c58ad6001430f861b0d0e190c3228573016a15947ae80b305fd022e04580c5026e2f0a062c56b0c3e186c05bcf1f012b159488e408b8c860bec0948137011600143218bc517722e3435a87551a4e15142b9408b90ca15ac30f861b0c46190c78f856505e22c7462d84591155021601483b7007a1a3c343868d0116025465f8039010a0ad409b8bf3016e02ee16a9102816f001463a80d9199a187c30d856518ae082c3b08cf108b21d22042c00518ea03643228f1f016e048462b823702ce2a5c35b86c1010a092c5d3409587b600a2045c02907b62db2014c083226200a201ec03d190201a602b80050d1e191434681e3119a07941d48433006500f60e6864303c62d3c01e8b9b192d016e105825b22e62a5a01ecb27000a317c11b86430c8a085c5c68c730d6e17ec3608865131625cc1c6889f12d61e34459809d171d0076034801d050900ae01c8037184900a6143801d803a0b245ae401d87760f0c5ac40098d1e1a1c3468b6d027604e415a800917e5003e3218b2c800b00ac2a286430c8a025415d800f005204bc06280c70b320edc1ea83db01ae00140e3803718923114628887510d604ec5c390dd176900160638005012a003c30d803d0c86187c01580291c2616641ed83d5076e09b425d80c500b604bc09885450d1e187434386450c42022c7f088cd03c621fc05d80d120ae08dc21f8b7d1b32035400e813b176903566538c9d194205d45c9401d81ae016c130801d1f0a0ecc09d8bc48117305c6188c2718423094616844f04c2022c69340d18cde078a063c00f0c3600ac30f8564818b003c30d802b0c3e1594007803d005200ac2a28643097605b45b48b4716ba2d54227805f04c216641db83db07662d94045d00301d100f600780050056187c30d8355007a2d3c0b68564807b003c015861f0c36159404a80290262003c01584bb011600f48a7408b800a0d5401484bb1926320c06b800f0002025419b82bb005615141db83d507b6071c6408c8d183e14447f080c5171d00a60078095000a00ac30d862305da0d5488d400f800a0d2c0158545001e1564063816d1a46022c1aa80d10c86))) (q (q (ReplayFast.packedGroup 6 0x1945ab803c80bf019c113808f00be1f02033c08f146a19c44f24065844600ea02fca0313f900ee04787c10f2e219401d8a8d20c500ee2e0805f00760ed4490403b8b82219404787c10f2e01942a183830a7a147c05587c70d6200ec066844d09121754231838e8077170401d406580e6002c2e0805f011e1f0431d82e700063bdc4ce406389de033202fc05f0baa219404787c1068a17243cb863b01562a34031853d0a3e1134078405f811e1f1c35888650b7e1f041a2893480bb017415d800b05f2192c2c0865b0f821c7c7528a0680bb01742bc89a080bb192c32d87c1128e27f41498a7a8067017452c401980661a0c191806504ae0c0c019832300ca3cac340823706961aa40da869f00be096c7d6854f06ca03746738461003101960198323048e1a0c33b867b172e3d040be4033806601d433c86810cf60c8c1b28303022500ce0da86790cee0c8c032806f00da019c041803305c620fc1e4403380da0c8c341803311360602036c323049e0dcc0be40678cf219dc354806721a21034365845d0bf21b32033c6790cee19ec262809d1d1e0472032c6790cf60c8c0898355084a153c04886a919ce11d433b867b0c5e30bc13c401d94d6383c50c401b8992132c1918b7900da006c041801d0d320bec0338843083a10945a680650e1e16640d28d31100a2c644b5874718a5019e036832316f209445a6808c8037006c0da825100cd01b601084cb003a0c8c34c80af034a0e840be830d16f21c3c2cc82f515ca39ec40782d9084a0b5403682c31086125c1fa866e80db1a64124806c816b19043e840b18ba2019a02ac0551fb1010e0b887ab1962114c12f8042804719c40114005800a0e4a057c00501fd02b6002836e814b0014061409b800a2cd204cc00518c502560028350811b00144cb408b800a2402042c0050dc5020600285ac80ff001475f407d800a21da03dc00514a501b60028bf880d3001457e4067800a3baa032c00504a50186002869280b7001431c405980ce24cc4c589951246148c7ec871506be0a840ed807b0e69015e65187da80a70eac45f403d811e1f0431d812c807300e404c80088073002426180ac806f001483884de801300dc0048072806f00dc003c00714b100de0108039145d002601b8009001600e652c865f15d10026041800b00720024359800b065627aa004c00b006e1864005899f0f8200e401b810d001200f4191817b02aa272c3708a7a80130434261800b007200dc00481df032a233c43288c516cd002601b80390016043461e8383001201b48748500807b124439981e70f9900e601c803d0cb2008426b404382e206bc0c58018803b00144e686990642174400e807d1d7e02744288c8f14ee3d040f28b96807b00e44328699006e002c0418a590c96196c3e08711007a2b4c00e8aa300f900f6002800b14b2192c4e68865162e16e4234898704f6006c32c82fa807300dc005800990ca2964004890a806f002c49886590b32020c2c5865905f601841ad4035806600ba018c7bf010500ae33584e080530e2c04140238b72040a00ec0050d41005608f8100801f075c5d84009822227fa003c865000e0aec325809f0cb61f043888f651215001e15d809f145d001600383f1002a002400380050d1e190c34683dd07ae0f841818257087a02340ac88b9001d00560048007000a1a3c32186450d1a108c806816f04ae2442004c6450012005436840098012001c34786450d1a108c0b78b250e650026003864507ba0f8400480150241002600286870d1a1a3c00440158c8a001c34783fe80132ee45e685fd0569001e00a8009000a190c01181e3037a3fec11b81e500ae001c00e8c6f18762e2c632803d16a631d43618c66803b001c01181bd03ca015c0f182371ff600540048643003a085c1058c51170e311462b8b530d86312200ec00900463fec00381bd03ca015c0f18237002a190c5b28b4716622d6401e802a800f008c7fd8009037a079402b80530062078c11b801d002a190c014800716ca2cc45ac85fd00572d4c5b686c316b9001e346843d0a8a190c322800718a22e8465c8bcd0abe0edc02d80350576059c11980a4800f15140038c45107a32d2003c545000e1ad435b87550d8206e45a98b98805300146378b4b1716319407e8006804700140148c1b002a2d2c01b800918de008c00e854510ea319a014c643002a008c00e854500120014347868d007200ac5b28b470bfa44ac5b686fb0b3200a480183b704ae2d7488481b916c100ae00e8643002a008c01c854500120014347868d20f600ac62885fd18ae166401483b704ae312459f86b50eaa32540dc8c4d22463112015c01d0c8600540118039006e15148958f530d6a2a5c66f802a8073151400a80091686305c01c8c2c8047010c0118b430416305a011c2110045010e0028b4b1836081c61d4029803a15143218599076e00a42b580150012001464280431696306c61d907b038e2cfc0ac864b0d6a1bbc7a99014808715140e58b43182e00e641e8c2680530054004800516ca31446378c2d20f6082c0c6912a803b005400480050c8616442b98b6d18ea338c62b907b04b6082c2fc8cf102b60edc2f58cdb003a30d41028b3f05761aec580870d06960a3411b8152803b078c7fd8237174e257c7ea89de802b3b34021802900120164014802b0072) (ReplayFast.packedGroup 6 0x3400780b9021605ec4f384071ba10036115800d014603641578086805f0c7c00282810a9a05ec0be800f006a042c05c83351f92028c326885d055e00ba01ac00505020c7c0bd854d045600d427b800505020c4418f854d02f608ac02580f901361d4c31384c08097029406086530ea500d618f8005050205f40bd854d006a039405c822b0cf60c640d68635055e179c0568752806b001405180d90c6a0abc156802f81ae048a007c67b063e01840078035045600cc02580dd0a9a00ba025c517019900d601a80db020d00d60078035063e001402580cd0f9605f42a6831f0dfe3bfc07e84850a05012e002831f0c6e3bd40db80c2806b03ec01a400f800a0a04019831f045619ec0bd854d005e003c06e81070b6612e403d403381be03fc083402d81420016002801b0096088c10d80c3000a00b4073803300ae01040a6813d0c7a1de4291863d16de0f94032847b0255015e2468056805b214406182230082148c019802d002a01b439d8673016901b61808064806b036c066402d863e05f40028097012200b407d80f1006900b600780cd01be00b2002c06d00ca0174061863d013a03a4065869b000a01f406d8021020e02ac19440cb81d2027410d83df01b6032c06640e980da0174111804100ca0fa4061867300ca18f43c480210155027611180e7027a01b406180410042019402b80ab023d01b618f809d044621440c08021013a174403640cb81d203bc065412d8a46005c4df8014822f341c08b8de281eb04341b28321116e0a0c07a402b810a07b40da810f00550476356811d0d9504a631e83a2824b030c0eb80148013195c004411f891a107a041c3cd010504761df8082822f0ef4041406b80d6020a089c3bb010504462368082821f1624041410b89b21432084c4d902c9033627880cc820f13d4066410187fa033207fc405019903f61fc80cc81f7141406640f18a0e0332077c509019903a628580cc81cf055406640df893a033206ec49f0199036e24b80cc81b30c6c20a40d789262782056c7e701590356327828881a717043d840d18a5e0e02063c5c1018503162bd808280eb0e24041407380e6076c03a401d92a6020a003c0070039030e0038b1880b3001c02c40bf800e1f8205dc007022d02de00381aa8163001c58e40af800e0562055c00708cd027e0038526811f001c5a0408b800e2bb2042c00713f101f600390c880f3001c4134075800e273a039c007142101c600388bc80df001c4cc4067800e278a032c00715b5017e0038a8280bb001c5864057800e2bc202ac007136d01460038a6a8093001c4d34043800e25ca020c007146a0104864831d1631010600389948073001c1128b18806b086c0654033800e222a00bc00713e100560038a36801f27cc066400b89220332004c67b054e016a003c0090016303c003800f00ba18ec04787c1002a066c46d86ec802b023c3e08711002a1c7c388800f0012001c0058a7b00aa28ba00ac009001606940e68a7b0dae28ba007c0090016303c007808f0f82219431d86ed00a226cc59c8148801f1964050808f0f821c4400a4009806a002432c8033007216448818041052a32cc76481e3000e0c7c02e800f034a08ac04284c5100e0d741ac80170fae2932020c0090066440c32c85910072003c0f182fb147900e6111805c806701741118032806b0174111805d007200ce0018072800f002c003805d0066012443280090016196409088f50b22379c17f800300dd00ce039808f0f821c4400a808f0f821c440058a2f11ea072c15c401580ba003c00584c50072000c0328a2f054229ea004c00b002a0024007858700f1002602e82230016005400483b700ba19dc0078035006613140588a7b14b22c1c57483850f821f243bd875f0082144c2318043019a049466b81411215010e0a3815680831dec3b784130b36002c27c86c9019a13ec0928d0b1e86242c0208141132500ce02e800b002a00d42949103215e15ac0194035802a01c403380150016017400486770cb2010c03f869b064a027410e85cf05ae017c02b8c7b10a20a6407d803480cf01740058015001201d4502806702ad01d600a807180162e0c03885d5001e002c54d886511b602fa038c65300ba14a400a91030ad1005600a82a700e2219403740718986005414e808f0f821c440078065002a01c432c810680e30a9c43284c500df002c607814280cb002c4f590a3145d005602e852900fa19dc4bd801480bb023c3e0800b0d5e2c5a021c00b000d00ce0d281cd006500f600f80a0807706c4021400f931a002e005803b0042027c01e800b8af2019401d8615044624940078065001601bc51f805d129101be4928065007618540078a490c96196c3e0871f04463a94534406590ca01bc0f08071102e003c0328a6880e301bc007807115b2003c68a810e80e3023c3e0879710ca01c4303860d011e1f041c6828b02d101be037800f159101be007806f00ea0194153808b019a0d5c03e408b80ea019404787c10f462bbc291830080eb170404787c10c7629b4376406f801e22ea02bc0b9143d00f600f803a801f00f404787c1001e43cc0eb806500ad003e01e808f0f82003c47287da80db05441004067829e088410c802e80bf11dc1fd8716807b023c3e1803b0cb2019c02f803d0b820424066830b0d36022a01ec5c100ce)) (q (ReplayFast.packedGroup 6 0x9c570811100120bcc33583d91fca108c0108a9f14fd002e0008007000a000c0138ae1001219ac00a800b158a075c2be84cd022211fc01084231c85002e00084cd0002001c005857d000a000c0138ae108d60024335847f07420032005c0050051001e00080050006009c4b78007099a002a003c0010006004c0f6800512de170401380150d2e020400c893f000e1c4a009c001099a00040028003004e2b844b785c1002a383c49f8697001602040d488ac800f00540018052800b005400281150c22183c79d8014800b005408a8017004e006c00085b7001219ac00286970026272c5f88b23000d006e00080090cd600142db8eee802f040c00a40118002002433580e1002d002e00080090cd6000c23f83a1024e157c0628e9080130004004869701a90026000858d00060024005801f12e9002e00080090016132c4bf400b801600240d488b08013006c0008011000216340128009002a075c00e8029005604442658001002a008c49784db160900ae0008f7f0016000c09082a28053000c574401d802a075c005801c804b002c00a802503ae007400a802503ae000400181ef0636005434b8363066a072c5748023019e2c5a012c001003600462c6800b000604846e784230021006e001800b002a23d400d860d01d9007600188f48037000c0058015063a23d2004c0010996000434b8a9f0012009449c8321180a06b2004c00108fe002400d8391056e007452d81ad0006450c77d401d800211fc004801b07220adc21383b901921164118401b9e2a00260008a9f08fe002c34b800901d6121c064801d06d2009400d87fe803b0c8460a401b800203ac243845508fe011447382b718090026005800302421b44004401180d6341a005c00b0022000c1d0801d0036002c014801108fe00c2014c01d0016029a00ec0010d2e0c8c1b1836904d63c4c000800b00220c8c34b83691226000c00e40118002133400086970006009c191816f00320d8c1b4826b052e301400887470061009e26580008033000434b801900fd007e2e0802908e6007a00ac001099613345148111126a0004266806b002a000c5178a1b005217040418c430e99005600084cd00290086035810f1ae50056062810f1261001e000800500061a5c04a806900160054003810f01e9001e000800500d2000c0908eef000e005200bc06b021e344a00ac001000600141be8eef00161ffc0f68015054a005c45688a5095200a445840178cea000c51681a9123a06ec026401594ea06a4453400b899a0002003c1e311a240d2002c001099a0004342867b0ffe002c27080070032001435681130d561f3c446400780060484003400b80021a5c8a286db00ed001e015859c800b0474270400180060054002800100bd001600280c7010a383a002c007002e00140108027018e002a013c007022a010a003c017000a031c003808b0205005e000801700de041402f4021822a014200fc029018a17fa009c32300c1004619188908013045c6f0400180020022007c101020d0026004801500de0b740614009810a000e26384c50e1e130c2638003098a044402e40038986000c26380be8007004400484c50026000c21983230611000e263801f0042123c60084c50006130c01380f7153e101c007401f886210d421484c3004e04642628a9f0d12131c0008003091e3ba4084806303aa3b5478e80b28027131c01080a08023002426284c308fd002600484c7098a1662006c0751d210026263803f0007131c01e8009098a000c00681190236043432b801f091e004c3bb80af03c6003c10a80a50021004e00484c500260c8c5bc4013898a195c00f848f036a00dc057870f0b323902008c70f0b3201640358d3e801f02bc0f1870f0b323172004c01f0006130c061848f0116027c2b780148007130c000848f0012003408684c5001e1b1c00180b6801f007c04782a701862ccc020870f0259003626384c3003e023c0618657091e131425980c507060034024807900ce0444007803300aa19d4362818500221d343c787af010600ec0548073180226ac2b6805b0a3e20ba008c7970c0a14847d58073016201044d5839a801f06a4038400d802a123c25983830186131406281db1c0e1e7c38c82b30c2215ba005c1250e250006016800b000a004400085730b220bec05d400180160014008800f03220004407814d050208a400982fb062a0032007c0050066002c061805d00de01940e9857d08d60a0c01780d3098a02aa006c1ad22f6078c057808880170054061803303b6003401a85c9000a174c0058673060e04a406284cf0155003633d800e80170c7c073800d001616ac08380dd21bd00d600285cd007100ce0028016805f166423f80af03c6390a005c31f01ce002c251831f01ce00cc11588c702f5003e046802c801b039c007400193ce001414090d3063e08ac33d800d017a00bc0be817b0a9a3e640098203006a0c6404a80130fba000431380470962135c1ea83d70ae62bca000c7dd09ee004c058805b0b5e00040f8877307ae403201ac6370c6a0ab402380d1073217b2017c0bd000a0a0418f83f71f3100364f3800505020c7c115800f0cf605f42a6802f12b6003404980e3176e14bc01a8319012a16c433d809b013202c436780018296000407985511be500d618f8005050205f42a6802f12b6) (ReplayFast.packedGroup 3 0xc00a8001022a001401381b1009d00060008009000206c40138a288003001c013800105ba06c4583400780020b740034005800a2a2a004c005140d001e0028a9a8003001400089850362255a000c00109aa26340048007126900264c68935000a255c00481a7116900262e0800312ea0a6c3398ca311ca036c073800e800f25b4003800312e9001e03a85c702ed0016000800b000e001400184cd001a002445f83210032174409088f5002100360008007099a00540eb80098002001c08780050006009c5708111001219ac035800d1c862d1469f400d8002001c08780050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30131 : (runProg 6 (evenMask 217) (s30131,get4 s30131 0) p30131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h85 h90 h99 h107 h108 h110 h114 h120 h127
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s30131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4143 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z968 u84 84),(R Z5341 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1909,(R Z6256 u28 28),Z1909,Z1909⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7238 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z247,Z4635,Z247,Z247⟩,⟨Z1193,(R (R Z5583 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2078,(R Z6538 u28 28),Z2078,Z2078⟩,⟨(R u126 Z3195 126),(R (R Z7752 u28 28) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5036 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R (R Z5834 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R Z2427 u43 43) u63 63),Z6734,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3530⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5174 u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1706 u99 99),Z6040,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2681,Z6890,Z2681,Z2681⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4230 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1056 85),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R Z1948 u46 46),Z6366,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2952 121),(R Z7360 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4731 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u57 Z1242 57),(R Z5657 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z6574 u99 99),Z2136,Z2136⟩,Z3319⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5069 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),Z5878,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),Z6756,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3593⟩,⟨⟨(R u71 Z749 71),(R Z5200 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1759 u114 114),Z6082,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2740,(R Z6961 u28 28),Z2740,Z2740⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1101 u21 21) u30 30),(R (R Z5442 u63 63) u127 127),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u7 Z1981 7),(R Z6412 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4939 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,(R (R Z5704 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6626,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3373⟩,⟨⟨Z609,(R (R Z5109 u84 84) u114 114),Z609,Z609⟩,⟨(R Z1601 u127 127),Z5968,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2585,Z6805,Z2585,Z2585⟩,Z3642⟩,⟨⟨(R u65 Z847 65),(R Z5241 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z6136,Z1825,Z1825⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7045,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4491 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2024 u99 99),Z6498,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7625,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4983,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,(R (R Z5773 u63 63) u127 127),Z1384,Z1384⟩,⟨(R Z2316 u46 46),Z6680,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3445⟩,⟨⟨(R Z649 u69 69),(R Z5136 u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1654,Z6006,Z1654,Z1654⟩,⟨(R Z2660 u99 99),(R Z6843 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3679⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5294,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z1864 108),(R Z6194 u28 28),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2851 u63 63),(R Z7129 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4163 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z974,(R Z5355 u90 90),Z974,Z974⟩,⟨(R Z1919 u69 69),Z6271,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2940 57),(R Z7255 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z270,Z4654,Z270,Z270⟩,⟨(R u56 Z1200 56),(R Z5602 u114 114),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2082 u120 120),(R Z6546 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3201 126),(R Z7766 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5045 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R Z5846 u63 63) u127 127),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u107 Z2438 107),Z6739,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3545⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5179 u84 84) u114 114),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1724,Z6052,Z1724,Z1724⟩,⟨(R u56 Z2685 56),(R Z6894 u99 99),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4251 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1064 85),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1953,(R Z6376 u99 99),Z1953,Z1953⟩,⟨(R u121 Z2956 121),Z7391,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4908 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),Z5670,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6584,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3324⟩,⟨⟨Z493,(R (R Z5077 u84 84) u90 90),Z493,Z493⟩,⟨Z1554,(R Z5926 u99 99),Z1554,Z1554⟩,⟨(R u121 Z2544 121),Z6761,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3608⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R Z1763 u114 114),Z6098,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u85 Z2752 85),Z6990,(R u85 Z2752 85),(R u85 Z2752 85)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4391,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1106 85),(R (R Z5463 u63 63) u127 127),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u7 Z1990 7),(R Z6422 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z7578 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4948 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1361,(R (R Z5716 u63 63) u127 127),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6636 u99 99),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3380⟩,⟨⟨Z625,(R Z5116 u84 84),Z625,Z625⟩,⟨(R Z1605 u127 127),Z5980,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2620,Z6812,Z2620,Z2620⟩,Z3649⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5261,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1834,Z6146,Z1834,Z1834⟩,⟨(R u62 Z2790 62),Z7063,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩⟩,⟨⟨⟨Z141,Z4515,Z141,Z141⟩,⟨(R u71 Z1161 71),(R (R Z5541 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2042 56),(R Z6508 u99 99),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u108 Z3116 108),(R Z7692 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4990 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1389,Z1389⟩,⟨Z2334,Z6686,Z2334,Z2334⟩,Z3469⟩,⟨⟨(R u16 Z653 16),(R (R Z5142 u84 84) u114 114),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1658 u80 80),Z6018,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2665 u99 99),(R Z6856 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3692⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5301 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1879,(R Z6208 u99 99),Z1879,Z1879⟩,⟨(R (R Z2873 u120 120) u127 127),Z7143,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z982,(R Z5371 u90 90),Z982,Z982⟩,⟨(R Z1923 u69 69),Z6286,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2944 57),Z7270,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z287,(R (R Z4670 u63 63) u127 127),Z287,Z287⟩,⟨Z1222,(R (R Z5631 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2115 121),(R Z6552 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3208 126),Z7810,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5053 u63 63) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u85 Z1484 85),(R Z5855 u114 114),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u16 Z2463 16),Z6745,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3564⟩,⟨⟨(R u7 Z720 7),(R Z5185 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,(R Z6064 u28 28),Z1735,Z1735⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6899,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R Z4267 u90 90),Z35,Z35⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1962,Z6390,Z1962,Z1962⟩,⟨(R u121 Z2960 121),Z7496,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4915 u84 84) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1282 u90 90),Z5691,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2177 108),Z6596,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3335⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1580,Z5954,Z1580,Z1580⟩,⟨(R u121 Z2551 121),Z6793,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3615⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R Z5221 u63 63) u127 127),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R Z1789 u43 43),Z6108,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u85 Z2761 85),(R Z6999 u28 28),(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4422,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,Z5483,Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z6430,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),(R Z7589 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4961,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1372,(R Z5741 u114 114),Z1372,Z1372⟩,⟨(R u108 Z2280 108),(R Z6650 u99 99),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3386⟩,⟨⟨Z631,(R (R Z5121 u84 84) u114 114),Z631,Z631⟩,⟨Z1633,(R Z5991 u28 28),Z1633,Z1633⟩,⟨Z2632,(R Z6829 u28 28),Z2632,Z2632⟩,Z3663⟩,⟨⟨Z876,(R Z5271 u114 114),Z876,Z876⟩,⟨Z1856,Z6164,Z1856,Z1856⟩,⟨(R u126 Z2818 126),Z7090,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3873⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4563,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5564,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2057,Z6516,Z2057,Z2057⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7732,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z387,Z5010,Z387,Z387⟩,⟨Z1393,(R (R Z5788 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2344 u110 110),Z6710,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3498⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5153 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6026,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,(R Z6867 u99 99),Z2669,Z2669⟩,Z3710⟩,⟨⟨Z941,(R (R Z5312 u63 63) u127 127),Z941,Z941⟩,⟨Z1897,Z6224,Z1897,Z1897⟩,⟨(R Z2877 u127 127),(R Z7153 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4211,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z992 u28 28),(R Z5380 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1928,Z6352,Z1928,Z1928⟩,⟨(R u57 Z2948 57),Z7292,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z291,(R (R Z4707 u63 63) u127 127),Z291,Z291⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5639 u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6563 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3306 126),Z7835,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z473,(R Z5063 u84 84),Z473,Z473⟩,⟨Z1496,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1496,Z1496⟩,⟨Z2488,Z6750,Z2488,Z2488⟩,Z3570⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R Z6074 u99 99),Z1743,Z1743⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6922 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4283 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R Z5425 u114 114),Z1088,Z1088⟩,⟨(R Z1974 u110 110),Z6400,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2964 121),(R Z7515 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4927,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5697 u63 63) u114 114) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6610,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3353⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z5098 u84 84),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1585,Z5959,Z1585,Z1585⟩,⟨Z2579,Z6800,Z2579,Z2579⟩,Z3632⟩,⟨⟨(R u1 Z827 1),(R (R Z5234 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1819,Z6126,Z1819,Z1819⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7036,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3833⟩⟩,⟨⟨⟨Z88,Z4474,Z88,Z88⟩,⟨Z1129,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z6444,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R Z7594 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),Z4971,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,(R (R Z5749 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2295,Z6664,Z2295,Z2295⟩,Z3427⟩,⟨⟨Z641,(R Z5127 u84 84),Z641,Z641⟩,⟨Z1641,Z5998,Z1641,Z1641⟩,⟨Z2646,Z6838,Z2646,Z2646⟩,Z3671⟩,⟨⟨Z880,Z5288,Z880,Z880⟩,⟨Z1860,Z6180,Z1860,Z1860⟩,⟨(R u56 Z2828 56),Z7102,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4586 u63 63) u127 127),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R Z5575 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,Z6530,Z2069,Z2069⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7743 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5019,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5826 u114 114),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z6715,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5168 u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1694 65),Z6031,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2677 56),Z6884,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3733⟩,⟨⟨Z961,(R Z5327 u90 90),Z961,Z961⟩,⟨Z1902,Z6232,Z1902,Z1902⟩,⟨(R u56 Z2888 56),(R Z7205 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4147 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R Z5342 u90 90),Z969,Z969⟩,⟨Z1911,Z6260,Z1911,Z1911⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7249 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z267,(R (R Z4646 u63 63) u127 127),Z267,Z267⟩,⟨(R u56 Z1195 56),(R (R Z5586 u63 63) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2079 u120 120),(R (R Z6542 u28 28) u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3197 126),(R (R Z7753 u28 28) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z427 65),Z5040,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,(R (R Z5837 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u107 Z2428 107),Z6735,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3531⟩,⟨⟨Z705,(R Z5176 u84 84),Z705,Z705⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨Z2682,(R Z6891 u28 28),Z2682,Z2682⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4231 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1058 85),(R (R Z5397 u90 90) u114 114),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R Z1949 u46 46),Z6368,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2953 121),Z7367,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4904 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u57 Z1245 57),Z5659,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6576 u99 99),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3320⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5071 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1542 126),Z5902,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),(R Z6757 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3594⟩,⟨⟨(R u71 Z751 71),(R Z5201 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,Z6084,Z1760,Z1760⟩,⟨(R Z2741 u21 21),Z6969,(R Z2741 u21 21),(R Z2741 u21 21)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4330,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1102 u30 30),(R (R Z5453 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1984 7),Z6416,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7559,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4941 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R (R Z5707 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6628,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3375⟩,⟨⟨Z612,(R Z5111 u84 84),Z612,Z612⟩,⟨(R Z1602 u127 127),Z5974,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2586,Z6807,Z2586,Z2586⟩,Z3644⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5245,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1828,Z6138,Z1828,Z1828⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7046 u99 99),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4499,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),Z5517,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z6500,Z2030,Z2030⟩,⟨(R u108 Z3103 108),Z7630,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4985 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,(R Z5774 u114 114),Z1385,Z1385⟩,⟨(R Z2318 u46 46),Z6682,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3446⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1655 u80 80),Z6008,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2662 u99 99),(R Z6846 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3689⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5296,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1867 u99 99),Z6198,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2863,(R (R Z7130 u28 28) u99 99),Z2863,Z2863⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4170 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z976,(R Z5361 u90 90),Z976,Z976⟩,⟨(R Z1920 u69 69),Z6272,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2941 57),(R Z7256 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z271,Z4659,Z271,Z271⟩,⟨(R u56 Z1201 56),(R (R Z5616 u63 63) u127 127),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2083,(R Z6548 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3203 126),(R Z7768 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z436,(R (R (R Z5046 u63 63) u114 114) u127 127),Z436,Z436⟩,⟨(R u85 Z1475 85),(R (R Z5849 u63 63) u127 127),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u107 Z2440 107),Z6740,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3546⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5181 u84 84) u114 114),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1726,Z6058,Z1726,Z1726⟩,⟨Z2686,Z6895,Z2686,Z2686⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4258 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1067 85),(R (R Z5404 u90 90) u114 114),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1954,Z6380,Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z7490,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4910 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),(R (R Z5671 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2164 108),Z6592,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3326⟩,⟨⟨(R Z519 u43 43),(R (R Z5078 u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1574,Z5930,Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6762,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3609⟩,⟨⟨(R u16 Z774 16),Z5214,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R Z1764 u114 114),Z6100,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u85 Z2755 85),(R Z6993 u28 28),(R u85 Z2755 85),(R u85 Z2755 85)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4399 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1108 85),Z5469,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u7 Z1992 7),(R Z6424 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z7581 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4950 u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1363 u28 28),(R Z5732 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6644 u99 99),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3382⟩,⟨⟨Z626,(R Z5117 u84 84),Z626,Z626⟩,⟨Z1606,Z5986,Z1606,Z1606⟩,⟨Z2623,Z6813,Z2623,Z2623⟩,Z3651⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5262 u114 114),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1837,Z6148,Z1837,Z1837⟩,⟨(R u62 Z2792 62),Z7082,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4539,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1163 71),Z5549,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2044 56),Z6510,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u108 Z3117 108),(R Z7695 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z367 71),Z5000,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1390,(R (R Z5782 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2336,Z6688,Z2336,Z2336⟩,Z3472⟩,⟨⟨(R u16 Z654 16),(R Z5146 u84 84),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1659,Z6020,Z1659,Z1659⟩,⟨Z2666,Z6858,Z2666,Z2666⟩,Z3696⟩,⟨⟨Z917,(R (R (R Z5302 u63 63) u114 114) u127 127),Z917,Z917⟩,⟨Z1885,Z6212,Z1885,Z1885⟩,⟨(R Z2874 u120 120),(R Z7145 u99 99),(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,(R (R (R Z5372 u63 63) u90 90) u127 127),Z983,Z983⟩,⟨Z1924,Z6288,Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z7273 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,(R (R Z4671 u63 63) u127 127),Z288,Z288⟩,⟨(R Z1229 u84 84),(R Z5632 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2117 121),(R Z6558 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7817,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5056 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1485,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1485,Z1485⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6746,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3566⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1736,Z6066,Z1736,Z1736⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6900,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4271 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z5413 u90 90),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1963,Z6392,Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7498,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4919 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5692 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2187 u110 110),Z6600,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3337⟩,⟨⟨(R Z540 u76 76),(R (R Z5086 u84 84) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1581,Z5956,Z1581,Z1581⟩,⟨(R Z2556 u114 114),Z6795,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3616⟩,⟨⟨(R u16 Z782 16),(R Z5229 u114 114),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1790 u43 43),Z6114,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u85 Z2764 85),Z7003,(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4427,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z5487 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u7 Z1997 7),Z6432,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7590 u28 28) u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4965 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1373,Z1373⟩,⟨(R u108 Z2282 108),(R Z6652 u99 99),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3388⟩,⟨⟨Z632,(R Z5123 u84 84),Z632,Z632⟩,⟨Z1634,(R Z5992 u28 28),Z1634,Z1634⟩,⟨Z2640,(R Z6832 u99 99),Z2640,Z2640⟩,Z3665⟩,⟨⟨Z877,Z5273,Z877,Z877⟩,⟨Z1857,Z6168,Z1857,Z1857⟩,⟨(R (R Z2821 u114 114) u120 120),Z7093,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z3874⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4567 u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5565 u63 63) u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2058,Z6524,Z2058,Z2058⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7733 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5011 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,Z5819,Z1427,Z1427⟩,⟨(R Z2345 u110 110),Z6712,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3500⟩,⟨⟨Z683,(R Z5155 u84 84),Z683,Z683⟩,⟨(R u1 Z1674 1),Z6028,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u56 Z2671 56),Z6876,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3712⟩,⟨⟨Z942,(R Z5319 u90 90),Z942,Z942⟩,⟨Z1898,Z6226,Z1898,Z1898⟩,⟨(R u56 Z2882 56),(R Z7156 u99 99),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4215,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1051 85),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1931,Z6358,Z1931,Z1931⟩,⟨(R u121 Z2949 121),(R Z7322 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z292,(R (R Z4717 u63 63) u127 127),Z292,Z292⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5642 u63 63) u114 114) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6568 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7848,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z484,(R Z5065 u84 84),Z484,Z484⟩,⟨(R u126 Z1530 126),(R (R Z5865 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 Z2497 108),Z6751,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3572⟩,⟨⟨(R u71 Z745 71),(R Z5193 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,(R Z6076 u99 99),Z1751,Z1751⟩,⟨Z2719,Z6926,Z2719,Z2719⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4291 u90 90) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z5426,Z1095,Z1095⟩,⟨(R Z1975 u110 110),Z6406,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7516,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4931 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,Z5700,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6611,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3357⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1590,Z5960,Z1590,Z1590⟩,⟨Z2581,Z6801,Z2581,Z2581⟩,Z3633⟩,⟨⟨(R u65 Z840 65),Z5236,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,Z6128,Z1821,Z1821⟩,⟨(R u62 Z2777 62),Z7040,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4475,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z5499,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6446,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7595 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4972,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,(R (R Z5752 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2308,Z6666,Z2308,Z2308⟩,Z3430⟩,⟨⟨Z644,(R Z5128 u84 84),Z644,Z644⟩,⟨Z1643,Z6000,Z1643,Z1643⟩,⟨Z2648,(R Z6839 u28 28),Z2648,Z2648⟩,Z3674⟩,⟨⟨Z882,Z5290,Z882,Z882⟩,⟨(R u108 Z1861 108),Z6184,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2829 56),Z7105,(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4587 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1182,Z1182⟩,⟨Z2071,Z6532,Z2071,Z2071⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7746 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5020 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5827 u63 63) u114 114) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2403,(R Z6721 u28 28),Z2403,Z2403⟩,Z3506⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5170 u84 84),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1695 65),Z6032,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2678 56),Z6885,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3735⟩,⟨⟨(R Z964 u84 84),(R Z5332 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1903,Z6240,Z1903,Z1903⟩,⟨(R u56 Z2891 56),Z7213,(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4150 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,(R Z5345 u90 90),Z971,Z971⟩,⟨Z1914,Z6264,Z1914,Z1914⟩,⟨(R u57 Z2938 57),(R (R Z7250 u28 28) u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z268,(R (R Z4647 u63 63) u127 127),Z268,Z268⟩,⟨(R u56 Z1197 56),(R (R Z5597 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2080 u120 120),(R (R Z6543 u28 28) u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3199 126),(R Z7757 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5041 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5839 u114 114),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2429,Z6737,Z2429,Z2429⟩,Z3533⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1718,Z6048,Z1718,Z1718⟩,⟨(R u56 Z2683 56),Z6892,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4239,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1060 85),(R Z5399 u90 90),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1950 u46 46),Z6370,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2954 121),Z7383,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4905 u84 84) u90 90),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u57 Z1248 57),Z5661,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6580,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3321⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1546 126),Z5910,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2515 57),Z6758,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3595⟩,⟨⟨(R u16 (R u12 Z765 12) 16),(R (R Z5202 u90 90) u114 114),(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,⟨(R Z1761 u114 114),Z6092,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2744 u21 21),(R Z6982 u28 28),(R Z2744 u21 21),(R Z2744 u21 21)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4371,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1103 85),Z5454,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u7 Z1986 7),Z6418,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7564,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4944 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1359,(R Z5711 u114 114),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6632 u99 99),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3376⟩,⟨⟨Z615,(R Z5113 u84 84),Z615,Z615⟩,⟨(R Z1603 u127 127),Z5976,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2613,(R Z6808 u28 28),Z2613,Z2613⟩,Z3645⟩,⟨⟨(R u65 Z851 65),(R (R Z5246 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,(R Z6142 u99 99),Z1830,Z1830⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7051,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4510 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5520 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2036 56),Z6502,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u108 Z3114 108),(R Z7689 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z363 71),Z4987,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,(R Z5775 u114 114),Z1386,Z1386⟩,⟨(R Z2319 u46 46),Z6683,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3449⟩,⟨⟨(R Z651 u69 69),(R Z5138 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1656 u80 80),Z6010,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2663 u99 99),(R Z6847 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3690⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5297 u63 63) u127 127),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1871,Z6200,Z1871,Z1871⟩,⟨Z2864,(R Z7132 u28 28),Z2864,Z2864⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4171 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z977,(R (R (R Z5362 u63 63) u90 90) u127 127),Z977,Z977⟩,⟨(R Z1921 u69 69),Z6276,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2942 57),(R Z7265 u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z284,Z4666,Z284,Z284⟩,⟨Z1203,Z5625,Z1203,Z1203⟩,⟨(R u57 Z2089 57),(R Z6550 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),(R Z7798 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z440,(R (R Z5050 u63 63) u127 127),Z440,Z440⟩,⟨Z1476,(R (R Z5852 u63 63) u127 127),Z1476,Z1476⟩,⟨(R Z2451 u127 127),(R Z6741 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3550⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z6060,Z1729,Z1729⟩,⟨Z2700,Z6896,Z2700,Z2700⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4263 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5406 u90 90) u114 114),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1957,Z6382,Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R Z7491 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4911 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1279 121),Z5685,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2166 108),Z6594,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3328⟩,⟨⟨(R u107 Z532 107),(R (R Z5080 u84 84) u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1577 u63 63),Z5942,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2548 121),(R Z6769 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3610⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z5216 u114 114),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨(R Z1787 u43 43),Z6102,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2757,(R Z6996 u28 28),Z2757,Z2757⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4407,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1112 85),Z5471,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u7 Z1993 7),Z6426,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z7586,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,(R (R (R Z4951 u63 63) u90 90) u127 127),Z334,Z334⟩,⟨Z1369,Z5736,Z1369,Z1369⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6646 u99 99),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3384⟩,⟨⟨Z628,(R Z5119 u84 84),Z628,Z628⟩,⟨(R u16 Z1614 16),Z5988,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2626,Z6815,Z2626,Z2626⟩,Z3653⟩,⟨⟨Z864,Z5264,Z864,Z864⟩,⟨(R Z1844 u44 44),Z6150,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u126 Z2806 126),Z7084,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3866⟩⟩,⟨⟨⟨Z164,(R (R Z4551 u63 63) u127 127),Z164,Z164⟩,⟨(R u71 Z1165 71),(R (R Z5550 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2047 56),Z6512,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3119,Z7703,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5001 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,Z5784,Z1391,Z1391⟩,⟨Z2339,Z6702,Z2339,Z2339⟩,Z3488⟩,⟨⟨Z657,(R (R (R Z5147 u63 63) u84 84) u127 127),Z657,Z657⟩,⟨(R u1 Z1663 1),Z6022,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2667 56),Z6861,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3707⟩,⟨⟨Z938,Z5308,Z938,Z938⟩,⟨Z1893,Z6214,Z1893,Z1893⟩,⟨(R (R Z2875 u120 120) u127 127),Z7147,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4190 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,(R (R Z5376 u90 90) u114 114),Z986,Z986⟩,⟨Z1925,Z6292,Z1925,Z1925⟩,⟨(R u57 Z2946 57),(R Z7276 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,(R Z4679 u114 114),Z289,Z289⟩,⟨(R (R Z1230 u84 84) u120 120),Z5634,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R Z6560 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3302 126),(R Z7825 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z456 12),(R Z5058 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u85 Z1487 85),(R Z5858 u114 114),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2485 108),Z6747,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3568⟩,⟨⟨(R u7 Z723 7),(R Z5188 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,Z6068,Z1739,Z1739⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6907 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4274 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1966,Z6394,Z1966,Z1966⟩,⟨(R u121 Z2962 121),Z7499,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5694 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6602 u99 99),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3351⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1582,Z5957,Z1582,Z1582⟩,⟨Z2572,(R Z6796 u28 28),Z2572,Z2572⟩,Z3617⟩,⟨⟨Z811,Z5231,Z811,Z811⟩,⟨(R Z1791 u43 43),Z6118,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2766,Z7007,Z2766,Z2766⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4465 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,Z5490,Z1121,Z1121⟩,⟨(R u71 Z2007 71),Z6440,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),(R Z7591 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4968,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R (R Z5746 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u108 Z2285 108),Z6654,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3390⟩,⟨⟨Z635,(R Z5125 u84 84),Z635,Z635⟩,⟨Z1637,Z5994,Z1637,Z1637⟩,⟨Z2643,Z6833,Z2643,Z2643⟩,Z3666⟩,⟨⟨Z878,Z5275,Z878,Z878⟩,⟨(R u108 Z1858 108),Z6172,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2825,Z7096,Z2825,Z2825⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4575,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z5571 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,Z6526,Z2061,Z2061⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7734 u28 28) u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5015 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5821,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2346 u110 110),Z6713,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3501⟩,⟨⟨Z686,(R (R (R Z5156 u63 63) u84 84) u127 127),Z686,Z686⟩,⟨(R u1 Z1675 1),Z6029,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 Z2672 56),Z6881,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3713⟩,⟨⟨Z943,(R (R Z5321 u90 90) u114 114),Z943,Z943⟩,⟨Z1899,Z6228,Z1899,Z1899⟩,⟨(R u56 Z2884 56),Z7158,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4223,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1053 85),(R Z5393 u90 90),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1937,Z6360,Z1937,Z1937⟩,⟨(R u121 Z2950 121),Z7348,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z293,(R (R Z4719 u63 63) u127 127),Z293,Z293⟩,⟨Z1235,(R (R Z5649 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6570,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,Z7852,Z3317,Z3317⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5066 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1535 126),(R (R Z5868 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6753,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3589⟩,⟨⟨(R u71 Z746 71),(R Z5194 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,Z6079,Z1753,Z1753⟩,⟨Z2722,Z6927,Z2722,Z2722⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u21 21) u30 30),(R (R Z5430 u63 63) u127 127),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R Z1976 u110 110),Z6408,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7520,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4935,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,(R (R Z5701 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6620,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3359⟩,⟨⟨Z599,(R Z5102 u84 84),Z599,Z599⟩,⟨Z1591,Z5962,Z1591,Z1591⟩,⟨Z2582,Z6803,Z2582,Z2582⟩,Z3635⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5237,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1822,(R Z6130 u28 28),Z1822,Z1822⟩,⟨(R u62 Z2780 62),Z7042,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4486,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z6448,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7596 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4977,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1379,(R (R Z5767 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2310,Z6670,Z2310,Z2310⟩,Z3441⟩,⟨⟨(R Z646 u69 69),(R (R Z5132 u84 84) u114 114),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1650,(R Z6002 u99 99),Z1650,Z1650⟩,⟨Z2652,(R Z6840 u28 28),Z2652,Z2652⟩,Z3675⟩,⟨⟨Z885,(R (R Z5291 u63 63) u127 127),Z885,Z885⟩,⟨(R u108 Z1862 108),Z6190,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 Z2832 56),(R Z7118 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4623,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1184,(R (R Z5580 u63 63) u127 127),Z1184,Z1184⟩,⟨Z2074,(R Z6534 u28 28),Z2074,Z2074⟩,⟨(R u62 Z3181 62),(R Z7747 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),Z5031,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5831 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2423 u43 43),Z6725,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3512⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1703 65),Z6036,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2679 56),Z6887,(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3737⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5339 u63 63) u90 90) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,Z6244,Z1905,Z1905⟩,⟨(R u56 Z2897 56),(R Z7217 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4162 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R (R (R Z5351 u63 63) u90 90) u127 127),Z973,Z973⟩,⟨Z1918,(R Z6268 u99 99),Z1918,Z1918⟩,⟨(R u57 Z2939 57),(R Z7252 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z269,(R Z4651 u114 114),Z269,Z269⟩,⟨(R u56 Z1198 56),Z5601,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2081 u120 120),(R (R Z6544 u28 28) u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3200 126),(R Z7761 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5043 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5842 u63 63) u114 114) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2431,(R Z6738 u28 28),Z2431,Z2431⟩,Z3534⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5178 u84 84) u114 114),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1723,Z6050,Z1723,Z1723⟩,⟨(R u56 Z2684 56),Z6893,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4245,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1062 85),(R Z5401 u90 90),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1951,(R Z6374 u99 99),Z1951,Z1951⟩,⟨(R u121 Z2955 121),Z7390,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4907 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1274 121),(R (R Z5662 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2161 u46 46),Z6582,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3322⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5073 u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1553,(R Z5915 u28 28),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6759,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3596⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z5206 u90 90),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R Z1762 u114 114),Z6094,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u85 Z2749 85),Z6986,(R u85 Z2749 85),(R u85 Z2749 85)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4382,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1105 85),Z5459,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u7 Z1987 7),Z6420,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z7566,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4946 u90 90) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1360,Z5715,Z1360,Z1360⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6634 u99 99),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3378⟩,⟨⟨Z621,(R (R (R Z5114 u63 63) u84 84) u127 127),Z621,Z621⟩,⟨(R Z1604 u127 127),Z5978,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2619,(R Z6811 u99 99),Z2619,Z2619⟩,Z3647⟩,⟨⟨(R u65 Z853 65),(R (R Z5257 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R Z6144 u99 99),Z1831,Z1831⟩,⟨(R u62 Z2789 62),(R Z7058 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4511 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5531 u63 63) u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2041,(R Z6506 u99 99),Z2041,Z2041⟩,⟨Z3115,(R (R Z7690 u28 28) u99 99),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z364 71),Z4989,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1388,(R Z5777 u114 114),Z1388,Z1388⟩,⟨(R Z2320 u46 46),Z6684,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3456⟩,⟨⟨Z652,(R Z5141 u84 84),Z652,Z652⟩,⟨(R Z1657 u80 80),Z6012,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2664 u99 99),Z6854,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3691⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5299 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1876,(R Z6206 u99 99),Z1876,Z1876⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7135 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4175 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z980,(R Z5363 u90 90),Z980,Z980⟩,⟨(R Z1922 u69 69),Z6284,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2943 57),Z7267,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z286,Z4667,Z286,Z286⟩,⟨Z1210,Z5630,Z1210,Z1210⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6551 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3206 126),(R Z7801 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z446,Z5052,Z446,Z446⟩,⟨(R u85 Z1481 85),(R Z5853 u114 114),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2454,Z6743,Z2454,Z2454⟩,Z3563⟩,⟨⟨(R u7 Z719 7),(R Z5183 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R Z6062 u28 28),Z1734,Z1734⟩,⟨(R (R Z2713 u114 114) u120 120),Z6898,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3759⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4266 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1960,Z6384,Z1960,Z1960⟩,⟨(R u121 Z2959 121),(R Z7494 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4914 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),(R (R Z5686 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,Z6595,Z2171,Z2171⟩,Z3333⟩,⟨⟨(R u107 Z535 107),(R (R Z5081 u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1579 u63 63),Z5947,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2550 121),Z6773,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3613⟩,⟨⟨(R u16 (R u12 Z776 12) 16),Z5218,(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1788,Z6104,Z1788,Z1788⟩,⟨(R u85 Z2758 85),(R Z6998 u28 28),(R u85 Z2758 85),(R u85 Z2758 85)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4419 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5472 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6428,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7588 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4960 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,(R Z5739 u114 114),Z1370,Z1370⟩,⟨(R u108 Z2279 108),(R Z6648 u99 99),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3385⟩,⟨⟨Z629,(R Z5120 u84 84),Z629,Z629⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5990 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2631,Z6816,Z2631,Z2631⟩,Z3661⟩,⟨⟨Z875,Z5266,Z875,Z875⟩,⟨(R u108 Z1855 108),Z6162,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 Z2807 126),(R Z7085 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4559,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5562,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2052,Z6514,Z2052,Z2052⟩,⟨Z3124,Z7725,Z3124,Z3124⟩⟩,⟨⟨(R Z386 u80 80),Z5008,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1392,(R (R Z5785 u63 63) u127 127),Z1392,Z1392⟩,⟨(R Z2342 u110 110),Z6708,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3489⟩,⟨⟨(R u16 Z663 16),(R (R Z5151 u84 84) u114 114),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u1 Z1666 1),Z6024,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,(R Z6864 u99 99),Z2668,Z2668⟩,Z3708⟩,⟨⟨Z940,(R (R Z5309 u63 63) u127 127),Z940,Z940⟩,⟨Z1894,Z6216,Z1894,Z1894⟩,⟨(R (R Z2876 u120 120) u127 127),Z7149,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4199,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R Z5378 u90 90),Z989,Z989⟩,⟨Z1927,Z6350,Z1927,Z1927⟩,⟨(R u57 Z2947 57),Z7285,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,(R (R (R Z4691 u63 63) u114 114) u127 127),Z290,Z290⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5637 u63 63) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6562 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3303 126),(R Z7832 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z459,(R Z5059 u84 84),Z459,Z459⟩,⟨(R u85 Z1490 85),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u108 Z2486 108),Z6748,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3569⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,Z6071,Z1740,Z1740⟩,⟨(R (R Z2717 u84 84) u120 120),Z6911,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4275 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1076,Z1076⟩,⟨(R Z1971 u110 110),Z6398,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2963 121),(R Z7512 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4921 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1312 u28 28),(R Z5696 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6604 u99 99),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3352⟩,⟨⟨(R u12 Z548 12),(R (R Z5096 u84 84) u114 114),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1584,Z5958,Z1584,Z1584⟩,⟨Z2576,(R Z6799 u99 99),Z2576,Z2576⟩,Z3620⟩,⟨⟨(R u1 Z814 1),Z5233,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z6120,Z1818,Z1818⟩,⟨Z2772,Z7029,Z2772,Z2772⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4467 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R Z5495 u114 114),Z1128,Z1128⟩,⟨(R u71 Z2012 71),Z6442,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7592 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4969,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1376,Z5748,Z1376,Z1376⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6656,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3425⟩,⟨⟨Z638,(R (R (R Z5126 u63 63) u84 84) u127 127),Z638,Z638⟩,⟨Z1639,Z5996,Z1639,Z1639⟩,⟨Z2644,Z6837,Z2644,Z2644⟩,Z3670⟩,⟨⟨Z879,(R (R Z5276 u63 63) u127 127),Z879,Z879⟩,⟨(R u108 Z1859 108),Z6178,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2826 56),(R Z7097 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4583,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5573 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,Z6527,Z2067,Z2067⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7741 u28 28) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z5017,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5822 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2347,Z6714,Z2347,Z2347⟩,Z3503⟩,⟨⟨Z695,(R Z5167 u84 84),Z695,Z695⟩,⟨(R u65 Z1692 65),Z6030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2673 56),Z6883,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3715⟩,⟨⟨Z958,(R (R (R Z5326 u63 63) u90 90) u127 127),Z958,Z958⟩,⟨Z1900,Z6230,Z1900,Z1900⟩,⟨(R u56 Z2885 56),Z7165,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1054 85),(R Z5395 u90 90),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z1945 u46 46),(R Z6362 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2951 121),(R Z7357 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4730 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 Z1239 57),(R (R Z5652 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6572,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318⟩,⟨⟨(R Z488 u76 76),(R (R Z5067 u84 84) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1536 126),(R (R Z5871 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2507,(R Z6754 u28 28),Z2507,Z2507⟩,Z3591⟩,⟨⟨(R u71 Z748 71),(R Z5198 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,Z6080,Z1756,Z1756⟩,⟨Z2731,(R Z6949 u28 28),Z2731,Z2731⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1100 u21 21) u30 30),Z5432,(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨Z1977,(R Z6410 u28 28),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7521,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4936 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1353,Z5703,Z1353,Z1353⟩,⟨(R u107 Z2234 107),Z6622,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3372⟩,⟨⟨Z606,(R Z5105 u84 84),Z606,Z606⟩,⟨Z1600,Z5964,Z1600,Z1600⟩,⟨Z2584,Z6804,Z2584,Z2584⟩,Z3641⟩,⟨⟨(R u65 Z845 65),Z5239,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,(R Z6132 u28 28),Z1824,Z1824⟩,⟨(R u62 Z2781 62),(R Z7043 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4490 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5505 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z6494 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7603,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4981,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1381,Z5772,Z1381,Z1381⟩,⟨Z2313,Z6672,Z2313,Z2313⟩,Z3443⟩,⟨⟨(R Z647 u69 69),(R Z5133 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1653 u80 80),(R Z6004 u99 99),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2657,(R (R Z6841 u28 28) u99 99),Z2657,Z2657⟩,Z3677⟩,⟨⟨Z887,(R Z5292 u114 114),Z887,Z887⟩,⟨Z1863,Z6192,Z1863,Z1863⟩,⟨Z2838,Z7126,Z2838,Z2838⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4627 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1189 56),Z5582,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2077 u120 120),(R Z6536 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z7749 u28 28) u99 99),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z5034,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5833,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2425 u63 63),Z6731,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3527⟩,⟨⟨(R Z703 u110 110),(R (R Z5172 u84 84) u114 114),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1704 65),Z6039,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,Z6888,Z2680,Z2680⟩,Z3738⟩,⟨⟨(R Z967 u84 84),(R Z5340 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1908,Z6252,Z1908,Z1908⟩,⟨(R (R u56 Z2899 56) u64 64),Z7221,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R Z4142 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30131 ok30131)
