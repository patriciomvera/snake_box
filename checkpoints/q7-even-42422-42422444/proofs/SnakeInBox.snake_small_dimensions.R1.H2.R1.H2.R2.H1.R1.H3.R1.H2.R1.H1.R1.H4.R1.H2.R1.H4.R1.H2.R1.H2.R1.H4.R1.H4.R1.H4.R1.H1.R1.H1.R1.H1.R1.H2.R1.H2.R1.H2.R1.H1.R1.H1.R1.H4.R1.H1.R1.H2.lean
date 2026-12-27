import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s23813 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265123215508996046876) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1103472077786349576) (lf 1335331) (lf 1335331)) (node (lf 121509793849485) (lf 7453232287984164061210) (lf 121509793849485) (lf 121509793849485)) (lf 3244301)) (node (node (lf 106507) (lf 119853479051304) (lf 106507) (lf 106507)) (node (lf 24741830492172) (lf 134705745313866) (lf 24741830492172) (lf 24741830492172)) (node (lf 1098999269653250196) (lf 7453376409769309945894) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277151)) (node (node (lf 1812111379) (lf 7527172402059630149686) (lf 1812111379) (lf 1812111379)) (node (lf 12550758555) (lf 891787498916200456) (lf 12550758555) (lf 12550758555)) (lf 6510329888) (lf 864791188308672523)) (node (node (lf 8043618172539877081226) (lf 9150566950839874437184) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7822338331541218279556) (lf 6125012668180596998164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 974947) (lf 1117009265149542484))) (node (node (node (lf 1335431) (lf 1116987273641295912) (lf 1335431) (lf 1335431)) (node (lf 3020202019) (lf 1103472078591655956) (lf 3020202019) (lf 3020202019)) (node (lf 6375989323) (lf 7453223284083444187168) (lf 6375989323) (lf 6375989323)) (lf 3277079)) (node (node (lf 112710479126669) (lf 9150422824656682041388) (lf 112710479126669) (lf 112710479126669)) (node (lf 368681) (lf 7231790284410349322248) (lf 368681) (lf 368681)) (node (lf 1549304248956297288) (lf 909834889216999492) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 819740903416971292)) (node (node (lf 10182981046450943836164) (lf 981884781036519478) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1532087) (lf 7305577262904345001996) (lf 1532087) (lf 1532087)) (lf 7181475939) (lf 864793387331960843)) (node (node (lf 103914386186381) (lf 8043735289215570313288) (lf 103914386186381) (lf 103914386186381)) (node (lf 15503843527) (lf 7453367392674450538516) (lf 15503843527) (lf 15503843527)) (lf 8121147495) (lf 128652189450340))) (node (node (node (lf 4630618117) (lf 981886979388424232) (lf 4630618117) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 134702523777060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 941365585509941392) (lf 7453232293481722200100) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260711)) (node (node (lf 9961593097067841011718) (lf 9150485875051465343020) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12550824083) (lf 7305604282303086018568) (lf 12550824083) (lf 12550824083)) (node (lf 999919527894007962) (lf 114362497564742) (lf 999919527894007962) (lf 999919527894007962)) (lf 105557411561483)) (node (node (lf 1499287) (lf 8265042167208377647162) (lf 1499287) (lf 1499287)) (node (lf 5033730115) (lf 7453178237092054122508) (lf 5033730115) (lf 5033730115)) (lf 7986798663) (lf 1008911878707740736)) (node (node (lf 6375612447) (lf 1117002666804543560) (lf 6375612447) (lf 6375612447)) (node (lf 128107132035209) (lf 7453205264187376533526) (lf 128107132035209) (lf 128107132035209)) (lf 2007277) (lf 1008892084880736284))) (node (node (node (lf 188423) (lf 1053952271081603112) (lf 188423) (lf 188423)) (node (lf 10994736881380184383498) (lf 134705745051690) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14698569923) (lf 999913477492162596) (lf 14698569923) (lf 14698569923)) (lf 3162439)) (node (node (lf 1187857) (lf 1008900881242652716) (lf 1187857) (lf 1187857)) (node (lf 12282388647) (lf 7453232278088559411208) (lf 12282388647) (lf 12282388647)) (lf 1576312652513787934) (lf 918828887084204043)) (node (node (lf 101165808386184) (lf 7822320312737077985344) (lf 101165808386184) (lf 101165808386184)) (node (lf 46734412161093) (lf 7453367388276404027404) (lf 46734412161093) (lf 46734412161093)) (lf 7181262891) (lf 981896878281670732)) (node (node (lf 53330676293663) (lf 1053958868151599188) (lf 53330676293663) (lf 53330676293663)) (node (lf 120410416439491) (lf 7453367393773962166294) (lf 120410416439491) (lf 120410416439491)) (lf 3187075) (lf 9150422815860589019164)))) (node (node (node (node (lf 286731) (lf 9150593952646429409308) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 1103490769484300296) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 7453250302382673575962) (lf 114912724033677) (lf 114912724033677)) (lf 3211535)) (node (node (lf 1155211) (lf 123152013983784) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 16443572312) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907031) (lf 909818390100131878) (lf 14966907031) (lf 14966907031)) (lf 3211631)) (node (node (lf 10403094675) (lf 8633977046484216512566) (lf 10403094675) (lf 10403094675)) (node (lf 12685107357) (lf 1044946173351772168) (lf 12685107357) (lf 12685107357)) (lf 141302345490641) (lf 954863185621057590)) (node (node (lf 15944730714125) (lf 1035933474257403968) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284611965060) (lf 936833394820726804) (lf 954875284611965060) (lf 954875284611965060)) (lf 811059) (lf 1053962166686400523))) (node (node (node (lf 1597579) (lf 918834384642424872) (lf 1597579) (lf 1597579)) (node (lf 3020201989) (lf 134704134258708) (lf 3020201989) (lf 3020201989)) (node (lf 778319) (lf 936839992695898144) (lf 778319) (lf 778319)) (lf 3195163)) (node (node (lf 112711552835717) (lf 8043645201829859950636) (lf 112711552835717) (lf 112711552835717)) (node (lf 532521) (lf 5682272789415183171592) (lf 532521) (lf 532521)) (node (lf 51683154083914) (lf 127556906319946) (lf 51683154083914) (lf 51683154083914)) (lf 954848891969896476)) (node (node (lf 14295474325) (lf 9150593966940080570422) (lf 14295474325) (lf 14295474325)) (node (lf 1499295) (lf 8191020978444014092300) (lf 1499295) (lf 1499295)) (lf 15772475619) (lf 981886979388424203)) (node (node (lf 121506840682637) (lf 8634031099575349706824) (lf 121506840682637) (lf 121506840682637)) (node (lf 40136939708425) (lf 8191246162823429537812) (lf 40136939708425) (lf 40136939708425)) (lf 8121139288) (lf 1053968765970890854))) (node (node (node (lf 9463472261) (lf 900825483422728232) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 134701180977188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 7305676355290286866468) (lf 1728595) (lf 1728595)) (lf 3195179)) (node (node (lf 1433745) (lf 8633995055385167888428) (lf 1433745) (lf 1433745)) (node (lf 409620) (lf 6051252706886319079432) (lf 409620) (lf 409620)) (node (lf 14832853149) (lf 127557309120586) (lf 14832853149) (lf 14832853149)) (lf 116553870016523)) (node (node (lf 12416376981) (lf 9150485882748046737466) (lf 12416376981) (lf 12416376981)) (node (lf 13624713411) (lf 6272613637970259607564) (lf 13624713411) (lf 13624713411)) (lf 127008828350631) (lf 1035933474257109003)) (node (node (lf 10805829787) (lf 981896875664425036) (lf 10805829787) (lf 10805829787)) (node (lf 1044949476249747592) (lf 936838892513165334) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1941693) (lf 1116978477548240924))) (node (node (node (lf 1237127) (lf 1008918473160097832) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 16443375800) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933972369429) (lf 7453250308979743342630) (lf 48933972369429) (lf 48933972369429)) (lf 3293511)) (node (node (lf 2214731785) (lf 1053936877919043628) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 7305676339897124077576) (lf 16711688377) (lf 16711688377)) (lf 1843423) (lf 954857688331354156)) (node (node (lf 50031738707987) (lf 9150485886046581620800) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042086981) (lf 936859782563315724) (lf 55531042086981) (lf 55531042086981)) (lf 129758144512170) (lf 981901276059746388)) (node (node (lf 10625756950164884652048) (lf 9150593986731289870426) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8634058123378647646346) (lf 1044946174291296278) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3260675) (lf 8265006121918684200988)))) (node (node (node (node (lf 548899) (lf 864785690750451752) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 134705744773128) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898132676) (lf 7453367395972985421850) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3326223)) (node (node (lf 1155085) (lf 1117019159478976552) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674252) (lf 5903588682303826657288) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14899789974) (lf 999913477626380326) (lf 14899789974) (lf 14899789974)) (lf 3187075)) (node (node (lf 12013723795) (lf 8633995060882726027318) (lf 12013723795) (lf 12013723795)) (node (lf 864795044787617948) (lf 5534689831825006821388) (lf 864795044787617948) (lf 864795044787617948)) (lf 141302345375905) (lf 981884783653765174)) (node (node (lf 15944663597068) (lf 9150639008433912496192) (lf 15944663597068) (lf 15944663597068)) (node (lf 12027736542807803314182) (lf 7453223277486374420500) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2007251) (lf 123152013983755))) (node (node (node (lf 7158066364012550996100) (lf 100062269456424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 134702523695130) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 936856485370560544) (lf 13893198023) (lf 13893198023)) (lf 3211553)) (node (node (lf 7527046280383705464964) (lf 8633941012189639344172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 450611) (lf 7453160220494521352200) (lf 450611) (lf 450611)) (node (lf 122610379350171) (lf 1044943978355015748) (lf 122610379350171) (lf 122610379350171)) (lf 1116978478555529244)) (node (node (lf 30238650327059) (lf 9150620988537844842550) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559201) (lf 7305586270103599759372) (lf 12953559201) (lf 12953559201)) (lf 15772442787) (lf 1035930175722176523)) (node (node (lf 8117288054694580748428) (lf 8486484168583169130568) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128106595147973) (lf 114359142121492) (lf 128106595147973) (lf 128106595147973)) (lf 141303956185273) (lf 774704900767809564))) (node (node (node (lf 10000375941) (lf 105559827677224) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 1103490771497566246) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107586627) (lf 909828290805055524) (lf 6107586627) (lf 6107586627)) (lf 3326251)) (node (node (lf 1695883) (lf 8486457131592242069548) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 828752500516749320) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804045) (lf 127558248693854) (lf 14832804045) (lf 14832804045)) (lf 9060515880)) (node (node (lf 10805747849) (lf 9150539925943575281722) (lf 10805747849) (lf 10805747849)) (node (lf 14161600707) (lf 936838891842076684) (lf 14161600707) (lf 14161600707)) (lf 136904835915977) (lf 954873077803057159)) (node (node (lf 10671579287) (lf 1117004865827799116) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 7453232285785140805654) (lf 58829979623499) (lf 58829979623499)) (lf 2097374) (lf 8264961085922410414108))) (node (node (node (lf 9740061023700435124228) (lf 1117004865827602472) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 1103492972534120516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48384216547348) (lf 909828290939273254) (lf 48384216547348) (lf 48384216547348)) (lf 3244363)) (node (node (lf 10805715085) (lf 7822257256844736544822) (lf 10805715085) (lf 10805715085)) (node (lf 3959832618) (lf 909828288926007304) (lf 3959832618) (lf 3959832618)) (lf 1827035) (lf 94564711235595)) (node (node (lf 120407194837147) (lf 8043735284817523802176) (lf 120407194837147) (lf 120407194837147)) (node (lf 97926681115941660810297348) (lf 127557308612620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726093) (lf 116557293060180)) (node (node (lf 12953329821) (lf 1035951066443448416) (lf 12953329821) (lf 12953329821)) (node (lf 5167988804) (lf 6125039693076896153626) (lf 5167988804) (lf 5167988804)) (lf 3178761) (lf 8043681221830785957916)))) (node (node (node (node (lf 1204357) (lf 981879282806915112) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1103490769752735756) (lf 12013887651) (lf 12013887651)) (node (lf 8707854107422429315212) (lf 909811793030365210) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3277077)) (node (node (lf 81000834017446539126980612) (lf 8264961094718503436332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433771) (lf 7453115184498247565320) (lf 1433771) (lf 1433771)) (node (lf 66526426865737) (lf 7453367404769078444074) (lf 66526426865737) (lf 66526426865737)) (lf 85770966990876)) (node (node (lf 1220629) (lf 8486457137089800208438) (lf 1220629) (lf 1220629)) (node (lf 1581239) (lf 6124985642184786214924) (lf 1581239) (lf 1581239)) (lf 1153045214564843680) (lf 1035927976698888203)) (node (node (lf 103914654638235) (lf 918844281857867848) (lf 103914654638235) (lf 103914654638235)) (node (lf 13893181639) (lf 936839991890591764) (lf 13893181639) (lf 13893181639)) (lf 1728691) (lf 1117015860944044043))) (node (node (node (lf 2483101701) (lf 864793387331960872) (lf 2483101701) (lf 2483101701)) (node (lf 94569074278532) (lf 134704134357024) (lf 94569074278532) (lf 94569074278532)) (node (lf 123709085556937) (lf 114359947427872) (lf 123709085556937) (lf 123709085556937)) (lf 3227941)) (node (node (lf 253969) (lf 8043681230626878980140) (lf 253969) (lf 253969)) (node (lf 12550856883) (lf 5903651732698609958920) (lf 12550856883) (lf 12550856883)) (node (lf 999920078253867210) (lf 127557309071428) (lf 999920078253867210) (lf 999920078253867210)) (lf 94567328481320)) (node (node (lf 1252030385236402182) (lf 8486367067296275890234) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 141300197695649) (lf 6125012663782550487052) (lf 141300197695649) (lf 141300197695649)) (lf 6778798116) (lf 1116994971498381370)) (node (node (lf 8117414157133615890572) (lf 8486511190180933402696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128106595147913) (lf 6125012669280108625942) (lf 128106595147913) (lf 128106595147913)) (lf 2105589) (lf 900805692213231644))) (node (node (node (lf 13221666949) (lf 918844280247222312) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 134705745018918) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 936859784173928484) (lf 14295916691) (lf 14295916691)) (lf 3350935)) (node (node (lf 1433759) (lf 981879283478380588) (lf 1433759) (lf 1433759)) (node (lf 12416639155) (lf 738665111585325064) (lf 12416639155) (lf 12416639155)) (lf 1826911) (lf 136348770959400)) (node (node (lf 87970997764232) (lf 9150593969139103825978) (lf 87970997764232) (lf 87970997764232)) (node (lf 1613893) (lf 936839991353720844) (lf 1613893) (lf 1613893)) (lf 136355080093896) (lf 1008916276754251848)) (node (node (lf 14966579351) (lf 8486484175180238897236) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 7453250300183650320406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17249018081) (lf 7379535384781250838556))) (node (node (node (lf 9740205152083120300038) (lf 1035944469373550632) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3020251173) (lf 134704134668358) (lf 3020251173) (lf 3020251173)) (node (lf 1098999269653364932) (lf 127555698212902) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3277145)) (node (node (lf 14027071633) (lf 7379562420672666271798) (lf 14027071633) (lf 14027071633)) (node (lf 12685107379) (lf 7453367386077380771848) (lf 12685107379) (lf 12685107379)) (lf 1826975) (lf 1116987274916986924)) (node (node (lf 6862900449933387776138) (lf 9150539929242110165056) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747322053) (lf 6272568606372032331796) (lf 117111747322053) (lf 117111747322053)) (lf 876647) (lf 1053958868151468043)) (node (node (lf 123708011454621) (lf 1117021358502264932) (lf 123708011454621) (lf 123708011454621)) (node (lf 121510062301387) (lf 7453223280784909303834) (lf 121510062301387) (lf 121510062301387)) (lf 3293449) (lf 9150485866255372320796))))) (node (node (node (node (node (lf 286725) (lf 8486484144393913319452) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1103473177297993736) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871693) (lf 936839992293244954) (lf 130305886871693) (lf 130305886871693)) (lf 3260685)) (node (node (lf 221195) (lf 1035947767908483112) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 16443375704) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967005383) (lf 936857585284857894) (lf 14967005383) (lf 14967005383)) (lf 3318163)) (node (node (lf 1812127763) (lf 7822320307239519846454) (lf 1812127763) (lf 1812127763)) (node (lf 846779546229620890) (lf 936859782294880264) (lf 846779546229620890) (lf 846779546229620890)) (lf 6510280736) (lf 900819990092513334)) (node (node (lf 1286173) (lf 1008911876358930496) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 6272586620770541846548) (lf 918844288368394372) (lf 918844288368394372)) (lf 974931) (lf 119853479051271))) (node (node (node (lf 1597575) (lf 837769590141796392) (lf 1597575) (lf 1597575)) (node (lf 6778298403) (lf 1103473178103300116) (lf 6778298403) (lf 6778298403)) (node (lf 647243) (lf 936838893184253984) (lf 647243) (lf 647243)) (lf 3293463)) (node (node (lf 112711552868493) (lf 7379562415175108132908) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362444817) (lf 7453151213295266594824) (lf 4362444817) (lf 4362444817)) (node (lf 1794139) (lf 909835988728627270) (lf 1794139) (lf 1794139)) (lf 837755296490422283)) (node (node (lf 10537312403) (lf 1008906378800791606) (lf 10537312403) (lf 10537312403)) (node (lf 1532079) (lf 7453151215494289850380) (lf 1532079) (lf 1532079)) (lf 6778806339) (lf 954865384644313146)) (node (node (lf 121506572230797) (lf 8265096218100487585864) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486430125394151096454) (lf 936856484565254164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121147447) (lf 136347495727115))) (node (node (node (lf 2483200005) (lf 1008908577555300392) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192706764806) (lf 1103489671851704356) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1008921229322190992) (lf 936839992964333604) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3309863)) (node (node (lf 1187979) (lf 7822338316140471222316) (lf 1187979) (lf 1187979)) (node (lf 837769598262853778) (lf 7453178234893030866952) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101305051) (lf 127557309087814) (lf 15101305051) (lf 15101305051)) (lf 109960223064104)) (node (node (lf 12282159251) (lf 900822186766958650) (lf 12282159251) (lf 12282159251)) (node (lf 5033746499) (lf 936833394283855884) (lf 5033746499) (lf 5033746499)) (lf 6912794663) (lf 105562176782400)) (node (node (lf 2080595991) (lf 9150620998433449492552) (lf 2080595991) (lf 2080595991)) (node (lf 1044949476249747652) (lf 6125057705276382412822) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2007261) (lf 85768618180636))) (node (node (node (lf 319495) (lf 1117002666804314152) (lf 319495) (lf 319495)) (node (lf 10994736881380117200906) (lf 134703329247300) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698569875) (lf 127557308809252) (lf 14698569875) (lf 14698569875)) (lf 3211591)) (node (node (lf 1140957193) (lf 8486511174787770613804) (lf 1140957193) (lf 1140957193)) (node (lf 828762948696850582) (lf 936839991085285384) (lf 828762948696850582) (lf 828762948696850582)) (lf 1576312102422429726) (lf 918828891312324652)) (node (node (lf 1269787) (lf 8043681241621995257920) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 7453376395475658784780) (lf 55530505183301) (lf 55530505183301)) (lf 58830449360938) (lf 112156897542155)) (node (node (lf 53330676293661) (lf 1117009263874310228) (lf 53330676293661) (lf 53330676293661)) (node (lf 8043708269824413548682) (lf 936856484699471894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3195139) (lf 7379562406379015110684)))) (node (node (node (node (lf 548875) (lf 1035913683048103964) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 1103492968507588616) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301325) (lf 936842191316533274) (lf 121510062301325) (lf 121510062301325)) (lf 3244303)) (node (node (lf 1269899) (lf 126450683117608) (lf 1269899) (lf 1269899)) (node (lf 846771849111306380) (lf 5460866824533992112136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14899888326) (lf 8191264187117543702566) (lf 14899888326) (lf 14899888326)) (lf 3285391)) (node (node (lf 12013707411) (lf 9150485880549023481910) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 114358336815112) (lf 12953559213) (lf 12953559213)) (lf 123710025113761) (lf 954863182198259723)) (node (node (lf 18143888187405) (lf 1053947873035321408) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 693635712381304852) (lf 1630279) (lf 1630279)) (lf 679987) (lf 1053962168901124186))) (node (node (node (lf 1335443) (lf 954863182198259752) (lf 1335443) (lf 1335443)) (node (lf 6778363941) (lf 134705744871444) (lf 6778363941) (lf 6778363941)) (node (lf 14027448523) (lf 7453250305681208459296) (lf 14027448523) (lf 14027448523)) (lf 3244315)) (node (node (lf 112711552966797) (lf 8265006130714777223212) (lf 112711552966797) (lf 112711552966797)) (node (lf 532497) (lf 6272568599774962565128) (lf 532497) (lf 532497)) (node (lf 51683154083866) (lf 13960151128) (lf 51683154083866) (lf 51683154083866)) (lf 954848888546885643)) (node (node (lf 14295408773) (lf 1035927976699265078) (lf 14295408773) (lf 14295408773)) (node (lf 864793395251757214) (lf 1044916486805815308) (lf 864793395251757214) (lf 864793395251757214)) (lf 15504007363) (lf 981886982677020730)) (node (node (lf 103914386137229) (lf 9150539933640156676168) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964745) (lf 936859783100186644) (lf 48933166964745) (lf 48933166964745)) (lf 991350) (lf 1117019159478976523))) (node (node (node (lf 10000343173) (lf 954868679756480552) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 134705745002532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107603027) (lf 7453250307880231714852) (lf 6107603027) (lf 6107603027)) (lf 3244331)) (node (node (lf 1695889) (lf 9150503889449974857772) (lf 1695889) (lf 1695889)) (node (lf 3355738132) (lf 6125039683181291503624) (lf 3355738132) (lf 3355738132)) (node (lf 15101305045) (lf 999910174259609674) (lf 15101305045) (lf 15101305045)) (lf 119852807553035)) (node (node (lf 10805764233) (lf 9150503897146556252218) (lf 10805764233) (lf 10805764233)) (node (lf 14161584323) (lf 7453205258689818394636) (lf 14161584323) (lf 14161584323)) (lf 127558852821190) (lf 1053947875249963072)) (node (node (lf 10805829783) (lf 1008918473428697164) (lf 10805829783) (lf 10805829783)) (node (lf 1044949476249731208) (lf 828753600967917590) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1810621) (lf 774704904525938716))) (node (node (node (lf 1368199) (lf 112156897542184) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 16443179096) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734814781461) (lf 936842192121839654) (lf 46734814781461) (lf 46734814781461)) (lf 3342663)) (node (node (lf 139273) (lf 1116987273641754668) (lf 139273) (lf 139273)) (node (lf 136352328261814) (lf 7453250292487068925960) (lf 136352328261814) (lf 136352328261814)) (lf 15101321423) (lf 981879282806915083)) (node (node (lf 85231410240267290920763402) (lf 8265060184905422045248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505150469) (lf 909804096448970764) (lf 55530505150469) (lf 55530505150469)) (lf 129758144315562) (lf 981901273039798283)) (node (node (lf 10805829789) (lf 1053962166686482522) (lf 10805829789) (lf 10805829789)) (node (lf 8634058124478159274122) (lf 114359276339222) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3293443) (lf 864776897073512476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814488306286632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1103463281961631756) (lf 11476983971) (lf 11476983971)) (node (lf 8117504253868195217548) (lf 936856484967907354) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178773)) (node (node (lf 42334217805837) (lf 1117021358502264872) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 6124949611188743929864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122059885166742) (lf 127557308825638) (lf 122059885166742) (lf 122059885166742)) (lf 3219847)) (node (node (lf 12013756563) (lf 8043735279319965663286) (lf 12013756563) (lf 12013756563)) (node (lf 12953542839) (lf 5682263784414951669772) (lf 12953542839) (lf 12953542839)) (lf 1153045214564942032) (lf 1008906381149601846)) (node (node (lf 17594132365324) (lf 7822338331533634011208) (lf 17594132365324) (lf 17594132365324)) (node (lf 12027736546106405347334) (lf 936838892378947604) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2007219) (lf 1035951066443415563))) (node (node (node (lf 1089541) (lf 1035927976698888232) (lf 1089541) (lf 1089541)) (node (lf 11544076450) (lf 134705744920602) (lf 11544076450) (lf 11544076450)) (node (lf 14966972619) (lf 891800693055733792) (lf 14966972619) (lf 14966972619)) (lf 3244321)) (node (node (lf 7527046286980976582794) (lf 9150449846254446313516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 483379) (lf 936831194992132104) (lf 483379) (lf 483379)) (node (lf 122610245066955) (lf 1044946177378304068) (lf 122610245066955) (lf 122610245066955)) (lf 1116978477548142603)) (node (node (lf 10256632915856606773254) (lf 7822284280641524072506) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526433) (lf 7453160222693544607756) (lf 12953526433) (lf 12953526433)) (lf 1053968771877191842) (lf 1053944576715079738)) (node (node (lf 8117414157133615939732) (lf 8634058121173113978952) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 110514274869385) (lf 999913476418420756) (lf 110514274869385) (lf 110514274869385)) (lf 140754200461544) (lf 819740897712603164))) (node (node (node (lf 11074117765) (lf 1035933474257109032) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 1103492970520854566) (lf 2751782921) (lf 2751782921)) (node (lf 1745107) (lf 7453367401470543560740) (lf 1745107) (lf 1745107)) (lf 3178801)) (node (node (lf 1302663) (lf 8634031084182186917932) (lf 1302663) (lf 1302663)) (node (lf 64874877435942) (lf 7305649318299359805448) (lf 64874877435942) (lf 64874877435942)) (lf 14832803997) (lf 126452897726504)) (node (node (lf 12416458901) (lf 8265123232001670463546) (lf 12416458901) (lf 12416458901)) (node (lf 15235342531) (lf 1044925282898968588) (lf 15235342531) (lf 15235342531)) (lf 136355080093896) (lf 954873081225707592)) (node (node (lf 1302683) (lf 8634112166567665778764) (lf 1302683) (lf 1302683)) (node (lf 99739700883462732043010058) (lf 936839992024809494) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2105593) (lf 819740900799725596))) (node (node (node (lf 9740205138888510980100) (lf 981901273039798312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695816810634) (lf 134704134651972) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 46734747664404) (lf 114361558679590) (lf 46734747664404) (lf 46734747664404)) (lf 3342667)) (node (node (lf 14026940557) (lf 8264979114614571089974) (lf 14026940557) (lf 14026940557)) (node (lf 3959832602) (lf 114361558433800) (lf 3959832602) (lf 3959832602)) (lf 14967070879) (lf 1053936877918584843)) (node (node (lf 102814874558611) (lf 8265096213702441074752) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681115943859833552900) (lf 999876089399148556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906726061) (lf 116554944118795)) (node (node (lf 15100813469) (lf 1053965465221365856) (lf 15100813469) (lf 15100813469)) (node (lf 5167988748) (lf 7453205266386399789082) (lf 5167988748) (lf 5167988748)) (lf 3211529) (lf 8265042150715703230492)))) (node (node (node (node (lf 1335429) (lf 1008900880973791272) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 134704134193164) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898083468) (lf 114359544774682) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3162391)) (node (node (lf 81000834017453136398098442) (lf 819749696892747820) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1433767) (lf 936825697433911304) (lf 1433767) (lf 1433767)) (node (lf 66526963769417) (lf 936859784576581674) (lf 66526963769417) (lf 66526963769417)) (lf 85764591550475)) (node (node (lf 1946329107) (lf 8634031089679745056822) (lf 1946329107) (lf 1946329107)) (node (lf 1581231) (lf 6272559594774731063308) (lf 1581231) (lf 1581231)) (lf 1153045214430625952) (lf 1116992772206690358)) (node (node (lf 86322065875085) (lf 8486421118188385828936) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503794375) (lf 7453250299084138692628) (lf 15503794375) (lf 15503794375)) (lf 134155586912434) (lf 1117015862219309152))) (node (node (node (lf 4630585349) (lf 900822184887795752) (lf 4630585349) (lf 4630585349)) (node (lf 11544076420) (lf 134705744969760) (lf 11544076420) (lf 11544076420)) (node (lf 114912724066449) (lf 127557308776480) (lf 114912724066449) (lf 114912724066449)) (lf 3162407)) (node (node (lf 647185) (lf 8265042159511796252716) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 6125012661583527231496) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867162) (lf 999906875724726340) (lf 999920078253867162) (lf 999920078253867162)) (lf 100064618266664)) (node (node (lf 10256632915856606773254) (lf 9150449853951027707962) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1153027620096901280) (lf 6272586616372495335436) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 55531914428452) (lf 900825487650652224)) (node (node (lf 1302559) (lf 9150593976835685220424) (lf 1302559) (lf 1302559)) (node (lf 128107132035269) (lf 6272586621870053474326) (lf 128107132035269) (lf 128107132035269)) (lf 2105581) (lf 918820090991149084))) (node (node (node (lf 13221798021) (lf 954873077803057192) (lf 13221798021) (lf 13221798021)) (node (lf 58827831861283) (lf 1103489672254357546) (lf 58827831861283) (lf 58827831861283)) (node (lf 1794259) (lf 909817290588504100) (lf 1794259) (lf 1794259)) (lf 3178821)) (node (node (lf 1695903) (lf 8486484153190006341676) (lf 1695903) (lf 1695903)) (node (lf 12416639143) (lf 1044925282630533128) (lf 12416639143) (lf 12416639143)) (lf 53332690034767) (lf 837764092583575563)) (node (node (lf 101165808402580) (lf 1116994970223149114) (lf 101165808402580) (lf 101165808402580)) (node (lf 42336097181763) (lf 7453250294686092181516) (lf 42336097181763) (lf 42336097181763)) (lf 16644907208) (lf 1035937872303685643)) (node (node (lf 1826975) (lf 1008922871475208276) (lf 1826975) (lf 1826975)) (node (lf 129206509478091) (lf 936842191048097814) (lf 129206509478091) (lf 129206509478091)) (lf 17249018049) (lf 8043618171436002656284))) (node (node (node (lf 9731907717) (lf 1053958868151468072) (lf 9731907717) (lf 9731907717)) (node (lf 3020251149) (lf 134703462678598) (lf 3020251149) (lf 3020251149)) (node (lf 1098999269653364884) (lf 7453367402570055188518) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3342681)) (node (node (lf 936836693155217544) (lf 864791190724673590) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12685107371) (lf 936856483759947784) (lf 12685107371) (lf 12685107371)) (lf 1843297) (lf 837769590141796363)) (node (node (lf 8043492070650799079562) (lf 8265123235300205346880) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111478853765) (lf 7231799298206673846292) (lf 117111478853765) (lf 117111478853765)) (lf 876623) (lf 1053958870366240852)) (node (node (lf 12953329809) (lf 1103463281693196296) (lf 12953329809) (lf 12953329809)) (node (lf 130306155323595) (lf 6272640667264605274138) (lf 130306155323595) (lf 130306155323595)) (lf 3326217) (lf 7822338307344378200092))))) (node (node (node (node (node (lf 548869) (lf 1008892085149630492) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 134702523547656) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301381) (lf 747682206444732442) (lf 121510062301381) (lf 121510062301381)) (lf 3293453)) (node (node (lf 352267) (lf 1053962166686400552) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 134705074274398) (lf 130303739125901) (lf 130303739125901)) (node (lf 14967005335) (lf 891803991590617126) (lf 14967005335) (lf 14967005335)) (lf 3342687)) (node (node (lf 5570224147) (lf 8265042165009354391606) (lf 5570224147) (lf 5570224147)) (node (lf 12953559227) (lf 909801897425715208) (lf 12953559227) (lf 12953559227)) (lf 123710025212113) (lf 918834388602028086)) (node (node (lf 18143888236565) (lf 8634085138372831739968) (lf 18143888236565) (lf 18143888236565)) (node (lf 954873085387358340) (lf 7231817312605183361044) (lf 954873085387358340) (lf 954873085387358340)) (lf 974899) (lf 119853479051275))) (node (node (node (lf 1204363) (lf 864791188308672552) (lf 1204363) (lf 1204363)) (node (lf 3020234789) (lf 134702523645972) (lf 3020234789) (lf 3020234789)) (node (lf 6375989319) (lf 828753601639006240) (lf 6375989319) (lf 6375989319)) (lf 3326231)) (node (node (lf 95118293049477) (lf 7527136367765052981292) (lf 95118293049477) (lf 95118293049477)) (node (lf 532525) (lf 936830095480487944) (lf 532525) (lf 532525)) (node (lf 52232909840411) (lf 114362498351174) (lf 52232909840411) (lf 52232909840411)) (lf 837755301926486044)) (node (node (lf 14295408787) (lf 8486511180285328752694) (lf 14295408787) (lf 14295408787)) (node (lf 1532063) (lf 936830095748923404) (lf 1532063) (lf 1532063)) (lf 7181492323) (lf 954865381221548043)) (node (node (lf 88521223348365) (lf 954873078876897352) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646665) (lf 7453376399873705295892) (lf 1646665) (lf 1646665)) (lf 7986798647) (lf 136348770959460))) (node (node (node (lf 4630683653) (lf 102261292744744) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 1103490771363348516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1008921229322158224) (lf 747687704002871332) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3326247)) (node (node (lf 1187975) (lf 918828888695078956) (lf 1187975) (lf 1187975)) (node (lf 3422855189) (lf 936833394015420424) (lf 3422855189) (lf 3422855189)) (node (lf 14832853205) (lf 127556637098054) (lf 14832853205) (lf 14832853205)) (lf 116553870016519)) (node (node (lf 10805764245) (lf 8486403096093294919738) (lf 10805764245) (lf 10805764245)) (node (lf 3615931174303144902723) (lf 6051252709085342334988) (lf 3615931174303144902723) (lf 3615931174303144902723)) (lf 128108608643271) (lf 105559827677195)) (node (node (lf 6375596059) (lf 9150639012831959007304) (lf 6375596059) (lf 6375596059)) (node (lf 936859236700815496) (lf 7305649325995941199894) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007229) (lf 1035913683047612444))) (node (node (node (lf 581639) (lf 954875276826345512) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 134703463465030) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 999889283538681892) (lf 1744981) (lf 1744981)) (lf 3227975)) (node (node (lf 2214731789) (lf 8634085127377715462188) (lf 2214731789) (lf 2214731789)) (node (lf 12953526455) (lf 747672310840082440) (lf 12953526455) (lf 12953526455)) (lf 15101321435) (lf 954857688062918700)) (node (node (lf 50031738724379) (lf 8265042170506912530496) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336097181701) (lf 936857583540027404) (lf 42336097181701) (lf 42336097181701)) (lf 129207851638955) (lf 1035940071326973963)) (node (node (lf 53330676293649) (lf 9150639019429028773972) (lf 53330676293649) (lf 53330676293649)) (node (lf 8634004080183119200394) (lf 936857584211116054) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3227907) (lf 7822284264148849655836)))) (node (node (node (node (lf 286739) (lf 1116978477548732444) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 134704134160392) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323533) (lf 765696604954247194) (lf 130306155323533) (lf 130306155323533)) (lf 3260687)) (node (node (lf 1400971) (lf 128649974808616) (lf 1400971) (lf 1400971)) (node (lf 1062952877763674276) (lf 5534653800828964536328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14899888278) (lf 1044946175365038118) (lf 14899888278) (lf 14899888278)) (lf 3309935)) (node (node (lf 14161191059) (lf 7822338321638029361206) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 999913475613114376) (lf 12953559197) (lf 12953559197)) (lf 141302345490593) (lf 954863185889493046)) (node (node (lf 17594132414484) (lf 1116998268758032448) (lf 17594132414484) (lf 17594132414484)) (node (lf 12027628456416746422278) (lf 7453205263087864905748) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 64877763379250) (lf 1117012562409111563))) (node (node (node (lf 1597587) (lf 981884780365135912) (lf 1597587) (lf 1597587)) (node (lf 6778298373) (lf 1103472078725873686) (lf 6778298373) (lf 6778298373)) (node (lf 14027448519) (lf 909828290536620064) (lf 14027448519) (lf 14027448519)) (lf 3277083)) (node (node (lf 6346382602072256233604) (lf 864785693166534700) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1369129474045837328) (lf 7231799291609604079624) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 51683154018330) (lf 15570960568) (lf 51683154018330) (lf 51683154018330)) (lf 981870486713761803)) (node (node (lf 954848892909928580) (lf 1053942375477182518) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 6124994649384040972300) (lf 1581121) (lf 1581121)) (lf 15504007331) (lf 1008908580441292858)) (node (node (lf 121506572181645) (lf 8265123239698251857992) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166948361) (lf 909808494495481876) (lf 48933166948361) (lf 48933166948361)) (lf 8121139288) (lf 1117021358502264843))) (node (node (node (lf 11074084997) (lf 981890277923356712) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 134702523793446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704933443) (lf 936842191987621924) (lf 5704933443) (lf 5704933443)) (lf 3260715)) (node (node (lf 1302667) (lf 8043735273822407524396) (lf 1302667) (lf 1302667)) (node (lf 294932) (lf 7453205256490795139080) (lf 294932) (lf 294932)) (node (lf 15101305037) (lf 127556905533514) (lf 15101305037) (lf 15101305037)) (lf 123154362794024)) (node (node (lf 12416458903) (lf 8043735281518988918842) (lf 12416458903) (lf 12416458903)) (node (lf 15235326147) (lf 936836692818788364) (lf 15235326147) (lf 15235326147)) (lf 127558852821158) (lf 1116998268757737483)) (node (node (lf 1319071) (lf 1035940071327170636) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 7231871356900223533078) (lf 1663051) (lf 1663051)) (lf 1153055660864929980) (lf 9150359765465805717532))) (node (node (node (lf 1630343) (lf 1035940071326973992) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 16443572408) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972254741) (lf 882806693175001126) (lf 48933972254741) (lf 48933972254741)) (lf 3162443)) (node (node (lf 270353) (lf 8634112148975479734316) (lf 270353) (lf 270353)) (node (lf 1531963) (lf 936842190108573704) (lf 1531963) (lf 1531963)) (lf 15101321375) (lf 981879286095626284)) (node (node (lf 85232590831888008332066826) (lf 918839883811356736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 1044946173620207628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1062978719843958954) (lf 1008922873824018516)) (node (node (lf 123705863954589) (lf 1117012562409193562) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679437) (lf 999881586957287446) (lf 1679437) (lf 1679437)) (lf 3318163) (lf 9150449837458353291292)))) (node (node (node (node (lf 1106053) (lf 918828887084204072) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1103472078054785036) (lf 12013854883) (lf 12013854883)) (node (lf 8707800064226900869260) (lf 1044942876024799258) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3195157)) (node (node (lf 80999653353768227677749252) (lf 7527091331768779194412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062952877763625100) (lf 6272523563778688778248) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53332287332425) (lf 999890383050309670) (lf 53332287332425) (lf 53332287332425)) (lf 9060024331)) (node (node (lf 14161240211) (lf 8265096208204882935862) (lf 14161240211) (lf 14161240211)) (node (lf 12953542831) (lf 5903624713299868942348) (lf 12953542831) (lf 12953542831)) (lf 1013431976714698912) (lf 1008906381418037302)) (node (node (lf 88521223397525) (lf 8043699260418551283784) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736546106338197510) (lf 828753600833699860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1859795) (lf 1053965467436007520))) (node (node (node (lf 872488965) (lf 1053942375476805672) (lf 872488965) (lf 872488965)) (node (lf 94569074278532) (lf 1103472079396962336) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 936859783905493024) (lf 14966972615) (lf 14966972615)) (lf 3277089)) (node (node (lf 7527046286980775231620) (lf 7527172396562072010796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 417811) (lf 675614716802023432) (lf 417811) (lf 417811)) (node (lf 122610245066907) (lf 114362363347012) (lf 122610245066907) (lf 122610245066907)) (lf 1116978478823964700)) (node (node (lf 1252017190627065862) (lf 8043645209526441345082) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 17248559289) (lf 936831195260567564) (lf 17248559289) (lf 17248559289)) (lf 55531981545509) (lf 1116994971229945914)) (node (node (lf 8117414157133615939724) (lf 9150566955237920948296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128107132035271) (lf 127557308678164) (lf 128107132035271) (lf 128107132035271)) (lf 140754200461496) (lf 837755296490520604))) (node (node (node (lf 13221601413) (lf 1053947873035026472) (lf 13221601413) (lf 13221601413)) (node (lf 2751766537) (lf 134704134406182) (lf 2751766537) (lf 2751766537)) (node (lf 14698586323) (lf 936856485638996004) (lf 14698586323) (lf 14698586323)) (lf 3244337)) (node (node (lf 1433735) (lf 9150539918246993887276) (lf 1433735) (lf 1433735)) (node (lf 64874877435926) (lf 7453223270889304653832) (lf 64874877435926) (lf 64874877435926)) (lf 14832738461) (lf 136348502523944)) (node (node (lf 12416360585) (lf 9150566947541339553850) (lf 12416360585) (lf 12416360585)) (node (lf 14161633475) (lf 828753600296828940) (lf 14161633475) (lf 14161633475)) (lf 16644907238) (lf 954873077803057163)) (node (node (lf 14966579355) (lf 8265123246295321624660) (lf 14966579355) (lf 14966579355)) (node (lf 99740291179273090748661770) (lf 747680007421476886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2105569) (lf 9150404801462079504412))) (node (node (node (lf 79791760605864921497911300) (lf 1008922871206674472) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 134703328460868) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 117112149942421) (lf 101166210547750) (lf 117112149942421) (lf 117112149942421)) (lf 3178841)) (node (node (lf 10805715081) (lf 837769592960401462) (lf 10805715081) (lf 10805715081)) (node (lf 3959767066) (lf 127555697967112) (lf 3959767066) (lf 3959767066)) (lf 14967070927) (lf 1053936880133685292)) (node (node (lf 120407060603027) (lf 954868680830386240) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853827) (lf 6051207677487115059220) (lf 117111478853827) (lf 117111478853827)) (lf 15906480301) (lf 1035944471588290644)) (node (node (lf 106113677893777) (lf 1117015860944076896) (lf 106113677893777) (lf 106113677893777)) (node (lf 5167939596) (lf 936836693758312474) (lf 5167939596) (lf 5167939596)) (lf 3227913) (lf 900805694092541980)))) (node (node (node (node (lf 1597573) (lf 94564711235624) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 134705744805900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 127557308727322) (lf 1695823) (lf 1695823)) (lf 3211543)) (node (node (lf 81000834017453136196747268) (lf 8486322023603420708908) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4362444841) (lf 5534689829625983565832) (lf 4362444841) (lf 4362444841)) (node (lf 1549291054346960968) (lf 909820589123387434) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 774704900767711243)) (node (node (lf 5704425491) (lf 9150539923744552026166) (lf 5704425491) (lf 5704425491)) (node (lf 1581215) (lf 828743704692031500) (lf 1581215) (lf 1581215)) (lf 1859683) (lf 1116992771199516683)) (node (node (lf 103914386186389) (lf 8633995070778330677320) (lf 103914386186389) (lf 103914386186389)) (node (lf 13893165251) (lf 936842190913880084) (lf 13893165251) (lf 13893165251)) (lf 2040053) (lf 126450683117579))) (node (node (node (lf 1409392645) (lf 918836583665713192) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 1103473179177041956) (lf 56628540153895) (lf 56628540153895)) (node (lf 1008921229322191048) (lf 828753601907441700) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211559)) (node (node (lf 253963) (lf 900814490185564204) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 6272586614173472079880) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253801626) (lf 1044957172494745668) (lf 999920078253801626) (lf 999920078253801626)) (lf 102263909990440)) (node (node (lf 1237139) (lf 7527172404258653405242) (lf 1237139) (lf 1237139)) (node (lf 1597507) (lf 828747003226963980) (lf 1597507) (lf 1597507)) (lf 6778552356) (lf 954868683179196480)) (node (node (lf 2214846491) (lf 1035937872303915080) (lf 2214846491) (lf 2214846491)) (node (lf 114912455598217) (lf 7453178242589612261398) (lf 114912455598217) (lf 114912455598217)) (lf 2105565) (lf 954848888546983964))) (node (node (node (lf 1105927) (lf 981894675969933352) (lf 1105927) (lf 1105927)) (node (lf 10994520700901422022666) (lf 1103490771766001706) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1728707) (lf 1044946175230820388) (lf 1728707) (lf 1728707)) (lf 3195205)) (node (node (lf 1695919) (lf 8634058105779951190060) (lf 1695919) (lf 1695919)) (node (lf 12416639127) (lf 828753600028393480) (lf 12416639127) (lf 12416639127)) (lf 53332690034719) (lf 864785690750451723)) (node (node (lf 101165137297544) (lf 9150639005135377612858) (lf 101165137297544) (lf 101165137297544)) (node (lf 55530505150531) (lf 1044928581433901068) (lf 55530505150531) (lf 55530505150531)) (lf 1925227) (lf 1117002667811340360)) (node (node (lf 1318945) (lf 9150593983432754987092) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 765694405930991638) (lf 129206375243971) (lf 129206375243971)) (lf 17248821441) (lf 8264979100320919928860))) (node (node (node (lf 900799099506311300) (lf 1117009263874179112) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 134705745281094) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098995421161226388) (lf 936856485773213734) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162463)) (node (node (lf 1204243) (lf 8633941017687197483062) (lf 1204243) (lf 1204243)) (node (lf 12550824107) (lf 7453376393276635529224) (lf 12550824107) (lf 12550824107)) (lf 53332690018337) (lf 837769595577647158)) (node (node (lf 8043618172539944263818) (lf 981890278594658368) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289221) (lf 7453160227091591118868) (lf 117111747289221) (lf 117111747289221)) (lf 843855) (lf 1117009264881107028)) (node (node (lf 15101075617) (lf 1103464381204840456) (lf 15101075617) (lf 15101075617)) (node (lf 114912724082829) (lf 828753601236353050) (lf 114912724082829) (lf 114912724082829)) (lf 3178765) (lf 918820092602056732))))) (node (node (node (node (node (lf 155659) (lf 8486511165991677591580) (lf 155659) (lf 155659)) (node (lf 3422855203) (lf 1103489669972656136) (lf 3422855203) (lf 3422855203)) (node (lf 130306155323589) (lf 7231889373497756303386) (lf 130306155323589) (lf 130306155323589)) (lf 3162383)) (node (node (lf 614411) (lf 1117012562409111592) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 16443572432) (lf 103915460010125) (lf 103915460010125)) (node (lf 14161600663) (lf 936859784308146214) (lf 14161600663) (lf 14161600663)) (lf 3162479)) (node (node (lf 10134659219) (lf 900819987743703094) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 8191264170624869285896) (lf 12685107373) (lf 12685107373)) (lf 123710025212065) (lf 954863182198259719)) (node (node (lf 18143888236557) (lf 9150593972437638709312) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 7453178241490100633620) (lf 954875284410613892) (lf 954875284410613892)) (lf 811091) (lf 1035947767908483083))) (node (node (node (lf 1335435) (lf 900819985864507432) (lf 1335435) (lf 1335435)) (node (lf 6778331173) (lf 1103489670777962516) (lf 6778331173) (lf 6778331173)) (node (lf 647239) (lf 7453232291282698944544) (lf 647239) (lf 647239)) (lf 3162395)) (node (node (lf 112710479093893) (lf 7822284272944942678060) (lf 112710479093893) (lf 112710479093893)) (node (lf 368657) (lf 8191020976244990836744) (lf 368657) (lf 368657)) (node (lf 50033349713947) (lf 114362766786634) (lf 50033349713947) (lf 50033349713947)) (lf 864776894657298443)) (node (node (lf 10537312389) (lf 8634085132875273601078) (lf 10537312389) (lf 10537312389)) (node (lf 1499311) (lf 666609716570521612) (lf 1499311) (lf 1499311)) (lf 6913024067) (lf 954865384912748602)) (node (node (lf 103914654638221) (lf 8486457146985404858440) (lf 103914654638221) (lf 103914654638221)) (node (lf 48933166964805) (lf 936857584076898324) (lf 48933166964805) (lf 48933166964805)) (lf 2039929) (lf 1053968763756265483))) (node (node (node (lf 4630814725) (lf 1116994970222805032) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 134704134389796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229187940496) (lf 1044926384021225508) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3162411)) (node (node (lf 1302673) (lf 8486421102795223040044) (lf 1302673) (lf 1302673)) (node (lf 409636) (lf 693629115311538184) (lf 409636) (lf 409636)) (node (lf 14832853197) (lf 999913480042299466) (lf 14832853197) (lf 14832853197)) (lf 116557292929064)) (node (node (lf 10134659209) (lf 8633977048683239768122) (lf 10134659209) (lf 10134659209)) (node (lf 13356277955) (lf 6125039685380314759180) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 1035933476472012864)) (node (node (lf 6375596055) (lf 954875277900152908) (lf 6375596055) (lf 6375596055)) (node (lf 1044945627757707400) (lf 7453223278585886048278) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1941725) (lf 1053928081825529884))) (node (node (node (lf 1122439) (lf 981896874993221672) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 134703731900490) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933972369477) (lf 828755801064947750) (lf 48933972369477) (lf 48933972369477)) (lf 3260743)) (node (node (lf 139277) (lf 9150593961442522431532) (lf 139277) (lf 139277)) (node (lf 16711622839) (lf 1044926382142177288) (lf 16711622839) (lf 16711622839)) (lf 15101321435) (lf 954857684640038923)) (node (node (lf 50031738740763) (lf 900825485301841984) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 8191246158425383026700) (lf 55531042054213) (lf 55531042054213)) (lf 129758144512202) (lf 1053954470104891403)) (node (node (lf 10625612834976808796176) (lf 1008926170010091610) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8634058124478226456714) (lf 936859783234404374) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3252619) (lf 8043645193033766928412)))) (node (node (node (node (lf 548883) (lf 819749693805658152) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 134699301928968) (lf 12013838499) (lf 12013838499)) (node (lf 130305886822541) (lf 909828290133966874) (lf 130305886822541) (lf 130305886822541)) (lf 3293455)) (node (node (lf 1663115) (lf 136347495727144) (lf 1663115) (lf 1663115)) (node (lf 1062944631225090188) (lf 5682227753418909384712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14094483606) (lf 114360350081062) (lf 14094483606) (lf 14094483606)) (lf 3252619)) (node (node (lf 10403111059) (lf 918834386253217846) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 127557308579848) (lf 12684992669) (lf 12684992669)) (lf 123709890896033) (lf 981884783385329718)) (node (node (lf 17594132414476) (lf 9150620994035402981440) (lf 17594132414476) (lf 17594132414476)) (node (lf 98531217785703672605851654) (lf 936836693355659284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007267) (lf 1117012563684425818))) (node (node (node (lf 1597603) (lf 1008906378532012072) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 134705744887830) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966989007) (lf 7453367399271520305184) (lf 14966989007) (lf 14966989007)) (lf 3178785)) (node (node (lf 7526974222789667537028) (lf 8486367059599694495788) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 7305586267904576503816) (lf 1466419) (lf 1466419)) (node (lf 50033282596890) (lf 936857587298123844) (lf 50033282596890) (lf 50033282596890)) (lf 1035913683047514123)) (node (node (lf 1237015) (lf 1116992771199893558) (lf 1237015) (lf 1237015)) (node (lf 532512) (lf 6272568601973985820684) (lf 532512) (lf 532512)) (lf 15772442819) (lf 102261292744715)) (node (node (lf 6936696433977169445004) (lf 981894676641169480) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 114912455614661) (lf 1044946174157078548) (lf 114912455614661) (lf 114912455614661)) (lf 991320) (lf 1117021359777448042))) (node (node (node (lf 13221568645) (lf 1008911876090232872) (lf 13221568645) (lf 13221568645)) (node (lf 2751782949) (lf 1103489671985922086) (lf 2751782949) (lf 2751782949)) (node (lf 5704933395) (lf 1044928583044513828) (lf 5704933395) (lf 5704933395)) (lf 3309867)) (node (node (lf 1433739) (lf 954857685714108460) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 936836692550352904) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 15570960472) (lf 15101304989) (lf 15101304989)) (lf 123151745089547)) (node (node (lf 12416376969) (lf 8265096210403906191418) (lf 12416376969) (lf 12416376969)) (node (lf 13624729795) (lf 7453223273088327909388) (lf 13624729795) (lf 13624729795)) (lf 127008761233574) (lf 1116998270033264704)) (node (node (lf 14966595743) (lf 1053954470105088076) (lf 14966595743) (lf 14966595743)) (node (lf 50033081294923) (lf 7305658333195195957270) (lf 50033081294923) (lf 50033081294923)) (lf 2105567) (lf 8043600157037493141532))) (node (node (node (lf 1122313) (lf 1053954470104891432) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 1103490773510832196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48384216547396) (lf 891813892429758502) (lf 48384216547396) (lf 48384216547396)) (lf 3195211)) (node (node (lf 9731940489) (lf 7084387493895012302902) (lf 9731940489) (lf 9731940489)) (node (lf 32439015923739) (lf 891813890416492552) (lf 32439015923739) (lf 32439015923739)) (lf 14967070927) (lf 1008900880973791243)) (node (node (lf 102815008792731) (lf 9150503900445091135552) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926681079912863791333380) (lf 114358605250572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 129207784521898) (lf 116554944118791)) (node (node (lf 10805813393) (lf 8634112174264247173210) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 6051252716781923729434) (lf 42336231399437) (lf 42336231399437)) (lf 3326211) (lf 7822320292945868685340)))) (node (node (node (node (lf 1138821) (lf 954857684640038952) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 134702523580428) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898132620) (lf 936859783502839834) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3227925)) (node (node (lf 81000833945388945089052676) (lf 7822239236948668891180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 7305541231908302716936) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 909828291207708714) (lf 66526963769429) (lf 66526963769429)) (lf 85764591550471)) (node (node (lf 7748434236364146507923) (lf 954863183272247350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581243) (lf 6051198665889813790732) (lf 1581243) (lf 1581243)) (lf 1153045214564941984) (lf 100062269456395)) (node (node (lf 88521223397517) (lf 8265060189303468556360) (lf 88521223397517) (lf 88521223397517)) (node (lf 13490512067) (lf 7453232284685629177876) (lf 13490512067) (lf 13490512067)) (lf 1859763) (lf 1117015861950873696))) (node (node (node (lf 1409359877) (lf 1116992771199516712) (lf 1409359877) (lf 1409359877)) (node (lf 11074289796) (lf 134702523744288) (lf 11074289796) (lf 11074289796)) (node (lf 114912858317001) (lf 1044946174962384928) (lf 114912858317001) (lf 114912858317001)) (lf 3195173)) (node (node (lf 139275) (lf 7822320301741961707564) (lf 139275) (lf 139275)) (node (lf 3959873587) (lf 1044917586049024008) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 999913479639646276) (lf 122610245001371) (lf 122610245001371)) (lf 94567060045864)) (node (node (lf 1252030384766599174) (lf 864793389747929146) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 17248559265) (lf 6051225687487578062860) (lf 17248559265) (lf 17248559265)) (lf 6778798148) (lf 1116994970222805003)) (node (node (lf 8117414155484147122316) (lf 1008916274405441608) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912455614601) (lf 999880487445659668) (lf 114912455614601) (lf 114912455614601)) (lf 136905574121656) (lf 864776894657396764))) (node (node (node (lf 11074183301) (lf 1116998268757737512) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 134701315194918) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 936857585150640164) (lf 14295916739) (lf 14295916739)) (lf 3309873)) (node (node (lf 1695879) (lf 8265123224305089069100) (lf 1695879) (lf 1695879)) (node (lf 531454995955236886) (lf 936838891573641224) (lf 531454995955236886) (lf 531454995955236886)) (lf 8265136760400524181660) (lf 136347495235595)) (node (node (lf 12416458889) (lf 1008908577824047162) (lf 12416458889) (lf 12416458889)) (node (lf 15235375299) (lf 7453232280287582666764) (lf 15235375299) (lf 15235375299)) (lf 15638249672) (lf 954873081494143048)) (node (node (lf 1302679) (lf 981901273710936148) (lf 1302679) (lf 1302679)) (node (lf 99740291233317385855918090) (lf 7231889371298733047830) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2105537) (lf 7084387479601361141788))) (node (node (node (lf 9740205152082650513412) (lf 116554944118824) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1417261) (lf 134705745264708) (lf 1417261) (lf 1417261)) (node (lf 121510330671253) (lf 999900283486847014) (lf 121510330671253) (lf 121510330671253)) (lf 3227993)) (node (node (lf 14026940553) (lf 9150422830154240180278) (lf 14026940553) (lf 14026940553)) (node (lf 32438948806682) (lf 7305793433487435923464) (lf 32438948806682) (lf 32438948806682)) (lf 1827023) (lf 1116987273641295883)) (node (node (lf 120409073885339) (lf 8634031095177303195712) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747289283) (lf 6124994653782087483412) (lf 117111747289283) (lf 117111747289283)) (lf 130307833036972) (lf 1035944469373550603)) (node (node (lf 123705863938193) (lf 1117019159478976612) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912724082885) (lf 7305649328194964455450) (lf 114912724082885) (lf 114912724082885)) (lf 3260681) (lf 8486403079600620503068)))) (node (node (node (node (lf 1204359) (lf 1035922479140667432) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1103464382010146836) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 6125057710773940551712) (lf 5302214727) (lf 5302214727)) (lf 3227927)) (node (node (lf 95118293082253) (lf 9150404810258172526636) (lf 95118293082253) (lf 95118293082253)) (node (lf 3020234769) (lf 5682263782215928414216) (lf 3020234769) (lf 3020234769)) (node (lf 1549304248486494280) (lf 1044946175633473578) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 819740903148535836)) (node (node (lf 5704491029) (lf 8265123229802647207990) (lf 5704491029) (lf 5704491029)) (node (lf 12550856863) (lf 7231790286609372577804) (lf 12550856863) (lf 12550856863)) (lf 6913040483) (lf 1116992772475125814)) (node (node (lf 121506572230805) (lf 9150503904843137646664) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503777987) (lf 909828289731313684) (lf 15503777987) (lf 15503777987)) (lf 2007253) (lf 128649974808587))) (node (node (node (lf 2483134469) (lf 954865381221548072) (lf 2483134469) (lf 2483134469)) (node (lf 10846928731713944436742) (lf 1103475378200330276) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8265082710607389065360) (lf 7305658340891777351716) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227943)) (node (node (lf 647199) (lf 8633977040986658373676) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 7231817306008113594376) (lf 12550824099) (lf 12550824099)) (node (lf 990912328639266970) (lf 1044946177512521798) (lf 990912328639266970) (lf 990912328639266970)) (lf 105562176487464)) (node (node (lf 1302679) (lf 7822320309438543102010) (lf 1302679) (lf 1302679)) (node (lf 4765294659) (lf 7305604284502109274124) (lf 4765294659) (lf 4765294659)) (lf 1892455) (lf 954868679756480523)) (node (node (lf 2214846487) (lf 1053952271081832520) (lf 2214846487) (lf 2214846487)) (node (lf 128106595131529) (lf 936833394954944534) (lf 128106595131529) (lf 128106595131529)) (lf 2105533) (lf 981870486713860124))) (node (node (node (lf 73735) (lf 109957874253864) (lf 73735) (lf 73735)) (node (lf 10994736873683535806474) (lf 1103492970789290026) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1728659) (lf 114360215863332) (lf 1728659) (lf 1728659)) (lf 3342661)) (node (node (lf 7600842271574581133446) (lf 9150566939844758159404) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 7305658325498614562824) (lf 101717107859607) (lf 101717107859607)) (lf 12913153249393756454942) (lf 900814488306286603)) (node (node (lf 101165808402568) (lf 7527172407557188288576) (lf 101165808402568) (lf 101165808402568)) (node (lf 55531042021443) (lf 909828289194442764) (lf 55531042021443) (lf 55531042021443)) (lf 7181459499) (lf 954875280517398604)) (node (node (lf 35736342749213) (lf 1035944469373681748) (lf 35736342749213) (lf 35736342749213)) (node (lf 129207314784459) (lf 909828289865531414) (lf 129207314784459) (lf 129207314784459)) (lf 3162371) (lf 837755299309240348))) (node (node (node (lf 1138699) (lf 1008926169741606952) (lf 1138699) (lf 1138699)) (node (lf 3020201997) (lf 134704134701130) (lf 3020201997) (lf 3020201997)) (node (lf 9003002017000365523092) (lf 882796792335859750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211615)) (node (node (lf 1543675923) (lf 9150449851752004452406) (lf 1543675923) (lf 1543675923)) (node (lf 12550824091) (lf 936857583271591944) (lf 12550824091) (lf 12550824091)) (lf 6510329944) (lf 864791193073483830)) (node (node (lf 8043618171440365453450) (lf 8634058116775067467840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 954875284611965122) (lf 936831195797438484) (lf 954875284611965122) (lf 954875284611965122)) (lf 201217742258254) (lf 1117009263874179083)) (node (node (lf 8265006124671624773776) (lf 1103466580228128776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 112713566560397) (lf 7231871359099246788634) (lf 112713566560397) (lf 112713566560397)) (lf 3195149) (lf 954848889621086236))))))
set_option maxRecDepth 524288 in
private def p23813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c120424380c6090a09bc061026d04e6030813887a7021c1e943d7810e0f5a04bc081012d026e040809a84c7021413143d9810e0f62130c08504c1179634785e48cef1a3c33b46398d1e18e230bc68f0c2d1a163488d928bbf1a442ef46838d221a1a336c6910cd9196632c86848cf7196433d465f8cb2197a33cc6830d19197634586788c6b1a2c31a45e38d26178a31bc6930cb917be3498636802717bc00945eb8bd6004a2f4c5e9002517962f280128bc7178c00945df8bbe004a6b2c0e900be361a6a7c10300c2353a6b1c1bd1b8934460468d108a23016c2884ce781ee339a67ac0f919e90f8e04783e2816b022405a40b1811202c2122c06b04890f9604783e487d3023c1f4424d80d60932124c06b0491091e0358246849701ac1254275811a09d2137c08d04dd09c6046827084e702341394cdd811a33722d9c59d0b6511ee2cf847a874701b41d140af811202ba056c089015902ce04480b28903167c240447d8b3e11f223cc59f08f111fe2cf847e80fb019c03e45b78b3a16da66cc08b19b105ee045817a82f3022c0bc417f811605fa697c0f71ac5334e0358cd28c8f17542e6463b884e36e2313c64704bd0bbe12980ed037a082404180630202061401b8d6f0be21a442ef86270c76004c6e2816d1aca34bc293845105de16942c64d879b0e01c22fac64b0d1e17d46df4dc79546062454c462d810a2d5c5cb827b02020624130862d02d537160418101030a05aa6e1c52f0061370620484409b7f03ac6b741b1881a14220d7c1b10b9606ba6decdbd030e06145914dbd969606245c64dbb8ae210426dccc87076e32026dbc155170d34fe0308d3e8c37040c0e185f10d22186c09a4d7d8206190e0e180eb00c6190c6b7462d9afa18b26dac25315e119ce32c86729b6717f46d8c6910c4d36be04080e704fe00fc04a4dad805a0e1a6d5c109006136a60e580de9b4f051c2474681841608da306c39b091d0306060860d0d161a0426f4da580ce013403e44a7894e16326d1c60d0181368621780de9abb357404c46198d1618626cfc6610be136761f684409b37198c337c6930cdd0f9e04783e68c0f017c06086070d2217c403a80031a610fae04783ea9b3300d404c4d979ae6192a305c0c10c1635cc03a46118c22030209ac05f02693656083812c9b27181c0604d319a6209026a6c05f04a200e40384d3d9ae61952321cd4d0be1188e204843e826703a4129805f02661a0c321823f001a000c69e413380be17e431181329b23187c3154d47802603046a385e28c9f1a0c3274d49811a35226c7c0dd0889363610682908cd719643354d5d9aba03026c5c0530506362610682308c1318240604d879aea079a6c2c20b1aa9360e02f80e3012a01cc6c0cd730c010976042825c9aff187c3194d7d8d1619326bdc64f0d061812344c6890afd34fe69f864a8c1f183c060465385660b22323c6470ca60ab2695c0f11a55185630a86930be517b607785ec9af30acc1634d778d22191a31fc68f0c7d35d63198d738d1e17d26b7c06304a635ba6b8c061026904ee030813a9adf00dc03845ff8d2617fa6b6c08500c608246b2825f0c7a192634986489ad7018c6b24d5d8c0e1a442fe45ed8112012405645e18c76190c2f085ed0be219a46ae4d698c1603026aecd5d00e9199634786649acf190c34186689acb0824120413380e200040994d63809a33ea6b0c08f1abf10ac06f45e78bce030230fc68f0c3d179e30f868f0c1504ee060860b0bce187c09d46578bda195a6aec005071d34ae04481a51a55356e348861a9a8701846a14d5980c200e40748d5780e234b60608d2d0be1355614d806b05b609126a9c68b0c5935460a7848e9a7334e431d4d4f838604ca6a6c5e10c3604d26a5c6910c7518a634986289a93083413a46618d2219826a3c6930c11351631781e882fb022c0be4d4382063506060860b1a7f179c30f81349a7b04cc0388d3b8c3634e634885f09a6f18c469ac6930c2908ee046823a9a03023c6804d338bda190a698c643018217b4307423b853209ca119c233003608ea0c0c08b030134be104823e8303043c0c04d2d8d22181a695c051015934a6035829b04160912693c06b0536082c1234ced809e33b2692c08b030116d62cf837909a211e210bc59f0b69085610a82170b35348e2ce85510b6534860a082e29a3f028420d4d1d82ca063268dc0f903fd346668180309a2f078c1974d158b3e114c269812908f5344e02b82349a230a64137444786da004c32d86910bbd10f621e80cb088d143e1a7850e9a1f023c218834f07d5194e34886529a1b0c1c1814d0b8bae0c2c2e64d098cce188634586209a0f0e8c682c5450b35340e10782110b35340621983ea99ff1654246467d8d2219f267ec0c501a607fa49dc8b3060e24ea67dc067078201f267cc5750b9933de2ce85b499eb142c679c42f088933c606c81fe8a23019c1df807c8a1f023c21883e28a13144428785cc8a0b142428285cc99d3023c1a48ce899df10b403683af068e0e8a673c42d19cd33b603380f7077a01f2675c067085a0edc1d14ce987ee10ac1f14ce7876e1112672c5750b22338e26a830f0b99338626a85cc99bf0f442544cdd842609ba66dc3d1095d336608a817a99af126c2d745ad8b4616b222cc45708b200c266ac2b705e1334e10982970499) (q (ReplayFast.packedGroup 6 0x3ac0a48bc10386040c5c6827714ce05245e080b10206070c61a8409185e00ec6c34b8d8412372a570c977051e18b426682090c462e32533c0f3186925de1478977099908e6681823892ef07340758bdf00a62b844bb8bad1a56069413b8de7065a03c453381b1194d2eb64bb862d0412188c5cf497797be014c078820902a62eb431e8d330c9217e412f8dbf12ee09dc058840917552eb631682091ad614fc2fa8ba581d636fc03c8977175a0eac5d58cef17492f7e3168c510c5a054c0a68b911afa2f1a4bbc0eb1b7e01c401d8ba08c5b03ac13c8dda8bdb08242f682791722188e6df85f58be235dc6bc82628bdb03ac1048ddb04be17d45c8428f851e039c2f68b4b1532039c0ab8b5e8bdb0a3c05c84cd0bda2b3461a8623184234bc61b4623841209e412f864b185a187c0aa814f171a188c5e045ed81c213343168a0b160617b40298ae117be09dc1518d2b015a02c40d4840d0812173419b8af915462c14240846d0ad625da5efc4cd0c5a02e4104825f0c96187c5ef8af0836302bc0d881fe97bf054c551810117bd17b61048c270bda2a8a613cad504f2097c325861f017204045788bdf829a35c4558462d82a20a9c266820904be192c30f80b90296055c5cf8bdf0c4704046b845278ae60a32147c4cd0412149c3118b4b159a09ec12f864f0c0a309c5a58dbd051e2e32311c2090c462a6413d825f0c96193c30f86050c5a05145588c7b838631060818d708c5b2a646e3828f1545188e0a8815702962d7c13d820904be192c30f862c851f00f404a428b851e172414545278a4e188c5668c2782aa30b2311c1510bdb054c5784527899a149c56682090c4601240778c27184231ec2f680b109aa06cc2e48c4119030a9442a8231846208442b64c418412018c0428c4098f70824031808504ee31066b6825f0c9e15f430781c31782053c6164c27865e359a1afc20904f235b41af825e8c4701240778085065a189c13b85ed0162135418681b28a4f1334293862315e12b8602980f1050e069c0564623954603c4199862304ee09e456a8053015a02c40d48b05160610342048af9090211b42b5832f12ed18ee3108d708c7315c42e646238202082412f864b0c3e05343118ab086bf082432586390c2e193c031808506bd149e293815704ee17b40f88279009203c405881a918a20a946548d2f0a2236ec42a4527899a082412f864b0c3e055c5cf81010296188c5ef435f808617ac11781210a4e0d7c29b462d973e2f7c0808623838635c2266c4cd184e320431d8ae118e203b43118b570c5a09ec0c38035029202545e8860114a7040c6f546238c762b846468255188203b4311862f84ee08ca19ac3351b91188e6388c4114a637b45cb814917a232240de8de30be218bc0f484fb09fa321c64580f3085e37bc039803b18f60eec3114def81e60e941d6843f081231ea6f6cc4114a632240808053037a37b46bb825f040208da6f6c0370be2184c3178073024212540f44a5398e2060c0c28b9702922f440818c8914a6000c12f864b1bd7187c09a4a53990e014c52980f3015a02bc14482870812102c63d85cd075a0cd42d8807305d617c41678d5b1a9d37a6086859a9bab0254001825e9ba30bb4196832a8c5b03b45ab827b030e37440de8d790c5932062668c2701da37545708c8116ae09ec0c38035012a375c3004c81990231c26f3c085055a189c32a80031baf35cc0384c8181da375c5cb805102922f446448de30be201c403c803b074a0eac63d8c87190210246f2c3470705378e0818de19ab604d26efc0f3081202c26eec3470709376e10280391bb3097c6cb80709baf017c07681bd010a0614080803700e217c42f985f71b621a1469a863502da04840f4844b09b612a26eac4cd184e18ee638863b01ee321a6e9c5730521374601f82051b9f02546e6cd7b04bd18ee07681bd010a053c5e88061020637346208da50c7635026e6c279040a372e69f825e9acf021413c82050c4d13362668b5704f6039c6b38ae1006a31c40a6815317a22e5c0e18103031202543008d3b8c3e35c2683cd9700e913362668d3b1a0e2e5c6388dcb1882014c1678a5305ba0b640ab8bd115c203ac01b8d4f0c4217dc03983a519120eb463d8c87069a10241c14dcb84aa31c40ab8ae09a77133469d8c70869b0d341a5859a9b27014c144840f016134ee16782dd02a62f445cb815715c203ac01b80711a76353a266c0f114a6359c5708d9304aa31046388c8d0666054c26681a70352372c6448b9700a60a24058840f0ae231ec24082a108da234a266c33300a603c40e680ad015e07fc1448287099a372e2e68dc98b620baa6c9cd9318e137162e98cf69b27359c57080eb1b26054c5cb4d93829a364c5e84db98baa366627485d09b2700dc08081c31b0f01c46c1c5f11adf356c6b84d6782ae31c26aec14f17b1356622281b1088134c66b3838e9a0f054c638469381023572348c0631a611a3e0368d068bc301942f0468d837e3562345c0811b0504d60df8134826706fc09946878102366203ac05f00e901c602f807080ef017c03b407380be01ca03cc05f00f105ae041816a847f018c11f40998102026204ec0810139097e042825e82db020c0b6439180ca0e421c7c065071d0256040809487ab021c1ea438d80ca0e321cac06507290e4e03283928483) (ReplayFast.packedGroup 6 0x13ec20e83ed19422bc465380f7077a10fa177c001181e00045af8627099a00043118af1037a0bbc316825300a203b40428063194e182405680b103061024650803b00e217c42fb86850c6a10740f48ca909f6109c22283b519451826104808500c609dc12f8d6d0c9215f43044a0b9aea07a2316c0f3194d0bbe1778b9e8c470124077800100fa32a41e08ca686bf36c40b64231806a038c6e740018462133450580ed000230245a0820904f6097c3258d7314be30245a082091b6e03b40c5803d14e10006000835f16b600d40c38253037a03b403885f11b62188c5cd814917b2040c0998cd502d50d7e104835f006a2b821afc25301da0bbc59181491666040c3168b4f06be00ec5b08b6d046609dc5e38d6d0776299e29f855686bf2c0c038400180022bac6ae800115d60d7c1278c4b193e34bc64d435f80022d6c0c38aeb03ba05545cd81af193a0d7c6258a671b4a03dc64d4a67820606f45a58c9a86bf087c13f828b0f610006104835f049e2c240198001175a299c01e815517562ebc26dc0f719f500060318209049e2c2400081bd09b62b5413d8dca96d3134423d4b0995c22a6456acb6d169e34bc5b4435f86be2c245d68ad516d52eb654c8ab1007a05245514b6b82aa2eac01e8a6696130d7c1048ae11532299e0a78b3286bf0824031835f09b6299c56ac15501ee00cc67d8ad5007a2eba56acb23008a33b45b044db8206020c0768a9904f6061c26d825e94cf05545d5803d16d10d7e0818209010607740318ae1153205546de8ad5164603dc1af8b4f1b4a33b41db8b6116d62d8c2368a6695c303b40c38a7095ab082407681dd1b7a2da4538c27b1b9d282e2668231141630245a08bf3041209ec073825f0c9635cc0ab8a5f9586094c529c03500e1282e26682310c4e2d6c615815715d6094c0738a0b029a2f62505c03517cd25de2f886439ab631ea266cc01099a31a2208c02f046d0cd66818236851f10b421f428781e23562118c411046231a452f8c0915d603ac1478b9b00a205245ec81c30206054c6158133059e326c16886431896327c19a82870465190e6c18d4c851f30241478c2b1b7e17c46d886239ac617b615982f0851f3024080814d0c862f62118c411010a2eb403182090c4603cc118824f04a62b545618b0900a6189c076828f05a20a8412f8ac302922ac408180531416192c30f8d4f059e0cd414380ad0306136a143c289050e1732168c0f3035a102c057428f95862a8c0c2810101da021426d89768463188c0798bad0412104414780ed04622b0c2fa8b8700a205245de8133037e0b44570827701621024608803b00e217c46bb82f304c508c6311828f175a08c42f6814900a206f40798a5315c209dc05680b1030606ac0d68409081a29c45f0803b054a3592538c0ed02660b3c5fc8a71066a1732570c0ed01e60824031808504be192c3248d730c3e18240388079083a000401d83a50882102409a8be094a7052402880f314a609dc058840917d203b45fc8cb294a7082412f864b14a62fa22f6c1dd01e617b40298ae104ee02b4058840b081a06cc1868c80984f07740ac4c21856e0bca5fcc03b17cf186c0384b039bc217c2566c02f0705188e5d684110c46094c5814623982e0a3c5d682310c4605245e3827704662b325e3c20904be192c5298be68c470bbc5d5428f975a0824208828f15862fcc31681530c462e1a2fac2091b7e18b42fa4acd8c5a3162208c411009203bc5668c0902ae30ac0de8155029e2e6c64e8bd9030a04045a5807c978313f40f48d7f1ae12d2e1de8c2119312b365d68209159a055c5f98155029e2e1c5a58bbd01fe097c0df8d3e959b2eb41048063010a104402480ef0c4e33b403e815507820edc5d78ccd196632fc0c28acc975b133460044118822326a5c8c6851a8910462088c16969709dc13c823317f1104602480ef00de1334313823104120774127807d02aa053c5a5825f04ee02b405884d5036617242088233077e31725a5c64b0c3e2eb257ec46d024108c657e84cd0c4e08c40a480ed037a018c04281551562040c5818b4b1a812e362e785cc969705245588103141601445c68277015a02c40d581ad081a17342e78b4a846308c457ec0ef01e62c0a118c0ed0412018c0428b9115460614080835f15aa014c58184db04be09dc05680b109aa1024206823115f92c1e6b88d9102d92bf657c8aa3160a1204236887a89b706f4325864d0c92187c6a986350c1205b40f484db160e109c6b88afd09122ac25c8c1bd041201240a78bc104be09dc13c80ad0162060c1198b91178e316c0808c590812314c610c04508da04845efcd6f0c252f060de864b0c3e2eb45e0818502020d7c6b88bc71a5e2fa25e0cc4116f92eb60de8bab020235c45f34b4b88522c1a566c04508da0404533c33f0c3304842f4c6190bd1189e266828f04a6093c3138acd184230dc6978c348c4f189c1278db518a232a46978ca68c4f054c129820902ae05345588aa30202189c4bbc2a104bd189e0e18d3e851f13341048085051e03ac4bb8a67169609ec197862694cf25dc14780eb099a0824533815316be2e9613d80351bb1299e4bb828f099a299c0a68ae104f62c8c6be8b3295c308246b6825f0a7e192c6b98ba494cf08245af8b9f04f636fc6cb825e92ef25dc14784cd15c230b43168c2100a6))) (q (ReplayFast.packedGroup 6 0x164c1958db905360a6427885cf03fe060c68a8b7b0a0e069c2e68bb9080604c40308a9f15862af45638abb157e03fc0438209008a11b41a086188807100c287413181d601842af8b8517162e0c5c38b8100760eb41a08085041201cc2f88c110262177a2afc0eb01fe00dc2af8dbf0be634d42fa8c07024211b460645f581d603fc2af83450be9157e01b8c0517fe11a61d6846d0c2a01ca1a2c085006e03fc030855f0ac2300460c8dbf041217c42f985df1a6a0484236846906892dee59d8b13151e2ce467d85f496f3044c17f8b7789e234925bac0ff02062c4a30ac61502412cd60e68609034e142c2838593171a2cb62068442951b13a424645078a0e06a40ff474b859e07341998599029a12340b5848f00da10d40a981570e960a6c14c8a8d16ee2c445bc8a9d04a603ac5968b339b7207fa596c593055e069c0d48b2d171a00e401d8b751b262dea596cca300e12a36167814d0b321234247843500da05ac3a58299053607341998157166a36e427885cf03fe34545468ab782263492546c2af151a069c5df8ab6951b2a345978d3b16592ade0c18599091e123421a85930352173455b8bdd15562eec01b8b33020217cc69a812108da2f5c5dcc34700aa103c1c34ab78b32123c2468435055e2adc01b8d3b17722f540808b330be62f0c2ae85611a1e2f42599c037166601cc20683a5087d2f0e3248d35193a04845e1846d1b262f3269dc2531b7e328e2f88d4b1ad6169416a4ab78b32123c2468435156e2aca5dfc599091e123421a859301d62acc54681a90b9a2ade206843f076a2ada3a5c1cd0666165c19582fd0e952cd617e8599029a123c036848d086a165c191874a966736fc5e9474b866607340ee8bf901be2cbc047856f16661584197874a82d716640a6848d091e054c0ab8333039a0b3c06180c901c203e4078832b09e20bb417e82ff05820afc0b58b3500da2dfc01e8bdb15662fac5df827b03121a2c04a83ad0bfa2f8c6bb8347194600c402d8bc882d705ac5928081173a2e2413d81c3020635c4695861d084619245d582610aba343a0b5c2cf02d603fc5a181c31ae218842fb8a9b1b7e09145ac4cfb8aba15846878b4082d70b3c67d816a9a5701846a0416b807a03fc5768ac50312070c13d816b1b66025267dccbf181633ec13d82091b7e365c12e4cfb848a300a666c05b046d32fe07f81891953070c69d862b02d5329e02d80309947081413e825c994317542e84c9f8a56166a64ec20504f2097a2f3c0dd0196091c00d807c871310c41c44139837e179c09c4c9b83a60c0414c832a99330c046884c9789aa02ac0dc4c8d8a3e14e2645c4cf0a2d32262658478990304240bc4c6988aa11e262ec5db18b70ba467b4389869e0e8a1bfc37f003a0e2262cc0f30161303e15882c68f57131422a847a8f4f115423f479388a611f23c3c45308f51d961358d0c87bf131c1ef84b88e33132438c475b86b211e2398c14109191c660bb84ba8d5f11c42c185a886f3160429b4305860a0de4278878686f30c1426c8083010e12b2182c083010e1abc3c38c690d5e1e1c3b283050ba61eac2ea87930b7a020c0438719093611e423d875b024a12342458d1506f204fc0a4850f02f6303a38cc3050ba61eac2d687190f4e0c8439847a78106021417b85850b511d960418087089212ba357c6af0f4e116c18285bd010e020425c83df07e61d923a4c45509711abe18285d50f26175c3a485bd0106021c0428c370ac61abc2c482f70e62314e0bb8c3588b612ea0fbc3070b9907b60fb81ed01bd144e094847a860b144c18287868eef047c0c84305860a1e4c27385d08a270c143c98c350106021c61584ad095e1ddc26c84490916144c6778478986b020c04384c3099631623cec26b0ad10c163ce8c5b060a1e1c62e874905ea1cc461a85cd0b2230dc357817709e212ea182cc5b0f3a314c3578083010e0c142e6859f18d330ac3bb43058106021c2578083010a162c17b8c370e620c143a44c5398b61e74041808718561ddc2cf85cd010602141848c5298b731a462d86ae98d3317461b874898bb0bd418b873098b7020c04384d3099231663bb8c2b0f0d0bd6041808505e9314e3988c5185660bda3cecc4b0eca15c43d38c410f39312e043808107e531060438085185930de0418081185d30d6041808106121abc617c1e3031d30b629085629857112c257400980c619a43328d331ad200241204c11810e108c3424bf9811203c406f4bf380aa02ba5f4c057046d182607c860897cf0e3c6cf807497c3073c07c8da0978f14a42b34bbd81ce0fbc0208692975f133c0dc4bad80760ea41c78d9f00e52e962a18b62973f012405744ef89de2e6e22d84b896db0744087817896d715d420c4519896a336228ac5190b7a14522fac2530be92d86075825304122e925afc5ff0c9237525a7c5311b852d2e299859a9613134c2e64b0386a60d442cd4af1885a0e8a570c45308f12b5622584a894e30ec41d14a5f80d2075c06f464f80e619366c080968c5b15c42b6462780d236a2311c3ed012d182628581fe8c0b076c19545b589a21732266c4530b690bbe19f838c813707a404b85ff0c610006000809b192d08c630b86008137000460784cd04120bbc13d825f0c9e1814326863501ce021403180010c4e06f40c38ae103d2183c118809b0082) (q (ReplayFast.packedGroup 6 0x7c439381af036a0464264872b0e1a1c5455087108e570adc16447278112022c26781f303691bf606680cf15561a94044808b0dfa07740f88145029a06dc2de8cf7065e1d3a37ec089011606bc35ec1190ca51a96044808b0d7a1a9437e8149028a1c9c39c8cf70b7a16fc0da47278d7a1a9437e814502323454393808901162ac40da84c9099e1cac550872c95631af435280cd019e2aae186832a8dfb1af43528d150e4e1bf4044808b035e05340f9872d156216fc5554ab18112022c0db85bd15572aa467b87389553125c2d64aa3831606145a14aa1892e112c23846bd8d7a2a7c54787390dfa2a462d185aa951f176c67b46bd8dfa0ac40a7814d019e005c013808b0d7a09145478a910592062455c8bf104a208dc5f74a918d7a022400b802715222d1c128823716892a3e547818505912a3e35e8089002e009c04582c903162ce45478251046e2cda54fc0cd019e0caa54ec45b09e2130254cc2970426091a54ac87710ca0d8c42d4a9384b20bc2538c2190436166a42ac20b048d1d8662c830f015d0f6620f8343072a366c1ec475f8696114c1c3474b80c6080c2ef46f5868e29c2376c4230686150c1ca46e9810e108434246e383a60c040bc4689839e037a341c42d08810a9e03482a68c47148429d46158bea037c04583028a0f15bc2b883e28807128433d85fa854f01b424842a381f203c4592429f894a0f4a0b5c27b012a35ec12e41318ac20f5204ec5970b320734167815702a60534246848f086a01b40b58b790bea0a7c04884f116f604c404e8ac3153e2af401e85610546100c14d8abb0412039c13d8dcd01310a8e21a83ed07de2b1430a8abe813b055c0a9814d0b321234247816b039a0ccc5bc829f09e2165c21a806d0bea2dec09882a70386040c6b8861d0c520a8c04e803d0c462a8a04ec1c3020635c430e85ff0122073421a806d0bea0b3c19985070c462a8c5758dc7197e0274176825906560a6c00046238386040c040842301ce34aa283c1cd086a01b42fa83ed0a0e2a8c1f78aa51542185628583af087d141e08181c3010206242838aeb01ce0f3c69545079ae218742ff80e704f60252153c1cd086a01b42fa8ab1156a2a745558aa9007a04040c4856108462acc28582a70a0e0fb41f7843f075e2ab2283c0e7012d0a9e30085fd0c2e1a0c090857f08da14fc6778aac82630b3c0b5829f026207341998599029a1234247843500da17d42cb815316f202442788b7b0ade1364283832b01be13a417c82bf03fe06dc68a85c709aa0a44153827b0dda1bd437486e30896337a153c1ff086a2f645ed82a7087e0e6c12645078b2e0734199843500da17d45bd814d02a60abc14d85070c120a9c5be8bd91a762f42283cb7f17b634ec5e942a781c600d40c182a70c0235cc038807304a60e9467a8bd2854f038c01a8435012e02541f7827b17ae2f6c1d782a688070ccc0a98599029a12340e68b7909e2123c036843509b20cac06f84e905f207fc0db8d1509aa1d7c3b08345889612aa098c2cf02a616640a6848d091e05ac14f84030b2e0734199843500da17d45bc84f116f60e2c28380bf0c2a060c311832b053604c43448b87068a0002098c38b086a2e0c5fd8c0b026236fc1d785f30bfe0a9a344c6890e951e566c080948d131584071838b026209ec6778b5f0a7e1a223a5cc030ac22d82311c2f9039a10d403685f50b2e2dec2b7809109b2054c0ee81f3036e135419180df0886305c60585610a021e52283c0e300be020428386230c0217f430f8d7101fe30445c346238c12060c0718035086a0a9c1d283af012e01cc2f88d5b1ae203fc5c283ef170d141e5c48c1701fe141a201c0e3006a073421a806d0bea0ccc0e181031ae2187431085ff0bee01cc1d282a7006a038c08181c31ae218842fb807104aa094c30e85ff080632fc0c482ed012a0cac13d829b18d5100e5cc8d8517250a9e07180350c12142c21f81830c450a7e3a584030106070c081829f054e03ac283c4231a550a9e14f85970b32053424782cf039a0ccc246843500da05ac2fa84030e96070c0818d710c3a18a415184a316f6054c0ab82a70a0e11ec5fc829b0c4217dc69a84d90b2636e42e781ff0306069c2e68bb910aa00dc56a812090ab2e845cb80eb0076094c038429f859e07341998599029a1234247843500da05ac2fa859708061d2c0e181031ae2187431482a309462dec2b7815302ae0a9c283847b1a6a192430f829f15462c140e685070b2636e42e781ff0306069c2e68bb90c322be2151c1cd02da060c599429f8386020c030806d039a10d45fc829b0bea0ccc0ab84231ad22a4c5718aed0412158412f829f05462152549c435166918660228afc8beb023414c80de854f040c0e18d710c3a18a4324861f010601840e68615030632a40b682ed09460cac14d85f50c322a4c54a820916f62a642b0842304be0a9c6b44b7b9a1e143c563c5710ad1186608181c31ae21874314816d094618842fb808301d634ac30c803b006e2c7c2118ce9164518660758073074a33d230ac1cd09d207fa2facd710c4217dc54d8b251b7e2d62201c74b059e0ccc2cc814d091a05ac247815302ae100c15f85f5053609122fac40305f20bf40e68b790bea2dec27281ff099206da2fac1cd00da10d41918bf88abf0eb4236849c88070b3c0e68b790716) (ReplayFast.packedGroup 6 0x31400a828708121d82553c27f01291aa620580ad00da1aa43b8c771152f142c15346e5874a01b46618aa718091aa666083ad195d180666184091809069e0d385cc8a1b139c222440b955e1dd2056c06d00ce1dd457780ad16010ce60c580e5012d02b6056846500da019c2368bb715ed02b6033806d00d20464069801f18d6180454b80ad158205ec0cb8158815b019c036811918d6180454b8a09074a031400a86e5015e02b455786a9081615d4036806909222b7c3b481650e460c1c2e683390a1a33f2205c06d00ce102c57f46a995be1aa2557c06700d204640ac46e580ce01b40348aaf01fe070c6b8861d1a6a180454b811903060484022804315ee2b4c37281588e7b134c3c346e5818a364c033806d1412008c00a81a9034e173419c87870e7a0e0405586e48c03019c0368069155e03fc3008ac103862f7c61f4601807a019c0368069155e03fc069801f02f634940c181210c26185c6ad86011ae202e4180809504f62ba2635c06d00d21eac24884e501aa1db63b6849b0ef930fe01e8189024130ce30b862a9833062c04d4c17807a03941184a0b941601c2606c27f013108fe101823e8eeb1dd4603c4d9054d301665883ad1989300e11582cc9803035c0628440954f035c0628aa68e7b0a9439e410584a604125ffc24f0d212fee2298c888eeb1dd45f8c4e9054d2d1e01180150b3e0e12553c40708811dd65f7877501aa1e5c1d280d7018a019c3b68499168e1dd406a87970eda126455383a50e8e0ea41d280d7018a111465a4be7874a156a5ecc4d115c12a9e3ba8aa701ae03141d2844517b12f762c282c897b301b403580670042320c57f8be917ba315a5d4c06d00d6320a553caa700da2ea45d34bb7874a1d1a5d4c06d154e2ea45ec8770954f2a9c3ba83a5176e2efc5f38bc317252f9e0358b9917bb09443664bb7954e0eac5db8bb117b3019c0348bad8a160562553c067154e2eb41d28bbf15492eb6034806702b2142c55240078cce19943108d69000e35c23bac4fb0ee92d1e2228b0a8eeb1dd41d280d7018a11145a345958b2a123a573c24f15cd2d1e06a8067175a2c2a3bacb47075616bc3ba4bd58a3e14da3bacb4707561dd41d280d501ae03140358021088a323c5f48c5f04a21b525a3c3a501aa2d1c5d6c49b092a2fbc3be4b4781ae0314036844519811dd61d280d7018a1dd42228bb495bf13443c34775874a03542ad4771874a2efa3a3c023002a0e12118c18b04611d0e2ba80ab08351cee1a183d28dff070c6a146d1844e35e2363c22b0a7908c604b823102411b0e008800317cd1afe1848bd88d3317c4330838c8c130b9c6e24535867e2eb2082c06d00d6019c56f8255187d035600a80211b8a31742e985b305ce035429a8105046e182435b86990892174c2d98bdd17de1c243ba87710d77169428f858d8562163235bc06d00d2123a34cc06b00ce2b8c34ac255188518262e985350b660aa43a084950e7615443a382a90e86177e1138c8c8a6b174c2d9806d00d21b3435d82b10a6a1b0c2a886d10da6147c2d2848f0892163229ac49517de1b1a082c25300ce00540108237049e2b5c5ee8105047a0aa43a3410585521bfa06acdc505ce0a9c2e985b318ba167400a802117e2154411b810501aa093c5fd40d581ae031436686d30da22fe42218c8d17f203540698b470d6e15d42a1832b0a6a0c1c67045358d7e034c03686090d32078c6194105802a008411b83a500da01ac034806700ba2b946478bd5190a31141dd803904aa03ac63f80730d2a1aec36986d1067e14d42f885a50562088c2ef81050b192fee0338ad984a62b625fcc06d0a8633025f8c5d30b3a035c06a80d3018a01b40358067004600542228b0b191e330412986bf0d860ea41528cb50d6e0cac18383850706134467c4bef80da01a4229848e97bb035c062855108892f6e1878c9697b313240bb81b297af174c2d94bd1899217325e6c01107292f0e00a8021046d2efe06b80c5088917862f08240843b16542cc821c97770cfc1d3838c9773080c1204ba189a611e25cbc5290add2e362a3885497170ffc1a483e2970f04040c4816c970b039c6b444b5896a34925bbc31716ed2e0e10a824497030c246704b7d88ba0d5c2cd4b7b896e143a5bcc0ef00f92d8618781b5175e2d7e0848d24951b175436c8727028a2a325a3c22b044a1b425a2c4530b352d0e2ab85b2966f16241654b3586ce2cce2908536960b0d8c29b4afd839a17d21fac09307e92be600c8dac95d7015405a4ac5843e35e2561cadd18da0ea46374abf98ce15846384abd8b4a14942c64a9f8a3e163254ec08f0116132425e4a8d88a62a32547c3690a6d1e3e24b85a88e570224046871105151a96186808901161a9238fc225181d1b6626587868d4b133c0fc81b48d43125c35742e985620b22066c089011a1a943508a9f019a0ba436c8d79043e089414586f8819b2a7c35280cd0d422a7454786b50e3e1e3c15b872a95770c2c55cc089002e0234013823705251c4600b8027046d1a8606686a5025e1c4435085a3056e0b52388c6a505662a7409782f302ca2ac43884a9d811e022c54e4ab18b460b52555c5210a7107f62ee81fd0e4d1cb615982f28e570594179472789d2145a38ac445082d1c36047808b0dfb116c25f40cd8dfa033468a86a5019e0224045832b061a)))) (q (q (ReplayFast.packedGroup 6 0x23b61b486c70a6e147c47649d390de273c11389d29be7112c4638df19b9e337a463c8c71a9e243c6f7c71f10d522964b68d4f114937b61b48b329bd7036c21f4de781b6110a6f1c2a5054221326f0c43307cd376e22e859a9a6b34d433148c7919215e44634dd9855220626eac3d1095b12b46e7c4d91b51373614e888498970aa440f46f387a2312c6d484d90952162c13c82c68b6f0b9c2db46f18de222ac154881a8de30a94150884e897b05dc26483090a0613fc0ee84d9036a1bcc37884bc9b9710cc1f24dc989b217422f4c44b092a0d84237427d85920b1c110827d095e04042f48be4977f13c45df4dc792521254485497392e6126c4b04715922a126448240d18112023c06180d10e29370e045802704e1347e07c8d1e9b830f9c6dfc4331b5136f61848dbb006205cc1384dbb857e0b040184d37811602240db4121824234dc0f44db786920f926dac4cd088936ce2698ae09a87350c06f4dad981e0c8448d4dab892a3562634c4c518d136a62e985d09b4304643c34d978456089c40d4d9384563646113882084e30c0c14c82709b0f08ac40c4d8380b20e0a6bfc22511111d1e07687469afb277c6a788d09af7233c62988169adf08ac6a64897922e353c44b4d6d8456089c4084d6786aa122a68fc4d51a3d358e1b483671339357602d83849ab3112c2374d53892e248a6a7c22b1555353611288769a8b24a46a088e69a8702840f781b49a8308ac607472f89920c243974d3f892e1abe08f86ae9a77014c0574cfd892e1f4267dc369023e33e6164858b08e5338607980ae99bb02441494ccb81220a52662c34f08620f9265fc42b088932ee047847908f60d246d54cb1805a0faa3aec0230eb932a607b807c9947058c6284c97892e16ba64ac43b01bd07ae0f580de99170d645994c898bae1742257c4af0ac532160a08490990304f40184c7f8552224a635c1d1021e05ea632c0f908892f765ee85aa98af2df41f5419383c6064a629c5211759312e29285629893117c2cd41178286117c08b4c41803a08da61fc39b16e5306602d8294981b089c29e413980c204e2603c495092e1fe2602c495092e2702600c23705291d4e0118752831b078c0c64bff839207fa5fcc1e30a05282e0748a0a96c3133c5b04bc183822f02553c0ed154d1d2e072874a82d7039c0b54bf788b61cc25bbc1d516ed2e160408b8497db03a40f447758ae61dd25f2c101187d2f7e01f8c0c968b167c5a24b2d81e62cb25e7c1f319151c9e2ea8726978b040c654468b806a1a2a5e1c1d50dc90ce601e83388e8713543a1476181e61d825dfc4c918a51a1e0718686976f150c18244b583aa12d25bcc5d919ed1d9e0248b788a33075428c42d180a20b423a2c29719b91bc6378874501611d8e1c184788e8b006c00e827101ba0f922f0c5430bc112be2c384ae8e5f05dc379c4bb0b320c0a378c0c9019609c401783e48dc316ec2e8428198960a0217bc20b04890a0614087630aea15c4378879f054a1d140418087010a158c2c482f7062e1cba140c2810dc215cc2ba8c410ecd0a06042808104560a02370c6e10ae231043794bad844e14e25d4c02b003208da5cfc20b0491141e283856885c7166417146c3867e0e422f0c6c30bc12dce22d84f109152d9e2788c3496cb015c096462386d2188a5b1c4cb08f5274e64685390a42274a5a3c9a5023e1fd2598c36906ce216225ac11509692c0602483c116f12bde0778b9e95df07546404ae98b360d34569c52d00612ad60e9830105320b74087832b1a4a116c5bb848a955b2ab411282270f952ab63d8822b0f851dd6135828c8c0316842d5405d8a860902011c069074a1dd402e860100460eac5f58bbf00d2180402e877500460eac0338beb0232301c5d68bec804701a40338119156a0e9c5598aad00460a9c034806702322eb2560c4d503712a9e0c58aa6952f134423f4a67832e02ba3b6c19702f51d2e01e8c188e8f080c5ff46e99a660902372c4b702f51aa60df86e48c031dd402e806b0d520eac3008c8f1b7e094c2f88d4b1786317c1018bf9048118063a387750d5203fc60384e9074a01741d583a90eea046465d86e90c0201743ba8037075601ac64a8b73199602041a18dbf0be21d2c5e18c648e8f0e9406b80c5088a1aa402e83a907560e9465a8bef0e8d1aa602e87750232019c35483a714ce2bec5f88023874a008c00a876d17de0e02533c7750d5204645578a97074a035c062843f0edb2b7c06a876d092a12643cb46a98eea046403480670d5205623b8c5d50a351b960768d2a8d53019c3b88b0a8c03035c0628dc0881706fc143c0ff1ae102b60e38d7080bb0e943548b4708161dd4056806d00ba18041438ba904a636fc2f88d4b1786315c1018a670481180603683a501ae031400a860119861b9421f87610a111ba6011801507ee33a411ac7ab0701017611a80eb006e0e94036805d175236fc2f985ff17862d9401180150dd20fb41c1405d8232035c0628023002a0174082c43f0db20e0202ec05d1786041202ec3f707da03ac01b80710be217cc2ff8bc30dd233d402e46e980da008404b80990312303413b827b17ee3264624405d80da01745b38b63038e1ba211ac0eb006e01b41d2806b00d200540108bcf04a62f9403885f30bfe0a1c5988c0107da026413b827f046a2f12143cb4701ae) (q (ReplayFast.packedGroup 6 0x37a62d585810a71377e2e884f11b9b10cc1f14dc789be05b4314867e9b87117c247491b89e2246a6decbe1085a122a6afc1c9011603e46af41a78352069a6d9c48314e136b60cd817a8c17017c30546b9811a022414586b889df00dc080818501d205b427780729b57071c1434d91884a2eea6c3c41f06860e32327c101037a05b2139c3ad07de193a10dc27304de086c2b34bed89fa07045f64d7d821e2f0a234c03708d135ee19b83310b993536079842b07fa02bc00e83e28f3b14a43a04713823e0ba2249c06d00d2116c27884928d9b1c4c3664797856e0b4a389c7130f2d1d062b9879c8e271d0418c8a910e2535162a7806d00d216523a0c2a90e811e5e06a8796954f00f455348d38156234a45fc4c9117d144e26985128eeb0c1c3ba4bdf81ce2f7a5b5c4c316d505d62648174882b176405341b181e606c2003c061000d08c601e8230882710542e384129a63150c698805c9a8719042fb8c9580e2000c12046ff81061bfa645c04d1a312a362658a8c91fb13a428a4835906a23f2640c11f0ca50e0602c8380906b0aa441a4c5b863a0c6c06f4bcf813e0a52474c7450a9d233607780b0897f132425f44ef8c5217ca239c44b08e512fe46684bf09de075406f47158e2a23a23acc1c91a491d4e3a98023092e1d625b5c4e518692d8612b85ec95a3022c0468302918b023c568417582ea231257ac0c71bd52b4e0e98d2495a30d240184ab587c610cc248492d925a250424c894e925b125c49649ef82b201a464049eb853209d2481c35507c51c5638a849b1205279669089e18536091a4e7c19703360582482c435074505c60b884ba9207240c48284971215261e488859a930b00dc039497f81fe06fc695490992122b441298c3c92e70acc549492d893624fa488c2bb1221249e02a8dde91cf2304473849511a9246e22d88cc92230af4018443f885e10fa484c255049e2b72476caf504a631e2474cdc712392396472896912f212544c348e592e6126424b896491bb0b0c1a648d7821637a20f5c1ef03d5234e26a8b6a919b132425c48c985660ac447941118b36044424748c7813e06d20f6c1ed01be027c5b048c588c612ea461c30f013e0a422b1c2570ac522fe0bb84be8ac70f342b1416b808205aa44bc369112d22c60f98726914b17642748bce9133176462d489786ce267a3c1c36906ce26523b7ca9112451bce269847a8a57166c271c52b15a5004e68a8012897b016c11c401389c6004c25e83211245004e00984e3192e1bcc19089168de7233c6a68c0e8027138c18b80130b1b23ac14ec98d053a223a271c31709c61dbc5df86f30f06239446b852108960c8444c85a30b191e0e37982a51a9e26123b7c6f300260c846a246f389c6325c00983210de6227c6c88c0e8de7004c18b8d4f054a2642363c4f70ba1138e27183211522225c48d4659825e1832271c01311aa353c4f2443786d20d9c4cb4013864210dc00984e31245188e26982b10bd3368416444e3886e004c25ec8e11afe303a21bc013086e239411584bd0626303c49344bd802610dc4c282a511c910de00985211a9e2eb440d4365844e361a1adc163036509f624a84fe84e3089c60740a785ce33da009cc5d0026029c11482a504e222f2114c8ad05422142053c0a7054a08a4138c2a91b52136427f84951a2a205a114c8bf0a422eb440940a7843a345445880a7114d0876115816f858e162429c40a791462cd445640138026029c119832317ae15442e98cf7011613541908309049605bc06b843709ee0e6413e848b0292053c0a68ab508ba08740dc83c500aa36f20b7cbd702de05dc04585d30b3a2e0417f8c5701aa09c411480df081e0efc0f780fa84e305bc04584d5061208a41ad8614814f174c00984d506122f5c67b8bbf06ca09c42cc82bf0582123c03683b5072e0ec468784130112029c018427189aa0c246e182710606008414c832504fa350a1b2c149029a06ca1adc0a1082509f627b8399092108a621b8c9480273174009422184560b1a009c3210442004c474892d181e089444640138442004c3798321118e23141148d15177e275a114c3d11baa0fc41f9808306b20d941ad8db3119e1dbc48b82b104f9088600986f306420884484822906c61b1c68a88d2845323246a089108443004c190822104520d8c59942218de6004c1108d4f116d08a6110890d1a82230a110cc8b1b65004e379859d0ba60c243118013139e26fc1b084951ab222944f540138c4612f419085e9119a2efc24a8785124223643c189c90562303c1b082c90452088428184ff08de0fc408e81e10842138c22686590025233619088c7917a241c607822510bd17a622588c70bd223164878def1189231e6f88998897b259c4638495097a25f2311c59d0642174c18488cd0c4623b44528dcd11b923b61908b351bda23b2311c59d064223342e983090c4625fc452c4c90aee1732311c8a50c462efc45448cd919a358c6d589099212350445f48cd919a23b41b489d387a20fc2476c8b51a822402466c49506ce3562463c96d0bd2259a311c22b0c451bce62e859d0642174c1848bd70aa215dc2e684d309921bcc47688c7119a353c4eb48ed93de22142ef89ea918f231c6f68881055225f2379c8ed0de621ec4f082271b591bce6be88c70de635ea476cdf313a623b447482a51315) (ReplayFast.packedGroup 6 0x2cac58b8a8b1a5e2c926dbc3f71b6d39e625b8d0e95830c245604e77829e39d65458e7387562c9a738c01d09b539be0a78b1c9cdb150c19f8427072939ae10282790e5a097217dc2fb061e34421d4ccb507522c2a734c983092e25d2733c4830429399607481e68fd3125c08f87e89cc325e408f87ec9157229c45584971165397e09f815c82e313240b84a6b97560fbc5924a25828e28945354e55803a0e8a722c05b070d390e028812c9c3f01542cf8e1e9c8301640964e1f86923952700c22710c528960908a249b1f04845444d81941e35fe09089fa9a7b0ff46624d0d8b3a0bac5364cfd83a63432671c90307c6127c2cd44b183aa12c40be4c65843e1dd2603cd6d10a12f9e027807c96ef006c01783849563078c68e4a69823e0b22520c089011a374a518c57519c5285e047808d172d273e68b86b491e7061c0f448f18a7e0e52345c5290a95127e017802d05851046092813d02b90dc627885d082370ad408d82c8839736043434121823216440e583710242057453683b9091d0b561cc848e824304841b881cb0b3a164472f848e824304840ab82d5039616745088a2f006e03fc075841086e3398c09081cb1b720dc4543441180e617c46ad8137059e0ccc17543718b221234247843518c90b560e58db9024216441d2848f091a10d416a8c65150d08c607f813683df16742ad8a6c839704840a68a6d05aa04840a68a690242072c0f8814d14da36e40f7846d04620eec53141ef8242072c0fd814d0296281401b81411c8636f40f78233180e29020f7c32d04ee0a6c0758a4d00e6094c69e41cb8282390c090814d039629a4090814d029629b450282d503de10440758183024205340a58a05006e11a4039800f020217cc2fb8a310c6e19744e78371093e285c719868a8823167453183bb0ab50b562ce8be683df04840f7814d1b7211b45368a6914c636f41dd8d8e839704840a681cb1b7207fc07c8a6883fb016c20883848243046409088f303fa056470f81610b3a0bac2dc82d50ba123866cb8d7f11c10b560878b7683fb23cc0fe812111e20b546dc811f156239141138e409563167427d84971c8a28e611387c885ab04640ac82b1023e11b40978a3909f6391416a85810a7528e6158811f023205640978ab10b3a36e440448f3823204840a0815883fb23c4090811902b204f42ce816105d6047c23681fc8b13162416341fd8b8616742cf859103fa0c5c38a8cfd1c3e2ddc2458e51147220bc49186d111e533f667e87d491e30464090815902c216742cf8e0102820bac4158917044e0c5c6bc88f09c0304640908161152216742cf887d13c6089c16782eb062e35e44a84c07980e167c73088169adf16742aa4c078b3e35ba51bce0100e51fce07480728243048423687f314ee33b454347f3824211b42c88e6307720efc6a88a62846316742cf811f180e202424c87f2824316742c88121146e28ec0a7848f0772156a090c1210462053c5368a690782398a118c591091e123473287671cc628745438a2f01ca03dc21f80ff07da08c2732c3b9076e2a1a731c59d0ab528b60268237041a08cc2e285c10ece0a4250ac6610ce904862e185b909f6146c7318121147634bc51a412181ee39946d2876700fa290450a8033029e03940c581211459398e2e185b90a3613ec2ce80431cc639943b3855b14da28740a780e5031604845174e65874a0f0424e8a6d0cea053c6ad840b145d398e2ce8a3b0782156a730c227119d397e1cd85549cbb367c6c34e5b87fa03cc21584409cb313642804e5783f2145a542c4d909151d2e0e0874a8fe7268c08f87f2947328e427e8a849cab0ffc1c34e5388122fca728c3af076a29da722c59d1c8a2032727c11f0ff1391e404811f13b936f672386b70b2236f406f4e4d93c630144fa4e4989323922725c9b7180a2692724c49b13b5391e2c881cf03961232722c59f0ffe125c4024e438b26171472146b78b221ada721cad10199390608f87c09c7f15cc71ec5290ad138ee0848bc299ab335412b828c9c73167c1878b089c6f0a5c2a743eb86aa12cc1f54e3595de12e2719c22b1bd10b862cd854f042a0b82718c2671a192b3600d8acc85c30a6c1708244816b014405a422f845e1e1a623c2271bd12b9e22d890295b7311c5738ada988f094c12a8c469c5b03ac7164e2f8552205a716c0ed159d38ae02f80eb1b45082e1058be89c53380c12a8d3c9c4f114c0a0848e824303fc0df81209c4b171c2e58290919b01244664c5980a63162711c1490f0d388622987308bdf1b64265822f80b211e2002c27f0022001431e85ff0bde2f7c117852306ba14da23fc4d308fd387e2e285c30365178621385e09c3b038c03a47978b4a08f43cb4e1b884e0cfc1d38d309c33089c112889a9c2f013411c46f98f4a08ac37c4e038072380a70ac03900e5384e1298d429c2300a41c14e0f806a0252706cd0317d1382e18681b49c1329c41374e07894605ea702ca711a2134f669e82ac9c0709540384e018bee197424e438f8686107c1c74dff806a01ca6dbc42b1b6d37f6265851a9bf700646fd4b3b810a020c59d4dfb805a0e0a46ec02f005a23722ecc5d90a350a5e10982970489277e4f889df092e27da6fcc3b700f937de00580110d2137d6229848c9be710a427f42d780c2018c16b4def898a2d9a6f5c14102bd))) (q (ReplayFast.packedGroup 6 0x21fa209c25705e10f5e6dc85a3123e0c64154897a85ef10ac1fe83e68547023c219868881b303645a9827916b9098e0ea8d2484bb14a42a9424d8a5e376a0e6c103160d04e62b9826b0ad904de184859f161104c60848dac81b309fc13d8c4e80170d040984009882615d468784c70835000e004800b0006056202ec5b305d5000e151800280230324122400980162a2c02e8b1904a600445908487164e03642f88b2b164a000c07080c50186002c5458009142601e470180710c0e2c5c019839f1a310366592867d00222c842448b29164e000c07c8b15038213f421484e08023017458c800b1516094c06c85f10cc2352c26d8543048200441c840d980162a2c02e8b1904a6000c0708b27075601e202ec0030192284c0a0805d1642121c5c1405d8282000c07080c900162a2c02e85f11c063a0202ec14100060384064800b1516198458e8e7705ee2c5c701824d0a7e109c1c94003964a1784590800b151604dc58c82530272000c29f8cef163e00ec02e8dd70ce1017628385e1164210b4001853f07460cf412e8b2301b201b42fa8b1b0ac210746ce83d48007097459185e1164210b406c806d0a0e000c2fa8b1b0ac204dc58c8209083a002c5458253001235ac31e86490cde098c176844107da0f5c251816700b9000e12e8b23010e000c09b8b1902720974591808700162a2c20e85e1164210b412981cd165614fc3038b268007107409b8b1900162a2c129813900be1a440018d568a0f17843208b2084bb1784590842d00da002c54581371632094c06c85f516362cac1da83890a7e179c6b58b1f1a9600ec2f8825d1ce110762f08b21164a10742118b230c820e2220ec0d90bc22c8403684231646358420e85068c1710ac2f345e180162a2c73981371632002c54582530272178209bc29b00d6002c54580d9164a3584591860b164204dc12a8b171b0a2c72305cb2500d6036421680df00522cac2a383b515e104de0058a8b1ce604e4595800b151604dc2f880788bcf0eec61344db801639d2124ce5d00e9002e0058b2a820b01f42f38e5480172c940058e6f078203dc03e801d1a720412005c139078239bc5888e83162a38a45948429037e2c8426d801b009e001c58f8e6d067e2c641ca853f0492002a12ec3ad164d09362f88d770192215458b80e101b20b6c1268cd30402097458d460787560eb45908b1f085a1bd2082c1051631075e21383a7067e368a09bcd770536075c58d8561026e2c845c68c9d162d075e21181d715310f662b9829483af198429f854703ae2c8209bc29b068619846bb84230ac2327458b88f110a901766928b12801304dc5908427026e2c843038b190a862f34594805d0c1604f4588801f004a39ec00481bf162a2f84592405d8c0e2c6409b8b2100ba150c14c8b1b1cf635ac59286450cd61bb47368b2319d22c7a02ec05d16262f3459484b71646128c3038b19026e2c842a183d90ac20a6458d460b803e009406c80e101be10bc5924009801237dc1ca405d827204dc59084270c0e2c642a1813d1622070c04180610c1e1844699866b1cf60172303c02b053639fc12241d786860e5209bc1d71516182c29f8137059e04f4588802d142619a458c8b1d0c7602e40e381bf03862ca458a8b13086a0ccc089811519362c6c10482530482352c2f8860700f118ee3348b19027a2c440eb8a8b0c1614fc07e813904a618ec6a146699d0a182a0ebc60b073604f40eb845f0919141e2fa85068c1700b4305866907452f3622f813d16eb13642464137826e182e2168b24826f00643348b25026e32a45454137827200b433483a30a7e04dc3108e1316e904de09e8b1101fa04da124c2cf049101765e6805c8c0f0e943478b2a839b181c305853f00760732738c25300ed39ae07580729c532c9c67681d716422c7c19f83a7163a3a0c58a80ed029e2c440df84271b47001c1c641d783ae007459584db1649075e48281d716eb3a1458c41d7964a1224082ce83162a2c440df8e890209073658f86f5165503660e68a8b1d062c5407681db165210a406c808303a62c4a06cc1cd1516036458c80630376368c3108e6f1622075c0e98b7483af06ec6b841cd839a075c0e98b1516222dd47148621026938a60ed8b2903a6073458a80e908522c4c04180d91632018c0dd8da29ba329c413a4c2787ee110209cc0ed01d62c547418a8a81b3075c06c8c27039a2c5206cce8302b60b6c0ed80d9048a3a1c09f84908017001c09c808500162c6c1ca853f153134c61a083d48a1b2c0c1d1450781ba0324213842908462c945908b2916460e7c1cd8d310a5214342834d318736343c2728cf284bb09e47148dd104b919a65928641876a2caa082c0f71a620414590842d0c8219a429f8ceb1ce22caa320c0670c7a190432486211ae2040c5ba8da503a617d458b8e6b163519a65dc8da5162d041669880f70a86109c33486ed1cda0e545918b1f067a10ac1fb804f020919a633386690c4234cc6b8800d048134c61d283b7077a2c8458f833f084e39b46988667001a18ea744ce8907822caa744c0f71b4a093c58b4d398772151c2f383a2848734e41214ca7869a329a743ce8700363a2403e4e8781963a1c744c3b916553a1e01783a31d0b151c5954e8382ae2c72740c2f7162d0fae21983ea9cff0b6c58e4e7d87662f9a73dc24f04a6) (q (ReplayFast.packedGroup 6 0x165467f47d78fae30ea008c01100f91f5e27e8cce8fa3013c1c347cf88b612323dbc1af037213245694797810a35a23adc82f106e125c41546978c7a366c6c344b1896a2bbc258847a8bd32524368886283c3078418787d70bd2203445387c88bd32f843eb81e1060e1a5c4ac85cb190217a44ee46979a2e1d6a2f4c2b30bd107863ad87b71a2e1f3c18785bf0b8a172c18381e11072029c3e887970d2e1eca3e8cc4b0f791e5e158844b0fa21f6c3cb8bac8fb7229c40547d18f8a169454f87c28f9f2ca418785bf060e07843e887db10061efc05387970f9d1f462df85c50b960c1c0f0883916521f444a689d910e616fc053879712251f764eb88a710e51f463ad8b29060e320415488408f6f2ca45f0830f0b7e17142e5830703c220e43db8953100232044ea47b78b7e17142e588390f6e1f744a7811f014e232416447b78b7e1fa440380a70fa21e5c3e0475b8eb62ca418585bf0b8a172c183830f03c21f5c4c0883912e224d464087e68eb70c2c3eb87b70fca25e422981e1131e172c4c6875b17a91f962df85c50b960c2c183830f0fae07843db87e510721fa449947e58fda20e43f247b788960c2c18781e1060e16fc49d88ef19021eda477c939014e23bc35d893692770c2c3eb827712760c3c3f487ec907316cc053845315c22c9c41c88dd0762241241cc45312ad1a6e2258165068a11c427e8d1c83c307845f085cb1072194c08c811f0f0e21d42e5830b03c21a6c41c8c2f05660b2408c811f0f0e2d72617c165185d255e10b8e23091920e6183830b12ae24dc453883892af2f841838ca91087210c45389569953345c0f0469b96520c2c34d8bcd909a229c4be469b97c22ca40f08d17055221fa0f0c30b061e2f843db81e105521f020f0c30b061e1f5c3db8bcd0b7e172c1858307061e1edc69182a90f6a0acc0f04697914e1f4a0f0c7b90d361a5c3e181e1059236843de47b78f6e229c3f54c8b868e313e36383a28faf1f5c5ee4c3588a61e1c713891f068e11e2613c3cd178d244648880310a622d124edc0171c211fa60b2872c8faf1f5c5f0830f0616276c3f485ae93b7276c08c8c2693b70c2c3eb8975188e212a3ebc7d702322f8459485cb0f0e30d408f8875185e05944eb8c4710e521d64ed88a710e930d618785cb02321e1c61a87bd061e312e45387fe986b2f8418787d7192e1f043688804985f35e4628821f04ae0a2c0488c2e984f172c3c347d78b5e172c1858307061e1f5c5f081190f0e309c154883e984f125c08f87dc8faf04643eb811f0f0e24ca60fc16510e52f862df8d98979f02241454bcd85521f225d6c8a70fbd2e36016801d02592e1e2c18cde9703155456d4b37802a007c0338b368b2b24142ca4b6d868e389a5aec97516a7229c4254b31966218ca59dc50f1206123a59bc12d02b92cc630f8c7a94a7038c5294b2b874a01d2594c5bf06e12c7e22d84f1163d2c9e10b8e23091d2c963c38b2397de247a590cbf305152c7e61a8b1d96da12322ccc5930b32374248fc125025600c2479c1bd11e5233e29488ce8ddb1bb448f44ef837a13ba208c03b08212c6e0df8e6496330214715473b861a2f3a31ec41f0e7517762ee863c8a9b14a42a64b1781c637fa58ac0351c39193e0c2864e8c77175431d45e7834a179a303c1950c0d17be0408b3a83a3114c2f7418183a20602589c0f31ca52c460338c8a897f116c25f4b09869e359a583c233046e08347124b0581e22fca57fc3af051d2bc65c38c3317c9299e0788a669597015c68c48f381ca23ca564c27b1c1d2a660e985f487532a641d483ab074e2bea54cccc1195e0eb457f4a978536092a54ac5ab0b02161429b82c906b2046423e4a8b892e13fa50ac5a90b022c12509c5a10b511d2627884c516e633143a44a0b90aa085a48fc91f002525ee2638b66923f15d45c048f182560dec23e48e782ca12aa1adc11906b518f62678e5689e708445f4411b84563232002c24f0406018c01f80810c7a00142ff85e3023636ba0b8c4f302e1233e5e3856f0ae61d12296c5290a5a09d2457c4d108f122ae24f8b028a37133c28d485588a61e1c23c805907060d1c0a4848e8ddb15c45c04691844e14f42368b3717591a2634486910dda125c27d8855115622bc18c889e915f1a2434886ed092e208415882c7044e23aa453c22702dd104e209856890ab1a4424b86890dda0aa4410481189e22fda376c6ed0aa2317445182a910251bb662e86ed189622ba376c6ed055220746e282e7101e0ac428f86fd8a6e1bd623682c887bf13c422d83de8ddb317445685df10211a4671788a718ba233c46a8c47102d1a2627d83a5092a126c4738c5d1c5e229a33bc1bf03d119a60df8d648c7713ac2e8400b8846002a26fc4df0c7621aa322c29b0c0919060df8a0a8c772a5426f836110bd137e5988a948177127433a86770cc218cc1c680bf017607a2227c42509fa0e3450a849c889b108427e84de88230eb45f68d750fe50a7e080846883cb108414f41e1892a0d9c29e846f0a0637cc111822d089a113c0f281e11a8d08561cb84530b3e0dec1d989110822348410a80308c2338d437e417b821205ea307c05119c1181e08481c902f5179e07885e180a202ba283c50704aa093c56545079592094c60f44e1860212d226dc57304d60c1c149441d86fa2a5a1ebcdb907ae) (ReplayFast.packedGroup 6 0x16840b385a882d32a444e04167980a1ac2010c02102ce26744cc8c5310b1059e010834502ce26843c1825c82cf0d1401081af05f637041ab8ded02d225843ab875507a21674616857b0af209646ea8da9063222dc0b1816502ce0c6c26c830b0fde12a41708449087a268c5c18aab0a021d1c64341699bda1d443aa83d1185a15ec12d8dd51b52059c0b484d9095211441f8836b055617943cb4357868a00844d48d6308962184348846e868b00840d789a5137e26bc2258df085f7251c4a18ded127d06be01081af133e26744c98999166636e464b8436835f00840d789a1127e1d544d48751134a0bec4b089a113520f446448db91bc210f42ad8cc885f70f445998c2d06ba0dac12d857b05560bec66d858b05e50bee0b381691a8d097659989b2835f008412e81af06d22ccc54789c50b0216aa0d7c9bf035e2702170c0150c76133c0fa8c5a835f26bc1e8844b19b6337c0b1816509b21fd465089b7092e2a8428183f30232077404881ae84bb251c6f689428043008412e80230b3a36a429484b503aa2adc2cd425d86ae0972137c529068a136461585d1079a275212ec25d133e264c4cd85a10da90976137802105f606041b4816304ba0454569425d97aa26c45ba8344804309742c882e10ba6139c28e8da9178e2e5c01085731b66344228ec02305c30b841abc55b06ad13a66dc892c86af1a2c2a6850f119d0b86323826f04ba154c1bf82e10b7a0bec1ab84e789661742170c25d0aa60b84224837f0d6e0da460a8bd508de26c44e1849702ca26e445887f685c324fc4a489450b421e3c6dc894084bb09742e382e109ce14a45e3850f0d99139e01182e184ba170c2e384e70a522f1c28782e089cf191c12e826f0aa60dfc27483cd0a1e1c0c1b48c1509ce0da428e816517aa15ba381c9af08962a1425444e98aa60dfc17d835786d20d5c273cbd513610d5e1b48c151966139c25284e902ca0d5a2b7c7f7099e10f465c435786d22f544e187f7099e2a2c4dc425d84ba143c2b785d31b7e0f8c1ab86cd16851b866e784a88d9b1674170456f84ba143c2b7899f13261b542d086cd13351b563c78db9132d15be12e850f0ade1b362ad868a8adf097413783cd0d6e0da41f8451d89d2122a12ec25d172e008c12e8b970c8e2e5c35b826f06d215bc28e853689d325244a285a10f1e13a44a046b7934a27044de85a10f1e1ac66dc89b68c8f267c300899a85f7270430089bc84df26ac30089a684bb095c17d825d0b3a38142b98bc70c8e09bc4d786b1134109be13786b112a624fa358c36917aa17b44a2426f92a6250a12ec2fb04ae097414c826f0a6208642b385c10b35097632381e104b91a7e1b48bd48c8f26544a9893c84bb15cc34f85730c8e17342e78567178e097435b89af13421ac44d846b7887a0dfc27384d70d6e24fc0b28c1c8d6f0da44de89b7092e284a17dc29905f617042b98e088d631e0c5ea44e7997a32cc2528c1485f70a6410d825704d2139c2ce85d30b9a0bec2f687d889cf139c34fc58f0acd139e12b84e70baa1a7a357c44b0566168454f469f8bda24fc4a08c971291139e0f085cc89af26ac44b89c08987166c249c015169d118672789aa8667130c39342a789ce328206bc5730b99035646086890b6501b600a872f0e32099c23040698a521b842b440238aae2f5a010c5290ae623a42b7401597e2035400a875d17e22fbc00a8021004601a418c870280d31d4c2d6406789b2322200ac49317de008400a80670ca60c5c39a4067802a01b401082e50e361df438986b103e22aba00ac06d00420b9400a8bf10d9a019c54887090e0a125c35784d50d3d019e0108bf100da0b9436680670e1e2aa43b44067804200545f883ed09ae07c4366802100d2019c0ac8119062e194c550872280db2fbc153401597de005200fc24f14050056036802100d2019c00f801501ae04b4199815881af01a459b806d804207c403640d3844a35e2036c021062e00845f885d7061a035c069806d00d2019c00f801509261adc2478d250b9a382c59683c5081e1d7a369c4c50f4d0b8e6a585f11ce1031625183e280d7128c0b64021818a0b8c17389dd00421b5430086d28043008400a80c505c608dc4ee82e700d6019c5c049dd80da01ac6a24971861e02ac2ba829485c7277417146a1817201ca171c2eb018b1a8406282a7854e01b4035806912e2046424782e305d21c22062c0d3018a01a4033897102be04a40ff46a197de1a82153c06900ce0a9c08c815c8d4301a40338a92854f3714036806b00d20a9c24782e305d21c6a153c2a70d4213a43664a9382be07cc59b49dd97e203524ecc5290a9d27562dd8566918f095457241f583ea231a4bcc7650b2e1d024b8c06700d2057245ec9bf152622f22ccc2990b312566025807c92af255c0c48187171d255e00181851699254e0b28c50929f10c4573494d8852108c663493b99120caa481c081010e2d02259c4b30866240a48fc4cb0901118e48f847c88c3118c2308030927305546564935821a2d92499c053046d23be104825e919315cc298884184d215a241cc075162a00dc0014807860e09ac6e94105877234e42a3802f020a03241234803818e036c2224801903a205c1b388128fd3313413d8b508fcb14bc298891e8fb72cec6e681410a5e2df42b482fd19c516d62cf85b48b2b))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac15686551ae618fc64a458795e60eac652446f86ce09f629b858708dd019e033827c88e3327c2718470858f2a4441a8db9058d1c1e623875a858f0b1c26eca910b4e16bc1ae88a70eb50b1e1638a910b5e13744918b330e0b0d645ec44dd89361334010435d9aa6245a163ca91058e0d742d787051666229c5ee846d10550d76548874906ba0d643a9879286bb2ccc48789d312410b1e3af8a910b4e34542d585af0b0616142d0871505921b441638043187e1da4383890d0e16245448b89131666088c66f8cdb0af60d7426e81010556351a3b4c49708da2ccc3b7475f952223ec62388248ebb023404482928eab1d9c14a412982520c1c568875516451d5e1838755857e099c1818cfd02f51d4e08c8bdc8ea32dcc1c486b689d713e42754747813e037a139c0e304e501b654e806c83eb0c2c0fa474381c62b220b3c4cf02cd1cd604189028b330bf42cc472f80be355a139c04104e51c9e0e28dc6889b0704226472381f236f22b1c3570ac6234a38dc34d00b20e1a10ec32506460872387c817054a212a384c42f12751c1649189171a7e1f4a381cd9f071d1bd62d185a112551b8606f8a5f09f2123236accc51b6e0f1a368c925092e2462308c61105190a46078829088ab11543d546cd8aea16d2281c59f0a0507ae0f581b88d6f13c45cd46b181920374221469195ea346a308cd3b052107fe06580db03fd05c622d81708437086c2b5445588aa1314308448182ca336a193c32701bd115e0f0829286f308bc1bc437789a2115c23d847906ee2c8a22bc4d108ae06bc591837d09011a2e1468933052107460e8838317f518ee1cd8e2689d3117427442e1861e02ac26a81b484b300e4320416986b2035608c87928043035462e80d502d2008418c890b0562380416340218042191c0b4c9c102d2035631d825917ae155c01085d3014e0354170869105520ba46a0811910261e744308b330bd30d643c9425984b217a40108a8d0c8e345c4dd42599382035454882588bd317a401087f90c8e1fd206ac0d50c77259c45388488a07114c27440d58bd2140c06a85d3014e1a2c31d82e106e21a4461082a902ca2172348c8a7104d1a2e15487b88c77345c4a045038bd2035431d8503137518ee31d80210c8f114c54a463b8bd2035401089430fea26dc0f1863b120e30840b181651bde26ba31dc0210c2b396471045f5819233c2275c4f701bd07b627584ed063607b22f4cd15004117662698a0a88c723741c14357861e0d5a06aca8d0043008418b80d4802b005423145a9802a1f922b7c0151869154e00a89108a570054565451d802a2a6210ac01504290a8e00a82a289c7005427144e9802a14aa273c0151ac112fe00a8ca688e300544c34461802a316a22cc0151abd07ae00a81ea88a3005425f4437802a23120f6c01503d90f7e00a8dba86f3005465d436b802a2ba2179c01515f909be00a85f4843b005430a40df802a037a018c015006106be00a845881ab087413785d301aa06bc3f1811f014e0ba447c41af81aa06bc4b3826f0ba6167401086ed12be0da46068848835f035413788a50fc6105438988f881ab035413782f3035e047c45382e91b8a0b9c41343459b9e1402179c0d506d609ba06ac26f0b3a00842e982f30dda0b842d3837907be0da41a2853d11c20a9406a43df916a3504190890086f309bc2ce80210ba60bcc37682e10b66155c3ce837906d2229c599886086f3229c42c4345854a0de445d42f3914a09be6dc82f304de25a2179c3450552218a12cc321120d06ce2498740804300842788da90366008421b846108a2135c12c42b78aea342a12cc969054e13c44dd82b709ce17442df82f31182131c22d83df097227141e6825918590bce4d582b71216131c5b3816305e6162c237847106b2046419384e90a07345c3fc44e9802a02ac5ed874311a6357c0db42b7898e0ada228c4510042118426381b30b5e139c15bcb67056e058c179446188c2008426bc5d706e11186010846113560a9c2744461886e114423081b3004213a44cf84d713760fc41e6891b08b613c43fc84c117f2058c61084e689d32a442d784e790221c52230c95f12d2096c4b24451854e008221bc9a50366008464087f5099213c45b3816318422fdc48343799b9e13fa12dc36906f21e3a0b3c1f30bb100860108c5d02cd0086010821d934a229c42d402182ce00840d98437043a258c15288b8843b112c12d8451043a228a228c2a50da2204a12dc6e105660f3445e825b0bd910de2ce85d3146210dc64087f0886f16742e98a3106d610dc2258dcf11cd10de2ce8a31035d0dae2e98b4705d2029c483425b84ae15c42b541b39286229c41d41af914e1ee20b4ca910632241a0b3c167134a26ac623885a82cf096c0108169035e059c1a289c515562ccc15986f5089606cc23843578aea02ac149434584ba059a194c3790b550bee5ee846d0b5d059e4e081670b5d0b86154885e84b726d412d8c9707ad096e3c78db9135905a60108169035e15c412d825d138614a45b0856884df23942d7425d8b5e2f742d5846d06f1096e30085e88367087c115846112e223020d7c94909d216ba0b4c9af128605a448381af137a059c00a8571178e0f6c1e685290ad2112c13784a908e235640b1816509b204641ac87f50ba213542df83290bea347c0d941af9382) (q (ReplayFast.packedGroup 6 0x362204cc5f30bfe17c42428c6d01ee2b7402f80f316aa00d404080f9184a038419c8685037e2f2c087809907de31c425b8d7d0302060c3a1830118cd026604c809704f6060c3718c668673038407b80f316aa03e4612848518da077c2f985ff01862934213842318de31c41a78b7b1cf20fb421d833907122e54241854d0a8a235c29541df8bf2195c2f985ff1ae62b7402f8909187a2a9c5ef8daf04fe2e541f78183030e0ab46388bfd03be04245c28bc3085231da242c0f715ba017c0798b55006a020407c8c2501c229342728c6f084e31d41d587f30be217cc2fc86610d0a17fc32b81c1037a06fc63b8bfd1796121461e8daf04fe077c48482ac890b03dc07c8161021e030c242838d067a14aa272c3af01ee2b740798b55006a020407c8c25149a1fdc2448bcb0d52108c63883f719d2139421e46a9837e0d1c07080c30e5e1aa448480fd0ec21fd23fbc0f715ba03e46128c7500be03cc5aa808101c2031c63b84fd085207045c880c10306061c25187f717f918163028da8918b28ac2e646ed8b3a174c37641b7836e095c65141939996064a448c17712f109c6138898f05522242460c32f03ba0872138c9f7063224c41388890917b03a45c848bb991e094c58548b78faa047c48e48b5896e37321c9c2ef0726150c63648b1894a1c9a451cd93100b223c11288ea8453201411448978646037a078c0f11a7508fe127823e800b080c002824f048121de6b68c07044a22b2431c05b10c3015414a485f86660b1a20bc089011e105a42dc4830d1d158e5998aab06b2087c2b1484b8eca165c09c47618906340a144c0530ec23164144850490932b34666483b8192031c19542ff85fe2ada322c6451b51209e14b828a8efb00643be480b96fa0f8a352c6a510a106be0d7847c884b31bc2128c76900b0aa4152881c8fff255c5fa895715462e22148c2910c211ff668184808ff716742e98a30822f0af408b47f580b600c23efc347091d1f4e08f887c8e0f235408f87cc8d4b212c1b388488833106421e45dd8b76172419d456b96d20e0c23e44db8a5e1652240ca7105190f7622e803087b732c4692435b83f214aa199c48106b907b60f6885c83f300bc62041ed83f21a942ee8333062e07b210ec65306b61cb2054c571060e09ac26d80a901460f7404483df043a0f6c2b546158c2a1bd637a8a911b72169c38385ae8ea72f7409085ae8e0b14a471e839b1c6d1bd638283288c2b01a4240c21f1bd101a617d80690c2a1ff424089cb1a7e271c2d585af0b42126c4e6863b0041185617d80691522243a240c06905f61ff45ee8119023e1b644e342fb85f6120430a86f500d21d4c1ae82c71a2e27cc71088110b5613645c389e68ea701a41ae87df058d1bd63a986d88c2b120417d80690dea1f4c5ee811910761f7c3fa81e30c291fd671387870b56143c2e385a1178e27c23efc8050b5e16ac24d85a10fea18ec40547d385f601a43fd81e10eea15cc3e98a911a2e248a3e9c7d319aa1f7a3fdc2fb00d20a94548889a8deb2a34240c06905f636e42408bdd023e191e1548876890301a44028c970ffd0bee17d835d00d21204163898b1c421364408897d170e16aa240c06906ba0bec2cf8bdd02321e1c3d585c70b7a1bd4300898885f70d7403487eb104e25d213ac275052901a6323806906520bec6238bdd023e219217dc2fb0ff501a6240832100d112063238c4710b60ca41b48363107e16ac300858310f621e461f87bd090221ca42dcc4710b60ca41b4864700d215cc41f86010f7a204443c8e3d04ae307c628485b988e191c719832906d2205a42cc4a30a1d01a6623806889db1e74276406980d22a44414406986522f741ac836915220464719835d058e20ac40786d30eea01a430088328fb7126c50a46f58ba21bd45e3417195ee2fcc1e24029805205c23adc59d1bb50f7629783dc8deb10cc3ed4215842a389a0f5cd3703d517a623084138bae1b1a1aec3190b4e36e41ae885b062e208c54885ab0b5e0b242c0875b023217a429b435d90ba36e4623830b062e0d742cf841317ba046418d84530f0e37442e3828c88270c5c2b988590b560acc37a852908250d762d585a306ba16ba42ec31910ba217c7198a91101d217e623885c90470ac4159882290bb0c642d585a310620a8444d485b952220c242cca9111e90d8e1b1802090770c843ec483588a60052413c11f17b9072e0e58a528223117c0884275851a178406482749027031c6f340d9811a022406c46b9811a2f3a06cc0d915b61ae23fcc027005214ca1f0c3e100411fde66c8c6b09191fc64e889ed07a227e23f7cd03169501a6294857300d22f1c287854e8da31b442d747e594e227aa368c6d10b5501a614b80688bab27d440681e3131913b62ea8e3f0ba20994276832a8fc70a642b4c5690ad614bc1f140698c8a01a2368c5a10b461b423ecc4c5163d0c0e181817b03a60c0a2bbc4070aed1e5e3cb8516883332fc20c462d95220d72228ce4b1c9239321f0cccf19720e9c66143dd87ba18b20b8c17107c211423dcc28b052a15cc6e847a79606123a271c4e30a9d1e5e217844089d314a462484e900611e3e5358ba28f07333c65c83ad161d1df601683848b0f161c65543e187c2037a3b4c3a90041124e2b4856b011e124a3afc75f049e2b623afc8c71889195602c83848c7f) (ReplayFast.packedGroup 6 0x5fc0af804b0a8a01f20bfc03f0a1631ca0bdc03b0fe5010601f8041017e2fea020c041007e31cc21c80bf18ea31b404cc3a70041010663a8035012a17845aa809918e2010419c8bca80830264638841f012a00d42f08b55017e31b41f78041067e31d41d3803f09f60bbc34b86630cce128c31b86210cba0dbc63d84a117fa1854084817b063e05fa04cc095006a17845aa8c73071600fc27d809917960734212850b184a065471d8bfc832b2cc4479409998e631d405f8c6d074e00d401f814715ba2c5c2f886611b2231dc28581d91afa309404c8194839b00d463a80bf18da0e9c01f84fb05de199c310865d18f612845fe806902122d920d2c27b18e902fe63980bf18de31d46768add075631cc6768add006a2c4c5aa8059162e17c42fb8d5b0cba0694232812d020e042421d8bca834b31d401f84fb093902fe01f8c73075e2de4201409798e631e4216868e806b00fc01a8b55012e06942678770812f025c636803516aa0694612819b17fa06f401f818309f602fc56e803b01d207a43198d7300e606c61d68c74817f00d45aa819b17fa06ac0c1803f012a02fc21683b7028e2f2c220810309f629341fe840d18e2141463b84a508421c9a05fc03516aa06ac01f8a4d18de02fc2068505028e124205fc09718da31d401a8b55034a30940cd8bfd037a060c01f84fb012a03b40f486330cca364463b842f021e110204bc03516aa0694612819b17fa06f40c1803f012a31cc2048097017e04c66768adc817f31bc27d80e903d218cc31a8d73017e30f470a80f7875631d205fc92708122934141828918ce109458c403598e606c45fe819d0262309407b8add017e31b401f8c750306025401a809718de0eac58b85f30bee17fc31a8bed18ee10bc28e874318cd025e1d78682806b00d40718a4d07da101c04b85050c0631dc31a8bec836304c461280f715ba00d40718091007e133c0c184fb012a058c47981b50c6618c42df8d730bfe2c5c04b83a507da1e5c28d413183e600fa07bcc73017e31b404a83bd028e054429540bf817e038c07280f715b902fe63a818302622f2c05f84e5032b2ff4020803f09f60eb42f38273162e0fb46398c710bee10ac31a88f3184a142c5738b6b0a1e122a05fc13117960d640c1803f09f6065461281b118de0e9c0a38add162e17c42fb86610c6a07a405f8392836306546128131179601040c1803f09f606c41f680970c0618d40f481c103bd06c60ca8c250082060c01f84fb012a06c404b85fd0c0619b431a81e9017e070463b843516f614746388abf1a6106c61f78c73036231c2098c041030604c4333860306b6025c6378c7307da0fbc638850f094606c45fe81c3039906c62168183012a2dec0ca8c77184a104428884408263060c01f84fb0c4218d463d867717fa0654612403f83620e94639854d18da04c401f8183090a0fb41fe8b550082176c2f3cb1701c61932242cc73090a04c201fc13118e6025401f83fd0bc100fe63981b1007e176e0878adc86b7109c5dd403f96aa00fc0848bfd03620e9458b85f11ab6041c1ad403f98e604c421581b1007e2d941d28b55162e17cc2ff8095187a110c1f68bde83bf122463b413198f204c40a38add18e231cc0d883a5076a31bc2ed8c71036231cc1da8c6f083e15346368131028e2b7401d805f010e0e940ef81a5033630945fe80e90fe606f469641df80a200fc6ca813198e215346368c7303620e9404a8bcb18f20ed41e08c7518de2b7401d85e703be361c5aa86670cd6178431085fb07da31ec3f9869717fa309425181c902611a4e56e88ed00ed179e2a68c6d007606c41d2818304e62d540d2819b184a2ff44bb87f28bb7077c5aa454d836231cc1dd8c78801f19846ad838d001e35c22a2c3b918f11066037815e8807156c63c41b1823200fc0d88c7505920ba41578d210e2906c60d8809519e631ca0d8c5a7012a33dc2dd85bd0b7e176c0d8838192b22b720d8cc7718ea0e046368095149a00ec1d68403184a31cc20c880300a206940d8440389fa100c3f943818a8a31bc63a854d15ba0e04639840907ee2d5413d8c708703151463783ab007e02541c0834918e209ec6c38b550cce179c5f98635184a060c5f68c77087e31ca2a6c059012a01f22a2c059007e3772295cbe702bd00fe01f8c7289cb051c56e435b98f62f2a01fc03f087a0d6c2728c71074a31b41a0846515c20b445aa804107de0db432d865f0cc217ec6c38b1718de14461db8adc89cb00fc242c09509090d6e01f809506b61216215844286b70d6c1de8add074a00fc04a8aff18de31d42328c71090a31dc2178442890b0d0c227827b184a179c5aa435b887a00fe04a803f18de10b46da403f97b231d420483f716aa31c401f8339828e0ce201fc3f718e2107c2048b5506b601941f68c79184a2f2c0df80e5012a057c2888c3d007e09fc349443b98f62ff21adcc7517b210241fb8b5518e2054419ccadd04f70eac0efc343083e1a6458b410f878231e207bc15118490386388835a8133062c04c8b94812b025463940998306061c5fe81090dc9025663a848518da03dc56e805f01e62d5401a808101f2309407083ad0fe617c404a8c7708520704342409581c203dc0798b5501f230942428c6d15ba00d41d687f303be17cc2ff809917fa061c3a18095053e319c13b8b9500ae))) (q (ReplayFast.packedGroup 6 0x14610782c2801731cc01e8c7100a631b400584210382021c63a805115ba025c01083a718de339c63a805318da00f46388035172a002c0358bfd010e10840e0805115ba030403884a318d6060463c830903ba2c045d74097807a31c4043805318da002c21081c100a22b7401a8b9508da0d041d283b7089e31ba038c05318da002c63a8035172a11b427e80710cea025c1d2849c812f31d40388675006a2e5401e8c710016014c636842108da13f41a08095089a127433f83a70cde31bc1e9842d1b3901c601e8c71001619f4226406b8202061425286191866193a029c05319da2b7463a805f007a31c400584210382021c27e88bc80a700d45ca818303162c4c5aa400b98ee00f4638800b083e31bc24480c080a3017c1d680e91a5a05ea005c1dd006a05840288c7703b60254639842f04de00f46388c670ac231b404a8c79078234bc61e8c9d0ca219cc6ce800a80a331cc0988c7718ea00f46388087006a2e540748051075631bc244897f1795014601a8b95006e31dc0ed809518e610bc1378c670fe617cc2ff805116aa062c3a140518be235dc0ed8095085e09bc633803d124e09dc55f8261193a35e2020c76716a900f601a803d16aa01ac024804100a231b41ff83b302fd014604b818300820d3c218805117fa014c63b81c5006a2e54080803d16aa31d430c86131b6205b4251807107c5025e01e8b5500d6012404a8096808300f45aa806b00920254020809780e202ba020c05318ee31d46378035172a01445fe8101007a2d540c1804102be31b2035c3cd00d5014e01e8b5500a601c61fe8c7280a710cc01a8b9500a22ff4080803d16aa31d404a807118da014c05980b1119a060c00e8add0c320a7c1f186130172128c1af4053806a2e540388c6d008a10cc0288bfd0202020c01e8b5518ea025413b8097003a012402983e31b962b7461e84a30aba017c1d684ef184a0a8c1328c67040a097c32585e5067e31cc0ca8c6e812f01c46368433006a2e540288bfd020200f45aa8c75012a02bc0c186190c2636c405d8c250352025c1f384a302da02e40e184691796052c56e40bb806a2e5463a805117fa040430c8617017e31ca04bc30f149a173c06b4071807a057c5aa405198e600f45aa83cd07fa01440c1807080a300f45aa83fd079a0144038caf700d72b74075807080a301ac04a803d16aa014463b83fd085631d404783cd032e05d4612809707ca02ec56e80e900e102ee02488cd119200c204bc4fd006a2e5419e8349069e31b4637846d074e02ea035c095007a2d540288c7707fa10ac63a8035172a35345c5850f07c6065c6368c6f067a309423683a7089d01461fe84b703aa22d417b802d003a14bc6928741016100f663a8035172a02540488051184a00f46398c77085601ac5fe84b703aa33a42738c6d08da025c5e580ff182e0fb459d4097896e35f4086818106122ebc358406b80a2309401a8b95031631cc63a8101037a02fc30b8619012e31b43188ce90c5201aa05fc633025d01461e6805103bd026e01a848902b9014663a8035172a02545268051069e026c636846d18e60edc67581c7039a052c5e580e517fa02fc5f240e59a1e14a422c80e5158e09b43ac40e58712023c0158019022a044c24684e91cf1026e04a8e7c80a300d404d8c6d00a231ca04dcc6f18ea03940a58bcb006a2e5404d8c73021f33d463b40e5821e31ca04dcdab1a12364201ec3cd03be00d45ca803d18ea025407281c1031613f404d8c7303d20fb4028863318da19946c88c6f076e071a0e6c035172a31d404a81c707ee31b423683ed08620f340e68c770f9e111427d81df02961d2c61241df95ba038c03841cd894600d45ca8489096e2f2c5fe81c315e1071e2188440832b00fc72d407198e231cc63a8add012a10ac0388443006a2e5401b8095149a0fb41fe83f907ee0fec5aa8c6d075a179c0c1818b031230945fe8d7b17fd01c627d8c75006a2e5456e8037032a01c42fb865d038e157c63641c7812a182c63c419595ba02540ca860b11d9065627d8c75006a2e5401b8c6d075a11b451b417f869208d4287415f87fe02545f980350e7a0ffc1a48055070d05460408035172a03fc0e38d2a821b31ac5608180812f00d45ca8185020231d40868619012e2b72097c035172a04040de862b02da128c07681e918ea33a46368035172a0404060861909fa184c63b866109120d6c637410d806a2e5463980c101d22fb414f8c7718da12246748c6f09460eac27740c183ba00d40ad40bf8c86184a04bcc6d00a30d2467483f70f561f42020cd911a6a186201acc73008202fc6368c75006a2f2c0a38add00970eb40104041808231bc01fc3b518f100d60208c6f017e31b45268035005a042c086810917fa012c01f8add007631cc02889770d25014621683b50d1d00fe028803f02a223f2028c0350096010463783b70041012e086810b005a01046378a4d074a025a01ac0bf18da31d404a8035074a0eb41c04035825e02fc01a803f00a2106456e804b17f604b2028c05117fa31d401f84fb18f61894310867b0bee127423280c102a22b72060c035162e390c5aa405180c205fc63b81c702be00d405f860718d2054456e84a3025a00fc27d805116aa020407184290181057e0bf812f008231bc01f80950a2a057c0258df882ff04bc0208c6f012a) (q (ReplayFast.packedGroup 6 0x6600c81af004a0184713839f08a6167c6818711175212fc41a40619c42389c21a859f0a1900967138141003206bc01284530b3e18341cb87ee803300943048d15037601a471381df068e114c0a081cd0c1a00642cf81af028609c41d7835903c208545a282e502a607142dd8dfd00c22f542ea832e83bf05040d781e108a6167c3c984790b8e1d7414680e514e22c8a0e6c1bb1c4e07845668dfb13b60d1c2b780310b8e21820ddc14108a613342ba8bd916d20df40dd41438ff2166a00cc1af004a0784229859f0f0e050c3c98b450de6171c1bd80190eba140c0e241bb83c21d740d78453091e12341a3890508a6167c0dd8470838f120413a41c58a661fbc24041af838a114c0d78ba0838b06bc15e82bb057200940f084530b3e2f643c9847901c2171c13a41bd846e1ae20d7c1af05760af43958b6d006106be15d81a9803a005c0f08453045e171c4318834822f171c11b875c804b009415d82bd022e06a40478031069e389a0d4c0250b2e15cc2b3411782561eac7138025022e165c229841d0ae6143c2b34117804a0af415d857303c2045c3ae803116da009415d81e10ae6045c3ae81ae82870dd43c94117804a0aec11b4025804a2d14298857303c2114c2cf81410f26345407b801906f608dc3ae84c2804b2d14092852f0a6215cc0f084530b3e03843ae8b228033050c22f81bb022e123400c8321096100660a1845f0376370c1d88319091a2be45d48143022e009400c802b035207542db81bc83830ecc6e141bb805a00940158b230efa00ac00c82370286370c1d885b708be0b542468025005600b459181bb05ca2be401581db037b01040f08575052a1a2c051826e83770af40a1802d003200ac0128b231b8627941cd8384836f094462a417995a6246c0bc41b18e9e273c3cd40ef81de0f120d4c3991b860f7424741a783f239120d2c2970519065e1748828832b0ba4415418588b633620bec45b129e2ad20bdc37f1969041e083859511ad05d614a804d160d05b6203843c8297052c6fd41618ca6210a086c10d105d057e3f1860482bb2b7c424879282a3162429d414b805600941bb877c826302241bb8af6825f35e410f8b61051904563c385bd042d044e2908562821f12642d7410d904a078c3d9404384aa010a07fcb9f104d03de29484da8183036c06040f183a60bfa074c3bf0ea9039622e87a681c70c343db40c181ba1c2205fc2530c7d02ee3c385bd0b6502e601c82e3047d02c671e879d016102ce24f824c8163099430240ad81c61e5441c409b914e221a04ac2e9125101ce358844301b61c22038c2971a520a32035ce19101e08ac4184065955a23840f1887680c32644599898c80930484524400b847a002a022c4d5061e02ac0db8356808703ac64e80391a0d010601f82291bd2010201fc03f1b72238201fc877054a08a40208c97007d0106451816f0b1900fe1948359188e2f7406a8816807b215c453898c806f208c16440358af2224a007c7d719a1002e005800f007e31ca005c04115ba010c63681b1008631b4007800b184a00f46388035172a025463a879308da00dc1f683ef16aa01141478c72808b0fb45bc81f3135603c417d4037806a010c5ca8c6d18ea11b4020815d027a397c01e8c71008a31dc210834115ba00dc0058c2506da196c32f866d0bf60f4c0f28b1709462ff43b68b54808b010404d800e808731cc0078095085a11045268095001e010c5aa842d007a31c4211800b184a00d45ca8405080e01145e58489090e31dc25c844509f614240248bfd033231aa024c101031222c2022c095001e010c5aa803d18e2108c022806b18ed01160208add01c60542021c4090d0501066398ced00163094020814b1795010663a8c6d001e0edc04a8da5187a010401a8b9501fe018401e8c71068201140058c25010e01242f1861d0085012601e8c7106820fbc01a8b9508da0114024822306e5012601a8b950016309432d8d5b008736ac087400f80163094007814b18de2b7407b8035172a00f46388c6f1b0e19ac2fd80eb1309003e637803d18e20d0c20f8bcb001e01cc1ca80710c3a19bc1ea85250c7a361c1d28049006a2e5407f8065010e025455f85411b4a30f402185e3040e02b42538bfc815b019401e8c71010e00d45ca80ff0686010c2f18201083e19bc1ea855d012f0c044f54071807a31c46378bcb001e01cc6c383a50686107c0248035172a03fc032800b184a021c04a8a4d050e08c40568c7b03760b3c63b8bfd1b4a30f4021807107aa19c42f28201040a319c2708c9b05e60a641808c9906620cdc27a817d0f720a140d34071807a29342ae807080e700d45ca80ff007a31c41a1841f149a198c333866f0c420f540568c7b0aba31dc5fe8071957e138418087e480932f2c637803d18e200d45ca8add006e01c40248d8680e32b7407b8c6e80d7002c67a8c24801f00d45ca8bcb007a31c4637841f07da01ac63683ef16aa003c56e8ac3008a0bbc024c6670cd618842fd86a1050d003e01a8b9501fe00f4638841f001630940248af714ce060c5fe8c7503860e9c30c800f0c2501ae63983ed18de002c612809500d62d540388add077a1244285843e80e300f40d28c7080d72f2c639803d18e231bc20f800b184a00d45ca8b13032e2ff40e18ced15ba00dc0758c7500a70eac039800f0be1) (ReplayFast.packedGroup 6 0x8ec14c82810435036e2e9859d016706840d180f6812f0204043808516b61cd468881d3005605e2036cda901c201b404b80db03aa073c0ec873505c22cea04bc0e1012e01b42ce808301021fec06e8de11b9a00b45be80b304c60b6459e40dd8b3a021c040808516b61cd46928ab7096a00ac2cd80dd0ba627ac14080a702bd03760408087010a2d6c06e84350a5a041c18240978dda01b4040808701e202145ad826704d6025c39a40f181c203c4135810e81e3038403680f10bdd043e6f0810e81e303c46df859d1015041e5d2824716ad038618780ab8b3a174c070406d861e16742e980e100da174c08380ab061e16740418087010a04442698e3901ae0a146e08c088223020c04281110262314439441318106021c615411181060214628872480db01fc083806d014a04a40418087010a04443c284af0f3d01b604f80a5064a01b427a8896822301fc05281290ba602ac0418087010a370460482851c720442094c765058206ca088c083010e0214616877918561e22083c5d3020d043e58483e8820f068c187859d01ef0a042e640f58d6603be04180810eed03a638f86d681cb317418b82f50e6d03861408bd0819b185468a80e110ea0334087802081c3325c06686f501c2264c486849b0b5903863ed8021019b169c199885f019a038401286d081c31bd471980e1112a303c113881481c3169c199885f019a038471986150c02039412d88d081cb188c44e40e19c66180447140cd8e0a15cc02040b18b4e0102057c543000902a626382b6806b0d1c6c1402983ea0c5401440159a2a167c2298015015e00d405887d9119202a400c80b3004a033408380b30586050c07b859a819b02a42cf8019002a00d4059802508a615aa058c0af0152167c00c8015006a02cc2b98025142e2f1c29488c90062235c1bb817f022102be00c8035002a167c05980af142e232441a40af8032009400a80350b3e02cc0578b450ae6078422987930ffa041c16140af8a5214c441a80cd0b2902a600d81a8806b00542b98a8d004a114c2cf803509a202a468180d106ed00d668a859f08a600543ba8d03006a13146f783790d6d00d600a826b004a078422980350b7a11ec23c83031b06165c1a48138806b09ac2b986c70ad1008e00a85730032317405880250045005600c81e108a6167c00a8c5d0ba61b346d484f9015e171c01a84d303c21f9419580c90c2100d607080350f25038601281e1002a174c3668da917ae1764191845313b637ec2cf8849159a02bc23b80190b8e2e0c074855701c2138c02a813081c307842448d0502b20bf414840af83c21b340128a0a806b114c00a85d306e2078401286cd0bb237140a4848f0eae2fa422984790b8e07843ae828d106a16641a9875a802b005400c82c7062e038200acd15151a00d418b81b1006a03bc057845302620054072848d064613aa072c13f027a00c419184eb01be0e742454015815e03d4546801501ca04a401285c702da1e1c0a380fa825302bc01a80ef0262078460040e5806a03bc057813103c2114c23c85c718010056057803501de04c41bb802508a6123c6f28453006a03bc057859f08f2005471282fd01c903d601a8317151a114c0ff85f501ea13ac313848c81eb02bc01a80ef02620ddc18b8a8d004a1a440f0859f01ea008409480310282171c71282950b3212fc58183a88283114c3c38479028a1f7a098c1e108a6007411788350b8e3062057c035011203bc0988025025202ba098c089003a015441a4129805a052c41a40af811200d40778377015e03cc0128021026200c40948347073e15643c14129806a0224077813106ee02bc07980310252171c012802103c2167c1d4834d08ee057417e828c82530094010845308f221541a3858681df0094229801b005600bc15f856b0252140c2628750806b0784229859f01de1ff400c8141006a022401284530b3e04c41bb815b0f26005430788ab0ed1056e04483770262167c46e8055160a2c8c4f7414188a6167c3f2403581de009400c859f08ae00d43c98adf028103be2ba80ee81c3114c2cf87e501c1050602d846281c307842eb86cd01c203be012801908a6167c2e3822f08c611e2070c1e108a6167c1468d030d1501766c68294804b13340f084530b3e34540128ae10f2631a42e3812500ba2ae407788350eae03840e340ef8b8e07841cb81f9052a0b44077817080bb0784520802508a60174464801480bb00943c98453072e369c01283970f262b84092845311e200642cf83c505a2201c24f84c2806b0494229859f01c1009622988f11a2a133400c8375004a00d40a085bd0996131423b88c9028637d402e8b050bea073c403832a80bb05640ad83bf00b9050e09e8c6b006210dc42580cc82831e1c092802506ea114c478814111922c920a0c573011a124a01ac141004a0dd422988f103c211dc01a8027022d00d601a81fb0bd100d62b981e1006a0a341348031027a07040ac4141804a15cc2cf8d0a806b15cc11b82111081009622988f10b3e0cd468a84cd08a600642cf8069004a0e641cd83b107662f5c13886b9028203245c18adb006905065f986e105320a2a012cd15099a1d241ba845311e2123c09e8c6b004a018401381bc80c300c41ef8e30804b114c2478d15099a00640f0859f0fca0a342e387871c4605142ee883b1641)))) (q (q (ReplayFast.packedGroup 6 0x2c62e185c50b72170401080b301ba016409088c480e329842ae8042808f02c450380471401017606d80e1074a03042e185c50b72170402e83b51ca2284401d8071118a082c52c8e710be217cc2fc85ff0cae082c52c825301d602dc196862f055902de6ad8149145e082c52c8153147604cc16781bf0b3e35c463d80fd14662d940cd8c9b030628743a18a6080e3038402e83b51b1d0176070805d078e03842ce85910aaa19642ce85550b1e01c4105854e80e3167406085550a7e08cc13b80e1074a17142e080e3144e287c01d80b705d60cb405f8071144502de16782df016e288a071c59d0182155429f80e10b22183411982dd04ee17142ce85c105d60cb40388121017e295a02ec0e1074a03042ce8a09140e284419f8555141e14fc02e89fd029235fa02ecba9046617142cf85c102420e444fd866717d22d94310805d18f6066c4ff40e19cc6008450880b31511037e2cf834907ee0e1a060c0c101b6298a06ec59f075e377206dc05b0b8a167c2e0823303f208dc1c3840900b903062ce8a0514da156c2aa83b50a7e030453240cd8be2198436140c181d602f62138534816f094c1218e7081670eb453b40b1807600e452140ab8046228a052c55b150d023e2e1858f0b2617142ce859f0b820234047870d15a215b45308a810ac21ea43d7877b0e661e2c35787a0813f0054011407b81ce09fc15640738046278c62e864716b901a604480a5025205cc0d940239b72008c26e4017863a217400b8317063615cc03d831900d203044648abb03e2037c1ae80b117d2027c071401780d201ec18b81f101660d7400b83190156171c03940ab863603046a488c308c101ce03480b109ae349403d80ab063207d403940b380d2135c18b81f105c22d7c5ed407b80f607c4034407b80d2005c209807a81632ea41ae4017861a022c01380170112045c0da407b80d2118404f80fb00d20c342eb833b02aa01ec1ae8b07037102ae0f680699b720c6419980b10b5e02cc31684cd08a602ac03440b38666009431640b19b72008418c83330b5e126c3b740238632008c00c80b0804702dc2d78db910220c642d585850b0202cc1d2839b0106321426c8023092e02f412e82a9111102f637e8e68804716bc2d585810b0a02cc0118b531cd1008e1d286470b5616842c285830b0237a4453822d04461b1425482c90a6e0d0425581010046025c1e883cf0cf215fa059c5a70166114205bcdb90b5616842c285810b5e169c4ef88a70dfa21e2059c0210dfa126c43a40ab8b3e340c25e8d1308f9008e01184468143008c3424097804617aa043c02302750216011868c80ff2e7c0d24067810e1f7403382a900fe020c19683a5166a021420a888517ae13b42ab4085810611bc24a887e80ff0cb4042406780fe213404388730106019c44c887e80ff021c041807f044e0d9c29e4087802a0d940b74083810e020c6dc8097002a279c64b89d6812f311c43f8c470b5e125c00a88728107020c04b80a1062e2552050c0831af2221c11389ec812f020c4c082a9110d021e04380830081021e041808711be0a844434087810e0d946f44087910223641128c0f06322482041c0830042021c2e98dc51a460b9c1548873110220b444182b10236206434f8a6910ce1fec3df408798ba2f32042cde31bb222a2041c0150ba6020c45c8d2311b2236c2ef8818810731746f14081844e27e203fc8a713ad01b615389f4808b0464022402380da0a94011807f0b56168418285af010236e4377849709361b9c31d86de810301fc00c8db9004616bc04084970ee6229c36440818f22229c367407f80462a440118db9019a1c5a036c0230b56008c2d1806d05ea01fc18b86fa80ff0c64036c06d0642025a036c02315221c02011c06d01ca1b0403680e500460a8436e406d80da008c152807f186e1bba03fc2a500da008c0778a8d0dcd01b6072806d0d4e008c152869c80470214011808100fe03940778875186e1cfa040c0a100da020c04380b30d5901fe14080ab010a174c2ce84cb03ee028403682f501060204351818f0322077403f40ab814201b4041808101561ab43bb876a816730ac35540ab810a020c04384ac80ff046403f40a1810a174c1b8408580da1acc072874d0106020461b87990322046404286d90efd021603680f480ff132c6fe891f16c62c4c67485170a321cd2036c06d00fe1c7417a83210e6d01fe036807f0dee01b4043808501421eb461687a2814301b40508737056222443d1878d0f3a0c142d28a9f17aa0b24224844b06b2046423f877e8143020c610407f81d201b60728db900da028403f86eb05421b2a03fc07f0ba602ac0418087050204dc0598c2b0e1502ce03f85d300da0a0409b81310dce1c7c36440ab864201fa050c07f061202aa04bc2f50e4101fe6d480b300da025c05b85ef1b7e167403f81db017a13c46e08c571a020284193849e817b025c03680b3016e17bc6df8083010a13c4140856907fa302a05bcdbf0b3a020c0408745047615940ed8e0504de12cc0508b390906153c5db8b3e816701b42ce80b31b52138470240b3812e036c6df85d300da16740c180b7017a020c04080851b5212dc0ea818104c62adc1ed880b165e042426a8639000606645a4840b0c3e18cc0f382a518a21b6a04bc5d300da167404b80b300da020c04380851812) (q (ReplayFast.packedGroup 6 0x25201ec0170079050e00b88b68283005c138413b802e1c1a09cc0171cc104de00b86f88267005c35a4131802e1e6a094c0170f01048600b84a08237005c4654117802e25ba088c0170f91043e00b88088213005c3e64107802e23fa080c017123903fe00b88b281f3005c4a540f7802e228207ac01711ed03ce00b895081e3005c39c40ef802e227a074c0170fd9039600b87e081c7005c42340e1802e21c206fc0171041036e00b88568153005c41b40a5802e1f5204fc01710f9020600b8893002e027c4ae80811af1027e00b809f062e264204fcc7f002f169c04f80170081024e18684d5015501b625c803280530d84010400b81b6002c07080df00170c5c4ad82b30052002c054880d012629a44f1402992b600a440680151902278a014c0330bae020c01487f1002a3724071402992b61e942b98d79043e1cec2f4400b801626342648bbf12b60acc6bc832f03ba0bc410e8279061e23aa005c06d001600a426480a48053132422d80e512b605dc38c88bf112200a46e540e5899207c4186821c8017002c070c0e112b501b627d806c81c72b544f140e1900a35e206ac6bf0065024e4e882ed0306024c06a83cd08a903561f883590d7a1b4a049c9d10066059404983f501c1024e1ac80d50126038600a88ea81ab03540c840138d3625ec019400b8016004a06fc8eb062624bc38f888e8017002c06f88ea80171e740348321062e09c407f892f05d6002c44740df862e0a7206dc98d0552223a06bc4750ca9033643b8851191a214a060c3a9078a0082022cd790ca6087c02240bf854e00ca00fc01f047102a600f80a8817b007c42d40b9803e1d8205bc01f01ad02ce00f84c28163007c38d40ad803e3412055c01f0c71029600f82b68137007c7334097803e3832047c01f11b9023600f8e168107007c518407b803e2c4203bc01f11ad01d600f836a80e3007c5c14067803e2c0a02ec01f0b99016e00f859a80930b34174806a808f131c019403f8dd2025a019c03300ce00fc68a8083074a00cc01f804713ce275c24a80490ff6272421e837f06c232d2024c88105422362023c033114a00fa019c0470082027c0194047802e00ca021c367004100fe6dc8047008600fc0418cd71302019c4be40438086011e4f3806713d20f5c2d540439a2e00fc3f382a90f7d00fe00b8c5d0067026c4f6401f8066048401f801f15120f045414033807e00cc00f859100860ee46a840438066007c2e185c50b7217040aa88c4807f007c2e285c100861d5401f4043945a007a01fc01f0ece007c0198155029e00fc3a985c30b8a06e4021805b008e012202dca2104fe000a021c021003e16742cf859111d623543838367144e013c6ee848e807f00cc0ab801e806707bc00f8a6d0772007c2c88a25091d007e2ce80710066017429f8043007e17142e0801f04661a2c100805b01d629541208d4b0be201dc03c4033806601c6021803f00b6094c52a405b807e2832019c01f1b1600fc106823700b6015c019823304ee28342e085c3083616742cf8a1b14e628a426f83a5015a008e01187d2803f00fc5068043007e295402e8043003e01c401c853f1772352c2f8807b1ce101c601f8a46803f007c50082531479007e12a801e80bb00fc2ce805c808700fc2ce804300bb15545434043807e2834038807b008600fc03a805c80f700fc2ce8077874a029203ac59d00820cb4119853f14f2291c12a803900ee17c42fc86610cae0e3c03d8a7f1c3e286a02ec0710a7e00fc02e8a7880e300fc2a38a86808700fc506803f14f214fc01f858f0b3a152c2ad83a50086017607580bd14e5010e2e285c100860a5470f8a4714fe00e43818076808f16742cf80aa8087016c340403f8b2200fc21680c0807f02c402e859d007e2a2452483b5016e155201fc0b301620e9402e808f008601c41dd8047007e01d405c80bf0be202347388a3c817f19846a580bf147a28fc1298d6a80eb0e9406685f10cc2352c03a83a5017f09545dc80bf0d86293a01fc05d016202cc047804300e20eec02383a5007e084c6aa80b9019a17c43308a650d86298a066c7f300ee28d205cc0f905e500fe1d2803f0be239aa046c3a500ef095403b403f8b8a170414683bb074a198403a803f14b61b0c52e4075874a29143618a42807f0e942ce825501d609e403a85f90cae0ab4196803e80e30e9452583c714fa0954075803900ea17c42f986611ab6352c2ff838f17722a0452c8db7011a01c2021c08f016602c41d2805d076a0ebc525804704aa03ac03a85f10be6356c6a585ff177229640468a610086157405c85611501023614d8a4b0b8a1704109808d01f203cc51d8295143a32646d78187146502360468a5f0a3a28bc63d8a3281730ed436a8d3d07da2f7c50e408f81620e9402e80cd01660ed4525853f011e037c07980db14b202e416784611a19037e52585c50b3a170414a80dd8082217445140db8536092c39182db1bd5033605980b1074a01742e185c50b7217040668a4b078e29f412a80eb0072048412488c51502016406f40cd8a7e35ba060c42f091502ce2ce8a110aaa02c42c88d810c1a052450240b180ba16742ad8a1114962a2405880b2817f2ee452840b7874a14fc5448a0f14f60eec01c825501d629d40668074816700842cf83ad075629bc1bf840904aa0fb450c827f0395) (ReplayFast.packedGroup 6 0x53c5bf807d0196031c06480c301322e9c0828b990ece000c07385b1074614fc0028b9304662ea411b8b0703c202dc03d80b903d600240bc8185129a1bfc5c4401d8016008c5da8bb11746012c5528767000602645d38105173216c400e804d1726001429f8c4e802f005c3de402d801616c4279807700a201dc02b812d00b606bc012c0b119ca08ca011cdc50015005e00b8db910e900660f080b6802f004c68b8b5c802b1824005401398ba002e00780170026005400580e5063203d200ac317002d004e00582ed002e0054012830b0aea004c01a821f052a028c2f4400b802e00542eb80930106002c040801918a6059200cc017002a05dc2eb808301ee024c0408d4f0015005e00b803d0552027a00bc019007a005c08f8110803f061c021827c802f007c1668019002e002a00fc019007a36e400f802d00460aa455880e2803f00f41748321055202a200cc01502ee0064022801f054a011415480de803f007c07f40359af20394166402d828a0582011c015008e057c05e8b1d0065004e6dc8015011604cc098812901e2047c0094015805a008c00a80351af217b410f8257033100d6007800b114e038404f808100460da44e9815f191100b600a802581ba35e2011c00f022e0644016801505660b2401180350102002c11080250b8e17242b988c1027500b60118b5d005a020401ac9d306d2002a016cb5d002a35e40058025045615cc07f4023802a008c016812f0066058c396402d802a04e43294023802a0acc01682c90552008a016c15f002a04bc05e80330e6201b40b183cd18a230842e882a507e6095c07785bb0b7e02445628292803f034c06d4015802a044c00a80f701c608940b7800a802b007c00c8317001e0c840168015198a02f40af848a802b01a405f8095002a050c0af8c0f043e02f40368181060e171c180828c802b01a41838035002a03a408382b1017a057c165806d0302087c2e38163060233743bb401585d202940c680bd02be005201ac2e9020100b60a38080803f00b43ce800b0282147c00f402d81f2003c0798573001600961b4869f07e2309c0a0401f98ca14e200cc1b1001500560b18180801f0054119800f004a2f641fb8407151a006426880d106ee007c5ec83590f0e002c59980810b5215b410c8b44804b003c00c8a8d0879003e007801f002a13443c3811900322f640a5835908a608bc0058b33010215c420b837701660afc09b400f801e007c00c855a801f0064007817d0f0e2b8466780351986008449c8b0e801f006400788591986333c0b6802106920e0c0278b0e801f3324631801f001600946678d15001e00b4631801f001600641b183d1197202041a38cc300422c3c57b804103c20f62020cd15199e00646618021161e2bdc5b8801f0016114c11581090082369c5da400f801e00640d4400f8032318c00f800b001e32e41b18025802a046a007cd15199e00640e8801f08ee37ec1c18bb5009e01545878b710042330c020810f001e0774012400f82b2122400740259876009460e84a50a0101060c5818918763074012c1c91c0d006622980190092009400f80dd0082002c1cd831b00e2276455580808093007c01281410016147c00f815b0015007e2298c5d003e1e1c05d81150f261bcc56f817d06b2012401283b107762bac247813d027e053470380650ffe2ab2032c53d0451012600f80bb0aae007c56f87931bf61e1c08a884902fa16f422986f30db210f4024848f027e053c0a68e07002a1b1c57587ff01f62ab413787e90f62229c3e54049803e02ec22980ad003e1e4c22983470ad601540278adf1bf6006456682c30db210f408a8849002a36a424482fd02b2027403587e9101e229c44d401f8256114c289804918ba36e46e285d3002a2f5c00f814902a605542ab848d091e151c05684f9024a029c3af850700ca02ac02e85b508ee10f462a804b15ad02ae2e38ae1141602ac2bb8ad704a6310a053cc5d002a114c5eb80490aae02b42e98125074236e400c8171016a00d423b85b5081e02ac05385990aee1fa2092c2f9062102d602480151b72006422988af087a02d407d826f0fd2029e607880e8093046400c80250091006609285bd014e006406e800b059a05a40a841258c12049209bcc030ca603da092c1b30f0e04945708e27068e04ac00c8359026e154c0408b33001504de07881371af106ce00c831300810396072811f01e504461548110834300a40d0412f8016171c0bb85cb008204bc0d8c8a701c506be24180c08353114c117876282ef01a4089c317008101a60bb80690226002a0bbc015062e01a40a3817702fe00ca0d2c0890e8d051e0058147022d06860c38d58828f0f44453814707e101a60408069100d045e08b82a901c10666185852681eb03d41644191813e229c005402380460442062c42b018900ce05e815f006501e61d2807882430e94090418f874a0e32010c3ab0041061e24a8020806712ec0194181898200ca0bbc177006505fe264803282fb131401940bd88b600ca033c067017905e61aa817c81af0d2c06b41739b721bb204ac145012905c647088771a2e2ab20b6c3c307c1023e047838481eb0acc15880f482cb25cc06f415f89e200ca0aec72d1085056e06e8538823708ac08d414786d2027a00bc0171471051600b8e468017005c0054095802e))) (q (q (ReplayFast.packedGroup 6 0xf402b402980b6008c0018155008a00340268153018230c427e8cb7035e00a40188547012e001a014c0030002008c0aa8045001a030402d8153186213f465b843500ca003c033810b006e078c0a48be3009a00f427c815f005a0bb40148bc51c0e304a016c02300a600b4003405b804600040018155009a2c2c0318cb500c211d404b805a80c7008c0018155008a0034026803d06b2018a032c0010046000c022800d009a00f4232818700460554585806100c7030445d8547152d01860fe805b84aa317a026c0030046054c01e8001001e013400b8db900c2061c61c82e900b501866dc8023007a0182028cb8d0ca90136011803d009a0184007804d0006008c0288045029205540318b0b17d601a402e81ab033a0192034c02302922fac0d6819f00cb2dbc60d861b14a5018e0008023001e00f40c3819480a300040118003007a015c03184df00a20a942ba880080c7018c0ca405780b21df402b812c80c7000465a818700c30ba4417405786fe01540474031800216ec2ab800c80530bb40c18309178a01740cf8c12800b001401b400795f606dc63e4005808600a40184001800a008c000803d05d20102000c0630002000c01182e905920aac2c582b5009213640af8149095212ac55984230386021a002c00f0006008c0aa8065000e000c0008ae305da008c587824f15ae015c5f481f917521c44119800516ca0184100820d15f6060c0cd8aed02d62a6a032c00100c6008c001800702a62b3c0a48ab3161600f45718db9001238b41278ad7175200b45b28b0d030613f45e0810302b9018e00181550045001e001802302aa0004003401380261bc202fc0130e1d016e009810c80170d14005405582e6002a029c00b00261912028c0130d49013e3fd800a809b059c00540499b52002a023c5b1001501162e9800a8083004c412403b8026262a01cc01310a100de0098b5c806b004c4b54031802625b2017c0130fd500ae0098982804f004c4c440258aa2002a010c01311f50076009884e8037004c4294019802622b2008c013126d001e587800b00461544010400181d60004129800700722cac2f88d4b008900362d9800a800f003c0008003001601bc0118bd70292054c0038be9000a030405c8da8800f03ac12980790be2352c6ad805f1792308c0df80a11ae200342be82408003003c00580030046001c0008059002200ac0178e4105ce00645eb800b00260d642a8838712e208a406682a517aa207a00cc00b04aa318c6218551152d00460038023002209546aa8c428023002c0018001000e00442a883b113c2016407580231886323c6418039165617c46ad814902a62f4c61481bf1ae2014c07e841f086e321a008c0030002016400380eb00de008c0088c4301b200e459585f11ab605240a983c917a630a41a3803101fa04d2008c9e10016000c02c806f00460b9c12283c9019e0d1c2a480770061000603783cb0016004c0038011003203ac03780030046154406089e118fa310c647803b165617cc2fb85ff0cba0b9c0a98c290002005c233801b003a0ba4412401d83c6048200dc7c50f861aec3d940018016008c0a98c2902922f4c01d8c8f0b62060c09181271b5e19043348b59054a02240d5819b035a0214344803100ba108c2bd834f050a000200cc00b04aa318c621855113c10046015801b000e01bc0018023025a054c0c180c10022095462f8c4318aa308c208809b18c10046005806f00060f2c2a8802b003604b4011815302920b9c00380eb00f217cc2fb85ff0c6a2a5c0c1802f0056009c00d800318862f4c6148c8f04b236bc58d8b59054a066c3448061006d001e03780030046015c0038be904162ea40a98c7d185204b40608c8f0306104405c8c90800f000c011820b1926001600585b117d2025c10780251269000e005801d00220014004855100462ec42d8871103f22ea46938b9900062a941dc83bf00f62e9c5d180350cc636445d98019000e2eaa00cc3eb096615cc00c81e1080205d201ac00b003a001400485511a4e2e640018aa5009a08dc1068b9d040207e45d4871100f6004413b864904be15740038bab07d636a2003c00b0046007400280090aa2349c5cc8003154a055c5c780ed07722e9c1df8ba3067e107c0a78b7f037e001c0c7400381d60074008827700460024002825300f217cc2ff8003006a2e72001c00b03f216c46c5820d00063334343878f07da377a01ac2090be235dc6a588ef0af2090200ec00b000a002400e8b930aa2008c0208aa501d600e459585f11a96011401a8b98808b0ba411f4041801600740028009172615440118bb107720efc5d38ba3006a2e641018e1a807b0b9c0054035801600861738a96803b2e4c002800900462ec412a8aa507720efc5d38ba302ae053c5c78b7f01da06fc0eb4011802600245d8800f045208cc5c98877054a1a246dc8d9680132f5c0054005801e002c0118bb1000a2e9c0108aa500121d9c00182e700222e640fe80af172500460278b77002100160058009000a008c5da85b1191500160078bb50a8e2e6429f8009068e0e146ae805517260014001400980462ed45d88ba301322e9c0258aa5020a2e643b3800301ce018c00e8157029e2e3c5bf81bf00120d441a78bab0f1e304421185fd177a2f7c13b808d172500260058023176a2ec45d1804b154a) (ReplayFast.packedGroup 4 0x9443c400780160024016821f003a36e4011801f00520c3c0418829107a001c2b98cd480531ecc3da87bb0aea078466a401f9b7200b410f80090eea001c02787c30f821f1c2bc801f004a1f12003c009105221ac0cb800710de0ac400f8b33004a11ac55e886c80170024016821f001608b41b48cf9058a04746dc800906d200b434f85370b02148c01982d700520b4a019c82f1066009400f400b803a20c43e1830f05d20464005884519aa171c460400b9b7222243ba888d0af2002c44581dd004a068406a401d9b72007467d8d17111100766dc811f0e2620bc41481e10aea064a00dc0090082003c02484d9056236e400e80370066009400d803905922f5423684fe8067003c01b818709fd00c60c384ff09b20122016cc0f002a05bc4184029840600fa011c0470045004e27b8048800f21a41548034800736e440d82a5003900066dc8003000200a40038059005a00c406b814b00261cac03a82af059100b60018007000201140168033001e0142019c17f00ba0674019402d800e0d64014800f08e621d2003c0290002000c022800d009a155c01181550182003c43a8547009206bc04b800700860aa401540298002008c0018155005a016c014804b02a62b3c27e8b0d035e0194007804d00e6025c1138ad6805b003c01180010006)) (q (ReplayFast.packedGroup 3 0xc3c3588813002606942bc803b100e0f6456280108047002c00d8017004615cc2bc803a8047011400d800b002e0074041853f0006008411e8009000e0c3c03f805d191e05fc1e085790ebe2b9401d825503f235e406280111096068c403401d801e007400d80370016007e389802e803b002c00d80150041006e1548002802f000c150800300160aa400c400b914e000a003c5570011000e00a801b005a0024003800b0006009403582a505d2207c40e8bd508d61aea001c00b0062000a005c00f00bd001e007802d043e00240118007002e01cc415830f01062194005887b0eea15cc66a883e8017003c599857906c6) (ReplayFast.packedGroup 2 0xd8003114e003c01b8001004e36e40158009004a061c003843d000a05ea003c00f006e000c00a8021003e011402a80830022034c00c4001802a14fc54b8045001e006c01b80230016005c00e8083004236e429f8003047a001c009800108da003463e83bf15c61a5400781a68027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23813 : (runProg 6 (evenMask 217) (s23813,get4 s23813 0) p23813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h46 h52 h54 h56 h61 h64 h76 h84 h90 h95 h107 h108 h114 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u55 := (R (R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64) u184 184)
  have u24 := (R (R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64) u184 184)
  have u23 := (R u55 (R u24 (R u7 Z1139 7) 24) 55)
  have u88 := (R u24 Z1182 24)
  have u119 := (R u55 Z2825 55)
  have good : Claims4 f s23813 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5029,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5974,Z811,Z811⟩,⟨Z1959,Z7326,Z1959,Z1959⟩,Z3375⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5166 u84 84) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6666 u52 52),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2188 u108 108),Z7612,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3754⟩,⟨⟨(R u1 Z392 1),Z5443,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1487 95),(R Z6865 u108 108),(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4319⟩,⟨⟨Z651,Z5630,Z651,Z651⟩,⟨Z1760,Z7055,Z1760,Z1760⟩,(R u57 Z2939 57),Z4584⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5071 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z869 26),Z6114,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u7 Z1992 7),Z7405,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427⟩,⟨⟨Z288,Z5233,Z288,Z288⟩,⟨(R u56 (R u24 Z1195 24) 56),Z6740,(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z7742 u28 28),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z4064⟩,⟨⟨(R Z462 u12 12),(R Z5482 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z6894,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,(R u57 Z2512 57),Z4371⟩,⟨⟨Z686,Z5664,Z686,Z686⟩,⟨(R u107 Z1808 107),Z7146,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z3020 57),(R Z4680 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5107 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u23 23),(R Z6362 u28 28),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2079 u120 120),Z7495,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3503⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5256,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u121 Z1280 121),Z6772,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2347 u125 125),(R (R Z7823 u40 40) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z4139 u84 84)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5525,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u1 Z1666 1),Z6926,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u55 Z2630 55),Z4442⟩,⟨⟨(R u7 Z714 7),(R Z5696 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1863,Z7196,Z1863,Z1863⟩,(R u126 Z3204 126),(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5134 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1047 u23 23),(R Z6486 u52 52),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u121 Z2126 121),(R Z7558 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3642⟩,⟨⟨Z334,(R Z5292 u114 114),Z334,Z334⟩,⟨(R u95 Z1378 95),Z6812,(R u95 Z1378 95),(R u95 Z1378 95)⟩,(R (R Z2426 u43 43) u63 63),Z4211⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5588,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1723,Z7010,Z1723,Z1723⟩,(R u55 Z2735 55),Z4524⟩,⟨⟨Z768,(R Z5775 u114 114),Z768,Z768⟩,⟨Z1908,Z7266,Z1908,Z1908⟩,Z3318,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5040,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z6002,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,Z7337,Z1963,Z1963⟩,Z3384⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5172 u84 84) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R (R Z6694 u52 52) u108 108),Z1121,Z1121⟩,⟨(R u107 Z2233 107),(R Z7619 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3820⟩,⟨⟨(R u65 Z418 65),Z5450,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1536 126),(R Z6872 u52 52),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2488,Z4330⟩,⟨⟨Z657,(R Z5638 u114 114),Z657,Z657⟩,⟨(R Z1764 u114 114),(R Z7063 u40 40),(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u57 Z2946 57),Z4635⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5091 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z881 26),(R Z6150 u40 40),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z7418 u40 40),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,Z3443⟩,⟨⟨Z292,Z5239,Z292,Z292⟩,⟨(R u56 (R u24 Z1200 24) 56),Z6748,(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7757 u28 28) u52 52),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4082⟩,⟨⟨(R u76 Z479 76),Z5492,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z6898,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,(R u121 Z2544 121),Z4391⟩,⟨⟨Z693,Z5668,Z693,Z693⟩,⟨Z1822,Z7155,Z1822,Z1822⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z4696⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5115 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z6386 u108 108),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z7505,Z2083,Z2083⟩,Z3519⟩,⟨⟨(R u71 Z321 71),Z5264,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z6779,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2384 126),(R (R Z7835 u40 40) u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R Z4151 u84 84)⟩,⟨⟨(R u76 Z575 76),Z5530,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1692 65),Z6934,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2655,Z4451⟩,⟨⟨(R u71 Z733 71),(R Z5726 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1869 u108 108),(R Z7210 u40 40),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u126 Z3208 126),(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5141 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,(R (R Z6550 u28 28) u40 40),Z1056,Z1056⟩,⟨Z2140,Z7572,Z2140,Z2140⟩,Z3649⟩,⟨⟨(R u7 Z339 7),(R Z5299 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u76 Z1439 76),Z6822,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u127 (R u107 Z2433 107) 127),Z4216⟩,⟨⟨Z618,Z5596,Z618,Z618⟩,⟨Z1729,(R Z7022 u40 40),Z1729,Z1729⟩,(R (R Z2767 u119 119) u125 125),Z4558⟩,⟨⟨(R Z780 u12 12),Z5821,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1922,(R Z7281 u52 52),Z1922,Z1922⟩,Z3323,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5060 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z6022 u52 52),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1971,Z7371,Z1971,Z1971⟩,Z3390⟩,⟨⟨Z247,(R Z5185 u84 84),Z247,Z247⟩,⟨(R Z1126 u88 88),Z6716,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z7624 u40 40),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3866⟩,⟨⟨(R u65 Z427 65),Z5460,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1547 u90 90),Z6884,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2500,Z4340⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5648,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1789 u43 43),Z7089,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u121 Z2952 121),(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5096 u84 84) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6254 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z7463 u40 40),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3470⟩,⟨⟨Z296,Z5243,Z296,Z296⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6758,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2325,(R Z7801 u52 52),Z2325,Z2325⟩,Z4114⟩,⟨⟨Z505,Z5501,Z505,Z505⟩,⟨(R u95 Z1635 95),Z6910,(R u95 Z1635 95),(R u95 Z1635 95)⟩,(R u121 Z2551 121),Z4403⟩,⟨⟨Z700,Z5682,Z700,Z700⟩,⟨Z1847,(R (R Z7163 u40 40) u108 108),Z1847,Z1847⟩,Z3115,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5121 u84 84) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,Z6422,Z973,Z973⟩,⟨(R u57 Z2100 57),(R Z7525 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3525⟩,⟨⟨(R u71 Z326 71),Z5272,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,(R Z6796 u28 28),Z1355,Z1355⟩,⟨(R u126 Z2391 126),(R (R Z7846 u40 40) u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R (R Z4166 u84 84) u114 114)⟩,⟨⟨(R u76 Z583 76),Z5549,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1700 65),(R Z6954 u40 40),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2700,Z4473⟩,⟨⟨(R u71 Z742 71),(R Z5741 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,Z7221,Z1879,Z1879⟩,(R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127),Z4959⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5146 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1072,Z6606,Z1072,Z1072⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7591 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3665⟩,⟨⟨(R u71 Z362 71),Z5421,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z6842 u28 28),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,(R u127 (R u107 Z2439 107) 127),(R Z4231 u114 114)⟩,⟨⟨Z629,Z5609,Z629,Z629⟩,⟨Z1736,(R (R Z7029 u40 40) u52 52),Z1736,Z1736⟩,(R u126 Z2806 126),(R Z4566 u114 114)⟩,⟨⟨(R u76 Z796 76),(R Z5838 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z7294,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,Z3351,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5065 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z6074,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1975,(R Z7384 u108 108),Z1975,Z1975⟩,Z3417⟩,⟨⟨Z270,Z5215,Z270,Z270⟩,⟨(R u95 (R u71 Z1169 71) 95),Z6725,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2256,Z7661,Z2256,Z2256⟩,(R Z4050 u84 84)⟩,⟨⟨Z440,Z5468,Z440,Z440⟩,⟨(R u127 (R u95 Z1586 95) 127),Z6888,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,(R Z2505 u108 108),Z4351⟩,⟨⟨Z681,(R Z5657 u114 114),Z681,Z681⟩,⟨(R u107 Z1796 107),(R Z7102 u40 40),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u121 Z2963 121),Z4667⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5102 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z6330 u40 40),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2067,(R (R Z7479 u40 40) u108 108),Z2067,Z2067⟩,Z3491⟩,⟨⟨(R u7 Z304 7),Z5250,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1274 121),Z6764,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2342 u125 125),(R (R Z7810 u40 40) u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5516,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1651,Z6919,Z1651,Z1651⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4416⟩,⟨⟨Z704,Z5688,Z704,Z704⟩,⟨Z1854,Z7175,Z1854,Z1854⟩,(R u126 Z3200 126),(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5127 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R Z6442 u52 52),Z1032,Z1032⟩,⟨(R u121 Z2119 121),(R Z7552 u40 40),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3613⟩,⟨⟨(R u71 Z330 71),(R Z5286 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u95 Z1368 95),(R Z6802 u108 108),(R u95 Z1368 95),(R u95 Z1368 95)⟩,Z2401,(R Z4184 u84 84)⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z5570,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1712,(R Z6966 u40 40),Z1712,Z1712⟩,(R (R Z2716 u84 84) u114 114),Z4486⟩,⟨⟨(R u71 Z749 71),Z5763,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,Z7232,Z1897,Z1897⟩,(R u126 Z3302 126),Z4967⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5152 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1077 24),(R Z6634 u40 40),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2183 u108 108),(R (R Z7595 u28 28) u52 52),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3729⟩,⟨⟨(R u71 Z369 71),Z5431,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 Z1474 95),Z6857,(R u95 Z1474 95),(R u95 Z1474 95)⟩,(R u127 (R u107 Z2446 107) 127),Z4248⟩,⟨⟨Z646,Z5615,Z646,Z646⟩,⟨Z1749,Z7041,Z1749,Z1749⟩,(R u56 (R u55 Z2826 55) 56),Z4575⟩,⟨⟨Z800,(R Z5858 u114 114),Z800,Z800⟩,⟨Z1952,Z7314,Z1952,Z1952⟩,Z3357,Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5031,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5978,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1960,(R Z7327 u40 40),Z1960,Z1960⟩,Z3376⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5167 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z6674 u40 40) u108 108),Z1108,Z1108⟩,⟨(R u107 Z2226 107),(R Z7613 u40 40),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3756⟩,⟨⟨(R u1 Z398 1),Z5444,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1498 u125 125),(R Z6869 u40 40),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4322⟩,⟨⟨Z652,(R Z5632 u114 114),Z652,Z652⟩,⟨(R Z1761 u114 114),Z7056,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u57 Z2940 57),(R Z4625 u114 114)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5088 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z873 26),Z6118,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z7406 u40 40),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,Z3428⟩,⟨⟨Z289,Z5235,Z289,Z289⟩,⟨(R u24 Z1196 24),Z6742,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2295,(R Z7748 u28 28),Z2295,Z2295⟩,Z4067⟩,⟨⟨(R u76 Z467 76),(R Z5488 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z6895,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,(R u57 Z2515 57),Z4382⟩,⟨⟨Z687,Z5665,Z687,Z687⟩,⟨Z1814,(R Z7147 u40 40),Z1814,Z1814⟩,(R u57 Z3022 57),(R Z4687 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5108 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u23 23),Z6370,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z2080 u120 120),(R Z7496 u40 40),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3505⟩,⟨⟨(R u71 Z318 71),Z5258,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1282 u90 90),Z6773,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2377 126),(R (R Z7825 u40 40) u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R Z4142 u84 84)⟩,⟨⟨(R u107 Z535 107),(R Z5526 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1672 1),(R Z6927 u40 40),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u55 Z2632 55),(R Z4446 u114 114)⟩,⟨⟨(R u7 Z716 7),Z5700,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1865 u108 108),Z7202,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u126 Z3205 126),(R (R Z4915 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5136 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u23 23),(R Z6538 u28 28),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2128 121),(R (R Z7559 u40 40) u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3644⟩,⟨⟨(R u7 Z335 7),Z5293,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1391 u123 123),(R Z6813 u40 40),(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R (R Z2427 u43 43) u63 63),Z4212⟩,⟨⟨Z599,Z5590,Z599,Z599⟩,⟨Z1724,Z7016,Z1724,Z1724⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4531 u114 114)⟩,⟨⟨Z774,(R Z5777 u114 114),Z774,Z774⟩,⟨Z1919,(R Z7267 u40 40),Z1919,Z1919⟩,Z3319,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5042 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z6006,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1965,(R Z7338 u40 40),Z1965,Z1965⟩,Z3385⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5178 u84 84) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u88 88),Z6713,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z7620,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3823⟩,⟨⟨(R u65 Z421 65),Z5452,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R (R Z6874 u40 40) u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2489,Z4331⟩,⟨⟨Z663,(R Z5639 u114 114),Z663,Z663⟩,⟨Z1765,(R Z7064 u108 108),Z1765,Z1765⟩,(R u57 Z2947 57),Z4636⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5092 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z882 26),(R Z6162 u52 52),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2007 71),Z7428,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3445⟩,⟨⟨Z293,Z5240,Z293,Z293⟩,⟨(R u56 (R u24 Z1202 24) 56),Z6752,(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z7759 u28 28) u40 40) u108 108),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4083⟩,⟨⟨(R u76 Z481 76),(R Z5494 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u95 Z1600 95),(R Z6899 u52 52),(R u95 Z1600 95),(R u95 Z1600 95)⟩,(R u121 Z2547 121),Z4392⟩,⟨⟨Z695,Z5670,Z695,Z695⟩,⟨Z1827,(R Z7158 u40 40),Z1827,Z1827⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z4703⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5117 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R Z6394 u52 52),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2089 57),Z7506,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3521⟩,⟨⟨(R u71 Z322 71),Z5266,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z6780,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u126 Z2386 126),(R Z7837 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R Z4159 u84 84)⟩,⟨⟨(R u76 Z577 76),Z5540,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1694 65),Z6940,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2660 u119 119) u123 123),Z4456⟩,⟨⟨(R u71 Z736 71),(R Z5732 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1870 u108 108),(R Z7217 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u126 Z3209 126),(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5142 u84 84) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,(R (R Z6554 u28 28) u108 108),Z1058,Z1058⟩,⟨Z2145,(R Z7573 u40 40),Z2145,Z2145⟩,Z3651⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z5301 u114 114),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6823,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u127 Z2435 127),Z4223⟩,⟨⟨Z620,Z5601,Z620,Z620⟩,⟨Z1731,(R Z7023 u108 108),Z1731,Z1731⟩,(R (R Z2769 u119 119) u125 125),Z4559⟩,⟨⟨(R u76 Z785 76),(R Z5824 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1923,(R (R Z7283 u40 40) u108 108),Z1923,Z1923⟩,Z3325,(R Z4985 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5061 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z6030,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1972,(R Z7372 u40 40),Z1972,Z1972⟩,Z3412⟩,⟨⟨Z267,(R Z5188 u84 84),Z267,Z267⟩,⟨Z1127,Z6718,Z1127,Z1127⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z7625 u40 40) u52 52),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3868⟩,⟨⟨(R u65 Z430 65),Z5465,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1580 95),Z6885,(R u95 Z1580 95),(R u95 Z1580 95)⟩,(R Z2501 u108 108),Z4342⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5653,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1790 u43 43),(R Z7090 u40 40),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2953 121),Z4655⟩⟩,⟨⟨⟨Z35,(R Z5097 u84 84),Z35,Z35⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6286 u52 52),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2018 71),(R Z7470 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3471⟩,⟨⟨Z297,Z5245,Z297,Z297⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6759 u40 40),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2332,(R Z7806 u52 52),Z2332,Z2332⟩,Z4115⟩,⟨⟨(R Z514 u12 12),Z5511,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u95 Z1638 95),Z6911,(R u95 Z1638 95),(R u95 Z1638 95)⟩,(R Z2556 u114 114),Z4408⟩,⟨⟨Z701,Z5683,Z701,Z701⟩,⟨Z1848,(R Z7164 u40 40),Z1848,Z1848⟩,(R (R Z3118 u108 108) u123 123),(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5122 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z976 24),Z6426,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7540,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3545⟩,⟨⟨(R u71 Z327 71),Z5273,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z6799,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,(R u126 Z2393 126),(R Z4170 u84 84)⟩,⟨⟨(R u76 Z584 76),Z5559,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1701 65),(R Z6957 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2713 u114 114) u120 120),Z4474⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5743,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1893,(R Z7222 u40 40),Z1893,Z1893⟩,(R u127 (R u126 Z3291 126) 127),(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5149 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1073,(R Z6610 u40 40),Z1073,Z1073⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7592 u28 28) u40 40),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3670⟩,⟨⟨(R u71 Z364 71),Z5424,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R Z6843 u28 28) u40 40),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,(R u107 Z2440 107),Z4239⟩,⟨⟨Z631,Z5610,Z631,Z631⟩,⟨Z1737,(R Z7031 u108 108),Z1737,Z1737⟩,(R u126 Z2807 126),(R Z4567 u114 114)⟩,⟨⟨(R u76 Z797 76),(R Z5839 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z7301,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3352,Z4995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5066 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z6082 u40 40),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1976,(R (R Z7388 u40 40) u108 108),Z1976,Z1976⟩,Z3422⟩,⟨⟨Z271,(R Z5216 u114 114),Z271,Z271⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z6726 u40 40),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2259,(R Z7673 u40 40),Z2259,Z2259⟩,(R Z4051 u84 84)⟩,⟨⟨(R u26 Z446 26),Z5469,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z6889,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,(R Z2506 u108 108),Z4362⟩,⟨⟨Z683,Z5658,Z683,Z683⟩,⟨(R u107 Z1799 107),Z7112,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4668⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5103 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z6342 u52 52),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2069,(R (R Z7481 u40 40) u52 52),Z2069,Z2069⟩,Z3498⟩,⟨⟨(R u7 Z306 7),Z5251,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),Z6766,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u125 125),(R Z7812 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R Z4130 u84 84)⟩,⟨⟨(R Z519 u43 43),Z5519,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1658 u88 88),Z6920,(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4422⟩,⟨⟨Z705,Z5691,Z705,Z705⟩,⟨Z1856,Z7176,Z1856,Z1856⟩,(R u126 Z3201 126),(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5128 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,Z6462,Z1041,Z1041⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7553 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3632⟩,⟨⟨(R u71 Z331 71),Z5287,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u95 Z1372 95),(R Z6804 u52 52),(R u95 Z1372 95),(R u95 Z1372 95)⟩,Z2403,Z4199⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5575 u114 114),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1713,Z6976,Z1713,Z1713⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z4495⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5768 u114 114),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1900,(R Z7233 u40 40),Z1900,Z1900⟩,(R u126 Z3303 126),Z4971⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5153 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1079 24),(R Z6638 u108 108),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2185 u108 108),Z7606,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3732⟩,⟨⟨(R Z386 u88 88),(R Z5437 u114 114),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u95 Z1475 95),(R Z6858 u40 40),(R u95 Z1475 95),(R u95 Z1475 95)⟩,Z2454,Z4315⟩,⟨⟨Z647,Z5625,Z647,Z647⟩,⟨Z1753,Z7045,Z1753,Z1753⟩,(R u56 (R u55 Z2828 55) 56),Z4576⟩,⟨⟨(R u76 Z801 76),Z5958,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1953,Z7320,Z1953,Z1953⟩,Z3359,Z5002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5036 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5990 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1961,(R Z7328 u108 108),Z1961,Z1961⟩,Z3378⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5168 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z6678 u40 40),Z1112,Z1112⟩,⟨(R u107 Z2228 107),(R Z7614 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3757⟩,⟨⟨(R u1 Z402 1),Z5447,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1530 126),(R Z6870 u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2482,Z4326⟩,⟨⟨Z653,Z5634,Z653,Z653⟩,⟨(R Z1762 u114 114),Z7060,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u57 Z2941 57),(R Z4627 u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5089 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z875 26),(R Z6130 u28 28),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1995 7),(R Z7413 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3430⟩,⟨⟨Z290,Z5236,Z290,Z290⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z6743 u40 40),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2310,(R (R Z7749 u28 28) u40 40),Z2310,Z2310⟩,Z4068⟩,⟨⟨(R u76 Z470 76),Z5489,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z6896 u40 40),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,(R u57 Z2518 57),Z4383⟩,⟨⟨Z689,(R Z5666 u114 114),Z689,Z689⟩,⟨Z1818,Z7152,Z1818,Z1818⟩,(R u57 Z3033 57),(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5109 u84 84) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z6374,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2081 u120 120),(R Z7497 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3506⟩,⟨⟨(R u71 Z319 71),(R Z5262 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u26 Z1296 26),(R Z6774 u40 40),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u126 Z2380 126),(R (R Z7828 u52 52) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R Z4149 u84 84)⟩,⟨⟨(R u76 Z573 76),Z5527,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1680 u161 161),Z6932,(R Z1680 u161 161),(R Z1680 u161 161)⟩,Z2642,(R Z4447 u114 114)⟩,⟨⟨(R u7 Z720 7),Z5703,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1866 u108 108),Z7208,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u126 Z3206 126),(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5138 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R Z6542 u28 28),Z1053,Z1053⟩,⟨Z2136,(R Z7561 u108 108),Z2136,Z2136⟩,Z3645⟩,⟨⟨(R u7 Z336 7),Z5294,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1426 76),(R Z6814 u108 108),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u107 Z2428 107),Z4214⟩,⟨⟨Z609,Z5591,Z609,Z609⟩,⟨Z1725,(R Z7017 u40 40),Z1725,Z1725⟩,Z2764,Z4535⟩,⟨⟨Z778,Z5784,Z778,Z778⟩,⟨Z1920,(R Z7273 u40 40),Z1920,Z1920⟩,Z3321,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5045 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z6010 u40 40),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1966,(R Z7339 u108 108),Z1966,Z1966⟩,Z3386⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5179 u84 84) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u88 88),Z6714,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z7621 u52 52),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3824⟩,⟨⟨(R u65 Z422 65),Z5454,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R Z6875 u40 40),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2490,Z4332⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5641 u114 114),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1787 u43 43),Z7076,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4643⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5094 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z884 26),Z6178,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2010 71),(R Z7447 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3446⟩,⟨⟨Z294,(R Z5241 u114 114),Z294,Z294⟩,⟨(R u24 (R Z1203 u23 23) 24),Z6756,(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z7761 u28 28) u40 40) u52 52),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4091⟩,⟨⟨(R Z491 u90 90),(R Z5495 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1606,Z6904,Z1606,Z1606⟩,(R u121 Z2548 121),Z4396⟩,⟨⟨Z696,Z5680,Z696,Z696⟩,⟨Z1833,(R Z7159 u108 108),Z1833,Z1833⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z4715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5119 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z6410 u28 28),Z969,Z969⟩,⟨(R u57 Z2091 57),(R Z7507 u40 40),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3522⟩,⟨⟨(R u71 Z324 71),Z5269,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z6787,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2388 126),(R (R Z7838 u52 52) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u76 Z578 76),Z5543,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1695 65),(R Z6941 u40 40),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2661 u119 119) u123 123),Z4463⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5738 u114 114),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1871,Z7219,Z1871,Z1871⟩,(R u126 (R Z3210 u125 125) 126),Z4935⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5143 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1064,(R (R Z6562 u28 28) u52 52),Z1064,Z1064⟩,⟨Z2151,(R Z7589 u28 28),Z2151,Z2151⟩,Z3661⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z5303,(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1447,(R Z6824 u40 40),Z1447,Z1447⟩,(R u127 Z2437 127),Z4224⟩,⟨⟨Z621,(R Z5602 u114 114),Z621,Z621⟩,⟨Z1734,(R Z7025 u52 52),Z1734,Z1734⟩,(R Z2770 u125 125),Z4562⟩,⟨⟨Z788,(R Z5826 u114 114),Z788,Z788⟩,⟨Z1924,(R Z7287 u108 108),Z1924,Z1924⟩,Z3326,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5062 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z6046,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1973,(R Z7375 u52 52),Z1973,Z1973⟩,Z3413⟩,⟨⟨Z268,Z5211,Z268,Z268⟩,⟨(R Z1128 u88 88),Z6719,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2253,(R Z7627 u108 108),Z2253,Z2253⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z431 65),Z5466,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1581 95),Z6886,(R u95 Z1581 95),(R u95 Z1581 95)⟩,(R Z2502 u108 108),Z4344⟩,⟨⟨Z679,Z5655,Z679,Z679⟩,⟨(R Z1791 u43 43),(R Z7097 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2961 121),Z4660⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5098 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z6294,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u71 Z2021 71),(R Z7474 u40 40),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3472⟩,⟨⟨Z298,Z5247,Z298,Z298⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z6760 u108 108),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2334,(R (R Z7808 u40 40) u108 108),Z2334,Z2334⟩,Z4116⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5513,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u95 Z1639 95),(R Z6912 u40 40),(R u95 Z1639 95),(R u95 Z1639 95)⟩,Z2570,Z4414⟩,⟨⟨Z702,Z5685,Z702,Z702⟩,⟨Z1850,(R (R Z7165 u40 40) u52 52),Z1850,Z1850⟩,(R (R Z3120 u108 108) u123 123),(R Z4907 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5123 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z982 24),(R Z6430 u40 40),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u121 Z2115 121),(R Z7541 u40 40),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3547⟩,⟨⟨(R u71 Z328 71),Z5275,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z6800,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,(R u126 Z2394 126),(R Z4182 u84 84)⟩,⟨⟨(R u76 Z586 76),Z5564,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1703 65),(R Z6961 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z4475⟩,⟨⟨(R u71 Z746 71),Z5761,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1894,(R Z7223 u108 108),Z1894,Z1894⟩,(R u127 (R u126 Z3293 126) 127),Z4964⟩⟩,⟨⟨⟨Z164,(R Z5150 u84 84),Z164,Z164⟩,⟨Z1075,(R Z6614 u108 108),Z1075,Z1075⟩,⟨Z2171,(R (R Z7593 u28 28) u108 108),Z2171,Z2171⟩,Z3725⟩,⟨⟨(R u71 Z365 71),(R Z5425 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R Z6846 u28 28) u52 52),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,(R u127 Z2441 127),Z4240⟩,⟨⟨Z632,(R Z5611 u114 114),Z632,Z632⟩,⟨Z1740,Z7039,Z1740,Z1740⟩,(R u126 Z2818 126),Z4570⟩,⟨⟨Z798,(R Z5841 u114 114),Z798,Z798⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z7302 u40 40),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3353,(R Z4996 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5067 u84 84) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z6094 u52 52),Z859,Z859⟩,⟨Z1977,(R (R Z7390 u40 40) u52 52),Z1977,Z1977⟩,Z3424⟩,⟨⟨Z272,Z5217,Z272,Z272⟩,⟨(R u24 Z1193 24),Z6731,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z7674 u108 108),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z4055⟩,⟨⟨(R u26 Z450 26),Z5471,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z6891 u28 28),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,Z2507,Z4363⟩,⟨⟨Z684,Z5659,Z684,Z684⟩,⟨(R u107 Z1802 107),(R Z7113 u40 40),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4675 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5104 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z6350,Z926,Z926⟩,⟨(R Z2077 u120 120),(R Z7491 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3500⟩,⟨⟨(R u7 Z308 7),(R Z5252 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),Z6767,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u125 125),(R Z7815 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R Z4136 u84 84)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5521,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1659,(R Z6922 u28 28),Z1659,Z1659⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4430⟩,⟨⟨(R u7 Z707 7),(R Z5693 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1857,Z7182,Z1857,Z1857⟩,(R u126 Z3202 126),(R Z4911 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5130 u84 84),Z88,Z88⟩,⟨(R Z1044 u23 23),Z6466,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7555 u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3633⟩,⟨⟨(R u71 Z332 71),Z5288,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 Z1373 95),(R Z6808 u28 28),(R u95 Z1373 95),(R u95 Z1373 95)⟩,Z2405,Z4203⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5582,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1718,(R Z6980 u52 52),Z1718,Z1718⟩,Z2719,Z4506⟩,⟨⟨Z758,Z5772,Z758,Z758⟩,⟨Z1903,(R Z7234 u108 108),Z1903,Z1903⟩,(R u126 Z3306 126),Z4972⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5155 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,(R Z6646 u52 52),Z1082,Z1082⟩,⟨(R Z2186 u108 108),(R Z7607 u40 40),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3750⟩,⟨⟨Z387,Z5439,Z387,Z387⟩,⟨(R u95 Z1484 95),Z6863,(R u95 Z1484 95),(R u95 Z1484 95)⟩,Z2461,Z4316⟩,⟨⟨Z649,(R Z5626 u114 114),Z649,Z649⟩,⟨Z1756,Z7047,Z1756,Z1756⟩,(R u56 (R u55 Z2831 55) 56),Z4582⟩,⟨⟨(R u76 Z803 76),Z5962,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1954,(R Z7322 u28 28),Z1954,Z1954⟩,Z3372,(R Z5006 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5037,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z819 1),Z5998,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1962,Z7335,Z1962,Z1962⟩,Z3382⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5170 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z6682 u40 40) u52 52),Z1119,Z1119⟩,⟨(R u107 Z2230 107),(R Z7618 u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3818⟩,⟨⟨(R u65 Z415 65),(R Z5448 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),Z6871,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2484,Z4329⟩,⟨⟨Z654,Z5636,Z654,Z654⟩,⟨(R Z1763 u114 114),Z7062,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u57 Z2945 57),Z4631⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5090 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z879 26),Z6138,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z7417,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,Z3441⟩,⟨⟨Z291,Z5237,Z291,Z291⟩,⟨(R u56 (R u24 Z1198 24) 56),Z6745,(R u56 (R u24 Z1198 24) 56),(R u56 (R u24 Z1198 24) 56)⟩,⟨Z2313,(R (R Z7754 u28 28) u40 40),Z2313,Z2313⟩,Z4071⟩,⟨⟨(R u76 Z477 76),Z5490,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z6897 u108 108),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,(R u57 Z2521 57),Z4384⟩,⟨⟨Z692,Z5667,Z692,Z692⟩,⟨Z1820,(R Z7153 u40 40),Z1820,Z1820⟩,Z3071,Z4695⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5113 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z6382 u40 40),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2082 u120 120),(R Z7499 u52 52),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3517⟩,⟨⟨(R u71 Z320 71),Z5263,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z6775 u108 108),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2382 126),(R Z7834 u40 40),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u76 Z574 76),Z5528,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1689 65),Z6933,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,Z4450⟩,⟨⟨(R u7 Z723 7),(R Z5711 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1868 u108 108),Z7209,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u126 Z3207 126),(R Z4917 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5140 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R Z6546 u28 28),Z1054,Z1054⟩,⟨Z2138,(R Z7568 u28 28),Z2138,Z2138⟩,Z3647⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z5296,(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u76 Z1430 76),(R Z6816 u52 52),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u127 Z2430 127),Z4215⟩,⟨⟨Z615,(R Z5592 u114 114),Z615,Z615⟩,⟨Z1726,Z7019,Z1726,Z1726⟩,(R (R Z2766 u119 119) u125 125),Z4539⟩,⟨⟨(R Z779 u12 12),(R Z5817 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1921,(R Z7278 u40 40),Z1921,Z1921⟩,Z3322,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5058 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z6014 u108 108),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1969,(R Z7356 u28 28),Z1969,Z1969⟩,Z3388⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5181 u84 84) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u88 88),Z6715,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z7623 u40 40) u108 108),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3854⟩,⟨⟨(R u65 Z424 65),(R Z5458 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),(R (R Z6876 u40 40) u52 52),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2495,Z4338⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5645,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1788,(R Z7077 u40 40),Z1788,Z1788⟩,(R u121 Z2951 121),Z4644⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5095 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,(R Z6226 u52 52),Z887,Z887⟩,⟨(R u71 Z2012 71),Z7462,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3469⟩,⟨⟨Z295,Z5242,Z295,Z295⟩,⟨Z1235,Z6757,Z1235,Z1235⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7798 u40 40),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4103⟩,⟨⟨Z493,(R Z5497 u114 114),Z493,Z493⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z6905,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,(R u121 Z2550 121),(R Z4399 u114 114)⟩,⟨⟨Z699,(R Z5681 u114 114),Z699,Z699⟩,⟨Z1845,(R Z7161 u52 52),Z1845,Z1845⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z4716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5120 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z971 24),Z6418,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u57 Z2093 57),(R Z7510 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3524⟩,⟨⟨(R u71 Z325 71),(R Z5271 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z6788 u40 40),Z1341,Z1341⟩,⟨(R u126 Z2390 126),(R (R (R Z7844 u40 40) u52 52) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z4163 u84 84)⟩,⟨⟨(R u76 Z580 76),Z5544,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1698 65),Z6953,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2665 u119 119) u123 123),Z4464⟩,⟨⟨(R u71 Z740 71),(R Z5739 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1873,Z7220,Z1873,Z1873⟩,(R u127 (R u95 Z3247 95) 127),Z4958⟩⟩,⟨⟨⟨Z141,(R Z5144 u84 84),Z141,Z141⟩,⟨Z1070,Z6602,Z1070,Z1070⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7590 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3663⟩,⟨⟨(R u71 Z361 71),Z5418,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1464,(R Z6841 u28 28),Z1464,Z1464⟩,(R u107 Z2438 107),Z4227⟩,⟨⟨Z628,Z5606,Z628,Z628⟩,⟨Z1735,(R (R Z7027 u40 40) u108 108),Z1735,Z1735⟩,(R (R Z2771 u119 119) u125 125),(R Z4565 u114 114)⟩,⟨⟨(R u76 Z795 76),Z5828,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1931,Z7293,Z1931,Z1931⟩,Z3327,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5063 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z6062 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1974,(R Z7383 u40 40),Z1974,Z1974⟩,Z3415⟩,⟨⟨Z269,Z5212,Z269,Z269⟩,⟨(R u71 Z1167 71),Z6724,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,(R Z7646 u28 28),Z2254,Z2254⟩,(R Z4049 u84 84)⟩,⟨⟨Z436,(R Z5467 u114 114),Z436,Z436⟩,⟨(R u127 (R u95 Z1583 95) 127),Z6887,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,(R Z2503 u108 108),(R Z4347 u114 114)⟩,⟨⟨Z680,Z5656,Z680,Z680⟩,⟨(R u107 Z1793 107),Z7101,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u121 Z2962 121),Z4666⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5100 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z6310 u28 28),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2057,(R Z7477 u52 52),Z2057,Z2057⟩,Z3489⟩,⟨⟨(R u7 Z302 7),Z5248,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1248 57),(R Z6762 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R Z7809 u40 40),Z2336,Z2336⟩,(R Z4122 u84 84)⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5515 u114 114),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u95 Z1642 95),Z6918,(R u95 Z1642 95),(R u95 Z1642 95)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z4415⟩,⟨⟨Z703,(R Z5687 u114 114),Z703,Z703⟩,⟨Z1851,(R Z7167 u108 108),Z1851,Z1851⟩,(R (R Z3121 u108 108) u123 123),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5125 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z6434 u108 108),Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R Z7547 u40 40),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3550⟩,⟨⟨(R u71 Z329 71),Z5285,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6801 u40 40),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z2396,(R Z4183 u84 84)⟩,⟨⟨(R u76 Z589 76),(R Z5566 u114 114),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1704 65),Z6965,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),Z4476⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5762 u114 114),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1895,Z7230,Z1895,Z1895⟩,(R u127 (R u126 Z3294 126) 127),Z4966⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5151 u84 84) u114 114),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1076,(R Z6622 u52 52),Z1076,Z1076⟩,⟨Z2180,(R Z7594 u28 28),Z2180,Z2180⟩,Z3727⟩,⟨⟨(R u71 Z367 71),Z5429,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6856,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u127 (R u107 Z2444 107) 127),Z4247⟩,⟨⟨Z635,Z5613,Z635,Z635⟩,⟨Z1743,Z7040,Z1743,Z1743⟩,(R (R Z2821 u114 114) u120 120),Z4571⟩,⟨⟨Z799,(R Z5855 u114 114),Z799,Z799⟩,⟨Z1951,Z7313,Z1951,Z1951⟩,Z3355,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5068 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z6102,Z864,Z864⟩,⟨(R u7 Z1990 7),Z7398,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425⟩,⟨⟨Z287,Z5220,Z287,Z287⟩,⟨(R u24 Z1194 24),Z6732,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z7676 u52 52),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z4062⟩,⟨⟨(R u26 Z459 26),Z5481,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u95 Z1591 95),Z6893,(R u95 Z1591 95),(R u95 Z1591 95)⟩,(R u57 Z2509 57),Z4364⟩,⟨⟨Z685,Z5661,Z685,Z685⟩,⟨(R u107 Z1805 107),(R Z7131 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4679 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5105 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u23 23),Z6354,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2078,Z7494,Z2078,Z2078⟩,Z3501⟩,⟨⟨(R u7 Z315 7),Z5254,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),Z6771,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2346 u125 125),(R Z7821 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R Z4138 u84 84)⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5522,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u1 Z1663 1),Z6925,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2613,Z4431⟩,⟨⟨(R u7 Z710 7),(R Z5694 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1860,(R Z7183 u40 40),Z1860,Z1860⟩,(R u126 Z3203 126),(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5132 u84 84) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u23 23),Z6470,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7557 u40 40) u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3641⟩,⟨⟨(R u71 Z333 71),Z5290,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1375,Z6811,Z1375,Z1375⟩,(R Z2423 u43 43),Z4207⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z5587,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1720,(R Z6995 u28 28),Z1720,Z1720⟩,(R u55 Z2732 55),Z4516⟩,⟨⟨Z761,(R Z5774 u114 114),Z761,Z761⟩,⟨Z1905,(R Z7251 u28 28),Z1905,Z1905⟩,Z3317,(R Z4973 u114 114)⟩⟩,⟨⟨⟨Z194,(R Z5165 u84 84),Z194,Z194⟩,⟨(R u24 Z1088 24),(R Z6654 u40 40),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2187,(R Z7608 u108 108),Z2187,Z2187⟩,Z3752⟩,⟨⟨(R u1 Z389 1),Z5441,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1485 95),(R Z6864 u40 40),(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4318⟩,⟨⟨Z650,Z5628,Z650,Z650⟩,⟨(R Z1759 u114 114),(R Z7048 u40 40),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R (R u55 (R Z2851 u23 23) 55) u63 63),Z4583⟩,⟨⟨Z808,Z5966,Z808,Z808⟩,⟨Z1957,Z7324,Z1957,Z1957⟩,Z3373,(R Z5015 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23813 ok23813)
