import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126450682626059) (lf 57349) (lf 57349)) (node (lf 1053937981860438154) (lf 136347495645224) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6107603027) (lf 1130511269750145062) (lf 6107603027) (lf 6107603027)) (node (lf 16712130745) (lf 882790194729222170) (lf 16712130745) (lf 16712130745))) (node (node (lf 1155211) (lf 1053967666459263076) (lf 1155211) (lf 1155211)) (node (lf 12349489300) (lf 9150485880549023481910) (lf 12349489300) (lf 12349489300)) (node (lf 52232909840411) (lf 666607516339306504) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 104465954062378) (lf 3293463) (lf 3293463))) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 9150620994035402981440) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 855765302456254476) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 909834882237677636) (lf 3244369) (lf 3244369))) (node (node (lf 6375596059) (lf 8486322014807327686684) (lf 6375596059) (lf 6375596059)) (node (lf 13490495625) (lf 1130522262853320712) (lf 13490495625) (lf 13490495625)) (node (lf 15906676941) (lf 7453250299084138692628) (lf 15906676941) (lf 15906676941)) (lf 3539327))) (node (node (node (lf 1204359) (lf 900819990092513334) (lf 1204359) (lf 1204359)) (node (lf 11879686285) (lf 954857684640153644) (lf 11879686285) (lf 11879686285)) (node (lf 121510599237843) (lf 138001058758704) (lf 121510599237843) (lf 121510599237843)) (node (lf 140754267504860) (lf 909820588183601184) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 6346382602072256233604) (lf 136349911810076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802505322663) (lf 105559156588602) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241755165) (lf 792708304429383688) (lf 6241755165) (lf 6241755165)) (node (lf 3457321) (lf 972881984928546864) (lf 3457321) (lf 3457321))) (node (node (lf 954848892909928580) (lf 13690945612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 46734412161093) (lf 8486529204579442917448) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 8191048000041778364428) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375457)) (node (node (lf 1368227) (lf 8633941003393546321948) (lf 1368227) (lf 1368227)) (node (lf 1053954476615417994) (lf 137998641659924) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2105583) (lf 8781559987581718446100) (lf 2105583) (lf 2105583)) (lf 12885426187))) (node (node (node (lf 4630683653) (lf 954868679756480523) (lf 4630683653) (lf 4630683653)) (node (lf 12819226795) (lf 918828888023990316) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 138001864179780) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 107757508788256) (lf 3318163) (lf 3318163))) (node (node (lf 1695883) (lf 105564659515436) (lf 1695883) (lf 1695883)) (node (lf 1414163272303001626) (lf 1035944469373550650) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 122609909481630) (lf 7453277314084833198088) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359035) (lf 107764488126532) (lf 3359035) (lf 3359035))) (node (node (lf 50029725442067) (lf 15435874394) (lf 50029725442067) (lf 50029725442067)) (node (lf 125908377247941) (lf 1026937269984641108) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711983305) (lf 7453277316283856453644) (lf 16711983305) (lf 16711983305)) (lf 3457387)) (node (node (lf 30239724216359) (lf 9150611967044938924060) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849485) (lf 137998776270870) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 909828289865531414) (lf 2023603) (lf 2023603)) (lf 15704342535))) (node (node (node (lf 1122439) (lf 1117004867103031372) (lf 1122439) (lf 1122439)) (node (lf 12953460881) (lf 9150638997438796218412) (lf 12953460881) (lf 12953460881)) (node (lf 8120901719) (lf 1130525565817438282) (lf 8120901719) (lf 8120901719)) (node (lf 3293453) (lf 999900283486847014) (lf 3293453) (lf 3293453))) (node (node (lf 5436088337) (lf 12214550582) (lf 5436088337) (lf 5436088337)) (node (lf 864796144030826654) (lf 7822338327135587500096) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 882780299124572168) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 1071978769453793374) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 1116978477548240924) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 16845881461) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224435015574619766954) (lf 675621313334919188) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539321)) (node (node (lf 162730942472230) (lf 918839882200645672) (lf 162730942472230) (lf 162730942472230)) (node (lf 7449731147) (lf 137999849668640) (lf 7449731147) (lf 7449731147)) (node (lf 974951) (lf 972862187813208090) (lf 974951) (lf 974951)) (lf 963856091493089308)))) (node (node (node (node (lf 548869) (lf 94561892663307) (lf 548869) (lf 548869)) (node (lf 33538393350187) (lf 819749694074175532) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430150867) (lf 1130525563401519142) (lf 14430150867) (lf 14430150867)) (node (lf 1153058410315055288) (lf 909811792493494298) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 1396146124410372118) (lf 8486421108292781178934) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 12765561280206010400794) (lf 675614713043927048) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244315) (lf 909831589742592042) (lf 3244315) (lf 3244315))) (node (node (lf 7748434236364146507923) (lf 128655746220096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5570617411) (lf 8412634141893413404744) (lf 5570617411) (lf 5570617411)) (node (lf 1603345245797105732) (lf 5682272791614206427148) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3424597) (lf 122052099571782) (lf 3424597) (lf 3424597))) (node (node (lf 14966579355) (lf 918820090991296540) (lf 14966579355) (lf 14966579355)) (node (lf 50033081294923) (lf 1130485979237498892) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076833871) (lf 101165002440724) (lf 61030076833871) (lf 61030076833871)) (lf 10470088732))) (node (node (node (lf 1335435) (lf 1053942377691824182) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1116987273641410604) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 138000521101360) (lf 121510330785941) (lf 121510330785941)) (node (lf 25636552798) (lf 12752191520) (lf 25636552798) (lf 25636552798))) (node (node (lf 253969) (lf 12885426216) (lf 253969) (lf 253969)) (node (lf 9076653869361651925142) (lf 954873077803057210) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510263619740) (lf 909801896485847048) (lf 121510263619740) (lf 121510263619740)) (node (lf 3260715) (lf 909823886718713904) (lf 3260715) (lf 3260715))) (node (node (lf 10256777044239291965446) (lf 117661971955796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 55530505150469) (lf 8412670172889455689804) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577847527) (lf 76970511826956) (lf 16577847527) (lf 16577847527)) (lf 3514795)) (node (node (lf 11476983971) (lf 9150485866255372320796) (lf 11476983971) (lf 11476983971)) (node (lf 59928820162635) (lf 1130525562193559572) (lf 59928820162635) (lf 59928820162635)) (node (lf 140753462198448) (lf 7453178242589612261398) (lf 140753462198448) (lf 140753462198448)) (lf 13422911560))) (node (node (node (lf 13221568645) (lf 109960223211592) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 9150503889449974857772) (lf 16040583343) (lf 16040583343)) (node (lf 135804653084887) (lf 16845881424) (lf 135804653084887) (lf 135804653084887)) (node (lf 3547567) (lf 111056043720736) (lf 3547567) (lf 3547567))) (node (node (lf 1433759) (lf 117659287601196) (lf 1433759) (lf 1433759)) (node (lf 4362575931) (lf 126450683035706) (lf 4362575931) (lf 4362575931)) (node (lf 122609909481630) (lf 101164197134344) (lf 122609909481630) (lf 122609909481630)) (node (lf 3506491) (lf 999906881764573252) (lf 3506491) (lf 3506491))) (node (node (lf 85231410240267290920763402) (lf 128658162139236) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7822338331541218279556) (lf 8486529211176512684116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030211084331) (lf 972878683977744396) (lf 61030211084331) (lf 61030211084331)) (lf 3482023)) (node (node (lf 88858040197222780681601030) (lf 900814488306286632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990904631520952460) (lf 1130494776270176282) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 972881983183716374) (lf 1859795) (lf 1859795)) (lf 16644104312))) (node (node (node (lf 9740205138888510980100) (lf 1053958870366240852) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691405347) (lf 1035927976698921014) (lf 3691405347) (lf 3691405347)) (node (lf 66526426865737) (lf 138004682096720) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244303) (lf 999903582021730342) (lf 3244303) (lf 3244303))) (node (node (lf 11879456905) (lf 12885426234) (lf 11879456905) (lf 11879456905)) (node (lf 175926223011888) (lf 9150503900445091135552) (lf 175926223011888) (lf 175926223011888)) (node (lf 6778806307) (lf 74772159971336) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 999906882167226436) (lf 3293511) (lf 3293511))) (node (node (lf 121506572230797) (lf 7527046286976412385308) (lf 121506572230797) (lf 121506572230797)) (node (lf 40136939708425) (lf 1130485978969063432) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742797) (lf 7453178241490100633620) (lf 7315742797) (lf 7315742797)) (lf 3391869)) (node (node (lf 58827026571307) (lf 954873077803057192) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972619) (lf 16845832224) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 828755800259641370) (lf 7986667575) (lf 7986667575)) (lf 1053928084040663068)))) (node (node (node (node (lf 548883) (lf 918828891312324652) (lf 548883) (lf 548883)) (node (lf 11068316686594672508940) (lf 7822239236948668891180) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14430134419) (lf 138001461362730) (lf 14430134419) (lf 14430134419)) (node (lf 761917) (lf 101166210138144) (lf 761917) (lf 761917))) (node (node (lf 81000834017446539126980612) (lf 109961632350236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015777091763) (lf 1026920777310224438) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869909) (lf 675614716265152520) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 909820588183830570) (lf 3178785) (lf 3178785))) (node (node (lf 1243039678052057092) (lf 117661166649416) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 13624713411) (lf 7896161336625625464904) (lf 13624713411) (lf 13624713411)) (node (lf 15369789637) (lf 693631310576697356) (lf 15369789637) (lf 15369789637)) (lf 3490135)) (node (node (lf 999903581552459926) (lf 1035913683047759900) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 99740291179273090748661770) (lf 1130496974353940492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927727) (lf 999903580813770772) (lf 7449927727) (lf 7449927727)) (lf 1138728))) (node (node (node (lf 1597603) (lf 117653516009483) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 864785692495446060) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 16845881528) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105537) (lf 12348686368) (lf 2105537) (lf 2105537))) (node (node (lf 81605370723245044590002182) (lf 14362001448) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953526455) (lf 954875276826345530) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 1071931485487104008) (lf 778331) (lf 778331)) (node (lf 3178801) (lf 8191264192615101841456) (lf 3178801) (lf 3178801))) (node (node (lf 118209782210711) (lf 128657088397396) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111478853827) (lf 1026932871938129996) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846502) (lf 6272640659568023879692) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457381)) (node (node (lf 15235113123) (lf 954848888949997596) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162629) (lf 1130494776001740822) (lf 59928820162629) (lf 59928820162629)) (node (lf 974899) (lf 82468741054486) (lf 974899) (lf 974899)) (lf 14228217940))) (node (node (node (lf 1220741) (lf 1053952273296474184) (lf 1220741) (lf 1220741)) (node (lf 35737416572945) (lf 963864884297777196) (lf 35737416572945) (lf 35737416572945)) (node (lf 999917878962176150) (lf 107759991914564) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3227913) (lf 828759099599880230) (lf 3227913) (lf 3227913))) (node (node (lf 1140957193) (lf 128654404042796) (lf 1140957193) (lf 1140957193)) (node (lf 4362575901) (lf 1117018059967332410) (lf 4362575901) (lf 4362575901)) (node (lf 6376071201) (lf 999900281473581064) (lf 6376071201) (lf 6376071201)) (node (lf 3408193) (lf 122058139484230) (lf 3408193) (lf 3408193))) (node (node (lf 85772310036618) (lf 136355146301546) (lf 85772310036618) (lf 85772310036618)) (node (lf 8412670172896167501956) (lf 1117010363385856086) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13355929156955920744490) (lf 999903580276899852) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3506547)) (node (node (lf 88859811120685952352403462) (lf 94564040146984) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097415308) (lf 138001058578458) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 991349) (lf 909809593470238742) (lf 991349) (lf 991349)) (lf 85765799510027))) (node (node (node (lf 900799099506311300) (lf 117657073041494) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466531) (lf 7896071254737473241142) (lf 1466531) (lf 1466531)) (node (lf 136903762043081) (lf 630578716770140168) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178773) (lf 909818389160575014) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 14362001466) (lf 1812111379) (lf 1812111379)) (node (lf 106115691389105) (lf 8634031095177303195712) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772459235) (lf 7969903241739952013320) (lf 15772459235) (lf 15772459235)) (node (lf 3162443) (lf 122058542137414) (lf 3162443) (lf 3162443))) (node (node (lf 120956816408716) (lf 8486276978811053899804) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933703852101) (lf 1130496974085505032) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315497005) (lf 104463537012756) (lf 7315497005) (lf 7315497005)) (lf 3506557)) (node (node (lf 58827831894059) (lf 954875276826345512) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465229) (lf 16844980256) (lf 5436465229) (lf 5436465229)) (node (lf 16577781943) (lf 8191120065332397817882) (lf 16577781943) (lf 16577781943)) (lf 94567060045864)))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 1204357) (lf 1204357)) (node (lf 11068532865974057410572) (lf 8633895976193365557292) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 102762974726248130400632900) (lf 1130514568553513002) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056413) (lf 91264834125856) (lf 2056413) (lf 2056413))) (node (node (lf 95118293049477) (lf 10469720092) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107859607) (lf 9150639002936354357302) (lf 101717107859607) (lf 101717107859607)) (node (lf 761933) (lf 7453178234893030866952) (lf 761933) (lf 761933)) (node (lf 3162407) (lf 909828291610361904) (lf 3162407) (lf 3162407))) (node (node (lf 10537312389) (lf 128656283091016) (lf 10537312389) (lf 10537312389)) (node (lf 15235375299) (lf 9150548940839411433544) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 693631313126834188) (lf 1892455) (lf 1892455)) (lf 3473755)) (node (node (lf 10625612834976808796176) (lf 7822284264148849655836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 129206375243971) (lf 1130514566540247052) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943791) (lf 81369229738004) (lf 16040943791) (lf 16040943791)) (lf 1105978))) (node (node (node (lf 1409359877) (lf 126453166161978) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 900814489514475564) (lf 11879702695) (lf 11879702695)) (node (lf 990909030104334484) (lf 12348989520) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3219847) (lf 111063425695776) (lf 3219847) (lf 3219847))) (node (node (lf 1433745) (lf 15704342568) (lf 1433745) (lf 1433745)) (node (lf 136352328261814) (lf 1053954470104891450) (lf 136352328261814) (lf 136352328261814)) (node (lf 778271) (lf 7453232278088559411208) (lf 778271) (lf 778271)) (node (lf 3309873) (lf 111063426596938) (lf 3309873) (lf 3309873))) (node (node (lf 7896026205551422750854) (lf 126458199326806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840344261) (lf 9150611993433217990732) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892553) (lf 855777397084340236) (lf 1892553) (lf 1892553)) (lf 3424615)) (node (node (lf 1876141) (lf 1035913683048022044) (lf 1876141) (lf 1876141)) (node (lf 100344827939109294114947084) (lf 138001461198870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13651122103079349665842) (lf 7453250300183650320406) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1138778))) (node (node (node (lf 73735) (lf 112156226453515) (lf 73735) (lf 73735)) (node (lf 11215908654132681310224) (lf 1116987273641672748) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1777753) (lf 16844980294) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 101166210400294) (lf 3178765) (lf 3178765))) (node (node (lf 2214731785) (lf 109963377180726) (lf 2214731785) (lf 2214731785)) (node (lf 864796144030826654) (lf 7527172407557188288576) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585318752055656528) (lf 104462732099592) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3178821) (lf 118759604551760) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236557) (lf 900805692213231644) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630151012419) (lf 1117019159478976602) (lf 56630151012419) (lf 56630151012419)) (node (lf 129207851638955) (lf 909804095912099852) (lf 129207851638955) (lf 129207851638955)) (lf 3424633)) (node (node (lf 1035927981061849222) (lf 1116992771199516712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 1130514567479771162) (lf 6376005711) (lf 6376005711)) (node (lf 991351) (lf 101165404782618) (lf 991351) (lf 991351)) (lf 918820095219302428))) (node (node (node (lf 106507) (lf 125353654517850) (lf 106507) (lf 106507)) (node (lf 1515699) (lf 7822320307239519846454) (lf 1515699) (lf 1515699)) (node (lf 136354006221012) (lf 630578719991365640) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162391) (lf 8781559997477323096102) (lf 3162391) (lf 3162391))) (node (node (lf 10403094675) (lf 15704342586) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231119024) (lf 1035933474257322048) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007331) (lf 1071931485487497224) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 999917877283504216) (lf 3391821) (lf 3391821))) (node (node (lf 2214846491) (lf 7379517370382741323804) (lf 2214846491) (lf 2214846491)) (node (lf 12101460473106039095364) (lf 1130511267736879112) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726061) (lf 972858889278324756) (lf 15906726061) (lf 15906726061)) (lf 3408255)) (node (node (lf 90068884532267569981440010) (lf 1117009263874179112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436416017) (lf 1130500274633703462) (lf 5436416017) (lf 5436416017)) (node (lf 206716307161204) (lf 999900282681540634) (lf 206716307161204) (lf 206716307161204)) (lf 3892641803))))) (node (node (node (node (node (lf 90117) (lf 128652189450280) (lf 90117) (lf 90117)) (node (lf 1053936882281627786) (lf 1117018059967332392) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107619411) (lf 137999849930790) (lf 6107619411) (lf 6107619411)) (node (lf 17249018073) (lf 7969876230037792391194) (lf 17249018073) (lf 17249018073))) (node (node (lf 1269899) (lf 1053968765970890854) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 7822338321638029361206) (lf 1499191) (lf 1499191)) (node (lf 12765570287955625001034) (lf 7453151213295266594824) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326231) (lf 909828291207708714) (lf 3326231) (lf 3326231))) (node (node (lf 14161207443) (lf 12885639232) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 9150639008433912496192) (lf 4765294659) (lf 4765294659)) (node (lf 59930162520133) (lf 7453151215494289850380) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342673) (lf 972885277557784644) (lf 3342673) (lf 3342673))) (node (node (lf 6375596055) (lf 9150404801462079504412) (lf 6375596055) (lf 6375596055)) (node (lf 14564270217) (lf 1130525561388253192) (lf 14564270217) (lf 14564270217)) (node (lf 15906480301) (lf 7453277320681902964756) (lf 15906480301) (lf 15906480301)) (lf 1105931))) (node (node (node (lf 1335431) (lf 100061598367755) (lf 1335431) (lf 1335431)) (node (lf 15906250925) (lf 94564040261676) (lf 15906250925) (lf 15906250925)) (node (lf 119311307530437) (lf 138001461411888) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986864223) (lf 96761721258016) (lf 7986864223) (lf 7986864223))) (node (node (lf 7526974222789667537028) (lf 11543085096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802505322647) (lf 1026926274868150330) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804045) (lf 101164196823048) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 882802288686039088) (lf 3162411) (lf 3162411))) (node (node (lf 1237015) (lf 125358016593996) (lf 1237015) (lf 1237015)) (node (lf 55530505183301) (lf 8634103157169387765832) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238163494748198) (lf 765688905285763084) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408225)) (node (node (lf 1400995) (lf 7527172387765978988572) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 1130494775867523092) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958065) (lf 972858889278717972) (lf 1958065) (lf 1958065)) (lf 13422362631))) (node (node (node (lf 9463472261) (lf 963875879145439243) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 8412634126500250615852) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 16845881414) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 972885277557686304) (lf 3350935) (lf 3350935))) (node (node (lf 1302663) (lf 109962706092076) (lf 1302663) (lf 1302663)) (node (lf 1414163272302936090) (lf 1117009263874179130) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14967029918) (lf 792708306576998408) (lf 14967029918) (lf 14967029918)) (node (lf 3391803) (lf 909834889216999492) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 15704342618) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289221) (lf 1035944469373599828) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040009) (lf 882806691430170636) (lf 2040009) (lf 2040009)) (lf 3285391)) (node (node (lf 56628540153895) (lf 8634112140179386712092) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 1130525562327777302) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 101165136740374) (lf 2056419) (lf 2056419)) (lf 15704342539))) (node (node (node (lf 1237127) (lf 116554273030155) (lf 1237127) (lf 1237127)) (node (lf 864788446912544912) (lf 864791188308705334) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 1130534361910591562) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 882809991709884454) (lf 3326221) (lf 3326221))) (node (node (lf 5436219409) (lf 125356540198966) (lf 5436219409) (lf 5436219409)) (node (lf 105015575691422) (lf 7896125303430559924288) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 7969876220142187741192) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 107764890779716) (lf 3211591) (lf 3211591))) (node (node (lf 51129505521677) (lf 6715389547731715719196) (lf 51129505521677) (lf 51129505521677)) (node (lf 1646665) (lf 138004682154094) (lf 1646665) (lf 1646665)) (node (lf 9224444022773874507946) (lf 6272586620770541846548) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3187075)) (node (node (lf 162730472685576) (lf 105559156588584) (lf 162730472685576) (lf 162730472685576)) (node (lf 6375989319) (lf 138000118136864) (lf 6375989319) (lf 6375989319)) (node (lf 974935) (lf 828753601236353050) (lf 974935) (lf 974935)) (lf 85767946993675)))) (node (node (node (node (lf 155659) (lf 94567328596012) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 7084369473998944649260) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 1130534359494672422) (lf 14295916739) (lf 14295916739)) (node (lf 2056427) (lf 8191264180520473935898) (lf 2056427) (lf 2056427))) (node (node (lf 42334217805837) (lf 100066027552796) (lf 42334217805837) (lf 42334217805837)) (node (lf 1396180759362289702) (lf 954863182601158710) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12765570287405265141786) (lf 7231799291609604079624) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 104465013801002) (lf 3277083) (lf 3277083))) (node (node (lf 1220629) (lf 136352327729216) (lf 1220629) (lf 1220629)) (node (lf 6644359235) (lf 8486421118188385828936) (lf 6644359235) (lf 6644359235)) (node (lf 1603345246266892356) (lf 855766401967898636) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3473749) (lf 999917870841004102) (lf 3473749) (lf 3473749))) (node (node (lf 12819095703) (lf 954848888547131420) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 1130488178260787212) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960527) (lf 909828289731313684) (lf 7449960527) (lf 7449960527)) (lf 10469212171))) (node (node (node (lf 1597579) (lf 105557411708939) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 7527136367765052981292) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 1130525564072607792) (lf 121510599237829) (lf 121510599237829)) (node (lf 25636487262) (lf 107764488110112) (lf 25636487262) (lf 25636487262))) (node (node (lf 385055) (lf 13422362664) (lf 385055) (lf 385055)) (node (lf 9076626847213796245654) (lf 109957203165242) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 74772159660040) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 96762392526896) (lf 3309867) (lf 3309867))) (node (node (lf 84023517546408279781031942) (lf 14227816532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97926090784102505085681668) (lf 8486457149184428113996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 909804095509102604) (lf 16040911015) (lf 16040911015)) (lf 3375461)) (node (node (lf 12013854883) (lf 8412634117704157593628) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 1130534358286712852) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 101165136347158) (lf 974965) (lf 974965)) (lf 13691314252))) (node (node (node (lf 10000375941) (lf 109960491647048) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 954857685043019820) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 138003609010270) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 118753162035232) (lf 3383707) (lf 3383707))) (node (node (lf 1695903) (lf 11543461932) (lf 1695903) (lf 1695903)) (node (lf 4094124077) (lf 128649974726714) (lf 4094124077) (lf 4094124077)) (node (lf 6376104025) (lf 909828288926007304) (lf 6376104025) (lf 6376104025)) (node (lf 3522875) (lf 111063023042630) (lf 3522875) (lf 3522875))) (node (node (lf 85232590831888008332066826) (lf 136354743648356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412634141899923931268) (lf 1026938369496268886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 999900281742016524) (lf 61030076604459) (lf 61030076604459)) (lf 3359091)) (node (node (lf 88859811084653856798556166) (lf 918828887084204072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 765696606900404250) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 882787995034877974) (lf 1859763) (lf 1859763)) (lf 16643981323))) (node (node (node (lf 79791760605864921497911300) (lf 1117009265149542484) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3959840803) (lf 1116992771199549494) (lf 3959840803) (lf 3959840803)) (node (lf 8120901705) (lf 1130534362850115672) (lf 8120901705) (lf 8120901705)) (node (lf 3260687) (lf 882796791127900198) (lf 3260687) (lf 3260687))) (node (node (lf 96766755176584) (lf 13422362682) (lf 96766755176584) (lf 96766755176584)) (node (lf 175926223011872) (lf 7896161332227578953792) (lf 175926223011872) (lf 175926223011872)) (node (lf 7181492323) (lf 972852292208869384) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 111063425695814) (lf 3342663) (lf 3342663))) (node (node (lf 121506572181645) (lf 7822194192156302082076) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852103) (lf 1130488177992351752) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742765) (lf 7969687075554907602964) (lf 7315742765) (lf 7315742765)) (lf 3416479)) (node (node (lf 32438613270563) (lf 963880277192015912) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040714443) (lf 16845881376) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 855777398023864346) (lf 16712130775) (lf 16712130775)) (lf 1116978478555529244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857688331354156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865974057410602) (lf 7896026213243641315372) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1744981) (lf 1130511270018580522) (lf 1744981) (lf 1744981)) (node (lf 1711431637323710524) (lf 104464745021472) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 81000834017453136398098442) (lf 112160655638556) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105015777091751) (lf 1116992771199811638) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869901) (lf 7969669054559328321544) (lf 6241869901) (lf 6241869901)) (node (lf 3211553) (lf 909820588586516522) (lf 3211553) (lf 3211553))) (node (node (lf 10537312403) (lf 13422510152) (lf 10537312403) (lf 10537312403)) (node (lf 14161584323) (lf 8486457146985404858440) (lf 14161584323) (lf 14161584323)) (node (lf 15906676933) (lf 6272586616372495335436) (lf 15906676933) (lf 15906676933)) (lf 3359067)) (node (node (lf 4362346527) (lf 1053928081825677340) (lf 4362346527) (lf 4362346527)) (node (lf 99740291233317385855918090) (lf 138001058463756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 882786895523250196) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 11543863340))) (node (node (node (lf 7158066364012550996100) (lf 6040272907) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468971) (lf 8412580083304722071596) (lf 7449468971) (lf 7449468971)) (node (lf 990910679573217476) (lf 16845832262) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162371) (lf 118759604551712) (lf 3162371) (lf 3162371))) (node (node (lf 1187979) (lf 737320) (lf 1187979) (lf 1187979)) (node (lf 16711622839) (lf 963882476215304250) (lf 16711622839) (lf 16711622839)) (node (lf 6376054863) (lf 828753600028393480) (lf 6376054863) (lf 6376054863)) (node (lf 3211569) (lf 972874282441506864) (lf 3211569) (lf 3211569))) (node (node (lf 819742003734659206) (lf 136353669906516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 117111747289283) (lf 1035940071327088716) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892581) (lf 828753600296828940) (lf 1892581) (lf 1892581)) (lf 3506533)) (node (node (lf 1417379) (lf 963856088204754972) (lf 1417379) (lf 1417379)) (node (lf 44535388872717) (lf 1130496975025029142) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 828753600967917590) (lf 811091) (lf 811091)) (lf 14362402902))) (node (node (node (lf 13221666949) (lf 1117002668079775816) (lf 13221666949) (lf 13221666949)) (node (lf 91880723694654925561987088) (lf 1026915279752085548) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108004270019068054) (lf 138001863278660) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260681) (lf 7453277330577507614758) (lf 3260681) (lf 3260681))) (node (node (lf 2214731789) (lf 136350985551916) (lf 2214731789) (lf 2214731789)) (node (lf 4094009373) (lf 1053968763756265530) (lf 4094009373) (lf 4094009373)) (node (lf 6376005665) (lf 882809989696618504) (lf 6376005665) (lf 6376005665)) (node (lf 3440961) (lf 111063023091786) (lf 3440961) (lf 3440961))) (node (node (lf 86871821664394) (lf 774704900767809564) (lf 86871821664394) (lf 86871821664394)) (node (lf 43435608825923) (lf 1035953265466703962) (lf 43435608825923) (lf 43435608825923)) (node (lf 130307900137643) (lf 7453367388276404027404) (lf 130307900137643) (lf 130307900137643)) (lf 3252619)) (node (node (lf 127005875298467) (lf 1053936877918584872) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 138001461231642) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 972859988790345750) (lf 958565) (lf 958565)) (lf 864776894657298443))) (node (node (node (lf 109960357789828) (lf 1026938372113596502) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466515) (lf 864791190053584950) (lf 1466515) (lf 1466515)) (node (lf 136903762026697) (lf 7231754255613330292744) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195157) (lf 91264834388006) (lf 3195157) (lf 3195157))) (node (node (lf 1812127763) (lf 737338) (lf 1812127763) (lf 1812127763)) (node (lf 141300197744817) (lf 9150539929242110165056) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 8191264170624869285896) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 111063425744970) (lf 3195211) (lf 3195211))) (node (node (lf 990878240020267148) (lf 8633850931400998748188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120437257) (lf 1130500272620437512) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941739) (lf 81368558338068) (lf 1941739) (lf 1941739)) (lf 3539325)) (node (node (lf 58827831861283) (lf 112156226453544) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465225) (lf 138003608223776) (lf 5436465225) (lf 5436465225)) (node (lf 16577650871) (lf 792718201510559770) (lf 16577650871) (lf 16577650871)) (lf 94560953106443)))) (node (node (node (node (lf 1335429) (lf 100059450884107) (lf 1335429) (lf 1335429)) (node (lf 11879686315) (lf 9150404810258172526636) (lf 11879686315) (lf 11879686315)) (node (lf 102762974726248130400632852) (lf 138000118448170) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105581) (lf 999890383049900064) (lf 2105581) (lf 2105581))) (node (node (lf 112710479093893) (lf 125354795368476) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669479) (lf 900825483422728250) (lf 135802102669479) (lf 135802102669479)) (node (lf 761885) (lf 8191047997842755108872) (lf 761885) (lf 761885)) (node (lf 3227943) (lf 101166881570864) (lf 3227943) (lf 3227943))) (node (node (lf 117108525670533) (lf 136352864600136) (lf 117108525670533) (lf 117108525670533)) (node (lf 1017928978064244931) (lf 1026930672914874440) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 65428391780423) (lf 7453178237092054122508) (lf 65428391780423) (lf 65428391780423)) (lf 3490139)) (node (node (lf 1335331) (lf 864776896402423836) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 1130525561656688652) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911055) (lf 972858889278636052) (lf 16040911055) (lf 16040911055)) (lf 475147))) (node (node (node (lf 4630585349) (lf 128649974464523) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 8486403088396713525292) (lf 12819243183) (lf 12819243183)) (node (lf 990910679573102740) (lf 16845832272) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3227907) (lf 118760007204896) (lf 3227907) (lf 3227907))) (node (node (lf 1695889) (lf 16643981352) (lf 1695889) (lf 1695889)) (node (lf 33539064422427) (lf 963886874261880890) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909938767) (lf 747672310303211528) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359031) (lf 12752191568) (lf 3359031) (lf 3359031))) (node (node (lf 1269787) (lf 128657222615126) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 9150639015030982262860) (lf 112713432342661) (lf 112713432342661)) (node (lf 16711999689) (lf 765688907164893196) (lf 16711999689) (lf 16711999689)) (lf 3457383)) (node (node (lf 1876101) (lf 1053928081825939484) (lf 1876101) (lf 1876101)) (node (lf 100344827939109294114897932) (lf 1130511268676403222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056439) (lf 7453277321781414592534) (lf 2056439) (lf 2056439)) (lf 15301959780))) (node (node (node (lf 188423) (lf 112159514902604) (lf 188423) (lf 188423)) (node (lf 12953460911) (lf 8634103141776224976940) (lf 12953460911) (lf 12953460911)) (node (lf 5973401685) (lf 138003205521478) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 909828290939273254) (lf 3195149) (lf 3195149))) (node (node (lf 3288473609) (lf 112162400469046) (lf 3288473609) (lf 3288473609)) (node (lf 105565935550638) (lf 7822320312737077985344) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585318752055656480) (lf 972881982244192264) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3195205) (lf 122058139484240) (lf 3195205) (lf 3195205))) (node (node (lf 33537319477275) (lf 918820090991149084) (lf 33537319477275) (lf 33537319477275)) (node (lf 98530627489893313900199942) (lf 9150639028225121796196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234498250) (lf 7969903243938975268876) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3449251)) (node (node (lf 1035927981531652230) (lf 6040272936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449747535) (lf 137999044706330) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 104463939665946) (lf 8121147495) (lf 8121147495)) (lf 954848891969896476))) (node (node (node (lf 221195) (lf 126453166162010) (lf 221195) (lf 221195)) (node (lf 12416606357) (lf 7896107283534492270646) (lf 12416606357) (lf 12416606357)) (node (lf 1117012018962530504) (lf 666607513789169672) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211543) (lf 972868784883367974) (lf 3211543) (lf 3211543))) (node (node (lf 12013707411) (lf 16643981370) (lf 12013707411) (lf 12013707411)) (node (lf 140750441922744) (lf 1053947873035239488) (lf 140750441922744) (lf 140750441922744)) (node (lf 15772442819) (lf 8191327221019652587528) (lf 15772442819) (lf 15772442819)) (node (lf 3457357) (lf 1071978769856446558) (lf 3457357) (lf 3457357))) (node (node (lf 2214846487) (lf 7527091322972686172188) (lf 2214846487) (lf 2214846487)) (node (lf 12101460473106039078920) (lf 137997836664840) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1941733) (lf 828753600833699860) (lf 1941733) (lf 1941733)) (lf 3441023)) (node (node (lf 129204227498147) (lf 117653784674344) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396576851988690042896) (lf 101166210785318) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264583256) (lf 909831588668850202) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 9328607272))))) (node (node (node (node (node (lf 155653) (lf 819749693805658123) (lf 155653) (lf 155653)) (node (lf 1053937981793255562) (lf 1117019159478976552) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107586627) (lf 1130514568285077542) (lf 6107586627) (lf 6107586627)) (node (lf 141303956054201) (lf 909811792090808346) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1400971) (lf 1117021359777448042) (lf 1400971) (lf 1400971)) (node (lf 30239992635415) (lf 7896125297933001785398) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287955625000986) (lf 666607517010395144) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162395) (lf 972878685991010346) (lf 3162395) (lf 3162395))) (node (node (lf 12013756563) (lf 125357211287616) (lf 12013756563) (lf 12013756563)) (node (lf 5033730115) (lf 7822338331533634011208) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426180) (lf 666609716033650700) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375445) (lf 1071964470836330564) (lf 3375445) (lf 3375445))) (node (node (lf 10671579287) (lf 864776894657544220) (lf 10671579287) (lf 10671579287)) (node (lf 118760746287240) (lf 1130534357481406472) (lf 118760746287240) (lf 118760746287240)) (node (lf 1957999) (lf 792714903646765076) (lf 1957999) (lf 1957999)) (lf 9060024331))) (node (node (node (lf 1597575) (lf 1026920777309929483) (lf 1597575) (lf 1597575)) (node (lf 15906218125) (lf 1035922479140782124) (lf 15906218125) (lf 15906218125)) (node (lf 119311307530389) (lf 138000521019440) (lf 119311307530389) (lf 119311307530389)) (node (lf 210014640652382) (lf 909823886718533664) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7527046280383705464964) (lf 12214255656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010591510958326464662) (lf 1035933474257109050) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 882780298318970888) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 882802289357127728) (lf 3195179) (lf 3195179))) (node (node (lf 10256632915856606773254) (lf 128656551526476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042054213) (lf 9150639012831959007304) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911075) (lf 101164465258508) (lf 16040911075) (lf 16040911075)) (lf 3440993)) (node (node (lf 1466531) (lf 8486403079600620503068) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 1130496974890811412) (lf 1679437) (lf 1679437)) (node (lf 1941681) (lf 1071938082557263892) (lf 1941681) (lf 1941681)) (lf 13422878792))) (node (node (node (lf 10000343173) (lf 105559156588555) (lf 10000343173) (lf 10000343173)) (node (lf 12819226791) (lf 8486421102795223040044) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 111063426048074) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 111055641034784) (lf 3449251) (lf 3449251))) (node (node (lf 1433735) (lf 112161729380396) (lf 1433735) (lf 1433735)) (node (lf 11584825526706189451290) (lf 117653784674362) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14966964382) (lf 104465953783816) (lf 14966964382) (lf 14966964382)) (node (lf 3440955) (lf 107764488208452) (lf 3440955) (lf 3440955))) (node (node (lf 50031738740763) (lf 16643981402) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182341) (lf 1053958868151517268) (lf 125908377182341) (lf 125908377182341)) (node (lf 136354878750920) (lf 909828289194442764) (lf 136354878750920) (lf 136354878750920)) (lf 3309935)) (node (node (lf 56628003266595) (lf 9150638988642703196188) (lf 56628003266595) (lf 56628003266595)) (node (lf 130305886822541) (lf 1130534358420930582) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 972878684648833046) (lf 2056403) (lf 2056403)) (lf 15704612970))) (node (node (node (lf 1368199) (lf 116557561413716) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 900819985864540214) (lf 1466419) (lf 1466419)) (node (lf 5973385289) (lf 138003205521488) (lf 5973385289) (lf 5973385289)) (node (lf 3162383) (lf 909831589474156582) (lf 3162383) (lf 3162383))) (node (node (lf 9731940489) (lf 128655075131446) (lf 9731940489) (lf 9731940489)) (node (lf 1581121) (lf 918839883140268096) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 8191237149027105013768) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 107764890861636) (lf 3227975) (lf 3227975))) (node (node (lf 85837127663781805736280076) (lf 774704901707366428) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453701) (lf 1130480481410842632) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 828747003763834900) (lf 1941613) (lf 1941613)) (lf 3219847)) (node (node (lf 162730942472200) (lf 1026926274868150312) (lf 162730942472200) (lf 162730942472200)) (node (lf 7449731143) (lf 138000520839200) (lf 7449731143) (lf 7449731143)) (node (lf 974903) (lf 747682205236772890) (lf 974903) (lf 974903)) (lf 85771235835932)))) (node (node (node (node (lf 548875) (lf 864785690750451723) (lf 548875) (lf 548875)) (node (lf 59926672416811) (lf 7379517379178834346028) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916691) (lf 1130500274902138922) (lf 14295916691) (lf 14295916691)) (node (lf 893021) (lf 8781559990880253329434) (lf 893021) (lf 893021))) (node (node (lf 80999653353768227677749252) (lf 10469457948) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1396180759362289686) (lf 8412670160794827784246) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1810525) (lf 675614715594063880) (lf 1810525) (lf 1810525)) (node (lf 3293467) (lf 999903582290165802) (lf 3293467) (lf 3293467))) (node (node (lf 1243008891726479364) (lf 112163608428616) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 5570650179) (lf 8633995070778330677320) (lf 5570650179) (lf 5570650179)) (node (lf 15369789637) (lf 7453160222693544607756) (lf 15369789637) (lf 15369789637)) (node (lf 3490133) (lf 999917870841004112) (lf 3490133) (lf 3490133))) (node (node (lf 14966579351) (lf 85767947239452) (lf 14966579351) (lf 14966579351)) (node (lf 58829979639883) (lf 137998104789004) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 101165002522644) (lf 7449960495) (lf 7449960495)) (lf 10470121500))) (node (node (node (lf 1335443) (lf 112155286781963) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 7822284272944942678060) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237781) (lf 1130534360165761072) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105593) (lf 12348604448) (lf 2105593) (lf 2105593))) (node (node (lf 647199) (lf 13690830888) (lf 647199) (lf 647199)) (node (lf 9076653869361651826838) (lf 1053952271081603130) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087639) (lf 972852292208558088) (lf 6376087639) (lf 6376087639)) (node (lf 3391789) (lf 909823887121399856) (lf 3391789) (lf 3391789))) (node (node (lf 118208171532435) (lf 125358553464916) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926681079912863791333380) (lf 8634031101774372962380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 76971182915596) (lf 131407143526567) (lf 131407143526567)) (lf 3391845)) (node (node (lf 15235080355) (lf 8486421093999130017820) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1130488178931875862) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 82468069965846) (lf 974947) (lf 974947)) (lf 13691347020))) (node (node (node (lf 1155205) (lf 1026930675532202056) (lf 1155205) (lf 1155205)) (node (lf 35737416622121) (lf 8634031084182186917932) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804250415255) (lf 138004682752110) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 828755801064947750) (lf 3178761) (lf 3178761))) (node (node (lf 1695919) (lf 125355869110316) (lf 1695919) (lf 1695919)) (node (lf 4094124061) (lf 136347495645242) (lf 4094124061) (lf 4094124061)) (node (lf 6376103969) (lf 101164197216264) (lf 6376103969) (lf 6376103969)) (node (lf 3350935) (lf 12348686406) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 128658296356966) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8412670170696942895236) (lf 1035945568885227606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164705535475786) (lf 104463000453132) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3391859)) (node (node (lf 88859811120682653817520134) (lf 954857684640038952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464460) (lf 1130496975293464602) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1728691) (lf 882787995705966614) (lf 1728691) (lf 1728691)) (lf 16644137080))) (node (node (node (lf 9740205152083120300038) (lf 117656804606038) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3959840787) (lf 7527136373262611120182) (lf 3959840787) (lf 3959840787)) (node (lf 119311441764553) (lf 1130534363252768862) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293455) (lf 882796791798988838) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 13690830906) (lf 1204243) (lf 1204243)) (node (lf 175926222913568) (lf 954868680159297600) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024067) (lf 999873890375745544) (lf 6913024067) (lf 6913024067)) (node (lf 3457353) (lf 12751339590) (lf 3457353) (lf 3457353))) (node (node (lf 86321998758028) (lf 774704903854850076) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535120453641) (lf 137997836353544) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693645) (lf 765693303332274196) (lf 7315693645) (lf 7315693645)) (lf 3441021)) (node (node (lf 58826892337187) (lf 109957203165224) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040845519) (lf 16844898336) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 7453250302382673575962) (lf 16712130743) (lf 16712130743)) (lf 1116978478823964700)))) (node (node (node (node (lf 1106053) (lf 94564040146951) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 819749696221659180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51133264076869) (lf 138000118366250) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105595) (lf 91264163037216) (lf 2105595) (lf 2105595))) (node (node (lf 112710479126669) (lf 116558702215196) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015777091735) (lf 8634103147273783115830) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869853) (lf 8191029983444245594120) (lf 6241869853) (lf 6241869853)) (node (lf 3244321) (lf 8191264189316566958122) (lf 3244321) (lf 3244321))) (node (node (lf 117108525670547) (lf 125357748158536) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235326147) (lf 9150539933640156676168) (lf 15235326147) (lf 15235326147)) (node (lf 1941733) (lf 828747003226963980) (lf 1941733) (lf 1941733)) (lf 3391835)) (node (node (lf 4362346525) (lf 7379562406379015110684) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 138001461116940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 882786896194338836) (lf 16040943847) (lf 16040943847)) (lf 12214919222))) (node (node (node (lf 1089541) (lf 9328869434) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 8486367059599694495788) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573217428) (lf 111063023394890) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3187075) (lf 122058139484192) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 15301640232) (lf 1187975) (lf 1187975)) (node (lf 136902151184567) (lf 112156226453562) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 7231871349203642138632) (lf 778327) (lf 778327)) (node (lf 3244337) (lf 107764891713604) (lf 3244337) (lf 3244337))) (node (node (lf 963857191810515078) (lf 14362034262) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125908377182403) (lf 1053954470105006156) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023753) (lf 7453232280287582666764) (lf 15504023753) (lf 15504023753)) (lf 3539301)) (node (node (lf 1876131) (lf 8486466129995403804700) (lf 1876131) (lf 1876131)) (node (lf 51132458639373) (lf 1130500273559961622) (lf 51132458639373) (lf 51132458639373)) (node (lf 811059) (lf 7453232285785140805654) (lf 811059) (lf 811059)) (lf 14362435670))) (node (node (node (lf 1613957) (lf 954875280517398604) (lf 1613957) (lf 1613957)) (node (lf 11215841098488869093392) (lf 1035922479141044268) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568621101206) (lf 1130522266879852612) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3293449) (lf 104465954029606) (lf 3293449) (lf 3293449))) (node (node (lf 3288473613) (lf 12214288438) (lf 3288473613) (lf 3288473613)) (node (lf 106115691372719) (lf 1117019159478976570) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241853473) (lf 104462732017672) (lf 6241853473) (lf 6241853473)) (node (lf 3522881) (lf 972888582535184458) (lf 3522881) (lf 3522881))) (node (node (lf 1286173) (lf 819740897712603164) (lf 1286173) (lf 1286173)) (node (lf 56629748359235) (lf 1117018059967332442) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411962027) (lf 882782498147827724) (lf 131407411962027) (lf 131407411962027)) (lf 3375481)) (node (node (lf 819750800901554310) (lf 1116987273641295912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 1130511268944838682) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 999881586957221910) (lf 958549) (lf 958549)) (lf 900805696709787676))) (node (node (node (lf 109960827576452) (lf 1053959969877868630) (lf 109960827576452) (lf 109960827576452)) (node (lf 12282388643) (lf 8412580088802280210486) (lf 12282388643) (lf 12282388643)) (node (lf 1117012018962530504) (lf 630578719320277000) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227925) (lf 909818389563260966) (lf 3227925) (lf 3227925))) (node (node (lf 3422740499) (lf 15301640250) (lf 3422740499) (lf 3422740499)) (node (lf 141300197695665) (lf 963875879414054976) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772475619) (lf 972852292208951304) (lf 15772475619) (lf 15772475619)) (node (lf 3244363) (lf 1071967774740168778) (lf 3244363) (lf 3244363))) (node (node (lf 120956816359564) (lf 819740897981153308) (lf 120956816359564) (lf 120956816359564)) (node (lf 48933166948361) (lf 138001058430984) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 909808493555613716) (lf 15906726117) (lf 15906726117)) (lf 3359103)) (node (node (lf 90068884478223274941366282) (lf 1117004865827602472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448841) (lf 138004682096672) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 7453277323980437848090) (lf 2039929) (lf 2039929)) (lf 94567328481320)))) (node (node (node (node (lf 1597573) (lf 100064886734902) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 864785690750566444) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 1130525563669954602) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105565) (lf 104465013489696) (lf 2105565) (lf 2105565))) (node (node (lf 112711552835717) (lf 126454307012636) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642841239) (lf 918839882200645690) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241820749) (lf 747672307484590088) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 972878686393663536) (lf 3260711) (lf 3260711))) (node (node (lf 14295474325) (lf 116561923440716) (lf 14295474325) (lf 14295474325)) (node (lf 1613893) (lf 1053952271081750600) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 693631313797922828) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)) (node (node (lf 2886000675) (lf 8412580074508629049372) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 1130534357749841932) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1076488969238724782) (lf 909808493958610964) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1138746))) (node (node (node (lf 1409392645) (lf 918839882200645639) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 9150485875051465343020) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 138003608961118) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 122058542137376) (lf 3252619) (lf 3252619))) (node (node (lf 1302667) (lf 100067101294636) (lf 1302667) (lf 1302667)) (node (lf 32439015923739) (lf 116554273030202) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087639) (lf 8191102041038283653128) (lf 6376087639) (lf 6376087639)) (node (lf 3424567) (lf 118760007991384) (lf 3424567) (lf 3424567))) (node (node (lf 50029859676187) (lf 136353804124246) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377215173) (lf 963886874530332756) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040037) (lf 7453250294686092181516) (lf 2040037) (lf 2040037)) (lf 3391851)) (node (node (lf 125355869618308) (lf 1116978477548650524) (lf 125355869618308) (lf 125355869618308)) (node (lf 130305886871749) (lf 137998776188950) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 792716003158392854) (lf 2023651) (lf 2023651)) (lf 15436144742))) (node (node (node (lf 319495) (lf 1026932874555457612) (lf 319495) (lf 319495)) (node (lf 106114751766673) (lf 8634112148975479734316) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 138003608223814) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 101166210482214) (lf 3244301) (lf 3244301))) (node (node (lf 5435957257) (lf 116560447045686) (lf 5435957257) (lf 5435957257)) (node (lf 105565935550622) (lf 900825484630753344) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585318751787155488) (lf 999903580008464392) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3227973) (lf 999917876880851032) (lf 3227973) (lf 3227973))) (node (node (lf 51129505521691) (lf 954848888546983964) (lf 51129505521691) (lf 51129505521691)) (node (lf 98531217785703672605851654) (lf 137998776573974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234498218) (lf 8191264172823892541452) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3473785)) (node (node (lf 8486322024707295297670) (lf 128649974464552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 1130525562596212762) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 84667093221402) (lf 8121147479) (lf 8121147479)) (lf 954848892238331932))) (node (node (node (lf 352267) (lf 128652189450330) (lf 352267) (lf 352267)) (node (lf 1466517) (lf 900819987072614454) (lf 1466517) (lf 1466517)) (node (lf 136354006221000) (lf 828743704423596040) (lf 136354006221000) (lf 136354006221000)) (node (lf 3227927) (lf 8191327237512327004198) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 109964048269376) (lf 14161191059) (lf 14161191059)) (node (lf 140750441922736) (lf 1116998268757950528) (lf 140750441922736) (lf 140750441922736)) (node (lf 15772442787) (lf 8781650052977196253192) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 107757508804676) (lf 3178833) (lf 3178833))) (node (node (lf 6375612447) (lf 819740900128636956) (lf 6375612447) (lf 6375612447)) (node (lf 14564270277) (lf 1130514566271811592) (lf 14564270277) (lf 14564270277)) (node (lf 1941709) (lf 7453232284685629177876) (lf 1941709) (lf 1941709)) (lf 3473791)) (node (node (lf 783720904639398026) (lf 125351037190184) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 138001058676774) (lf 1728595) (lf 1728595)) (node (lf 206716307144792) (lf 999903581216423962) (lf 206716307144792) (lf 206716307144792)) (lf 109960223064104))))) (node (node (node (node (node (lf 286725) (lf 94561892663303) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 1117021358502264872) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 137999850012710) (lf 6107586579) (lf 6107586579)) (node (lf 16711884985) (lf 84667764621338) (lf 16711884985) (lf 16711884985))) (node (node (lf 1663115) (lf 10469310492) (lf 1663115) (lf 1663115)) (node (lf 65424633159703) (lf 918834385582129206) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287955624935450) (lf 7969660047360073564168) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195163) (lf 999900283755282474) (lf 3195163) (lf 3195163))) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 918844281186779208) (lf 5033746499) (lf 5033746499)) (node (lf 1603345246266892386) (lf 7969660049559096819724) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3391829) (lf 118753162035270) (lf 3391829) (lf 3391829))) (node (node (lf 12819095707) (lf 900805692213379100) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1130484879725854732) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 104465953882132) (lf 7449960551) (lf 7449960551)) (lf 117656804573195))) (node (node (node (lf 1204363) (lf 1026920779927552054) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 1053936877918699564) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330785989) (lf 1130514568956166192) (lf 121510330785989) (lf 121510330785989)) (node (lf 25636552814) (lf 96762392346656) (lf 25636552814) (lf 25636552814))) (node (node (lf 7527046286980775231620) (lf 475176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651925158) (lf 1053947873035026490) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 74771488571400) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 7969876242132420296752) (lf 3244331) (lf 3244331))) (node (node (lf 10256777031044682629126) (lf 136353133035596) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55531042086981) (lf 954875277229064268) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007335) (lf 104463000141836) (lf 15504007335) (lf 15504007335)) (lf 3490145)) (node (node (lf 1859747) (lf 8633977032190565351452) (lf 1859747) (lf 1859747)) (node (lf 44535388921925) (lf 138001461182484) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105521) (lf 693636810684973078) (lf 2105521) (lf 2105521)) (lf 13422362635))) (node (node (node (lf 1122437) (lf 954873081494143048) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 8633995055385167888428) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 138002266832970) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 5369282592) (lf 3514795) (lf 3514795))) (node (node (lf 1695879) (lf 116559775957036) (lf 1695879) (lf 1695879)) (node (lf 1414162721943142426) (lf 125351037190202) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122609909481630) (lf 882806691161735176) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473723) (lf 972885284000301124) (lf 3473723) (lf 3473723))) (node (node (lf 50031738707987) (lf 126459138850916) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412670172896167502018) (lf 1117009263874228308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925227) (lf 101164465651724) (lf 1925227) (lf 1925227)) (lf 3342703)) (node (node (lf 56628540137507) (lf 94561892663336) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062970472097464516) (lf 137999044313114) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056371) (lf 909831588400414742) (lf 2056371) (lf 2056371)) (lf 16643981319))) (node (node (node (lf 9740061023700435124228) (lf 1026937272601968724) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959873587) (lf 100061598400566) (lf 3959873587) (lf 3959873587)) (node (lf 8120901717) (lf 138003608223824) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 972881984257458214) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 136351656640566) (lf 11879456909) (lf 11879456909)) (node (lf 35738221944865) (lf 8486421113790339317824) (lf 35738221944865) (lf 35738221944865)) (node (lf 6778806339) (lf 909801896486158344) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 972885284402954308) (lf 3260743) (lf 3260743))) (node (node (lf 86322065875085) (lf 7084324429206577840156) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 1130484879457419272) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742821) (lf 855768601528057876) (lf 7315742821) (lf 7315742821)) (lf 3375485)) (node (node (lf 1400875) (lf 918844280247222312) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 12348989472) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 7453232287984164061210) (lf 7986798647) (lf 7986798647)) (lf 1026906486276390940)))) (node (node (node (node (lf 286739) (lf 900814492802809900) (lf 286739) (lf 286739)) (node (lf 59926672416781) (lf 7527091331768779194412) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134467) (lf 138001058709546) (lf 14430134467) (lf 14430134467)) (node (lf 892989) (lf 972862187813601306) (lf 892989) (lf 892989))) (node (node (lf 81000833945388945089052676) (lf 105563585773596) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1396180759362191382) (lf 8412679167994082541622) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 761947) (lf 7453160220494521352200) (lf 761947) (lf 761947)) (node (lf 3375389) (lf 7453367404769078444074) (lf 3375389) (lf 3375389))) (node (node (lf 10182981046450943836164) (lf 116561655005256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6644392003) (lf 9150503904843137646664) (lf 6644392003) (lf 6644392003)) (node (lf 1876195) (lf 675616915288408076) (lf 1876195) (lf 1876195)) (lf 3359063)) (node (node (lf 14966841503) (lf 1026906483658801180) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 1130494775330652172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927759) (lf 909831588266197012) (lf 7449927759) (lf 7449927759)) (lf 1105960))) (node (node (node (lf 1597587) (lf 112159514787898) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 7896071249239915102252) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 12752191605) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018049) (lf 111063023042592) (lf 17249018049) (lf 17249018049))) (node (node (lf 647215) (lf 14227767336) (lf 647215) (lf 647215)) (node (lf 9076653868811560468630) (lf 1117002666804314170) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087631) (lf 999873890375434248) (lf 6376087631) (lf 6376087631)) (node (lf 3457325) (lf 7969903263730184568880) (lf 3457325) (lf 3457325))) (node (node (lf 118209782145171) (lf 126458065109076) (lf 118209782145171) (lf 118209782145171)) (node (lf 112713432342723) (lf 963882476483821644) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941351) (lf 972854491231813644) (lf 135805726941351) (lf 135805726941351)) (lf 3424613)) (node (node (lf 12013887651) (lf 8633995046589074866204) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140421) (lf 137998775877654) (lf 51132727140421) (lf 51132727140421)) (node (lf 974931) (lf 909809593067241494) (lf 974931) (lf 974931)) (lf 14228185172))) (node (node (node (lf 13221601413) (lf 1035937874518523976) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605737) (lf 9150539918246993887276) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568621101266) (lf 138001863196740) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211529) (lf 7453250308979743342630) (lf 3211529) (lf 3211529))) (node (node (lf 7600842271574581133446) (lf 126455380754476) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362575917) (lf 1053967664244621370) (lf 4362575917) (lf 4362575917)) (node (lf 6376071249) (lf 972878683709308936) (lf 6376071249) (lf 6376071249)) (node (lf 3375425) (lf 118759604551750) (lf 3375425) (lf 3375425))) (node (node (lf 86871888846986) (lf 136354877866086) (lf 86871888846986) (lf 86871888846986)) (node (lf 8412670172895966150788) (lf 1053959967663145046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355938164705535475754) (lf 909831587729326092) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3424627)) (node (node (lf 88859811120685952419553286) (lf 963864884028997672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854107422429315212) (lf 1130500273828397082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1126035161941164210) (lf 82468741365782) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 774704907143184412))) (node (node (node (lf 79174032212100) (lf 117653784674315) (lf 79174032212100) (lf 79174032212100)) (node (lf 1499315) (lf 7822284278442500816950) (lf 1499315) (lf 1499315)) (node (lf 136903762043093) (lf 5682227753418909384712) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326223) (lf 7969876236634862157862) (lf 3326223) (lf 3326223))) (node (node (lf 1543675923) (lf 14227767354) (lf 1543675923) (lf 1543675923)) (node (lf 1441187618913386528) (lf 8486457142587358347328) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15504023779) (lf 909801896888844296) (lf 15504023779) (lf 15504023779)) (node (lf 3490121) (lf 118760007204934) (lf 3490121) (lf 3490121))) (node (node (lf 120956816408724) (lf 8412490002516081475612) (lf 120956816408724) (lf 120956816408724)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693613) (lf 101165002129428) (lf 7315693613) (lf 7315693613)) (lf 3473789)) (node (node (lf 58827831877675) (lf 1117002666804314152) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535523156041) (lf 138002265882656) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577781975) (lf 765696604417376282) (lf 16577781975) (lf 16577781975)) (lf 94560953106439)))) (node (node (node (node (lf 1138821) (lf 94567328858156) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059404) (lf 8412535047308448284716) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933972254741) (lf 909820591069544490) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 909818389160312864) (lf 2056429) (lf 2056429))) (node (node (lf 112711552868493) (lf 117658213859356) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505339063) (lf 9150620988537844842550) (lf 135802505339063) (lf 135802505339063)) (node (lf 761941) (lf 693629111553441800) (lf 761941) (lf 761941)) (node (lf 3277089) (lf 104465954111536) (lf 3277089) (lf 3277089))) (node (node (lf 14295408787) (lf 126457259802696) (lf 14295408787) (lf 14295408787)) (node (lf 14161633475) (lf 963880277460566088) (lf 14161633475) (lf 14161633475)) (node (lf 1876165) (lf 855768600991186956) (lf 1876165) (lf 1876165)) (lf 3440987)) (node (node (lf 4362346513) (lf 7527136358968959959068) (lf 4362346513) (lf 4362346513)) (node (lf 129206509478091) (lf 909804098395127820) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 7969876226739257507860) (lf 16040943823) (lf 16040943823)) (lf 12214951990))) (node (node (node (lf 872488965) (lf 125351036928011) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 9150449846254446313516) (lf 11879702699) (lf 11879702699)) (node (lf 972894631594852500) (lf 138002266783818) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195139) (lf 12751257632) (lf 3195139) (lf 3195139))) (node (node (lf 1302673) (lf 15435874344) (lf 1302673) (lf 1302673)) (node (lf 16711688377) (lf 1035940071326974010) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 747672309632122888) (lf 778319) (lf 778319)) (node (lf 3260721) (lf 12752191558) (lf 3260721) (lf 3260721))) (node (node (lf 963870386419851398) (lf 125358687682646) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 117111747322053) (lf 8634103159368411021388) (lf 117111747322053) (lf 117111747322053)) (node (lf 2040039) (lf 828755799320117260) (lf 2040039) (lf 2040039)) (lf 3359079)) (node (node (lf 1417349) (lf 1026906483659063324) (lf 1417349) (lf 1417349)) (node (lf 100344827939109294114947140) (lf 138001058545686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 747680006884605974) (lf 679987) (lf 679987)) (lf 1106010))) (node (node (node (lf 1105927) (lf 112156226453511) (lf 1105927) (lf 1105927)) (node (lf 11215908654132681342992) (lf 1053936877918961708) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568553951382) (lf 1130525565414785092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 882806693175001126) (lf 3326217) (lf 3326217))) (node (node (lf 5435957261) (lf 105565330604086) (lf 5435957261) (lf 5435957261)) (node (lf 106115691372703) (lf 1117021358502264890) (lf 106115691372703) (lf 106115691372703)) (node (lf 5973352481) (lf 909831587460890632) (lf 5973352481) (lf 5973352481)) (node (lf 3547567) (lf 999910180299456586) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 85765799608348) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 1053968763756265562) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 909804095509413900) (lf 131407411765419) (lf 131407411765419)) (lf 3408249)) (node (node (lf 1035923583015338118) (lf 100061598367784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 137999044624410) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 765696601867157530) (lf 2023543) (lf 2023543)) (lf 918820090991050763))) (node (node (node (lf 1138699) (lf 125351037190155) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 7527172402059630149686) (lf 12282388627) (lf 12282388627)) (node (lf 119311374647496) (lf 7453115184498247565320) (lf 119311374647496) (lf 119311374647496)) (node (lf 3277077) (lf 7969903258232626429990) (lf 3277077) (lf 3277077))) (node (node (lf 10134659219) (lf 15435874362) (lf 10134659219) (lf 10134659219)) (node (lf 106115624272048) (lf 1026926274868363328) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 999873890375827464) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 122058542137424) (lf 3293515) (lf 3293515))) (node (node (lf 1302559) (lf 7084369465202851627036) (lf 1302559) (lf 1302559)) (node (lf 48933703852041) (lf 138001461084168) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726093) (lf 81369229426708) (lf 15906726093) (lf 15906726093)) (lf 3383707)) (node (node (lf 90068884532267570048622602) (lf 116554273030184) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436448785) (lf 1130496976098770982) (lf 5436448785) (lf 5436448785)) (node (lf 1693419988264583256) (lf 909828290133966874) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 100064886702120)))) (node (node (node (node (lf 1138823) (lf 864791188308672523) (lf 1138823) (lf 1138823)) (node (lf 11611234445) (lf 918828887084318764) (lf 11611234445) (lf 11611234445)) (node (lf 102762974726248130400518164) (lf 1130534359763107882) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941725) (lf 93463186325536) (lf 1941725) (lf 1941725))) (node (node (lf 112711552966797) (lf 128653330300956) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642742935) (lf 954868679756480570) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 765686706262507528) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 909831590145245232) (lf 3309863) (lf 3309863))) (node (node (lf 14295408773) (lf 117661435084876) (lf 14295408773) (lf 14295408773)) (node (lf 55530505150531) (lf 1117002666804461640) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012121219142) (lf 7969687071156861091852) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3318163)) (node (node (lf 3422904355) (lf 8486367050803601473564) (lf 3422904355) (lf 3422904355)) (node (lf 1053955576194228362) (lf 1130488178797658132) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1958125) (lf 8191264177221939052564) (lf 1958125) (lf 1958125)) (lf 12886007872))) (node (node (node (lf 4630618117) (lf 918839882200645643) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 7822338316140471222316) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 138004682702958) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 107756837699616) (lf 3285391) (lf 3285391))) (node (node (lf 1433739) (lf 11543199788) (lf 1433739) (lf 1433739)) (node (lf 1414163272303001642) (lf 1026937269984591930) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 14967029966) (lf 7453250292487068925960) (lf 14967029966) (lf 14967029966)) (node (lf 3522871) (lf 122058542874718) (lf 3522871) (lf 3522871))) (node (node (lf 32437539397651) (lf 15301640282) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111478853765) (lf 9150548947436481200212) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876169) (lf 8191120057635816423436) (lf 1876169) (lf 1876169)) (lf 3441003)) (node (node (lf 30239321546787) (lf 8486529180390187106332) (lf 30239321546787) (lf 30239321546787)) (node (lf 112713566560397) (lf 1130514567211335702) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 104465953898518) (lf 2023635) (lf 2023635)) (lf 15435874315))) (node (node (node (lf 581639) (lf 1053954472319729740) (lf 581639) (lf 581639)) (node (lf 12953460909) (lf 9150620983040286703660) (lf 12953460909) (lf 12953460909)) (node (lf 5973401673) (lf 138004682096710) (lf 5973401673) (lf 5973401673)) (node (lf 3260685) (lf 972878685722574886) (lf 3260685) (lf 3260685))) (node (node (lf 3288604689) (lf 117659958689846) (lf 3288604689) (lf 3288604689)) (node (lf 105565935485086) (lf 9150485886046581620800) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585317652275527712) (lf 882780298453483528) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3342661) (lf 1071975470918910040) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 85767947091996) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848774) (lf 137999045009434) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023324234301610) (lf 8781559983183671934988) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506553)) (node (node (lf 26940786663433) (lf 136347495383080) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 1130534358689366042) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 909811792090497050) (lf 8121147447) (lf 8121147447)) (lf 963856091224653852))) (node (node (node (lf 614411) (lf 136348770959450) (lf 614411) (lf 614411)) (node (lf 1515669) (lf 8412616117599299239990) (lf 1515669) (lf 1515669)) (node (lf 136354006204616) (lf 7231790284410349322248) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277079) (lf 7453277332776530870314) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 112163071557696) (lf 10403111059) (lf 10403111059)) (node (lf 140750441873584) (lf 8486529200181396406336) (lf 140750441873584) (lf 140750441873584)) (node (lf 8634112179769926238370) (lf 6272559594774731063308) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211601) (lf 972885277557702724) (lf 3211601) (lf 3211601))) (node (node (lf 2080595991) (lf 8412535038512355262492) (lf 2080595991) (lf 2080595991)) (node (lf 119310502109321) (lf 137997836746760) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941677) (lf 747678907372978196) (lf 1941677) (lf 1941677)) (lf 3506559)) (node (node (lf 8633859947400709554314) (lf 128649974726696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 138001461329958) (lf 5839167571) (lf 5839167571)) (node (lf 16712130777) (lf 882790194058133530) (lf 16712130777) (lf 16712130777)) (lf 9328869416))))))
set_option maxRecDepth 524288 in
private def p28220 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc416f4c63973a2fd40168f5117be05647fa8c1f0342302c118805d0062034c7e880790c16032c0c7818b074631b45e28c631f6a03cc2408fec9fef1d943434ff583e6086c7f9c6170c16089c7e1c08504823fc212ec1f30c2e182c05980b701720b7c12e8fc3044e3fc60d182049f8707cc05b80b905be097461682e51f7a02ec05982070c2a182c04b80e5073e31a45fa82ff170a318c7e8829300b201fc605822d03be3f0a370c7630dc13fbe1eb805f030202c4334863d0dca12b41ad4fed829602c43438c3f8eca199a0f9c1f3187d3f5e079805b1fad1ce630a87389fd70b7c06782e507a63fa60cc80b11f8a1a427f3c083029d3f8e2e385bb00c601941558b629fb702dc1314fbf80b2037c7e8822b00fa3efc0c7818b030e31b45e28bdf1f6a3f6607980b11faf199c33486390c7a1a1c33e814b095a049a7dfc22b05c60b7c14982e50c7e302a7a8c1871f6518fe0ef80df1fa2066434b863f0d6e09625d5c05d03921a6431a864d01b63f44528800500cd294602e81df024a07244e9c67f0feb1d0c34e47f3824a019c33c87630c9907ce0f980c50fe907ce3f982b103e61fbc60f861905be02dc05e818704c630b41058b9d04fe01340b780a08feb1fcc1498c0b03e61fbc60f860b017208ec616820b173a01340378b8503be229c0f788b88fe707cc3f78c1f0c320b6c7de8b6305ca0bc45fa8c2d1fa2037c1058b9d04fe020402680a1175601bc0aa816f170a061c7d9803901da1a4e0cc810d0d260b763b2867283e70b743f98c3f05622d8c17181f301721fd23f9c2dd13a60b7a16ec2dd0fe5274e0f980b9018a1fd6122823b18163efc61647f38b8a16ec0c7818b18da2f1462f8457088629423f8c2f1187d1fbe30580851fb1147e0438f50871b190434f42dd831e12c463641f38b8a16ec4e882dd03e6063c63684bd08ae273a0f9c60b13a6271c3fa8fdb183e07c40f9851f119a159c27287ef0fe21fcc4e88fd71fc60b6c16f82830172091411d8c0b185a072434d863d0cd20e3405880d501b62e745c2804300dd0e367da838d0c5615347f2c7790e7b1dac39e4fe3987e0b9430589d3138e1fd47ed8c1f03e21fbc3f98fd705e230b47efcfc318d10b7630589d3138e1fd47ed8c1f03e207cc3f787f10fe627447eb86190c2a062c7e58bdf0286254c5fa817102de03dc16e8fdf05fe3f8614a81329fbf062c11d80e705c6033c141829f07a6302c63481c901c23f7634f80b10c8219b216ec2dd05b53f6e3058fd9848208027ebcfd117e93f5632e863d0cea04327e9c37f18d53f460bb817902f62f7c5e28fcf81063f2a7e6c19d0391275616e8bc48a3f147c5b189d49f9703fc0a94fc984a63f1e05886b11f8b1d8c3324fc381c6094c35886350cca02c41eb8c5e9f83012c0504fb587c6317a5b1c0c3018a0b8a4eacfb50a3e3ef45b18fc1048a08ec6058c2d1f7e3c8c4ea4fbf83be3efc5c24fc18a3e3ef416d8fbf170a228c61f82f1185a077c7db8c0a9f7f011c0374fbd816e3eee05c82e29f7301941228fb7834207527dac51f05b60adc61f4c6b80c201ca28fcc6b0a3e181c61f4f9d80ca09140d081d698d7234c28f84590c891ce605c80e90c970bfc16f46458bb2189c78f8f108a3f192c30586450a3e2982322c6150b763e7228fc64b0a7e31ac51e853314be178427586270ef6191439c851f06d631a27d9c08302a53c8e2ec8f228c9717643254fb1852630fa16ec295187d0b6e16e80c905b5192e31387750c961d545b185f89f5f182c124859d1f5b032c16f4fab866e1afe25184328c93192435f41ad88de18220d5c1ab035a173a7bac4a71ee9191e323875e9f531d5432587751f4f17643144f7d9efa1b027d2c7590c8a1b4c1744fa384de0a027d0c5ed1f393e7e2f6862d1f3b0acc3044f9b834a00ca7ccc64b0d9d3e5e3678f958c961dd47c74f93834601340de4f91881211bc7c54f8f8bca18a27c6c409094a3e2e08e84349f130bac14686cf0d771ddc35d4f8789b21c1c3b587229f0b129c7c1c57d0c411d3e3a785b88e131d6c3844f818e0a1c4e3bb87129eff1c4c7bec7770ea91c3e3bb870e9ef7098412d80ce9ef3167c3104f77805a00bc27f4f75812a05c27b9c24103f93dc6251858106820f1a7b7cf111edb13647b5c7590eb61c927b4c5e505153d9e03080e900dd3d96030838300e53d8e12a8f618d321d8c3584f5f816e02ec26240018012001400083d706d610fc1ad81271ebb1b9c7adc7430cfd3d6606080c700653d5e2e9850b1eab184c397875b0ed906960d281a70b9d3d4e043860b17063d461f483a29e9f17ac25f4f4d8c0e11fa7a5c3ed019d3d26030806e9e8f03dc0904f458b06188222ac6e10ec61bf2228c4550b7e1142261cb7d09022e0a25fc4c3019612fa7a1c61305d21da43b586d09e8306ec0da80329e7f171479ec4a70c413cee249838b0ad23ce62418f378c261c4c79ac7770ecd3cce0d481fc9e6317442fc85071e5f1d5c396c76b0e593cb61098f2b8c261abc3a4876e9e53123c2424f2781fa041c0b74f258ba2176429885851e4717e4790c6271e3f1d5478ec7770ee93c6e2e885df0bf53c66205840d00653bee1338ef185920afa734cefb1de214747344f17835208fc0ee4f15891e12b420184829e1f117c1fa8f0e9e27070c0f04f118ba217da787c35706f1) (q (ReplayFast.packedGroup 6 0x3ede05b80c32025191e323870c9ed708e47db4b879ed6136a5b1c2f105b5053e30588f90c16053c47247c38bb217e20a7d091029e182c484414f829e421a360c5c7145d053e30a860b04fe0adc0a7895105fa099c5f587c305821b0436587770dae1d543c08f1b09a23e9a3e1c6190c160b2c16688d1113e08840ba414f8bca42443058fbd16c60bc45c38083030e3d440a782e300321f043e181550452092403781f320d22f947e58b73203e03647f44b8784fe099c84186190c1605bc5e7889f059a2e1c160804d20b61b145b5875b03be1af414550938ef21c563b58714a10f171c8438c30a1230b24848826705821b2c36b87811f1e182c2588942a123182c47247598eb61d62847c66d016142365e98fcf1771422e0858280a1133f3c5e845fb8ba217642fd840109221d5c20d87078ed61c1a843c28117422f42842c0e92025420e30588b8a1030814608507f85e22f427cccf990d8141f62f184b50c5141ee0c382e29f9f06147e75077810641da83cc083006e00e45ca8ba720ef03e40b38150a0eb099c160501b805a00640de4ba38ce61d943274a2f97420a024e7cbcd0a962f62325c64b20d11ce605b87388987130c5b5464b939e09245d186150496192a4e7cba30fde092c2dd86150b8a05dc0c3818b031e3fec17f82db08ae0a0c5178c33187a406c4e884bd139d406e1f1824d04a22edc5e8844301e64152517ca31145e12f461e4fc1845608b45fb4fb187da13127b1c05b183a305480d81831f612e8e1258f63202a3f0413f8ba2a0e30f8c6014ba3849218640b78ba300ca0a4c7de82e303aa02f400d80a1170e22225d1c61902de2f845e48ba302ae2222837c18b052a0b8a7e0c24b202a09240c39058974303e47a84b8b816e02f47e04b87974241bc5c38157171541be0b08159173d2e865d08bc702be2e327b1cf6320d2092402380610c1601bc03980bb0a7216727f0c06303163f827b1c7ef20e23d447fd90691ff241bc7b1825d03be41d45b550178c16405c2ce50758c32232c45f8143111241ce13f816e9ec72dc40ef88a284bb0924116805d0c16067412e83d30b3a14647b1902aa0e3171c2e290710316061c13f8108a0e341a41249058a0df41a4124817720b141b65f7817b177d416682c82e2a09b41345d68179175d41ae0bb8be302f205ec5e68fcf1765163e02e866b0d3a02c42c781d0a0d3092c80a506783ea02c461f86a4a0cb1d8c351505985620b7a7b2c0471ec918f617282da8c6b017411780b10cd218f434d86650c6a1ac482c5063810a09043058201040a081c0cd825ca0b341647e6500ba0163f32830c7530d35417e34a905d8ea61942825c05d03be412a82dc0e500dd416614182db20af0b9412c505580b602c4806812aa0a71ddc360505186220f42827c0cb05c541360bd817f178d1ace35286b304a9412e01c80668cb71d9432d50499f8e0952823c2831f9941165e4851d17ad3cd62dc86131e6a1d2a821c6650d4602c40a281f8a08318a481fc6131e6a1dd281ec04d014140ee3b286a4a017402c34d503980ba40aa81bc17902b202c404790358cca1d8c32c5033809e02927fec619008601140b946438dd602c4321866e8c831a6434f86350c8219343748ffca06319a40584ffd9ffa01aa817c7530dc940b60cd8204a05706740e550298c2a171c2dd82ab05fe0b6a813c30708860d82812c51d06b9408e0168204a04309041024fcb82f205ec5e78fcb1769407e1f28c24a03b152c18384810729406e07680f31ea22f32804c0f32011406603380050249405e1e99004a02b185c30a85a88d671d943595013808a01ba804d009016140463a9867ca01f110c5db500d8cfa402e3a98668a01319ac7ad8124a00f036c802c0b10cda095c801c6410d7140067ff8bdd03062eb27ffc17f03022f0a7fec00906b93fee03d807d17993fe607180db16fd3fd63b186789fb3016c7ec4fdf80ce3f460588fc59f8a19327d8c4430255302e122806505260752345c7430d152e7630a80b70c951fc6178863f85260b6a31cc28305ca3efa12ec22d00ba02c47e4866905ca18f416d869b050607220f9c63904ba07cc103821f0442013460f8c2d00fa08ac31f80c302ee063c0c58c6d178a2fd47da805b01be02c4334863d0d363ec460587f11f923f344eac2e505060b6a3f8c1df00de2e1231fc63903e60884616821f183e08ac03e82070c7e05547f38bdf0fe2275412282e305be0a7c1728bc500b605fc7ef49d597ea18e40f98221185a2e745c2821f183e302c02e87f1045601f41038fd113aa0b6c1728fde8fe318e40f98221185a013412e8fb11816077c3f84fb180ca09140d08fb103a93fb60bf812497570914155463f8c7e2fd25cec639009a01847f6463f973a031431f8ff5170918fe31c81f3043e307c5ce824518160884616822b13aa0b6c172863e93ab18e40f98221185a077c10f8c1f033a08ac1418bab13a93fd631c804d1fdb09740374fbf84a63d840e44c638ec61a625cec63903e60884616821f183e013412e861505be0bfc7df87f19e922e1231cc639017a1fc231ccb9d03e63fcc5fa80d3047601e47fa8c1f18c61fc4061818f0316061c6368bc517be0564079805b1f6a3f447eb80b10462302c0ea8283024a19ec31c86870962052a3f8c1f31fe608ec3f84c6383e63fcc11d8c630fe3) (ReplayFast.packedGroup 6 0x2e2a34ec1cd0506063c5b18c3d21c22f4403d80d902ee016484b90b7181e3f5c11890d4839b43840bb87f30d3a2f3c5e882f103991a760bb87f301b2016403d80f3215e2d7c33f815502b21d0c0e6866b0d3a30041788b929f6b056481e8b948b1304a42c48bfe98a703cc03d901f0291162609190e1032203640bb805917a603cc2c4815503323ed434a4589a1c22f4c03d905101b205dc05b80bd00b240a46249071006a00dc01d8b9518820284051903d040e0efc6118c4703be08b41ea8fc8825303648708177016e02f402c82e502520a0c16d858917a601ec629902920a231248388035006e00ec5ca8c41014640f41df8c23188e077c11683d51fa201b2838d0e117a603cc03d80d9019602f402c860b00d219343b1863300260c041d18c47060e310a828c0c9017a182c0cd819d2101314e870828305b62f4c0798123032205dc02c84bf087a049c33c87630c9a314c814cc4306da3122629c61921c205c414182db01b2016403681df18a6308a80fc6891f6b1d4c33e8127171f10f425f458985ca04a414182db17fd04a617280d921c205dc02c8129039a2f2403d90af0cf219fc3b187430cb2193433585890162036405b80bd00b23ed40338035006e2e3c81e80a117f2087c7e04fb5a1c22f2403d82e501b202dc064824d17f240f41318b8f040e307e01b8fb48b1341c487b41cda1c205dc06580bd0c32185c30581cd0fe616245e7814f212e168c5ef9051139d16260bb87f301b2016403d90af0cfe1d0c335869d0b1230023f9c0d903be08b43f9458980b205dc857867f0e8619e43b18659039a162460f4c4f8a32167260fc0d9016e032402c8263040e407c62782350b46307a80fc07b019202f4305819b000e08145c88fb582b20232627c07b02ee1a7406580c90c16074428c859d0b1e307e84b8c1e8b1301640bb90af0cfe1d0c354869d0cd601ec06c80cb016e0324305819d046202c40e8851904c6167410381f51f6a16240c78c4c839b03640bb80c900b2313c03d90af0cf219fc3b187430c9a19ac34e81cd03be420c600c1770196032430590cb033a08c405881d1203e14642ce8c2c82530b94870861902e23004627807b0c3243840b8805902ee313c85786790ec6193433f87430d3a07340ef867d0ea61a2407981550252052c2408c531856063c6114c538192420a0e6c0d902ee032c06480590c161fcc033822d046208d400390cb039a087428c859d183d313e06c90e102ee032462787f3045a08c45e7821d1799313e87080c903be314a094d0e102ee016462787430cfe42bc094843d097e2f5c2218bdc989f03640918653189e40a2629d083179d313e34e866b0c3243840b880d902ee032c06480bd00b2182c01d90f9073e0efc04f8c4f18a608041eb8c13046202c287cc007019243ec0ef90f8a1f703640bb80cb0192016430587f3039a08d428c8c470b3a07ca814c61921c205c40b7805900ce077c81450f9a106309a814c0c9210609fc8148c2298031864870817102aa03640bb80cb017a01643058bc900f603cc85786790cfa1d8c3a9864d0d12052c87c8c05073e0efc6018c0718020db401d8068a1f3120487bcc09031e2ffa87ac07d17c6134c60d50f38456308a878c27f05f543be1b4835ca1db14640eb50eb8196032430590e98a561672816c0c9017a182c7e681c9203340b45f147f380b2406438f869f0392003c00387f2a033016432a86812031439e84b8be2a1cb036406e8bf0a1c7168c5fa50e18312061c86fcbeb189643762698c48a1b7425c60880cb019202f430c86170c16420c2d18c4d0a96311c828c39f20a20e8a86cc0b10cca1d8c3588258a1af0f8c5de50d58162434e1ec83e318b13ed6118819d00fa182c335869d0162074428c85890b3a3ed4636507b847641ea868d0110d11433e18183d7187f004c0588c3f0c6d433607b82808d571c7c35550cb8c163034864c0851fe1431e14a8b62a12f068c84b50c580c606342258134a1870e8c61346dd8ea61b72860c0f71fc11bae36686ea843b0204305821d040140d681a80b0a17f199c0584ba38072016406c815700d22e8c08650bd810a28ba85dd09905dd42e60738262a16f05540ac8b93a07a2e4a84bc60b010a425a85ad05f0331302e0d08c0aa1670164068808d00d242c682e865ca15f03cc09250ad891e100c25684849ed701947b550ab830e42a611d82dea14f1f0c0f086a10eb91f0e2e887c2a14b0b3c12782eea13f0b241745097846e0812517c60b212d053e0a7909f056228ba851c7790d871dac3614b5f80b203640bd8199024a404434a4a2f96be3f3c0a785c70b7628bc154509f96be3f3c0a785c70b76427c15482ab2143061c12282dea13f053c30588f912120b2484f82e904960acc4a885d11e46161480a509f8c16250c47c86d10daa1dac36b86c30f020b042d8909d896218a2842c0612109426e38186cd0cc52d7e5af8b9f04fe2f4284ac6ab0e3e1982841c0e70442098a81ec08101ce088481e4b5f97a242545af8b6b00c2011c03780b9016e0b7c5e94b5fa12a2d7c0a790830c160acc47c890912a20b245e982931792077c17487c321331d643695095821642540a75097835208fc10250958b8e0ac4140509184720752843c5f91fd3184c3ab876b0ed11a863a486a09f8b02c47e280689f970064021817502a1))) (q (q (ReplayFast.packedGroup 6 0x48c35a839302822e4c0c789d5173d04fe09f81230d6a0e4c8708129217a3fec0bb80590d2a1a7c0588bbd0b1b16ec30585c508ae06442c681f28d3f048c31190e1025242f47fd81770cce1d94343814b01e61a7c5dc4695827e048c35a839321c204a485e8ffb02ee01640a38695016227545dec18f177730441198c4c93ab04a485e90e102ee032c05e80590c1606440f982331766307422184811716306433f83a30e860c0418886e706b60da4609469582ee19a43a9867d0d7212ac0c78695171e2e2a35cc6690ea619f433287630d22048c311812921c205dc02c81910fe22fa435c819913aa42ba35cc1230d6a04a406580c9018602f43058bc309022efc1d186b906222eea091c6b50726438409490bd1ff605dc02c812303161a546088c4d046602c433387650de62edc80e8c46976f438409490bd1ff61ad40bb80590726313460882330162032c06480c3017a182c5d6c3a30d720c44620413f828604fc5d4cb93031e0e4c5c981f3031604a485e85bb0c16171422b8b9f0b1b08cc5d98c1d088616345a74b9f9726062c31181290fe21ad487090bd1ff605dc02c80b10cd21d4c33e8bb71716110c61e4b9382aa188c7da8bea939f1ad41c9812921c2032c06480c3017a182c4e783a30d720c445ea4b8d885e11fa5c5c059024d2d8600d81d696bb110c5df49cf825242f487087f5829e273c5ef474d8a960e5235cc6690ea61b94180803100b20da4876835c8d6f0a0c0ea46b587260f941eb8c688d631fc461e469f8fe22eda34ec44320a91a5634a8c4a8cdb19940584623a02a0e4e8758128839f43cc6084129839e062c0948bfe82bb3fec5e6819d061904a61c980cb0192182c0ae859d0a32073c0c5869d025205dc02c908d17d64144625807b01b2434c18681df0c450e4e0ae81cf03160e4c11686238b46308a1c9c1cf03162ffa0aec1cf03160574187cc4d046a2ffa0aec1cf031631340e7818b0d3a312c87281cf03160c3c0ae839317fe032431181df2195188e1f3817700b201ec05886650ec61ac40c580c9017a182c6088c230402081c12a4393839e062c8708bd282bb073c0c590e102ba2f4a187c3e721ca43840bb80cb017a0164305830f029e425c7fd89cf01620e8c334904517ae0c04188875317aa1b94877430f839e062c5f583e721ca05dc02c807b0162057433287630cb2073c0c5807b019202f43058c11040208741038c1f1729057687280bd0196182c0e7818b07ce05dc02c807b0162199c3b286870d4a1bcc0ae83a3060219a43a986e5061e2f845f88bed06da4092187c1cf031643720aec07b07ce05dc3058beb17fe41445b08c470902152c56581f507260e5415d82bd0c4605720e7c129017a182c06481cf1fe22eca186cfdd0395073e094869d1786435c5d881cf21c22eb403d81770196032402c860b04620c345e2859d0a320c3c0e5869f0e3e19b435a430f83be168c5da430d82522ec4118869d1786435c0e790e1175a01ec5ae817700b2182c35b8bbf0902152c565862305760af45d780d90162199c3b286870d4a1bcc0fa8393072a05762b88011061a0c3c79a815d02951ade8708bad00f605dc06580bd00b2182c1d18bbd06020c4428e8bbb06d20d7437287530cd21ad605880d9175d1a76094818f0d2b06345dc425987ca31620e7c0c9017a182c0cd819d040a2eca0e6c253039d04a609481cd17d5094e7b08258839b04a434e8bf30d2a07348708bc70d6e094c35a822d04622f945f1825f0fdd1ad68708bc700f605dc06580c9017a01643058be905e22f9406d86b917ea167428c82590d6a1d4c34d81cb2056406235ccbe507ce418c31a8be28d6f43845e3807b02ee01640ef8be917ca439c35b8b628d2b04a4870869d0d2a2f1a34ec18f17d51a5603d82e5039a04a40bb805917e61a540ef869d05b62f9487386b78506439411890e307ce402234ec177016e032402c90511846098c84b90830b46436c1038c11172a313411880d107ce419a34ac0c902522fcc17281cd019602f430c86170c16094c34a822d0462308c6088205043a00c45ca83a318920f3462383ab090227ca34ad05100f605dc06580c900b2182c62480dd07b202c433487530d36072c28c859d189a14746214681823a10e22c4c76b0e9a16e2129c0f3039a04a406480590c32185c16d828304a62fbc2408589045a08c45f28be3043a2e345f883cd075627ca2c4c05902ee40b434f871f0d0242ba129c1770196032405e860b07462fb40188443040a04ac5f1867f04621fd47e641cd97c204a62c4818f0252073460484d3180d07360c780d921c205dc06580bd00b2182c0e6869d04a61a5434b87530e8618ec328867d0cd61adc35c806703be07040df8bcf185601ec07980b100260f7c18090c28d7303640bb80590006001409386b903be070461580b108860f6462c46b98d7230ac2218c248d7303645c942538d3a063c06c82530cf21d8c3588b8b0d722e4e11682589717063c0ef86b99856134c614425382ee1a740c790e100b2094c0ef8bcf185603cc25a812684a705dc06c81990c2a073414182db0d3a0bfc0c790e100b22e2c03d80f304a6049c35a86b9096a1d4c38f8c2b0ca219b4116806d01620fcc6334b8b97ba12d409380ef04fe2e7a129c155031e05dc079815702b2049c25a8c2b17362ea41168253040e) (ReplayFast.packedGroup 6 0xd7a09cc23900ca0a6484881db005a146409c843d06bd2b3e0c08c4a93ab19a43a986e50cde311a12cc12313aa2b3c52885a304b207ca528c3d307ae13145284b9b8ba23c8a5c9c12304760b7c1788be8959f2754091823b05be0bc4567817917d12b3e2d189d503e608ec09182df05e22ff409189d504760b7c17882e500f6016411a80b10cca1d8c5f48691216e0662556c2311f9927566248aad17fe275409184c5012e01ec1f683e918861a54623851d060e19bc10e8ab98dc61d943794aad87ae0f6c2d18c5e873f021c1cf49d593aa310a528c3d918b908763a6838f18220eac10e8b9493ab0db41eb807b00b2312c5ff81810b461a54187851d016219a43a986e5096a0d7a004c0590011025e8728096934f02c480681268eeb08b460141cd82460164305824905be0b8c2ce82e5050614646128c0303be0732358c0b10cca19a43b187530c9a1b94004c06900120d6a2fbc13b02f241345f5851b853e0b8a0c8c60b028b021c1d14097828a025c0a3c1230989051604b86150c2e0fb42d48123019a2e6c04b83ed0c2a185c2d48123019a051462482df05e230ea0a2c09707da185430b85a9012e0fa43588145188e1fc461b4145828a1ac404b83ed0d2a0644119836d07a6033406384ab00f6016430583070a962ab40a38ad30a3614fc2a18acf03ae2b5c2e9819b1f4e07e43ba86a70eee1d4c3aa86e50bee11841ad41478c160db429c8aac828b1ac404b83e9019a048c0a18147028a311c17182df05060a7c1728bef16be2efa0a2c3d300f6025c1f68695032208cc02c8145016219a43a986e506da0c1c4ea46b1812e06441f480cd02461ac44d38c4705be0bc461b49a7812e0fb42dd85c30a621a5406681230c16152c569851d134d1ac604b83ed0d2a064411983e907a6033403d812300b2051405886690ea61b9434d8b93033a147433781d114a2311a0c8c09707da185430b81910b51190e117823517f1064632190bd03223042321c09707da1a541f483d3019a030403d812300b2170c2dd8531173e2ef455c8bc5043a2fdc11a86b120d6190a55cc6190c2e02241d583cd15712ef63058c19188e080412f82de9573182c55c8587156d2e7e04b83d3019a01ec0918143177a2e7c5e2821d18220b7c1788c0e978b425c5c84bbd812e0fa484b8c18973f00dc18383ab011e19743a986e5173d19fe30583db0cfe317a5dbc60b0cfd2ea63bc8624973f01641b689d5971e0d6a358c51d0cde306a33fc24721d1025e04b84b118ba2e7c5d48c4b13aa0c3663686b104660f9403d8059033a19fc28e8bb706192e7e2588c1d173e312a5dbc1df18552ea606e8c66843b08dc10e46b198121ac480a467f824608ec33f82de973f182c7e14b9d8fe230ea5cdcc4305be0bc46194b938246269e5ff89a705bd294614182e2934f0bc45fe469583e6313231ac0db01ba30a222ac0370121094e0ef8634825301647e681df186e0bc461340978c1612c404b808707d60e7c1d18c5d074a0c041888c5706d2319c34a83d701ba182c2ce851907f611544d3409789621a542588c67012e094c60e812913ab05e45f949cf83be07da094c60b0b3a14642588c610246312c171812918ba19be1ea8059060e19ba4d3c0590cdf0db41ae42538c16432204bc4b118ce030405d8c5d1896269c60e80970cde3ffa0fbc2531f99025e09182df06da12c463080dd012e01ec02c81f7045630ac33fc2f1187907de1ea81f682530a0c63083d501ba01ec02c86e50dce1d4c3a186690cfe02c41188c09053e42bc09449a78c163fc20fbc0b10cca199c3b187650dfa1a941fd83a507160e9c1d581f718ae2e6c35cc20720651ad63b186fd07f5163609182e30506309c295822b180a067452843939ef60bc47f140978286051c2c6809707261a561248c4a87272f0c0918c4b05c60b7c14182e516be2fca04bc07b0c161a5404383eb07460c0404b8229049231241c98c42812f185c3058695010e0fac1cf861907460c441e8801d004a00c4091859d019e025c34fc53303791a56240858d028e050c0918129188e092417182df05060b945af8bee8b1b163462582490cdf41bc61e458d80c61634621824902460b7c83784810cde021c1f580cf04c22e722c6c4810d2a182c337808707d60e8c180869f045209242c68c488d3f185c30584810cde021c1f5839f0c320e8c18883d10602018c09180cf0b3a039c04a85390d3e31248378b9c8d3f050c1b6858d03e2269a337cc47049219ba34ac0630246186430b860b0d2a021c1f5839f0c460e8c6088311049241bc1e880cf01ce2e7234acc19188e0904337d06f186d188e042860b0486081401883eb0745163603d839381ba0db47f74123a1ca048a0c8c7f1181d050685e8c0e827f19bc0584129978612045df41238252063c0918c42825304fc311812921c206443f88123186504fe091818b1885048e8708129217a3fec0bb805907261ad40918bdf179a273c11980b082470e4c09490bd0c1604fc0a08acb0246063c6088c4d176e152c6234123827e182c0a08acb02461ad41c990e1025242f47fd817700b206442c681f30162161c34f8ac9175214e40798aab06da2f020a0c13f024605dc02c81410d2a063c6298bb88d2b048c35a839321c204a485e8ffb02ee01640c881f30d2a02c411989d501e62eca34ac6b90283)) (q (ReplayFast.packedGroup 6 0xc3c31a814f00fe1ad45ff90bd1822073c2a58695048e1ae4372818318961bce1f68bb68dcb016435b80b08d730f7462146b780b219a43a9867d0d6e049235ac097211a1ad40bd8bea8d6b0c3c6118097211a2f4c041812302a603e45d38635209619343b186790cca08b403f80ed00b202c409383d307be10f42648c4a8d3b016433286690ec61d4c37e867d0d3a2f045c48c668d3b0db41fd467f87d62eda337c097024601641f58623032200bc1888fb317aa2f3c5eb8bc91ff600ec1b480db03be01ac32687630cca02c41eb8bda8c87309c606854b185917de041812302a603e46068ba520962fda1afc52b03ad0c3e04b814f0246016430585a317a6423434a808302a641e4017830f00fa08cc2a58c470746310c1e983e921ca3124625836d03063f12187c139046e304210ec6190439097604b87f484b32ecc5af8be2843b020c7f38153004203e406780e702e9051e370864c8273025c091860b17a63044041902302a502be05886b50cc9025e04b80db01ba30a4057809701b22e4a094cbff0d2a170c2dd860b0a62310c28e8b56815f025c06e8c48812f096409c80af025208740a3860b07a602b404b807b18522edc60381df04ba276c0f789fe828f051c6144129827204a480a414180b2077c0a04147983609041874129843a04a4057812304920b8c1af822b0bee0a0c03d8c07053e2edc5e08c59028e03cc0bf869c8bef04a41af822b0246087428dc24905c60a0c16f82e500b2273a1afc21d049204a4057830f82460b8c14182df05ca01643058c1b010a28bc3f78205180e081c0cd81df045a3efa12cc139202908760578c48825302bc09c8c28815f04e409483d3015e0f5c1ed8c5f0cfe07341eb8c42825304e430a86170b5204a4091821d04920b8c12c82931865096609c8c2504b21dd40e6425982460924171828300f601641f68c0318ba077c116818120c602c48058c14843b310c094c1390c2a185c2d4812906da025c3058585043a09242ce85390a6614dc58d8b1f0ba63c8a10ec129176e048c10e84c5159d08761b6813900f6016412c90f3016219943b1864d043a2ffc0ef806c84b3087412c822d17fd0966094807b00b2182c0588c110c46090c62789d4843b04e461141298272185430b85a90252033409183ed043a2b3c28d8ffe843b0fac1f68129217a03341b68139012e048c02c85bb0c16171410e82df05c60b941418293053e115c12c835f04560c3c5a781f115890d7e1b6813900f6016405886690ea61b9433e835f061e30f42fb8b5c861f30ac2218bb484b3307460c8bb3060e3d8c22186830dd60d6a10ec3eb07da04e403d8059043a43cc0588c4b0cd21d4c372836d00b2311c18384b506b5087609490bd182104a609c86150c2e04a42d441f7861e190c0f94129819a04e4091805907da04a40558181159e302461582df05c6077c1728283028207dc60e4141819a030430582050402066c1038fbe82530fb4066813900f6048c02c814105c60a0c0948c091856077c11680b120160962094c139043a079c094830d9f8208c45fc4129843a048c066814105c60a0c16f82e507d60db409c807b00b202c433487530dca1a6c18685f7025230122fbc07b00b202c433487530dca199c3b286f306da025c183866f072a0d6c28c843d202e07bc5cf430d819a0164613830706b63084221906f17690876066812302820b7c17280c1027201ec3058ff10439096630580cd0182048c16f82e5043a080410383eb00b202c433487530dca096480b8fc90a32077c3378c0484b30334865421d80b230345fb822d03be43620a0c0cd0182182c0a08ff1182105061f580bb01820db409c807b00b243cc05886650ec61bf41fd83a517fe311c61183ab074e077c8248b950d72310209cc1230272294462c8a5107a60f8c2628c66827304e412c8b9d0281051e1f68c668283312409cc2590472048c2fb821d04b204e40a087f1028e30f20a0c21d02820964091823905c60a7c16f8139012e16ec30585c50956115c5cf839304be21f40f78816843b310c09c8259047242f4032809700f6016430585a3177602c433387650de6304434a874d188e021c5d6413984b204e43f88c3302720964091823905c60a7c14185f70fe242f403d805906da2d840f9821d061a0fa40a08233016219a43a986e50cfa2e3c1af474d860e1d321afc35b00220c1c0958bbe828309643f88140861b0c3460e421d86da025c03d80590b761714255821d08ae08cc05886690ea61b94807860b06bd2d8609c82590fe20fb461e85c502720964091823905c60a7c2dd83ed08ae17dc85e809700f60164305821d16c202c45cf81f1096a2d3a5cfc4b515892d861f5813904b2048c11c82e3053e17dc02c86690ea619f45b08bbf01e62e26221812696c319a43a986e50cce1d94379836d02720964091823905c60a7c16f80bb0182019404b807b00b20c1c337835b071e146422183a507562d845c4825f014908762698be28273310c2d18259012e01ec091805906da2e7c0bf8acf0d2a2ee41f48c47060e087437a87530dca04e25cfc259217a168c5dd809700f601640588b9f0cce1d943798c4b0d2a0fa4623830704392e7e1b685a304b2025c03d812300b202c433487530dca1a545cf8139827230c25cfc4ab0b76182c2e284571772110c1afcb4f0b0e) (ReplayFast.packedGroup 6 0x40ac7e681f5021e13b420282bd0bce083424b8f348c7342d4033463580f603c40ab81488bef13ec019458d81b6055c85a904a8b171d24357451b81b6412a1d1c5a10c4101ce031807301ee3edc09940739a7a388406f8ded00f601746c0803d00e60e047498e911d1e0f5c1d990368163199c0588e0907ae38121c9c39302b2055c68143939a56057c6ba435f8086018c82d41cb8396399474f8dfb1d12371c02e822d00f605fc0ce8e3901be054c1accd4f041607d435287650cce02c4779830d87ae3baa0e5ce651d3e37ec7448cd71b8e3ae418681cb061d0aee079817f00f619343b186790d0a1a8c5c5814903ea0aec1068f15091e3cda0e5c0f301b6067403d81df045a017401c904b0c9a1d8c31986992086004c0e583591dd50c3606d81df045a38e41868157061f09fc6c7430d81e605fc03d805d02961a2434387530eca1944333806d01620fcc779425d84fe35f2129c27f1b0508760ac8e16839b15e411340a980de171c2dd80a91f9e094a054c1cd00de02a47f180e90b8e404c14041cd845202a684b8141015201bc11d82f105be063c05b90c7209a053c03f809716de2e0c5b883df04620674131820703ea073435240a9a12e02a20fbc7630d0902a60a0809704b901be054809716ee0c3410e80610c3201bc82d80b703ed0c3607c8fb71f650a7e077812484bb2dc42d1854b170908a604b8b74843b011404186191f9507de0ba8fe6829f016c02e8bb0815302a45e94123848e01941af40a9988e048c85e8c1103ee1a542a58beb012e2ddc03280a9029d07de5f58c49176e0fb42698c4a83e706840de41cd8eca199c05580b08247048c80a81cd21bd07c6121859c839f01840238070839b0fb404b8b7700c2182c26280c9016e1674023853900e1057633580b082a7010c030905a829f312462386190c2e182c5ca83cd02e20eac0ac89ae8283011c7b3413980863d9a091c09716ee048c042860b046e08140748023003601ba094d0350121048e60885a30fea16ec04b85c30c1614c45bb8c4717fe310c34a806101d214742a5812915a6050c4e18ffd00dd02b604b8b768157025c5b680e116fd01d602480748153010c82d4097824604e40ae8097048a0b7c17182e505060a7c05480ab209a07c41f4821c815702a40fb8096815304e404b8123048a0b8c14986c10272025c091824505c60a7c85e815d20021bcc12e40978272048c305814f010e025c0a9802f074603341f482df05c60b9414181f0812f053c04381cf02ba02a40558139012e048c3058bc9179e02b45e6824105be0b8c10282e5050600c40a083a2815b073c04b8bcf1792077c5eb815d015a02a4055813900b207340f99045205619041b68bda839b057405480ab0272048c28d414f8272048c30581cd0106054c0169021039a3f3c09c8229029e07ca12cc7430ced053e0ae8097029e41ac2a5906c845304e4091824905be0b8c17282831f6207c6041812302a603b47f381551f9e05740f88b5f03062fca0f8cbaf02fa2f0a0e6c1cf02ba02a40558139012e048c02c860b17922f3c0ef81cd010a1fbc1208205040e0b7c171819b0c71073604b815d015202ac09c812304ba146c5e6415d839a43940ae81f103ef19fc80a41f182720734872815d02460914171829f05060b7c17290bd010e07c47f38153061e08740aa80ed07d6096411981f283e3048c09c90e5045205760e680870246182c0e7815d02a600bc1d180cd07a60fac0fb866882bb07340e78139012e01642e185bb17922f5c5e781df045a19bc0f9853107ca14740ae880120c507368728139039a048c12282e3053e0a4c16f90bd0c2a0c3417f83930106048c0a980ed1fce055409c82e305060b7c1728097029e09640f881e904be22fa1c9c13902460b7c04b814f04ba2f3411581f103d22f3c2c5839304be202a2c5cbdb178e0fb42698bdc861b04e40e68123048a0b8c14982df0c2a0c3417f830f8106048c0a980ed005a3f9c0aa8139048a0b8c14f828305be0b9485e806500b2087412c80bb07a601f47f580b10d6e2eba186c139039a048c114c24505c60a4c04b8bd0839b04e42e385bb039a08a47e7863504a742ac83d82f1055508a606c8097178d073609c81230b8e16ec30581cd04520b7c17182e50506094c0418fcf1fce054c1558155005a03b41788205061a0962129c139024608a416f8097179208b483f8bce839b04e4091860b061e020c0a9802d2042094c09c8097029e07342c581f2839b094c1e9830f0106048c0a980ed1fce055409c8fcf039e182c124859d05be0b8c172828304b207341ee858d177d094e18781390cd20904129807d00fe3062129c097029e073c09c830f0cd20904124864303e6016405886650ec619342fb854b04a63012334c0830246054c076802d1fce05547e7813900b2182c16f82e3040a0b94141825900fa02c433286690ec61d4c348867d033204945d7430f839e025c5e78bd917920c3c1ea8bda861f077c04b8bd900fe04e409180590162418c334825d179a1d4c124869b208e0b8a0e7c139012e048c2e385bb04760b7c17182f121120aaa09cc09702460164305830f17a642340418fcf02a618d4016802f01da073c62383a30742310c06683d307d60fa41d28139040a2eec625807d03061a7405841cf812e42345e980830246054c0768021005a)))) (q (q (q (ReplayFast.packedGroup 6 0x320a3bac0df18ee18f610581590c7a07d23b9c0df02b21dc610587428edf377c1c98e208ea3181c15c40079bce001c72741c982a607247298df51cfe33047128ead01b205e403d823100ba1d443b7803904a51dbe034864d0cda0f5c754475186da3aa20e4c1530392393c65f872f1d26036c6f6807b045a017471081790a3619343a8866c8edb02e43b4c0b705bd1d461eb8e90844b0894310463d8d4e18f480882830d091d3682986988393072c0e480b9016e416235ec2b105c51a1e018834a8893143c0de425d8c9a1da432a420981be1d220e4c76d033a0174115807d02a6199c0e481df193233bc026839302f2038c3b5908f0d5607d410380a5074a02bc26b84d306c633c4679860708fe11f47b88409089207e60d281bc83931db40a9825d1932072413f8d688393067411580390a3619343278c6320ca0b7402681c9207207d40fc85e7040e082413380a105820554362810d0d7a03bc146425d8ea21db40e58687009a09fc0bc80df033a0174115807d01021e3c3b7888704ba07d4103874c84bb0174353903b20ba42fc28d825c8edf05e403e808102aa055c050825d040e419a3a8c7511bbd19c67fa86708edb001c6f346878396001c1c9827f0d0d1dae1eb8ce68e9f049c868814a8c7b05e435486970c7909761e98d9d07b20f6c6cf8da1031e0972343c74f01ca02dc05c82e305060a543438c8e8ed3400c82b876a8e9f0674115874f03ea081c026874d01411d3e06f8179033a08ac35386a920c21a5c0e4828302a6320c0ab863d8c7a06621c9c007033a08ac3a8874f1a5638bc10580d503ea1aac330827f07251d3e0ef874e8ea70a0c82a4751800e06743a980db0ed21d423b5c19d18c6072414182d88ed31da413f8e2e8ed31d4c0268007033a08ac0e58d7501e2146c01c864d0c9e318c83282dd039207d41418207021a05543b3cfbd01411d9682e806a8ec7011c7a4475b87ae39123a9c7530eb603540718d588eb71d4c0a980e319dd1d4e003819d0e9e1d46695820b0d650e4e69583931aea00f4046474f82a632a23a6c0a5094e05ba3a5c5770c411d260ce86b384561acc0fa47479eaa1412343c68713a61a1212ec249019d001e0e58e17000e097465c42bb8a2e0d3212ece5b057609723a2c67102190aee38f82bb1ce9001e72d822b01be054c69a820b02b2011c0bc807d0e8a43047db8f491b6a02e402d8e750cbe023400381f5207642fc1eb8e708cbf03cc0bc865d0cbe404434b812503320a0c17282d88e8b037c69a820b02b235f4078803d1faa023215dc36d1ce107ae0798179045619340fb814b029207ac15d4743811a42540fa47418c261b541754313862a0c4c2e7473b809a08941e280a48e6f01147a447318d3a1bf426c42ad855a04d2397c27f1b010ab62f982a6854b0a942e082ac830306047ec412980f204a22c7c2350b1d1ca606990368e4f0f7c813471f81e22e8a38dc07921650a7e0bd829e8e2305ec5c5470d82f61fca22ac07908a9130e04b84c280d70164035406780b2019a034c05900d101b602c806c8a13174c284414980f605220e4c05d0391024603c809083eb01f40fa414b80f6052a1aec05f06b9023603c808c872301fc1c8435b80be0d6a1b0c05f06c1074602e81d08257016c095412780b6049a092c05b02490e3e03f838e811f01e4047409380f2024a20fc5d5083d10762ea841c8837175420d41f980fa07e21cac07f072917e62e885f88bfb17442fe44198baa1062285c5d30a1514162e985048a0f174c28347038eb61d3a35ec75b0d791be63ad872e8d371dac34d46f18ed61be2356c76b0d59004e3a980128ceb1d4c33a466d8ec619b2319c7630c651b5e3b186f08dab1b5c36a46cb8dae1b2a37ec7290e4d1bee394871a8de71ca438846ef8e521c32376c7290ddd1b963a487408dbf1d2439d46db8e921bea366c7490dd91b063a487308c771ddc31d46b98eee1cda35bc6cd0e8d1ad636687028d5f1b3436f46a58e3e1d1234bc7430d2d18de3b286368d471d9436d46138ee6184a34ec7710c251a6e3b486128d331d9c30946958ede184a348c76d0c2516e63a885b88c771d2c2dc40138c76004a31bc637002518ce31980128c73036402c86388d1301640bc80db03be00e40ab86388d0f0174556468581e6016c7f6467f80ca424233ec4a51f2106b62f581ac8cf302147b9439b810e0e6a053c081014d029604080a483ab01940ea439d810e0e721d0c08707411576305855c83bb01940ee41d980ca07620ebc06503ad076e03281da840b021410241fd810a07f20ffc08503fd080604282008cef02147994203810a080a2b0c60b0ac104ce0318132826f018c09b40a38102028a050c081014104d603181348abf182c2af45638c16158a2adc60b0ab501c60308070829b020c0a6415181060542054c387015119ce0328f168cdf025c5c1466b812e2e02334c09716fd199e04b8b7c8ccb025c5bd4651812e2de2321c09716e5190604b8b708c6b025c5b7458d812e2db2276c09716d1101604b8b6686bf025c5b24359812e2daa0e5c1cb1cca3a7c6fd8e8900ba08b403d819d1c7205e406f83591d3e38e46fd8e89188a0d7c66b82bd1b1e09fc75c42bd83be037c0bc819d00f608b402e80f102ae163401c904b05ce193432787630eca18cc34286990d4619cc00986350296) (ReplayFast.packedGroup 6 0x197a394d09905d51c9e3ac8f1a8e373fa4788416580f601e4168819502c91b8e85687170d0b1d64788466184ce0b1a32fc4010911196e2538f75019e196604081708c7b013c05146398cb61b8a095c05b08861c9c7ae812a8bef13d42ad4147828e01a227fcd5f0a3a355a25dc04301450fbe0c280ff02990e062c183ce869f01540de8031023a0d3a187c10502990bce0c2813285cf06f41388280857b035c01f83b3012108ce023838300e1087627e85f6827313fc2e740b1894a1882009c4a701490006009800101ba036472440018026000405882f2821b102421940b18162043406980e11ab1043669580d71c9102c60a980b1199501ce17a8620802708740008013027208cc0398e8281e3100424140738e5e01cc8638db880e70434178823b210634f47498ded02be03c4039807b00ba05fc342828303820af41038263053f02dc16c410d9bda305c125810d1b0243046dc817f01e602c469e803700ce193432781f70cb60a7c046808f0292052c165857105ce3882086c03900ce193c16e8ded01e204340ab8e20857b00dc38d808d07e640d2039c03700e50a7e0ac8e208273004c6f68001197e08cc741823b01d20bc431e90850272098c6dc8d811a7a081c0bf80f3007a057c710808d0cba196432f901103ee063c093814b095a3a52119c0131d1100d631882fa8027087402e800100fa08c414f8013006a0af468d80371bee377c704823300d2193486385a31b5238340bd8380857b00d46fb80b184760bc48414035806a05e4717803502ee08ec1788639097500d6118819d00fa017415e830f1a8a00dc7178ed302b21d1401a8ec3040e015428b81bd006202c4818872920ba0e94034836306950c3e18780b705e242a2187c2f1047601f4131820703ea1a9c81d86ab20ba42fc330830f006e115401a806907de0564724430f8b4635641ed8d5e861b018c0c580ce857b039c11d80970579004e0098dfa846738241b68e0480270a7c10e80010026039c1198d4f1c723bcc118805d1d720c341874745806e0dcc1d9806906ab42c4047430d82b200dc03e80f10e8a0c34336401384660a7c10e8231033a017400087691d72353c187803700fa03c42d18ef51de60f6c84790310d4a4174009859300d20d547754769812e40f402682210e870294253857d07b11a5e0c6813287b3169c31043938aee158214fc21d00020bcc1c98c9901d20a7c6d4863d1bed0a7e3a180e9047608c40ce807d00ba1a5c131820703ea1a9c81d9011217e0f64705818f210a377c6b482d905060a7a1ecc3d91c111d0e0bd8dde8d2f0bc46fb4393872602dc074823b05be0bc4665439382820e4c64790c719950e4e66582f102fe08ec118819d00fa017434b8393217d1a5e3b58cee8ce306f40e4c573039118f67f080191e9118e614a82d8897705e40bf8dae8727098c81d820703e90bce000814119ad08ce0bc8e38843b000472782330002399431c823b0ed200046f382f319720e4c69a8e651c2e18e40bc821d0476034401b805900f6168c73c8263040e023432c84bb0cd918e61788e5a846708cc2d18e7889770f6c73a4393980a00040738e6504760af681e804d05790e061ed866c86a7128c31042f38282000215ec221210602941798f848397063c0e5429d89ea158212ec46d08123eaa129c30306b5001e2cb80ce8003000474c8001000e3a0a107c3130699082624e861283d70a8c14e85ce839709247a541c989e2158206ac2dd021d01b62b98560800f00046fb8007033a08b4036820b03ea1aac06a807d00ba00041c98179211e3b4c058c3d71d9501b60008df7000235141c980070002072c0a98ccb016201b46e08ed301ee134c76b84d7218a3b52036c1df01be072405c80b71da601b406f822d04b90726058804b03be30d406f8ed30412081c050815503d601b6036836d1d9502c661a82bd1b1500060e581c90002394c6fa8e7f1a8238940588cc104a608c40ce8159006e034c0bc807b00ba03c43a28633041e19b2173c0d30c9e194c32d8697011e06642498f42841f1c7c1a98ea8816309fc6a08df51c4a05640698d83007a394c118817901e2011c03d805d0e8a3fd40fb866d029602c410781271b76062c7dd8f48841f0f4c21e84bb1d62063c26440b185060a540928dba80e719c40864035806e03443a140018392072c003805d045a1dbc06f80011bda346c03e819d041607d481d80351ad243046d4817b016100d606f8161007a1dc2000c001006a34f401b8159182e077c0bc80df0c72019c173864d0c9e07dc32d82dd011a023c10784990c261b2c0398d81218236e4079870d1df60522039c0f1021900d6116819d006a00dc3b94035972e0af413f8d028003000465f822d006a36e414a8fe1003201ca01ac0011a7a32fc1c08035007e1fd47474381800234f465f80df008e3a4c0ac8f4918d602e405b83810cbe3a3c049c3b3011d00060ce817900f6037c116805d0fe200043bb863d0416056401e81f520761aac85f866101260fc46ce90c11ba118f601a8d0d21822002000c05d045a06743f880df0eea18f40bc8d591eca356c0008d569003340c0208d530feb0e0463547f3894610d23f8c17900f6037c3b98c77008e35643f98d0d1fc231ac07687f08fe73564023817900f603cc63587f18702354c8678d568eef31dc647803d2182)) (q (ReplayFast.packedGroup 6 0x21ac015801710a2214a240c01f0c5e1ed443a8731180600ac00b8bc710be0d2424082cb1026203c42688108903007c31787b510ea12043988c030056005c5e3885f069211643b587cf0f7221344088bdd0f62216a3dcc80f10961ee43d8c4010f611f3e409884710ca21543dc83f5091e13643918c390d351ed643987b48f73159479e87f68f63125c2ea808101061a74377816d0216106a398c48110e6007c3178731035a1ee43f04731890221cc317801f0fd21f3c3f082cb178e21d422c87dd092e17543e787b10e621f5404380810056005c1fa87d90a7a15f41a683ca8fd302fc05e8027002e04841718bc28f73030405e808310e21304434448190e6007c43c88170f7218bc4338087010602140008027002e120443d812117aa1fa40e482e6902f151c258881690f706b43da48178c5e009c00b881710e206b40908bda90f321e444084a5091a14dc43e84b1102e219443d82cb0baa2ee243ec4b110f921e6440861f003e18bc05f80bd010e02142af85a310f12206317876b0c42007c05f80bd0b4a21e617182f890eb11c45e3485f894e217a439c43d003e030405f80bd09820b8c25a8ebe90d3050c6fc4867817e00a40ea485f810e020442f837d0791217e04380810056005c29e834d079121762e6828090a30d24426c3f506423b123f3c5770edd1e4e13382cb0ad62fd2393c6ef083116e637785b88cb71e4c32d87e70e4d1ec604380850f611f9e601878c8f6315ac2b787e903921f9a393c7970e4e1ec424b848f10c91ec63d884670596174404380811e361d5c34d85650ae22f74413c4a707991c9e3cb87dd092e119c13382cb0ba2021c0428bb70fd207243f3856f0e4d1fde2b88bdc8cb71e5c00f87930fee174424d82cb0cb615bc30986cb04ce0b040a187b88cb7177c24d82cb0ba2021c04080850106209c34d87571e221164235846110a2196c0e48867109a21cc20488791f56050c42e808b1a292146133849b176d196e22c81550102020c5e8887510a2102432d8fab10be3452413c087010202142b285710ad62f7441381c910d2128c1a083ce904f030405e808310f213140a184b11bf11fde24d87930596174400f8087010a119c3fb87970bbe3c443ab87550d363c742b2856b0ade22042af88038b0a189a3fbc467093605543fb82cb0ba2200c4138bf2900702fc01481d5010e02140e482cb0ba2020c78d87570d3615ac29988830cb6070c6f147f78936119c16585d110061a6c3ab8f1b0fed200e0438085039215ac401401f803e1e4c603c081010a097c5f24c058c3e089a00fc01f0f39300e0408083180312945ffc11d02e52fe62f7845290bf022c42f4bf78ba22eda3d6c5d10b0a3c8a00fc2b70f9a007c1038087002e021401487ad03de06f40e487c48f5b09fc3d6878c97eb07bc3a64bef810e02041e64be389ca141a5edc7e510fa07bc3d6c08517c61eb40ac815f1ad91eb65f18081010a33fc0ab8d228ed702fc05e808705c601ba32dcbdb0fd1007e05f80c1017a007c041876b0cb61eb23b5c2cb0102020c2b8849917de12943d8876b02d92fce3488bf18eb217f23b5c10b0ed52fbe24c8571059602040418173021604743b587b08e4f1c9c348476b8ba2119c34e86910dde1daa5eec087010a15ac2b78bdc97db0e2c2414beb8802106a2a8c38b0aa12fa613f8172979714942e7474d810a020c1628bcb0e992f962bf822697c7020404280831a26375c0b08d6297c340fc3134bb785962eda5eec85f039221725edc14310f92f0e040808317832f045e148298bbe20a25e0cbc11ae2057c6934bc39786376a5eac0810106376468a81611ac920a61468f110c9319243b04827810e02142b5856f104e20a25e9c4b10909209e0e4882697a3119c4344bcf8c8e106a5e3c5eb0c112c7e58f8418978b174438d4bc39ace058468b4bc182ae05646804bbf82be34ba5dec23f0352075a11cc23915712eee02780a4977315ac2c3869b0ef22ec25dbc56b03de1a6482982be835f06bc0d885ce976b3c5423084ad0e2a1c8c26d4ab98342075a1cac3dd060e0d8455c839487c30f84183851d06c12ece0c3814c976317843134baf9d8e0dcc76c4bad846e086c5d3c1a303f92e9679785f897470b3c1754b9f80c611425cec4091f152e5e27285048ac701541074147828e0d6a147c5630aee0e6a144c2890b620a3a0a4c17f01e605225cac23b04c52e4e2bb855c971f09140ea4105820a3eca4d3c05b134d2e2e02a8032971313dc2f885ce970b3c6c78f86289707129c04f8174970308ec1714b7f9e3a18925bec1c31ca92dee4c582d1153d2de6271850696ef0ffc22d841a96eb1ae43954b6f87fe2dba5b9c4db16e31bf43bf4b6f88b641f420d87090ef52db6317862096d7097c17f4b69866e10ea5b3c5bb0c412d9616482c296c315cc3104b5f8afe18821a8c6f90e7d0d1e1a3801d06a12d763168620963f1bbc34e4acf89622b1624784da955b1d5c3e14a518e0e1cb428285b3083128be2bd862093ab0d0421c49d38be6115a4e7c5f30551270e204843690030cf421d47f58d2a1b942a847f1881210d23bbc4f10ab5121e25884868d0b1a1439247758ebe3c423b9c24105bd1bfe19686a30dfd1dc63ab8f108edf18c4310476b8eb2106c2d78f108ed3046c21c416589360592397c46708320c741e8465f8922) (ReplayFast.packedGroup 6 0x10f41b6836907c604a4373845900ca018c7628dcd18a239b430381831c82015c06c878317ea1f22094c363004a00541848c110dce0954255836300c604a4217860708f621842e285bb08ad21861b18c110dce2184094cc1f18360954031812908863582094cc1f00c2101412a8c1b07c63044373806500c630846b08d7f030604a468283c3077e0f146ce83d91b0a01fc02b8066825301842028363074a00dc0688c231b0a1694612807300ca35fc06280b500ae098c2d182071b4a08d40944c2588563d32611c0d1006e01946bf8057002a008c1168129040e145c0de4c2180c2321260fcc1b00c20db412a84d318f5306e12a8c1b1b32134c6b94c1b80c2199460886e706c6009400a842f10c20d2260bc1ef1df5191e32385fc982b018c2e485bd08ad304e25887b690c32e34302886098231b9c0308c0f085e31f46c4836d1b19303e1b182ba981b10ac15d4c098b9a170422b4c018bba3c425ffc64708311b9e5ee827f0dcd1e1e1f180570306110c3c3806781b6077c116866d134e1934002806697eb0a1432246e78dce2fd46cd83771b312fd61b7836d1b451b9e03086e719012f765ee8bf506de0db476c4bf59d9e0ddc7664beb9f521f0a5eec0611992333c1b58ccc910701845ee864290c310bc441842f10c12f76063806500c200940c88bdb8152199a5eac49117d52f46718836d1c592ee671f836d1c812dfe7888b7f0ea918ee1b1830b804a0054184c51706950a1e28b8544850b147411a9031205e0d84008830b0612415414382851e2218ec3aa46e7990e0dac642400b8dce40bc7ad90310016049a5b7c4c508a1275627285670a0d22162fe87c890a717242de845284ab095442948838042005479e812090ff17f41bd86ed0ebd214e03083e110a633da425c5a507b10fe6271850484ab095413f83f884ab0f846cc83e106c6212c032806300ae009400a802306d20dbc6b08d7f1b2a368c43f842b0a2e0d2c0de82070b0618842d385a11b0a36946bb80db03be08b412a83e502f61e147e3487f86c60da415d8d9487f30f846c683e106ae0fe43e4846b1db10fe61f0836306ae116423f87c90bfa1d7c37e84d909360fe243ccecd10cf0da476242bb804a005415d415f90ce37740af8d2890cf05840ab8d1890bf102425189d490a3176431243e187c20ddc1ab87c90c073ea42fe43f9823a1e221f0c3e100c2214c67643f38b06027c1e843e187f20fcc1b5836d0c0616841b18357018e030c032806300c2015c01284c519f632f464a8cfd046a14744288c9b00f605fc09f86eb0d6e164c2a3814519e60f8421e847c90a300840618fb28c070d941b680c70186018430184c519c91a0625286808c070d8c301885106ae11fa428c36b10bd180e1b5884b0c06217a425c0c701860184262866e8c070d8c26388788a27144c638815f192d144e0b0815718dd131e01280150afa144c1a5435790a2131c303887f06c6219c23786030a6e0d5a301c60700c208a43018cc910d2212c43cc42b0c41219e1b18061004a005443388791991219e1b18061004a00541b6836510ce331a440c869199121fe2a187a490fb125c26d487b8ade142a43cc36d06e614f41a68ec090970fd4425487390e60db41b98d9290e70184438cc8106ca31fa435c48f208121a61b683731d81219e29e834c90cb1934370835a90c3009400a851306991e3e1b68ed0898f214c3f48861098e01943c78e7c90c3131c428885f90a6018467d836d1e1521561ff8418898f131c42a885106ee1fa43c7c78f0f491fa62f682b30fd12156428806109ae214c65744c790a2217c263854310a9217e03284d71c352146429885090ab217c3d2885508ca1eba42fc7a510b7117c3d9485580c6102422944c7818e030c2f584c690a32144786806310aa375240ec6a306551e3e29d878f103a1e5242ac855087e3c2242ac06310a211443d94853818e030c262439d8aea0e72428c85108b2214c23787af0bc2125c26c87211e3a18a2429c0c3018e131c3038eda90a314dc3de484d96fe1c82425c57d0f55211e7c7883985d220be36a8780903b070c3de48198436098a1abc7bd0f4a0d5c3d9481783be1e3a3f4c06500c609bc15540098ca61b9c1b680088ecb05fc7c447018eca1c02021c0430fd1204e0248fd28dbb1b7437a4811817602e42ce480f86220e6a405c3910b261a9437b47fb80b6060c84747f7881e1fb618c85ce8e9f05fc07981570e9d1fa607280708fcf01940eb8029019d1f863ab872d0a091f7620487d98be6173a3e7c56d0f9d1f560228c6a8f9f0c8c28247b9864a29423dac49716dd1e5e30f817102de012c05247938d2a1b6c1dd474d8be6113a398c48f0962120a34fc583013e089a14ec087010a0a72338c5870a41196e6038481803e120440e80bf002e00a40ea87fb0cb6070c34f88388cb7202c0438081002e02140148e4d1a66396c1058e510b4a06f428b83cb1cba395c1d3882e8903196c240876b003e1e5c13386710e6221fc40c808101061d3460087ec8e9b218404080830116050c68a473189461cc43f388848e6321fc24788190ad607bc251887f05960204041874d02862ffc3f646718cb612044358731092e20643cb80870102005c04280290afa0f34253887f0fda050c3c9867111091cc632d8481003e1cc429f80170f6300a40de473190c2))) (q (q (ReplayFast.packedGroup 6 0xf8628e85310f7d0f662368432842b1ab410a43c58ade2de2001c6b1000600340a341d983420762147c28f0ab90ef62e682aa873b0fb41c7c18f09890dee5bd82c9059a26621a4c86d177e3782185c92b092a2252072c0e509750c260d181bc85bb13e401942bb8bb22dfa119c6310b51088e18283a7071d07160838fb282bf0fa4262414d81fe3f82094c57709f60e642ad411181d208ca06ac56d0a0902362ed84e30fc217e2009c0b5002a004c050405780c6023406a805702220dbc1b68dd28223018c0308c9306d6324202bc06300c20354046805719120db40318db080af018c03080d509da02340948065029a00e41b6815f074a015c0888db71a1e212c4308c1b1b79044625183630576044202bc15f06c6015c1a4811080af03641b6806300c213b406380c300ca015c0888db7078a0efc1ec8dd11b7a01fc1ee822d0a361934336817d098a37520afc363004a00541848110829b018406a806307c23242088c06318420da41b68dcc81ab216c111808d029a0db40888607025200e422c810b06c6057c23f888508121d7c21c86fd038a0352142c4a308710536088885b04460234094836302be3d3408580c3016a01840108015081210e425284a30f120534051851282bf0c2c23e411190b61164111831d050a181c3e4887f10b6088c303812902be05ec0778363007211f423f843d0826049c33d82dd0221057e1b18025002a0e741de885b0446181c142831d08b2057c5fa837a82bf216c215812902be02321dec53306990e7642d82230c0e0a1418e8459011a04a41b187c90f7a176c788875d0ebe1b3437e837b007203521b0c4910802106206ac45901de11fc26e841309be0354259430b8e860d5a142c3e1011a0f5c1b6836310b604a4111810b00ca018400a8023050a32742c68c710c0e0d24425847d08fe3284116830b074a0efc1e2885f19520c1c0de85450c42087c28c85a1193e32c42a5880a850b216c6078285085618ec0448363098e0f32142c85b025202341118c0f08560d8c077810b018e00940c8828501ae022403c83d706da0d8c032806300c20084310860508fa10f464e81751096328411686310ea20a0c2f9826f20aa0abc0bf8bb3192d0a160638025002a0ef41ce834a84b305ec06f89a682bf0d8c1b4836d01de2ee412c8d2d01a200e401280150046145c0af834b037a19d41d282070cba115212cc0651c3200e404b80b502be1cec12c83d90ca6146c71341c590b60d8c606848d011a0db41b4885b08b2088c09483630186008430381c5094e128c0a684751c0210f43a781570fd61f6c2fe840117fd071642d8223011a0da41b6860700ca39b40bd80d9091a04a401c80ef06c6031c02b8025050a12941cd84751e0210f403f83dd060e1c444d3867b0d0618dc37581c506c10a1642d8223011a0da41b6860718a20194736817b01b2116409480b500ae00540518d5500f205843f585fd0ebe1bf426c83e30886019c1428ea50b463c12436c16102ae347a42dc879011a216c1b6836f018e030c3d9844309823c3206ac49b01aa19ea42dc86d10b621e606380c300c62dba436c061195a0f8467a48178b7e173415742238446018466683e119450d2601280150786309a111c08d06da04a4030822906c6019400a802306922f7443c8e5d0a363a6c15d8517085606f411183d886930d24094808d06da018c6e180ef0c9e0b7401c836302bd1e167708ed70a963a1a3a1c4430f6512ce0c18443024d0d26046836906da3b120afc2bb08260442046c86d02520d2471684b31c46023411080610cca02d400a87430141023601c8d2901a2057c3c2865d011a081c06280b504c60bc471b478582be018c6d680ef00720d8c33a810f08260aec71f83731c8d057e061802102aa05340af44b390da0d2403288171c290d26612834910da04a41b1806500c60f847398dcf1d5603bc28d81df045a19347fa871108be3c1c3c284b286930f84614886d02523b341a482f11dd90d26085834906c6031405a82630afe0184332860707b2129423f434980c219941b180c5016a009400a8f070b4a0dd413183d91dfa2e0c2528348985330943c444b382f603bc06c803900ae19343278ff50cda0b74388810f087a104c259835708e9309609480c3004205540ab8c25029a381a612c02102aa030c094886d06e605346124c2788560d22612c15702aa03640308665016a01940318057002a057c6f28da71bfe028c0bd83c3077e0f1470283d900fe0f546f9851b045a3f423bac5dd088a1bcc3ba4c1ba162146a436c061194e33a41f0c4d307c121860b080d3011d1b9e2f982ae874712b43db425588fe11f42518409087104a6430812900c209546648cc706ca333212ac12910c209540308c250746134c67443a38252218443686e70c0e0d8c60d82550956018c23e847f084a115c2dd85ef07463094269806500c232ec67c851d0f790e8e06380c50b3a15cc1d14c2580c2308e6528cab06ca329a610c06300c2322c439c365192121b603088731909130e25580c70186018c0308025004217142dd84ed03223ecc22b8443098621b260fccb7196a0d9465d4c119e7e129c21c486198220dcc4308ecd04fe366260dc42d08fd3046430812904aa3bf42698bb897eb1b343e4875d0bf921861b683690252095403188610f66110c6e6486184aa) (ReplayFast.packedGroup 6 0x2b7c2328af2962b119c58a4a97967a189c2f08a9695d32bf4574463b8c76323a001c05f00052bf62588afc81f703ec07e85ce8703129c1c04d5599520e6a6a9c2671a97070c7b44ae995d22bf4579871715bd350608084529a5f0fd46974a9f95421d4c54f4d2f8642119478146b18d622142696c92b08ba24d25d2c5d90ba62e9420a867a9a5324c422e893a9a4f231c23488c29a4724c4234891899173734645836d1b951a5e2298697089d347e27287ce9a1f25142498926853f02e414f454d89ca1532686c5430571341608e87329a0717645f14c9199221a62680c2b705f533fe417862699fb0c9443d4cf9864621ea67bc4a5086933ce23089369933119c49646058ba2181263dcc9918f533be3188f7b05fd13de2f785cf05bb13dc16e4ced8afa0cdc1e34ce78bbe32fa672c3330871335e02a834b199700c40de4cc98b6e1212660cc87215932fe27285671e612f365e6850697e3125c4fb477ba0fa2fc43bd4cbd887232ee18e850a908f0b3c4234be38ace2f8a371c4610dc532e623089348fe311b43f84cb780aa07e265ac57d07a132c635686d0995f125c2588bd321263e3a5e7c4b112891cfe5e785fc8a9f1cfc2a74be39e223cbc5f1473385720a02376c6ed0e6532ae23787f096e72dcc3144b97864e2e5a654c4a71949213642684da9497125c5254ca7896212d449a4ca58afa2d722a7c4e50a9d2e5e7aa8b969683125c2478b40948f070c2904885823a05d220ec41d110a2e5a521ca43148d32861938361110a142a64fc10b08b2106a647cc8f121d1b8e2ee86e2993b103c7a04c9b881e0c6a64cc3e9073d325e20785ce992b0e1c18e83c699270acc7d14c918e261212647c45f12511c5e19083f508ca3e1c1b047098e2e1c241b04847849e211a5d4c69b1751322634d87790c55321e09d816e83ff068c0ff4c83892e320a526c4010716119419083f508320edc36d870a947f28fc2b88569149928fe596856b147d320e24c848f164d31a663485690ad629025e9c40117a52d1e12782e8962b11ac56d485b9236119449947a580ae1e92329c65310b62c5259fc48f168d2c5659f845f1629320623e843298ff1184235891098fb02ec2604a719e22177c2ee8a7098f70e7c5b7cb6f08ad31de24c848f124107fe11b81fe98e33d6405e84c494c329842b4856b149129865308571167531b676b8ec9075a352a634ca570ae22cd241cc8390c4d319e25e885098c71024237843298c312d423082ba98bf04ec2444b45892e123c5a249af893612644d74c5d86220e824ccc4091331316602580a098af126c24789ba96e312c45b8499988de2662629c5f109f2173a628c48f093626f2621c5c90b7e310a627c4a301360d0c1e84c4d87ea1362625c48f12bd31262b58a52988f123c4cd4c4383a614c2620c433063a2e9261ecf2f1e2130ee2e88bf2986b17bc2e744d5986a13542658c399f2e0baa61acf1b0dd61d542668f949357126424d89aa9867126424d8996985b014421c4c2b849e3d0a52dc58714b63f945d84b298ad2159c5944a4b891e292a341c57f0d05309e2b58c2698533db42fe4ba58ace2e945cb4c2794b63f946064c258ade1a6a393c7270e652c7e2b68327163d308623283250831306e37c86d2981f01541a64c0d8b0e17843124bff864e2942405c08b1a95107e20f87328de7138c2ed8f308ddf1bf437986ef0bc60ffc25a880a97eb17c41554703896a1c0a58fc5d5163d2f7e2c285a8966f013405347ed862e1fb252fca5b14bd2c8629b85431641290e2b38a4294b713ac2c3854c948f296c2b7856d148d296e52d8571166d290e2b585691485208602b882097bb01340514bd9832a1d025ebc5690ace2ce25e6cf2f0bf9107e377841e97930fac2d44bbf9eaa141a5c2c2490b512dfe2f7853096f711ac48a4b77832a227a342c68509b52dc625a8b4a8ed3128c1a187688e7f1cfc37c8b9696df032c09946058bba1812588c02d005e0814066814490ff0324065887e8e5f119c39785fc86730ce41f94025804a2c425b5d0bb1e212cf62f28626963316b47884b11818e0512397c4a70eae1c1c39749998bd6113a442c6ef0e65220e1f5824310ff081443ec03102891ac6358877a89873c547c084c290db3d241c24861896212d459e485b88c211ac588484b88021cc23a9c4010e6217643a9480b883211141b284d88fd710442e747e1882204bc4e947db89622faa3bbcbaf199d1c8638987208ea73dfc2fc475187d608ca3a2c4b509b51c0e83e8b7110f91b1636282670e051d0e02a83d08e770cec1e8471b832a1bae3948f1a8d631d643e1468384be08ca33dc69b155919de27285d91e6119b60e190a68ca71194233845b163118ee232845b122118de23089288c47428c313460588c21c6a28dc5e51709002606e80088257060c095409381ae024a243c48f090d141606b874484470f5411144dd8312057a1f9c4a707e513263188b6a898f159c5cb44c3892e2dda179c0ff05e5025e04b8f5287c301ec03f8bd917ae01f45e690bd1792188c5ef85c30b760f820bfc151005e182c7f380cb028a061c03740218046182c06282050042030c7d98ffb00c60184276835901e6199401280c7028a199c1ee888300ca18d411684c30cde132421e817f00de3fe43a982e2897715d43bb44b38312071222ac23f0ced)) (q (ReplayFast.packedGroup 6 0x191457482a1059e18ac3bc87810e2a1b545a389f88a931f0c3b086d517362fac2688548830b061409a4627894e129424681c9147e189c23f864b1d7928fe0e487ef094a129c514848d0c32004c13c827f02da3ecc28782b91ae628b451bcca717d51fbe0648fda8c971db45ca42638176098a0e4c013039218c42528a3684171fbc325820b0c81024e01f80928393004c0e48631146d28f60d18202946f05c40ba8ba121e1189e6b1885b08ce189c3284a2d92a22514499891b149a249a0e4c1b9094e123431880130af6072442d8d6308ce194431382ff05fa09fc158816d030e2e141714627859617441258a291a4628fc0f78f2c8393129c24686310026189c17f81c90a2e28b2313c4a7091a09fc158816d0276189c4a28933195e239a516c47f1266246c69789268c4f18c42bd85d90bfa1d5478e8a2d05e22f7c3134a2d8c620bf40e4ca290a660722514cbad0af613c42d1855c943739dc67881df1d5d276618880328ca3119c55441c98ba219145f584b118d207245f982cb1596161c564402581de049a009c0250c62194400947f784920b8a328c57b094a047431085c50a2e10e2009c025008606d40dc804d0c6215ec00986210c16080c320847f0cd6216c6b18d2303de194411446bd88ce23ba328c6310af6188413f8517080a194420b88ee802718c404084a70026029405c80b70176039c67786bd05f91c7e7218e6f19c63a9c6cb86891c05090612082048543292452c8a4f1ac20a8238cc031005a3ecc7a880cb0ddf064403746cf862e0e6a012c517004a129408e8439087611d6204847c855b0aac153818b02690a8e3638d7319390a8638b8a3c851f0b3c5a34217999e3a740ef8e5e842309fc114420d816e31f20e4ca570b0e295205ac24503ad0256124859c804b06e414781b5016a072428b85330af6143c04a84a7009a020404483c7070e0514012851f019a0fac7ac8d6904c6075c08985a905021854150820d146e085c38c87c3153e1d5c0f7871515f6212c578420d82260a0415080cd04c6083410842a18ca6104436382b8841b033406582df0086022438f8f27027603fc2e785d705460ab423a86cf049e08344ef82a113b111d65278a1b195e2962151c04301120ab415140b5809a0a3c0e481b90a6602042bd80a5016a02dc05d80e70eda204426285a90c3a3d04089816f01fe11d422c84510ca5152632f8ba31acd0a3e0e481b90a660204044857b0c1613c402687d9070e1fdc2538397036a3cf42d0828f03ce2ef40fe8679018a03246b48f41098a0844579821715fa39a4580421782261f0c54f87570ebe1ab436187150e320b2c10b860d190e0b2c2a482c50b6e12245398add15da1f843778af48e3328b43a98a308cbf0b24175421182260224793816f0b9e04ec2eb8a5f15022b345148ac313be0b3c32f824f0e32162c1084a8185922b5c5b28d610d9235f437d89f993f2212c5004a5f81121f0c3ab86ad0d862d9452f82cf0422093c4534a5f94461d4c51042ad850611fc15647f7814a02ec1cd47d989e215ec25d8561034635c2386c2c920e91b1e13787d88a930b2c83a42a18bca0b2483a86c70d961b0c2c586e50f021b4431482eb0a920a8452f45499b0a2c92156ce671d42336c71d870d1b910a860f78216852f0ab415241c983921164329840f052e1d3416d82b910b62fac2678eba852f12ac5f5885a839315ec02181b9005e145c279853303921fdc25382a1078e0c5c14b8548946f28dc57e8b03184e2c022a4c4a7078e2a5c38f8fb3030a11d6617847485471f0c5f58b9b0eae1d8436186d50546184426682ea8547174415182cf0d9e2fcc5a3856b041a0b0c4ee42a38ba2359c164907505862fcc2a48a188543169c310847f0cd50a5e16d8d77050609bc23f85cf05420a5c1518a80985f11fc2284a9789ba1c7a3fbc01d005e029405b80e70eda20447d985a90c3a1c7e0b7827f08fe3af20e4c57b0a2e07242538399078d07263058031037200742bd851709e600bc2998043014a02e405b80bb01ce1db40fe8fb3098a15740e485850b4218840b5871f08eb11d46538ef88e3f1c7c5cd8ae88e3f320c3058a970fee175c3138b9b0ef21e0438386d50e3e35841678b4713f227bc4fa83211ae91c7e7748ef719ba38f46fe8d9106e61c7a54bc27904de3afc5cd8d61152e0b3c3bc8c2f1d023a5c106869a9b133c843e14d8589a63b9466c83691dd9330e6618ea506d23aaa5e8cbd11945360e5e4839e8f6b1ed44f44a819b8a333c74e8e5f0e1a38ca53cca7908ce2a0256acf411ad22b526c0c5f11abe173a56ac11305011b3e1678d8105d21b4436786ad0d863c7410c8a970ad62b5483a8a989b030b3c7d28f109aff15c410c4d7d968e3e641614aa988d62aa2081c2ab0206173a6bbc6151f5e16a26baca0106c227e26b9c5f30fd535c62b0859903f935b608980329ad309c413980329abf09d46af4d578b42355c3104d67944a161c5134d65889a111c2e74d639a4e216a6b0c4b114b1357e13b80329ab7091c0eb4d579f5e01ba647c467121d019e02e806696a312d45a84ad7859218a485182c295ab2b5c2c38ad4949b15a45264bb18be6104413b85ce962b129478c8033022a10d2574cc8315d11b9e1ce84c5097e0634373462b8c562ec42588b58904f027c41346238592188c1614af3962a) (ReplayFast.packedGroup 6 0x6b2051c04b01452136258884c8e4315c42b68a528907136c39084829c0b00c40fe8203048604a2701c46717891e5e2bf87969c03011c6354dff894632926fec56d0ace2cd25b0c60b16c1001e2cc80069beb0c9c06a434386860a126f9c61d07a137b613789cf036e04bc0194de7862205126f2c2d105922632497c467125d2d3625a8b4c9bc318dc499845b127918de23386369bbf247423389269bbb356c2ae4ddb8192075a675c25f05f112ee647837319d5095e2b984bb04ae156a6e1c0651b8530f618e8c3c9bb310246b14dd5866e341a33ac5850719043e33a810e9ba707bc13382cb057d37462df811d1976348a640c4a51901373623e84349b9714d40094dc9859e2a7a6e3c0331e320ccc6914b3f892e2cfa413c583104d039e073804d014a40f4253876f2105371630e81749b8706845c54dc188c2119c5754dbd84f22e2a380c03b06e61c02297c2391ed614cc657406b86da01aa0d5c1ab03ad14b6296852e87cb09d46218c5286bb0f9428e835c8017002c1ad4ce386ca094a5e5c3d5060a0e425c5c313171503760c6813480d7037403548198aae167211bc237103114a62948bca8f2f15f43cb4c8f991e338c1b68f02991f0d941b48cf490b7216c2358c8e9b77225423388a09b733e8c6dbc051024136d64668db18ae2248a6d7c56d118936b627185229b53357c4e74da7894e0f1a380c0dd0e0232726d2c5310a8932761d38c9c9b43426c1fd4d9f934e002c008835a9b3b06247f34d9b91520654443498785a20b244c34849896221226ccc4091869365e36a909e9b2b0ffc22e841a9b2716046c943499e363df477d4159869205626c9c4a306820f3a6c8c6d50cbd363e0408085039936362c18f3c9b1702fc05e82de97cb02040428be4890b100c242406d810e02140364b6988e62da26c2c57f16b935f62b484a10d3530f661e84c69af3123c24d898c988f126c62343eb87d60e6a67fccff0cbd35de169849b0d3535d60a082fe9ae73cbc28446d98dc21b62004c0dd001135c62ef87289ad715e427a855c948f179c5234d419a821a5a081c2a70556062c08187dd02690d7e165835e94a329443b8468780361a1a6b3c04b014d358e25183410865293652680328c93177c6b186490f85358e0e188829ac312c44284c27894a309a36ec30507221b741964d578dde0c440374d4980a610ca697c267057d2fb62018bec8e2313d43884d23894a10e21ecc40907b117de2ca85f69a27090c1024d07894610ea0accd071ad605646bc4cf184fe0bfa677c02b069533b6079814a835f06bc0fe480f830e3f9a18ac3e9101d095e18a834a80d308ac12b4037806e01a253dc5df0bba29ea66ec08b11a5198e00c86628d5f01f403d8d128cc700bc1a5423f8d5e198a0eac1a9047e0752667c0f71f6e04ca0c2c0b91e9103fe07f8184995f07cc26cc26f0562014414043db87ce0f6c26c438d8aea0e32653c24703b504de0c58136958b12b45624c9d87aa0fea3bdc4610ef51cfe1ff845d0e7d325e08e8fa2990f0fa41cd4c7d85a20baa634c467118d30be25183d0984f3c6421945979792165c2ad4c258b2e15723bec6df0ef92fce2c2868297d310442294bb585623e8a5d7c2cd0d352e562e882cd094219ea5a8c25f167718c417e4b258a3e113a581c05513b12c065ad856d16752bf61ee830706b506c610081fd0362156a1c6c4f10ab907461c681d095f720bc32f4af589321a6a574c3870ab5066606c819920be01a256ac4b50f652b0e36182be9553125c2338684945b019403185cb0b7a0aaa441c26705151d962478bb48e2315cc5164381813e0e022a6c5670a990f2e2518cec8617125c18543c98aae220a0c0c1790ec9016e03d81808017016c00541478796187c1e4402582f60092004c373007601a2002c00906da3d6c3888011000a051a54fc5d318492a5e09d811d02dd1a462498690808b01140384a818e5a142a394c7290bf1297e0ca849b09b529662588f8e8cb3157422a85308107020c32c43cf8102021c1e74a4f825e0aaa526cd5f1ae52926041808102d927e62e585bd055114be29785ce802706e4009460589321812384c4b116a1192e2f98c968af706ec56a454b8e12212a150c17502e2044c4fc41c984de2e22009ca490a96216c2a582a10392004c57987c30eae1b0c52687c30eae1b0c2bd84f10ca22e6c2c281710aba04ec3254a4d82e204ec6b18d230ca207bc5b2423d8b3208f42d4435f83de084a105c64304160d7a2a5c54b14930a8408e801302e928fe19a840b087128b62ca855c8b6316c431447eb8bde1faa4fcc0830065152e2bd82a1002627e428b83cf145a28f40e485331aae11fc51f827f0faa3b547638e851a923b7c66783ad0a962ebc5864a3f80260a840ba49f98542004c2bd8a3f00260a8451681c9074200bc23f839f019a032c16f89f893b3021c4ec4a2d854215ec0098a2d147f145c1e84a2d89e215ec150860b0c4216842ae84bb002606d433c81fd0192033423f839b005e27e675e8fb317d1192e0f38b648c57125c26f4263819a098a11ec237047a1572313c1c315f115260248c6a85430a840e484a50c4e2bcc299854910b5189e1508627094a129c2468a2c8c4f15ec31386450c3a2f7a150c6270392129430e857b0a661f642d4858505422e6c42d42a18b0a0e1c25384a5091a))))) (q (q (q (ReplayFast.packedGroup 6 0x5ce04f838102e60e1c62f46e38bee151232cc4f50cb118167d08c9f1925140e2c4850306c117762ef8638877b0d1461643a986220d2a1abc5cf043b000c10e42e1864e2b6a0adc5730b51031e19986be8187110c15e4057800604646b6401581ee04d2001c003002a0adc02b801506ae212400a835700060054317887515a901961b48e6c80c70c0c19540618ada1a42010c631184100563d28015091a00843e484610bba38643ab875f0e2a1bf403084a3094a1eac3c487b7095a1b8c78a8ac51ede056c1d4860480c31f240108e190eae1c1c230843d002a123403087af08f21e1c42a40218f92008460980c701861ecc2628b9f08b21c92010c0030042019403182b1077a28b436382e10f65005629f8014804718c45174015800618c4010801500462d7c0de4787863a0e123c1cca319a2134c66647258a361e521fbc3f7187d12de2be876e8383099c0e0828a887f176c31c43e38bb2128431c43a386d2391a1adc61d0b510bb636a828e80071e942a1800300ca1f2415c87c30eaa3c747d384ab05c21ecc2f98c151e4a1edc67787bc85c31f243e187551e3a0e8c7d3425987ae0d6a0c9c11d1a35060e164867a818b16cc28440678ada1c92001c0030f5e1e94033846d10f1019e00187af0fd21f243cf87b31c321d5c06286c30f2a019c252811d02de04ec386879880cf1fa43e487b31c321d7c37e84610bba1e7c3c4819500ce297a001c7e90f92000c062c06300ca28b41de80210d8e1dec3d940679c5a018c6d584430f3e019403180610fbe36ac7168e1119460b443c38b6a8007000c21f84670f3e019403180610f061e546d58e2d1c22328c2ef8f1b15521d841f181830daa019c1764003887e119c3cf819703261e5478d87570eaa1c1c78e86bb00061e6416482590c05000e3ca84970f4a0d8c06280c300c2106c2db82e11f1e2cf425b8f69198a08d40018eb6887f104c3f480c5018610f423c82e1087d1ff608e885d1a4510fe0318eb71b7e10fc75e47e98fd20314061854305c2208429b805700ca213c5be87fc9043150c410445b832a116a741c10b17a93a0624a8bae978b126c5e24e7f80aa0b9a73ec55b0ac2090c0d74a0994120b4c4ba4d9f89c639f268dc4a508750d462cd8d56808f0d442a6400d808e3802005cd9f001a002a526c07900fe346a3a0c5f308a6214c2e285cd062d011e0d08539008d192e78c8438862f192c52641c9862e072216ec5c905b906161688740808f011c0c281d69cfb1b04284419d833a08c40fa4a218af213f40fd855c8c73174484342bd99be18e415e430f830e0c3a3f7c2d3144100d60c580350fdd39e67a8816c9cef3e8c16d4e7598fe246a69dc07d00f234ea20fc49d064e107c6fa4e7183120fa47d9802f03211f3e27187ce8e2f12c438b4cef8bc242721f7c1e70585041e0a883ef020e115a160c6c30e2a0b042db8f2897db29d42b68a6c970b119c5ea4985802e33ba36ec3d50db9191e3238bec8e9f12c430144af8962261212cc2671e361bac41487570ec203bc36186d51df641d4174807d04561d3c25782588b631c7437d86cb0efe16c211dc2df04762e12727c2eb21321f0a6d4c12f021126160a1849513091b3e3678452975702fc6af85f3175636a25ecc49b17b10b7608482dc8b6316c45bb4ce989362622672c19518f9338e0ca865e99c3172c71146739c9e17f2123c5590b9d077633981dd048e0e32148c29105b5111620184bd088930862518f8297ff15b45ff44eb8bc213aa5f6c49718410d7e2b5835e8927124c5f645978ae6165a5e5c3a71795337e1eb8ce29973087c7c94ca189463392105cff304152da62518b68806f034401b4c8f8c162b2a2fbc5730bed1abe03c86ae974b159c5d246e787da1b9a629c56d19412f4e65c89448e2f125c38b4b7785920b0211ec5730479153e2b3854e963312445e9427584ea314a3a8c57d0ea12c5e25a8b168aaf01447cd40e78442039a027c04f06220efc1a544bb8486155c10043bd8b7e0ef21bbc377191e0dbc1b5836719c10dde25d837706ea0dc467443779dfa0ddc66f44bb89763bfa440c8811d99091608d811505b9076e12281da94a32ddc484472589320c9c2338a508e4711ac62687230e4a1cb43ac8b190f9d1bb63768f0e980315fc0584b87970e3002737c1a31a250f6625283d8905f06544174c91892a050c6484d979b2e1d825ffc49d17fd39a62f78409089d19ee2e8867a9ccf138c5234e658c0e1322729c5d309c615b47aa87ce9c9f426432f482f9f1e20bc63e44bb89763c1a675c63119d519c614b813289d713ac3384e4582fa180a721c2d30116128479582189c831b3c2e74e3f89ea13e41024e3d8ae235da71bc53f0025389e03e9066986b13bc61a4e2588a603dc34b4e2385520aac12281aa9c430d2c3008312854709bc151458984ce1622381c62f056e21d222dc45b0e0508fe01f832b047e023a401c4e10b5a200c2ae4d91987617f43018761099a364270cc46118012cee7bd8b3a9c2f09bc2e74ba182e22e840ba4c4d89323132706c63116c1382e13f82aa800b0f5c0024d018c5e3402653c52b194d26167d387790d861c5466482c092cf26144b382c912c9261616782cb1309379e1f48de69c13006c016812090cb05140a3406b80d60f5c432422d80b2077c1168fde883b0c9c20e4e078c5a) (q (ReplayFast.packedGroup 6 0xfcc3db88268073177c2fa8f110ec21b543aa86bb0eae1cb415c84a5023a34143fe864b036606dc21a8e7704ca09cc18e88130f6e3a146628eb7051620a41748eb905d6361c01c83dd02f601fc06d4e7f823a39fc3fe4e939d1e2412748ce690bb93a3e2ef8be29c07126c61d4b2d89322cb26dec8cd182e23d24bac2d1059225d2297c56b1aed0d0e2e6834280b717d402d406788ce019a222c5e30889036612f852e800b03640024c9198063242650cc031b7928fe6018a3e949b01ec526472f8816328220ec4970e5d08b62b6841c81b7036c1164483891e120a426c48f1099355624b8e0280d70db4035498b832235524b5c89b032a24123f7c96b059a1fba4b5c98b059625aa4b9c97305a60b2c4c94e89859a258a4b9ca27059a25ca743c2cf059222fa742c2c91d0a131c47a4e85859223e2734ce6905a20b244464b9f973e223a736ca63059a25da734c88f059a23a2721c2cf05a222224b4c969132e0b4c5154969859e0b444b44aa79c862a741668996934339a455382cd134126562df89949cd30b4416489929c870b4416489889c330c94191891c9bdb32ec3fe4cbd84fe32f26f3c06f1bce115a6eec4950c710d0e1388add06861eba4cec48f157905ce18e8172931f26744c782d11545371e46682cb11e9267616482cd1339264625289909b7f126c44d4dab822e102c3cf4d43867a324608e8d230376350a25ec403097a3242609c46d1cd12ec623689c2818738d47188d251c5638b40618daa88770cfc028843a969b15fc6094a2597620b3c1648a24946712c45a64991823a1fc24b7c96f146626724b8c99112e20b34512499185a60b2c4c84d6d894a35b26dec11d0ffa36de1408d81867e0cc43d74d6d8bde11b42048e250fe1286650c88d6806b00d417d818f08ad35a616588c0881f00bc20786969a8317346a04d4980ae1ebc140418b831e062c228484f817202dc05d82e3109d2a5624d8d4889ab184426a4a19921223046e988e8942f2a5450b856714312a562b5856f1529357e140901b1b6d352624c897a9a8f06548524d43836a1e6251fc4a5023a28fc21a840d0f3d346e10582fc94670b4c519471b88d61c6a64fc2db1d79317e234892c81bb03dc06e4c3f88fa10da211c511084530f607d8120986f01340288174868b0cd41a2458b8f3210ca1a2c4ef068a1f221afc35f0b161c2a616cadd0871309e5de8ddc815302a461b4c1588c22aea44ec1951139108e21185ce98272f741134aab826a0aa249bcaab126d25be16782d112dd2ffe247849716852ec651a82cb15492eae7bb8bb08f670cc43d94b1d8ada2bd24b3c967163a2e7e16682d314392e76018801d03792e2e2048456836306c42af4b0996120aaa5c3c43708da12fa5bec5cf0c3210d259dcbdb04151f263cc87c890a321844284b2385022a5c6dc4b0984de0a54866813495bb047c56e472796121c9c5914b1d85a2259a584c7270ad22c2258dcd49086903e607c8150962f0ac464b47419b7238240978740962b15c47214add822e00ca561c24f213d2aae22e892c952f03dc15544ad832a12b227bc40f09ed28e62588a3894ff03e40904a7d859e19ea160c2cd14b212c40a182c10ef112be48d805b80b623ac257891280b7016c44844af859a12ba53ccb19159e055c5ea4a6585a62a7a339c4a316c1140e20085028b13182c5af43fd832a393a115c56d0cf5016e02d822b07fa129422c8b9d18fd0ff6532867314f217f43aa8f1d14b21d5c31884a516c217642e88b1d09ca16241fe84a5023a30f421c46738ce6299653f8a650bfa1d5478e875714fa2b0c6b0851b0b0a1a0c506422b90b62a5c1154a798bfa1d5478e8a78952f17f43aa8f1d14b2244a53cca59163519ce2fe87551e3a2964555451b85962a7a115ca790c0612c453e405b91b2016c47588fd0a3608aa328c4b1162d146e22c84a5173a39d2115c267094a3c6c3ab86c3152e2dda02dc8d90ca2146c115815510b6016a28dc2c904572bcc28d84b115b9016e1338f1b0a36191433988290eae1d841f386c30daa34bc5bb909f0456016a328c6510c0612c45554171813e129c0b8486b896221aa02dc0df00b52c0e325843482e7129c0b947478ba61d1a56ac49b0c712b162468b60895b11842564ac3891e29f2557c40909ed2aa63cc8434934704241a18032930f126c24c89a28f0f10e4206840b036e14ae0d980328a4b261c3c38a9a820714ac2928102945b12940ba43ad875a28b41d583a71a8528b676183b31a890eb66a38ed3075a3b1223ac43908ea346a07fc0ff02dd276613c8e7e85e70bcc0b7464b823a192a4cac5c90a611cce0c3816e8c97173439940038006192a3a0c0030e810b7600182dc862f000c18b45578006155a43cc00317550916001824490ab000c6f644f7800613da427c0031675001e00180069093000c5c54821800636f23f4c00316051f7e0018dc68f93000c6c047bd8006309a3dbc00313b10a8600182a08af7000c2bd42a380060a8a3d9c00316291ebe0018d688f57000c6af41cb8006072a3d2c0031ef51e7e0018f40819f000c0674033800600ca3ccc0031e311e56193890c895b12b45c3478995861d5a3c3c2c9059a2652393c56d0ace2c3209bc295026d03562c18b6c80cf127419380670b5a16bc39380d48ee32ffc3b846518ca22aba392c3870bed) (ReplayFast.packedGroup 6 0x239444582e111790c3e4558917123623ac32488d882b30d7c0ac82b708f62ed4414835f02b20adc23d8653102618c41e187b50cd62ed41878545145e1234400469381de1a4a1e1c63105fa19ac5da81b9036618c4257824107860dda409c159056e11ec329866b06be2ed412f85a50ede123423d8813105301540dd826490271ed423d865310030ddc3e0c9191122230c48d82e185a60b82187c7b508f614cc132c377095d05661af82810b8209942e3863105f60c3c17f903d099216943b7848d08ee18ec30481591142227c4468bf711110d7e318810b04fe014413e8cf10992357c12587b50a7a11ec329866b06ee28bc48c8911121e230c48d88eb091a0d7a279c051034a173c2ab84f303790d7e1af8d9489bf137c71847b58a2e1e3a353c1c31615085e10b86a680cb019460f478f99960d3225ec2cd09791e0e1e8839e8e7b00bc00e81208643056438f8891112a0c84449421b859a22fa0ffc21b03fd1c3613785f1054e0b5c13785f116111afe3f48311036a0d32023c04713a90f0e1a38f4507863012032c06506e60db4735406580ca39ca354cc7318f20d9463a46a78f6a27aa325c37306d2373a29ac8810a6a219c666406b885e0ccc03545dd88be24f22d3cadd050115364fa838b140114d64348365198d140e066904e89d70204043814689bf0dcc71544698f1e3b6a231c28100a23d1a219c527016910764af849112b91056396873d098e32542a640c5863a0312116c3ff04590fde4ba8e6c87c7125c59643898e0e140a1a1ccbb0f0d0c7e18f83f682e72f541b0810b02e50b862b58c3a851b0c8c17040f3813e1072035c343050100e603588e500d600e40798467126103ce035803908b217d40798909113e177c2fc87610daa294463e41bf85a235c2035c03900d606fc1c188e311ba11a414643838bb232fa0dfc06b11ae00e422c81bf0706376446d85690712222c16883e2870706fc035803911be118c146c53f11b106fe03588d700721164471828d11160b442ec85670c72125447040fd8ace19ea035c0fd00d6177c01c81bf0bf21d5c3aa87610d863c7436a8383082a305c14788a6882b349c59e85870a6a233a1c1c03900d606fc2ef85f90eae1cb41c18433059e15ac2ee84150922131c49f4433919a3a1c5d2438380d603f40df85df0bf21d5c36188c7182e23ba0dfc06b0f861d5c3618a18824f17d429f865281fb01ac2ef803908b21744093838309be390c2fc87570eb203f46ec818109d617720c0c56b0ad2231207ec5df0bf21d5c72184590ba203f40c08d7d037e364c6b183411b56341a07ec5df0bf21d5c3ac8e4308b2174419e857b0ad617742468433100203f420584eb1b261e7a2bdc4611191137e1c1806b0bbe23044478b9f0ad637744814383824e00e422c8a3e824f01ac2ef803908b2049c2fc87570e5a1b0c1c1840909be15ec35f831d098e36f22bdce430bbe290c2bd85dc89bf11647c643838072049c26f85df070515ee2fc87590eae1744275c4eb1afa125449044eb91321a4444944df80720e2622c828d8bea03ca093cce7120901ae0dc806b024e00e42fa8dbb1932159c0e082d1093617720e0c467120101ae0dc81270bbe00e422c81c107061024035828d05a20e242ee856716f50e262468c411b7d0a36235889080d7177c12e806b051a0974035889309323a421c1ccf30ace07d4146c2d115a907d623088968383223c482849b0ace3a420dfc91f08c624320c0c89708c62242035c56700d5049e2ef85f50072116407981b9197e3262079c4a5023a2c0a01cc03911ca00e42ef8f110ec21b5448488b901e60a3c46840f38072242445c85df1e221d5c36180f3113e23e43868143128503ce10387c10bbe3c443b086d50eaa1aec3ab87150d86055447c82c904ce1c34441834903820a341748181037e079c0fa80f30496094435386a90d3e389c808868b124a049c0a583891e290ce61458e7e807300e446b88a50bfa1d5c3b086ad0daa0e0c45e82cf0ad6093c8528c3b0672222c0b18218870700e446b833911160b441c181b911c50e0e44585671c050ce601c85f51a0638dc47142f38672004a145c7fd18060cd42bd408380861f540ba403985e6020c2fa82b900720a2c0dc838309be11fc0ca8e3289bf177c78887570ba20b446be87610daa1d7c37e85f5057213ac5a388c51186065452f849b068212ac26f8e011c560dcc3c144eb8bbe3c443b086d51b3631f21c1c28b05e600e40dc85df1e221d8436a8383051e22221c1c5df1e221d8436a8d9b1746254a179c039051606e4179431b838613aa179c5df111e2e7c460856b17890a2e01c85f50026020e29f803880d715a449140399d1e00e448285df1e221d8436a896b131e0baa01cce8f1d2600e42ef8f110eae1b0c6de40399d2600e42fa82b9036606dc14582f3094e01ac04142f39d1e17d47498039051606dc0d982b907060a042e685c104e631ec52485cb0b8217346a48d410bea11fc1be831a81070a042e585c10b9a020c1798c9f1a9211fc1be831b08ae13740b743838bbe17d4788828b0eae1c1c085806b091a0e0c5ea893e87072ca455f82c90bb901ae13e8113087a06dc0d9857f0572020c64f82db1a9211fc618830109ee0df41c1862103b23ad475b8cc51d76169c72a803b00d6077c74b428b8bea0ae423c8c9e81b7))) (q (q (ReplayFast.packedGroup 6 0x26944bc866d1351022e04585fd1235022e3ab875d0d5a1a840f0825505c20b4c0458d7e84ab28ec0e18a0c80e709fc01180d30a2e270c0328515095201ca069c06505623dac17a82b70046151412f85a32036034c610847f04a9034e12f82f119ae034a12ac2550b922dfa12ac5ef0d2d03ae2a68a0681a70b9c25740a780aa1e3a032c2b1014e06ec0dc80650c2a0bf43b380d280cb029c03282b70046007c13c81bb036a077c3188a2f0562076413f885f10b6145c12a85150372140417282fd046609241ce837701d602840a38bc9061a1142075c39d074a03ac40883c10a8e203c38f830f00760c8419986dd14350cce4f489ef13da1c043a943219b46392c73d8eb30d12383a187ccfb195a134c67a40a7803e0adc15880230a8a18c405386430b8a17bc17e8fbd20d209240e582f9a0de115a053c2b700ca18c4610847f0afa18842a2827900460bf411980a7073a10447f0845085cf0be4173836906e63bb217ccee519a60db477142e18d4e29da132c60b09ea05da0efc4ef02ed034e30a8d1a814f187c30c85290465019615b80d300ca11fc42d866b0c6212a4517406581a606e40dd85150a2e143c0da80a704fe09e400f82b70562008c00189c30c3a186424684590cfe36643e0823300ca161432281df129e070c17041df940e2984502854d14b5034e13f82b705620b9431882fd01a611fc42d866b03be12a45af41df868e3ee480d8b3717660c82069c023056e15142f780a704f2007c15880d30cc6335c34387e91091034e0118409056e18c42a2827f04f210e430f86190a5216a2053c0a70c1609e415b802301a615d4254876e82ef1fac27b803281a7182c2a285ef0bee13d431885971c81029e3058023081209e413284f10b9e06e40dd80a70aea06d4158815903b209fc15b85170c62165c4e1844d0fb20e6c01781510c620b9417e86790aba16142cc82e302ee0c3c325806501a6077c44040d38d52308c17c80d30a2600f434941df83be330c1b9836d1d450be64388c8484e327242ff857113cd0996011827902b20adc2a241598c1613d46cc40e9856e03a209bc02f069903a6158826480d711ac45d4023804604dc3ea8c6b039e010c00c80e91b8a39e417e402382b211f429e8023026e056423e8477045a0adc601811d00d60a0466b85c71b09085e08e84a502de18c46108b830e3206f20acc023026e085c0ac422d894a129c1a342178c620adc304853d0b7617046548281023a0d1a0acc0230c6204dc0ac8013042e04741998434842f04dc00980230c62194c1a3866b1f0505660118137094a129c00983468047008c0ac8137042e0adc3fe8476842f18c409b847b0026300c08e8d230f0e16fc2e285c9186e18840f9859e804718c41168159026e1ff431d866b0c4216945af802306ee09c429b8fa10c1207642e0908b042d09c61bb82f9095d08b609b82b1056e004c1324159826e129423b8159026e05fe29e801282b3056409b84a50c7618c40bf8fa305021704304880082ff056409b84a7094a123430f86310216044c08c82ff0992168c184882906ee08b20acc377056e0ac409b84a5094e1ed209bce0104e2007c15b815904fe05fc2ee813686671714205805504e730841a5417f836a145c0dd8272826f09c413c827f0c62007c15b82b102b215143718055084e2d843bb81b304be2d7c3cc817f0fd20ccc4d19015026e0d423f4cc5d00de3fcc7de8bdc8eef056413882b70dc618c466b8c2108fa19aa213c5450c32128c213877719ad1b8e13882b7056212bc13882b70dc519662ca86588eef14a434146e388fa0dda2ffc9e7139227bc4ac84a108570b4c33d442189422992173ccd506ca3362139c799187d09c670082e702b218c45b0842100aa10c42158bb50502196c2e0827304e21ebc30487e9066a1b8a210c42108fa177442e442182b20b9c3058631184214f42648b9d084218241bb87851e9e19443bb44218ae6182c6108b610bfe108421682810b9608f473e81af184a0e6a0eac1d5194e0e323bbc8c3121a202c448470d90d232ca2cfc59f1b49192e645864b0eed0be6657870d0a8908e67ce823905f11e1681e82fe8eef21cc64642e785ce11f42ee866b0f0a145c3188a2f099212343bb87c090bb12fc1bb88668f0b056431882e708fa17743358c2109922e743c2805506951e1617385450992056423e885d023e07cc386826485cf18c4264815905ce182429e85bb0b822e746ff8281023e0d2c05383091e9e0e841bb86510f090b9e264853d02b2223c2ff8897097e194433782e70a7a2e743378dff074206f40268a3d0f0b10942d18812884b1e146368b0c85cf006c0d2842505cd225e29e888f0a6917762ee8e74911f015421782e68b4f1ebc2d345dd98fe177242ec85d086d05667008159111e0adc23d88970b0a16542a2851706ee2e6c48d489782b2225c2b98232912f056444782b70b462eb4388838d0a89223e318857309920bfc2d1888f05022eb42e5855c911f38240288a290379222e184882891032e6c45d48699cb20db472e42178c76085a433c6511db920a62ae855f010e0872409c2b70c5e0bfa400c777095d19fe33f8b8f05f9014e029834c82b338040ac47b58ca6246c48a890f121a29ec3b843c386ee0c3a116c919122a2444487822d12190d7e48a890f121a314c48942e191ce) (ReplayFast.packedGroup 6 0xf9c10384b901ea0ff44f0883d107e29b457381c30b22078480381e281eb2fac25c877b0f861d5435d875d0d422e6c1f3897b0fae256c4d689971e26070c2c88d4b04a20a2407a89a689ab135430786f30c22007c37185d30f861d5c29c86a889ab13541b9848d1c1a19da26ac01f0a721b8c18688ad11b618c412f87c30eaa3c742b284d50c122cca26ac75d0dbe138c5f98a46861b1b8c3368969061a0dcc54a84d5186519de33b89ae8cdb140429686e30d4e06bc33d86f30cd91a9e30786f30d4d1b8e3718e690ada12641b947018a722532371c01f0a7215b43e186f30eaa3c7436e8b9511ed1b764c08a5913711ace29c89708d5326b45d78ab68d4f291416989ac8d270c9c540468992de19ea340c49b112519fe0f38ef0838f071c359466d893626b213ece1904f9031e20580c6820717c4081465985923642329c25f1699191e23386468c9712c4520446188c224ea304cbdf1ac10e563d6868286e70dcc31c43798ada1f3c24c846b189a0fd41918d1f096212d41db839506f117fe2fa8dde8bdf0c9c28545c193961dc44e641af9b6a06bc6d745ad8b0a2ba22d3c0cd1f5916962e485c319c1046e252811b02e9117648e845d123d167e75b8ebb06da33122c5c5f30b9e114c14a806e8af7290c2b6856f143e283c697864903ce1c4452245758ae619622a6c49919d114b629c801e88532d8421483578c160d5a145c11d094a0a2c277443f887e30ea294c313027110fe21f892e8a4315ec469451582a6050411345138a5a356a1c5c9450716249a212c425117513de1688bd889e72ce45aa838b16b5084e167821319620a3a09cc1a502710eb608e84a5075a13be80d842382ea108c05b84df9f6605ba211c04d01490eb600f811d094a28fc23683ac85170a2c51f8c9104f2108a256cbd7160112a650482cb1d11127e0e18ac885bb172c16e4481938e2774297895688f714fc00f444d83ce0d22224c1b70366169a219c46111e1109e6df8a7512fe2a442568a8e884b1184458441d891e12644f943c3883a125424f89f68783406c44543ad836a06ec0018799067a37321d1c46d081236dc21b43938b9213ec1a5843887232f0c3c64007800e157212ac117023e00cc189825486e716b406c435989c614821a8c46718290cce24d8888864315b4309430f97da34bc551856d15390c362b6856f11890bee3908b30830b2b7c0c289a885f3308c5dc837307450bd62be82e3866e30ba170c49d163d0a061988adc84e310bc138417f82fe228213ec90f0f2a2452138c73d00a5043622c810d0bb9095608f858a842f2ccc3798b3083bf242c16488fa835f15bc6d8417f832a242a08cc60b0e95039e0ca88fc80471ebc702802281b3174c5df409789be328a02bc4b1120500d644e89068047172c3d783990725008616982cb1119007e7008023006a008400f8c9700ae039c409825f01b214f45ce8bdb0cd2025c269858c80af00840bf801f006a132426c87b10c62008401a8bb50226008c2f9826f09b2007c02b8bc703e613cc22382aa80af008c01a85f30c6200845da811304de136400f81bd09e6151462185a305fd00061c88000806b008c01080570b8e007c140811d01ce1dac2dd85c5004600d440940e788fe095202bc01f0992015a045c1b3036e352202bc02102fe09c42408b9d0042007c045828100ae069c10b81190f1e0c2412d86310b46169417d8f3d0aba039c1d082e3031e14d421283ad09622c1a045c01f0042120413e8b9d0f5e0134318802313b2173412d85c1035e172c2d185a51e7a1574045853503bd085e010801f1cfd008600f82290041062e30c86170c1601bc6ab87828043007c01180210c5e17ac0d6818b176a13641378e09187a118c4fc84330555062e010801f0992204c01185eb0a7a18bc0d6830c8043085c00f802300422ed426c818b0c62301c61082f48317008c01084d9176a085c00f85f304de0be42048117034a13cc6c981bc8043007c31882ff003e0084011863108fe0bec0c58b808043008410bc01f004618c410b85eb035a14dc170826f1b72118c2088e2285c3085c00f80230bd614f431881ad05c2097c186cd5f0902173401ac0350a06340201ac25f0c6200d43d242e19026085e00f802304e2097c10b8bb509b209bc2f982e105f311fc231885318790bd623f874085c317cc13784090fba0694224421784e2085c25482e0842f09c4318801f042e032c5c082fa842f09c400f80230812098412f848104b618c406782170502170401a4217803e18c417d827104be096c1308481042e033a170c5a50edd085e00f825f004610243188035031617bc216821684e318c400f82fe842f28bc2a241df875a2432032c17902f60d647e784ec803f077c00f8065056e008c12a847f0b8a1da415b8013042d09567c6885b0cd5077e00f82b10046171430585bb011601bc17885bb0c2e17141198249073a0be200fc065003e03a625384b6803f019400f82b70025007e03280e9045a0d1c08e801f056218c45af8175109e2eea074c06501d20adc011847f00e71024340406580ca0bc4056807281a71a5c0178b24811731ec01783a080e7019417a801f056e0ac4011827901a606ec0da851703be01cc610847f078501ce03282b70046007c13c80d3036a06ec0ef851703720ac4178824b00e6116417382710116)) (q (ReplayFast.packedGroup 6 0x9bc1568fa3036602d2281c48f17e10b5e13785ed0c5e007c43a853b01690ab6137901b055a3e7455c82a90193032409a40b585ae02d454b82ac85af0aa41538ddb00290a9616b81310549111e4568327115d07ae22381ea895309dc52744818fda0e8221ac3230dda1f3a1ffc7f3069610da170c3ff05c10ff625183c687ef126434043e3964a2cea10dc4a71c190086010821b11110f062fa846b091e31dc489825d17a503de5fa80f70559034e24b80d281530cbc05443ad8db2018a1d4c4111b5102060428081044d046e04c811a871309bc01380bd1b162aaa1c0c60b039217da1bdc5f304de06cc7d1873d08c621541a9cf9d05550a06236840900a20a043a68f5f10d90d0e08980da861f0c941918ae0861b15fc1c98b610b4228842ad83a900050bae06480cb0b390a762e6831685171ecc3de425b81ea0a2c04a80390bea209c1cc808704b50a2e04a80f5007215dc30585011e7a08942d083c084b70ae40454225894e026c3a14217894e026c39d4119873200ca069c48f15d902a62bb84a7079e0e041cc808a812b18c400f80f50bea025422c80a91806129408e81e1086a28b41d685c5044902a604a801f01ea02a42ff856d0de614e449740a988b218c400f85f5094e15f408c84b71e7e2d9c6f08b9b01a6161403785a90a72076c5b180a8812b18c400f80f50a02025465084a5023a2d842ec8f110eae1d543968f1d13aa078410b85650ada290c59a825f0c11085e08e84a51806142c65e8dd1063a17143c3828a83c318c42be833718210256318801f0bea03d4280809504b615cc29c85d91e221d5c3aa872d0d861c5478e8217053a097c0f0856d0c122ccc55a864913e50a762b7860f0a0215ec2e042178a02141c5bc84e10b66153410b87711685096e2fa850101ea0254318801f0f861d5478e825b04be15fc14e86091bf90a7600f85d917c61f0c3ab872d16f21c0212dc7c30eae1cb42ec8be307c614045218b790cf614e414e40958c62007c253857d023212dc79f8b670cb6213c3b1866b045211e412d853906fa406c5ce80951b4e1bbc28f8b6e857f0e6419784fb19350a7656982cb14b9096e1be83f2812b18c42be850305e202542d44233a18205340b741e18f861d5478e85d911b618243b88a8a836315bc06c415782862c6207ac0f502ae00e42bb8501036208cc14e859509ea17dc388812914420e1c0f3853900b6055c07a87c30eae1cb40f0860f0c2211ac3dc837b09462b741a141e18f861d5478e87570d86078412d8efb057d096e23583fd0e9e25f20f0c7c30eaa3c743ab871502ae00e407a825b03c22964550425b94e625dc5318143090d08ce12d85d90bf21d5478e815704660fdc52c8de484b717642fc87610daa1d5435d8f1d0eae1b0c0ab81b1040e08cc12d82e905d6176401c8547061a0ff436e430d81be0c3415fc3fd14b2263212dc5d90bf21d8436a87551e3a096c36e8ce314d1096e2fc87551e3a0ff4677897c8467055c46b8233154a267c1608af88467055c67789e30c922a820d8c2330a72055c4b385d90bf21d8436a87550d763c743ab86c302ae00e42a3825b03623e3c17482eb061e037c15f84b114a90afe15f830d9df6220c6a98748857f33bc51141b18466096c2ec85f90ebe1bf43ab87150e0e03d40d882bf12c628541e5825d032a0e1c3b28a1284b717642fc875702ae311c54f88c08467055c01c825b0e22079c1868e4302ae00e427a851902ae00e42a380f50f861d5c3aa875f0ec23c7437e86d504660ba40f08f8f167a08bc17583e702fa164c06f86b7061e201c404813e861f372412784d484670e2454f8232861b055c4b38157188e1f0c33d87570ebe15bc36186fd046634bc50e425b8a0217d42a241b18bb217e43b086d50eae1cb42b781b1078a42940ca8980836306c44aa423392c628345058a1508d612c452f4157872a055a0d8c49b0cf5055e0ab87c30eaa3c743ab86c30ba6140400f82330362096c5d78a650ace285c52c8a5683631f0c3ae86df0eae174c0d8848112e612a418d86b28467055c3e187551e3a1d5c36185d90466096c28d896d14b2258a12dcc570666374c1c44233997e264a0d8c7c30eae17640d88495153e19ec2b38a26836332fc5654157803e055c3e187551e3a1d7436f853903621a0c2c28233059a35841878a6684673584186897c8363055c07a860b0aee18c41a9860f0f861d5478e87570e2a1cb40d8823309c2141a119c54d08021fba0d8c7c301ea055c2bb860f003e14e40d882d3119506c63aa8f1d0eae1c5439685911ac21614119825b0b5a1cc41c381b08b5b16cc283459192da0f144dc454d9ac216b4398438989360e2226ac49b18950e26247897c82af182c3e1875701ea12dc2468a9f0cf60e540ab430f93b6399c564430d9372399c4af41578f861d5c38387150ebe1bf407a860b096e128c15f88c70f861d7c37e87570e2a1c1c2ec85d31196119c5c28b19159e0e240ab8964857f258c5088a1508ce078e5c28b1902ae2b3a0f0c7c30eae1b0c5cd8d2f0b0a079c5c940f5861a135401c85790dc617643e187570eaa1b0c78e80f51e6216d440181e7154e0afc2a6837281eb1f0c3ab86c30a021b8c26a8039061a2e6c2c28beb0c1e03d46b581e7061e393c1fe84d112f60d244c440f58c1e1f0c3ae86a10dc613541868b9b17d6) (ReplayFast.packedGroup 6 0x114472e40e781ce2242111c6d7060a2f2c111832d065618cc272840117aa09a42dc43a78f2e2d72181ce5f00c6216c181862d178d0c0e72f80630c7506661818063033218ec72f430380c611dc0ccc3ef092e32cc72e83ef1c220ad40a4c4d31cc1018e03183ee81bb135c708403f99be00fc1d983ac814b03746d940639cba104c106842f1cae052405283a500c605e639b8cb280c705e403141499cba06641d28148833339742178e5702f2104c10680451966018e01d80090c9e1a8c0318e5882f30d9472c4149885e395c1068148814b02942178e571cba0834236891f02930ecc699811d014502962178e571cba104c21e80a506c63964181814902f232cc01d854b001105e61068736829310bc72b8e5906c608341d783b3074e0ec4699804b014638440aa81671bc605247a48cb2829305e421e8bfb007600240cc864d03ee134c73080dd1b6611040a48ced05923ce2052ce59085e395c2168e5d06ca02922a5c81d0c9d02961068bfd121a11f41d98d3300963614052408f81ae3684047423f876608fa281c4d31cb9125e1bf87d488a3002432686e107f7337c72c42b5856a39621f7c3ef1cbd083672e8e11041a135c72f43ef9c220d0e26b8e5c841b3d9472c80d51c2232cc72e82b504190c2e1eb83b307f50ad621e844b000a36ca06ace5d1cc2034e2698e1080e3035403880d3056a140c29b853d092e2ffc5a08ac318360f1215ac503167e1f0c3b086d501aa034c0388ac3092d0356641857d01aa11ec5a040d5891a035459f862f056e2db46ba822881ab12342ec8cbf1c1a2d12038c30b07de320c525807105623e8c26c81b3068501c61f7830b1906292c2288071167e02545a040719496320c1f7830b091a035404f854b00de097c67585430ea20ad403881908a97097c7f943ef9906152c59f8a4b06161844069849702771f0c3ab87610d861b540b882e9049604ec1f7869e8a9b39bc34f454b8a96292a24bc4971339152e2468d85036e13d42a0c2db015a150c70044f58b8e16ec15984a9854a08a2234c06f1676302c114406580ca1632179c53d05e5116e43f8fb288a30bcc2a0801e8853129408e87868847123c34e86fb19810bde15881a303fe090417b43e381721c4205ac2b30bda007c1f1853b01690f8e381801e87a723ec67f890a821317242e5810880e3007403880ad0317007c16d4071808601c405d8fbd03150f3657d907c87930acc00b4381874e327418286fe86b7186c6f9415b9ebe1142067c2cf185501b608e815b094a1404277811d00da08945da826f192e300c0ad81b3069e06dc3cc831d19ee116406785cf09c209d2067c4a50b863174037863f0e66033c16f42458b423de2112c0950071056e0ad85c90b861da460182451706089213acd730bf9089628081f882b7056c3b4806d0a02096c112835b04ea209c0de435b82b6385c12d42758ed209d429c8c6b04520a4c05642758a0214c41e4859b0b46051434f8b9c844b00c413a81d3044a0514186c59b0a61089638c84a50afa0f341e5804320e608a20adc25b0afa313c2528bef0f32074c2e28f3d0b422652036c15b070217c427a806d0b2a15d427a860b1442046c3e4415b812a14042fa825b09ea14e403682b9023a129419c81b7061902e605c815b0afa089429f830882b728f42b9815b0612014400c81a303fa2eb4211824306b508de5ac8a93038628020adc53f017302e40098309009a02e451e815b00260c240288545173a13d42fb801f0736098c6e2859682b728f42b9815b044a0c220adc0130173056c05c8ba682b7007c31681a3046e07f451e859902b50ed62da867f10050b1616684b1028618943bc86c30e2a332416243a9867a32421c8c5d30ae21cb4356869b10f60ed410c435f85921a5216cc2db00dd0b5646981ef11f509ee4c286630d0e208213cc7570eaa1c5478e854c8427093c1094017803e005c70082db0159005e13c801704fe292200bc279017a007c05f82d90722007c15c8607003e0ae429e801f057209e400b8c6b05aa09ec3d442d5817a02fc16c8027002e04841c84279803e0ae416a862d04fe09e4654835f18021294277435f88ee007c15c827919520b541a38e0106ee007c15c827905aa32a431d835e84f3007c15c860704f2007c15c82d507a637fc1d48e0106ee007c328889111b220bc47e43d384f20b5400f82b907a60154300820e87a7380400f83771122243c47e845b12210ea633186870c02212213dc27b023e0ddc6ff8e20869f12943c34137803204da17fc7ed07350b5600f853d05710aae2348cd0854b3d240068739054d0a061278b1484c317b405a42498b7a169211cc5f3095108c613b83a8834317845b940f78342309a067c2490a6102be2f880f6815718c429c8238800f0a0426482a5003e09bc2f982a705aa0aac09786311aea2ed426c81bd06122e740d38fb301560d3c00383a1015e2f6c17f40af84de35941c240078c6215cc17f8261000d02ae00f863106c60e94253857d1eea1884067864107c218d433483d300ba08c42c680ab00ca02ba140c26f0be60aac09782a70c6235d45da801f09b2118c214846d0812097414084c903f2359c01883e28713174c58e42d78962055c0a185b0855b0fcc413831d070e152a060c0c1017a0ab42628998855b00a415685ed07110ab616b8bb4816b)))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c3ab86c30d36374c1e088e10cb22c5c02b40e78962174455680d1913214bc465406b834224540cc891b003e23f403588d90026224407381be80d702a400f88fd0332246c035891903422454278860b0f52004c0dc82a301ce390c46185dd0bb203420ccc199034306840fb891b041a084c16488ea8427138c0fb891b0c5a01ac48c860b04262d7c24680d90ada24346548dff1122243c48982d711d5084e0fb891b0c5a01ac48c88c30a6e0b3c2b7891709c62b1406c41f78a021f0c3aa87611e3a1b5405485f500d61e9c3d188eb0592393c84f8fa71736093412883e702fa04fc35b85930a32151201bc2cf006d01ae03581f70b0e083629b891681c715ac07141f783ee007c47e88eb059224542b385d31226123c2588c8883ef14f403541a1803e23f2035c06b1236004c1c1891480d7224448d801f00d623f43e185d90ec21b540d0909f11d5068600f88fd05a2093c46181b9122a159c56a415797d612c457640e984de03a415884d9095102a645980a90fb622ea063c4b11f4d02a605488ad0932031a054c62d00d602a410c88b50ba6129c5b088b91166159c43585e102ad031e06381578a6e22da063c219116a22b405481f680d7031c29b806b115e221c45d87c30eae1c5445381571165031e03583c30152086445a88b7018e22ec2ed87c30cf61d542b2856f1e3a228c0d0863104be182445941a1815222a46cd8728818f150c00f88a900d622bc44388a705ae22ca035c0c71156068400f85f50f861d7c37e806b0429068645d820d018e007c45588871c0e14dc45888b71b36126c25a845f0341083606383c90566084c29b88b9116e22942f38219116a159c05485d30b0e13545f040c7818e150c45d40c7818e13540548219116a17d407a82b10f8619ec3af856d0dfa22b412e88b1084a366c3a240c78a8622ec26a81610f861d5c2ec80a9043222d43c88639153e15b445188ad018e1122054c219116a183c10680a9115e058411188bb0f861d5c3968255110e0b3445342559976064a054c4130c1e086445a8223117602a422387c3047f2a043ab40a98152228c16588a68153088c45d8219116a096c3e187570e5a08343c888a705920b3445488870562275404580a91171088e2a1820d803e083210cc53d043201ac29f88aa843322ec2fe875f0dfa14fc009801f042b366c56788b2842718b410986731159084e29e88b50ba614dc45b85431156381c2b687cf0df2084c34888b284270adc106c8a90592229a0fbce530a8622aa0f7c409034a095201fc365007d03c624880f083cb061c08241db87e20c7a0e8c4f10725041e6ce8106821b043442d41b180aa1afa0ccc53d1229065e0ed8008831f15a42a8417b8682128c3cc8c2c82f30a3c16782150da100de3ab824f006e2a7a0b9c2b30bda09bc2a482290ac505ae33784b682c311cc2368161127a1f341be816b094a350c08e894b069e174c4a288d30ade108c16588fa82d70584239816b02f2234c2b7817282f305ac2398161114211b449e84b508b206e44a5856d0ace249c4a884a3079638341c389451216100c0ca848282d7058423988a108da24f40bc81b91296174c0b5894482f305842398c51114211b449e84b50bc6234c169853f1296174c82041738a7e252a0b5c4bd11f5058e15c8ca081ff0cdc251846d023a07cc80d828501fe205c7a8816e82c311642fe846d02921d3c49a41498eaa3c7483e41259cce2dd41fc41218a7a38da087c58706361df459e40ed87162542071c1ef042503762b5867a81ab17841e940d3924e337445040d1849e2daa052c2630b2d028e0cb862b01c60bba049c40104f1023e200817280eb0d7428e81d10dd101a61398c0e80c70764004405985621322021c543003d00ee27181b0806f15bc3ab875d0ec21cb435683910d421b5443d821903ca429401d8163006d00963b682ae802302f40c4810900650026708850300b23984034800900c6010c38640099cc212fc72c80111cb600240128d7a80d339640088e5b001235ec1b184bf004b10f42258afd004a36ca008ce111cba00441f481488023397470880111cae0fbc0048d7b01aa01a421e844b1cb236cc1eb836504a600967ae802480d30354260818f1ca901661a18e5e8023004402c8d32802300246bd80111c21018e0048d7b0023058472e80d7001235ec01e80631cbe01a472b8371082e024c11f865d0022043a034c0631cbe39740048d7b007a39641b583d7011e0e941d58e5b062a397472f84cf1cc1018e72c8e5d001235ec01e83d700c6395c1d98365011d018e031820d06fe01d2031ce5d001235ec01e8cb30a0a395c3868037074a0eac72d80d3062a398202cc20d077e18f4043831101162eea021c0431a6500de01b80d106a9002672e800901ba397a004ce5d041a05e41348e1102d6052415a80a51cae002432686e107f605ec72b84590332016403480631a6501a600486570d6a03841b1830b1cb1018e0ca8e570012195480180e1041a316410381b9197240f472680691ca10166004864f0d4619340fb8ff5007601640cc836300c6042c1068bfb112a1e2c2828d330096028c0908a7f074a03b46f18125029617a411184c282d709a472b8e1100c608345fe81550a0a34cc0b3816b09a6398415a83a708f109a61be819980c608340cc8e57060601146598477087a) (ReplayFast.packedGroup 6 0x17cc04080d9023204bc1578115004e203c16e412786da01aa08ac1151705036606080810b06128c1378bef155d020608c840904de03045c485f303720d2c06c8439022e15fc04040d9881209bc0608b89023217cc30f80d9022e02062ab827f017a020400f90a9054d036600880c104de12942468409171206e41a581190fba138400f8c6b024e2abc6c582e7122a1c9c29280d8824f17cc0978231101e0aba08cc0c104de149c3ee40c18022102430c8e0104520304093811184fe10e2060c4090c32380411480c104fe0a4c6ab84388183102430c801104de06e4088802f1c0208a401885c30c2e17cc29885a31a2609fc1138439009e1b9c0608b8a8223102408c8111024f170c2f980bb039e08a418682930532379a08cc619081210e408880bb008a0842088c5f30dde06441c787e117163804060410981820c4459240c184523f8403740b384de0044204846f016603041a081090c2a170c0d68c5d0b15042606080b304de14443ee40c1821209bc655846f08122c6c2f984f5056603040f74109816611bc13780110be6102430c8431062604e429d805507fd02ce2378c630c3a3e82043c0870231014e2ae83eb0ac100462bc860b0be6102413781b70d8e056427e84fb01662ed40848053025e08c400884dd02220abc7d887730abd04463058bbd0a26157a059c60b08121b1c27d84fd04de05640db811715ba3d6405980bd017e301c6c587e704fe19c44e741098fc2102413781b70af217cc1ab80851b1e168c414405398e20d5a00cc12f0822006411885f31b3a115a00cc12f0be62fa41be802f0032045c0294019803231ac208812f04ee00bc2f9810910f208e41148c350355042609785f317d20acc5c6400d801a08a2080cd65139d03c6204869708a60404208802f003203c44e141078a2e158a078cb7d0a1a0ffa073c0e708b217d4078810708c233cc51f81b903ea14842b5842a820f11842b380f108b2041c3e187570e5a0952083c56701ce19ec0fa82cd086503c66948127070624da073c5f5091e2f4a03ac23500e903862048e2481a322240ca88c08127024c1ea875a8127391c1ee8e48811f18b425385888107300c214406d80da14dc010406d804223dc049808f111a01b404180e111e9020e06885e111e6174c0418459004212c44268ba9032a15bc4748e65117d023e47b808f11da024c2be80210c5a178425388f3096218943bc80e111ea10545b088f881c314f401040d1891e23ca049c08f11ee00842c2862d11da15f42d480830222181c068853d11ea150c035845911e6024c4778e07097e0aaa049c32506c2367c385408f91ee0084049806b0a7a23d421a88f10106008423788ef08e201ac38b88f281070084041888d011e23a473481950c5a3e8446a80d11871020e010804301a2020c45f80a9004223a44238f9f11a9034625888f28107020c25384a511da23cc477871700d6024e2a18020810700842a180210106361403580210cd608a423283c90cfa23ba047c043004101b60218e68806f0584145402191f600843bd88f08043023c0368757006e23b401088f511f61744009888d1c7a06e445f408f804214fc47a406d8f8623ea01bc8fb006e010447c4037804223d4278803711de160447d87c3012623ca01bc02111ea23ec3ce83410812128c12e810d0bfa01043aa88f91e3a0ef44798d610b0a0e3409481a302f5008647d87c30eae1cb4010806d04b600dc0398409063a010428488f909c2182c363403780da008401b88bf11de23ec3e187570e2a1c1c47984910d7a023a01bc8ef11f601b412d80a90f861d5c383872d19fa00dc4748bb511e61af4741406d804223ec3e187570e5a23b4068806d117e33e443d806b064e264447740d191f61f0c3ab872d13aa23e2036c8ed0ada008447d87c30eaa3c743ab872d0f3a15e403688d5012a0ae416d8b3d011637b42c284fb11de156c19383111d6901b630588ed04de015c477811d094a06dc4c881d10fb9015e2b68692804323ec3e187570e5a1e7444680f504de0084476856d084222fc4ea8b79036606dc47c826511ed008647d80f504de1f0c3ab872d0f3a015c0108e69003e0ac426c825d06f606cc4ea826511f1015e44688fb0f861d7c37e87570e2a1c1c02b88ef0d7a29e4479405791f603d444685d900ae18e424a88f280af10242f9826f0f3a159c2b788f9117e182c0db87dd06ae045c0978107021101060368aad00820344073805681a301b40688567037223d444d87c30eaa1d8478e86d519c6241400f893f0a7212c4606894680db03442b3860f0a8e038407882f311ea04ec03640f1955a0104068856702422332070c5690ace06040dc892281a32ab439689d5155a01042fa80d1119a38dc556804101a223342e883330d3611ec4b340d18372031e3e187551e3a031c49f406d920a097c2a68682808317442b5806d05961a6c247820701a2081c020406d8ba214bc10380411119015e46588bf155a123c3018c690bea174422c846b0a4201ac12e8181175e3e3444440418ad6015c2ec85d10e5a1c1c38a806d11e6123c34d82cf11d2007c1b189d51b8e0ea435e88ef185217ec342836101e20384020838080db1b0c2b585f50ba20b2c6e9869b00e20f0424782bb11c2161c4a08e370be201b449f40578bb2174425888cb11e615ac1658d551256)) (q (ReplayFast.packedGroup 6 0x192c024825b011a283c2ef85f91f2a1d52046c00b0a0217d425780f5044a096c02d80951806020425285010bea00f4005808d08fa2c6a046c0f50bea002c02d809504b6140401e822518060204640846b0d0e198c2bc87b7043a156c2b0858503ce31845718ab306922a12040c40d0816036408d803280b7002c280805b01020c9432385b308ce09d2040c0810016096c0468b051506026c558864913e1026e235825b150608945958711089a2ac2046c08d0016140402d408d8ada11ac191823f0bf90206038800b04b6089404a85f515e602045708a6f15b615b414685df07ea02347888aef0eae1bc439283b68103096c04a806715b2191c2008ae48017025400580810122370404d814914e1026e04a800b0102096c07a85f515c6058c0338aea8123024407a408181ea0204048c0950bea058a040c00b0bb217e43ab807101361d5478e80490456096c112809108ba1d8436a875f0dfa1aec2a3860310c214e4519907d01022a12048c25b0121026e12d82c90bb217e43aa8f1d0136019c83e8aba81370b24048d07d1565002e005809b0a72024204dc56d0de5024604d8091001601c42b6806703062b0204dc99101e90246005856d012a03d4024809101d60f646b6831d011a28d2048c09502ae019c005c09504b601240058a2b14da011c57084670bfa1d5478e8a5915c9002e07a899106c6012403885390015020636182c91106354c77d80a3038e0ba2005c25b00162fac2588b268017096c23385fd0eaa3c740058a8919de2a1a005c4670bfa1d5478e85d9087a096c52c800b05922ad2005c4670c8a17f43aa8f1d1f1e12e43af86fd07b629643b086d50d761d7436f825b01460ba41178b3310b2215c82481c31b5a002c14440498102024404a8b170136024404a87c30eae1cb404080490ade081c28085d10de6142c18e801f176a0ac41378caf01ae030405740d792e22bd44d6409b8122025414185d9010201242b782070a02026c00f8bb5056213641378caf037a0d8c12e86f31e6202bc004819b03ea26d42d984e718c212d403a87748137024404a8b1701010246040856f040e17d404880d70f861d5c3968115094a140408e81750a16026c18e819301fe11d208ac08101221294103850101cb047427740d78122020410385f5012f0ae419c40918ade176410389670c72311c3e187551e3a01242b7809112ae19642658fa681231f0c3b086d5158635e2040c097012a081c2808bb5056232bc085826f010201c42b785d90f8619ec79886f30eae0b2c2d9870706a2106c0578ac0810301c42b782070a0202042f98097176a1364657810b037a069c04886f305961af42fe8bcd0eae16cc383841b1e4a2b0204bc091059e070404b80910bfa1d5c3968207078a14e4512409780e215bc2fa809714fa2bca04bc0710ade17f43ab872d0a3602441678d0310f62f3427085b315361d5c038856f0f720c3c5788aed0aee09e2040c20701ea08941f1809504b60204048c5d900e215bc31c40818ade0b3c3798aef00ce2b9a024c2d30ade126c1b9403f93561a2201ec011057200f40758011010100f601e809701d6011c0088be7009224544c3803f01ea15b40c24049808e34940758207087a38c4716836b057a38cc1388e2a807f245407a8b0e807b10f4008804701d60ae40408d6f012e3494716803f1c5e0c1c01e82071c62035c1d580910cba40bc12c8e0117a100fe00880eb01020ae404b8e2d1a4a011c21e84130092198c01f40498022011c07580810572025c7168d25087a104c024803f9c5600fc71840498d0e1edc0248bd1095d025e00882b901d6011c00880e5022a020404b84ae822b039431e829f0b3e01aa084c047003d03ae08e8047003e00440238109022a04645c180ea823312946558047002504562528cab00721024691831d0e5e0cd42568175011201ac493894b0932174c1fa81df0f2504262528cab0812348c02385891c6e2e0c075801d0622168412b40eb8812348c023811b069502060bf80f512d5011e084833d08da00442048991008e009c05e8133022a1f3407a87ba808f14e40d9810906622b743f8861d0c3e0e8c2048d8113220cf418e808104ba004408c81390bd60ae412f85a90b0a204432981e7024a2e6c0758a07008e280a092cb9b129e12b409284f314b62d6a092c54f024a2a6208cc011036604241988add07463434341846d008604640f381b302120cc456e899104ba10241fb8d81067a0c7400885850aaa2df42eb8d89025227045aa82c515a104a64a784e30a121cac35c8359046e04a409681c3058a2582096c2c5130504a64ef8e6714d504660d9810906622b741d1833f0066264412e801102320ae43418129016e194a094c7f716a104663f8861f06620974029846d10a626640968c871f62157a08ac5eb08a50426236801117620e143b18ccf02b50366018857909fa07ec029408188da00442dd84090b8e170c0708b7c802310242f9801104de020412e846d01820cc406c85c316fa0e8403781150be63e7470580550be6042208ac0550be62fe4084c12f02120a5415240d9802209bc0dc8081018217cc20481a508da14a45fc812f00aa0cc47ac8c1302621312060c46d0be610242278f5f0ec60e12059c631180102060dc808101661512040c1b702320364040827f0471020613780c10fba) (ReplayFast.packedGroup 6 0x15b45bc872b1e3a33bc4a2407d803e01b4318857d128a14fc4a585d300fa00b42538045126638345b388d30802254407482cb09ca0b5447385e50d8a34ba03ec01f128a228403e825d011a01fc473408d858201b203fc01f04de0ac42f980ab164501f64a2806d1142050c24a82cd127a1c24242871d0d9641d447382b1176a03e425f8df88077252c01688a10076234a03ccc51005a01c2022c02d008a209c1c38933128a212c37d85390efe33bc4a74045805a24cc42d82ad128900b608e802d170604740168079003e242c71b894b0152234c176873513aa0f144a883e3129d00b671b894b124e15b4016806b064601146878f56808b00b400f81de805b1f3471b84a502c200b421d80b9008a406c5ce821d0ae6014a03cc1611ba900ee05489270ba6128416982811216007c29c803b129d01164698037059601b201bc005124e12644a5895109ca159c2e987c70d2a1a6436086db0dca1c4c01b8933008a234c67c874712360c741948161032625140768bcf1142034c79d818f090e0ee420381e903da04f40ed40459296254449380371266159c2e984990d321c4c022893d096a124c4a24045821200f201bc4990ace174c5cb402d836e06cc01b400985720022002c0050eae01e2002c0050bea0084361802d008901ee18e8082808b011403cc7c3000901163d0847b0eae1c54361872d000a01fc03c8095104a011441b407980f601e403e82b1176a0bdc69b90771bd101fe03d807f011a121c419408d9c1a123403d807f00fa0b0c163860f0b6a16dc283848910ed011603d807d0cc1010e2f880fb039200ca002c00500f601fc02187e3090e1c7436580448087010c3d0804302ca036434740778ba60c82022c005008601ec03e87d116ca1f4a016c07b00fa2d92002c7cb008600141598005005a01ec03f80791a8a03346fb4005805a001403d807f00f20b6416d8077008a20241678dfb1a9e31140b4807f00fa18b45178ca916c220dc521882d1076139424c87f4808b0014016807705b60b6403d807f00f201f45b286cb1bf6353c622878102d238e404680450c51023603d807d16ca1b2c16484cd0c2615945ae407780f601fc406882b103e0b2c83a86c90df6121c422402d800a01ec01684ab00ee0234406882b103e0b2c83a90a31f1d023603b802d0956001403d807f00fa023404d8b6515ae1b242d785e50df6122c411408d80f601f4051880880ef023401684dd0bda0f8403b807b00f2324c08982b304de34543f6879f1971023601684dd00f601f404682b31bd1023603d807d05b637aa016c07d005a023406080791a7e059c64982db1d1900b6052802c819b059c64940a5818202940b3808d19260b6c06640a581820234052807900fa34e416d8187038a34dc0a689d2814b029403d807d096a178441886231085029604680a5019b01f470e84d31d15029604680c1014a059c64982da814b01e403e8d3b0a3a34c48508d38811b03040468559000a18b411e81fd006202944c540c1800a030425d80050182035c1008203019a21f206bc0c1000a01ec03c85530ab2035c07f8d2081af03042ac8553000a01ec03c80d71a3a03fe31685a9047a42e206bc0c10ab2154c002862d00f601e426985a9047a42e468840c180f601f46f8807b00fa375c2698dee808b1784016c5370f7d0016060802d000a01fc03c8d5d1a56134c6ac402d800a030401680cd01960b7c02280ff1f9e0234305839701ad00b6016804581821abc03c807d1722011485582db03ca1a7c0e685ed090101160608100805b0014060802d0bd617b416d80ff1f9e0112016c02d0ee603fc08281c5011a182c12340ff818201ec03c8d16805b21fc305802d0c1632a2016c00501820e6c17f802f005a3f3c7a880d781ae011603c8d511a9a342c22184b110dd00b6060807b00f2345c1488d14800b030403d80791e9e00b405b80cb03120634526817102da34446848d19097e10f43678471008a31bc0028d1c805b03040af8f4f00fe01e45cc8a4d1f660414259802d0b9e131403c807f00fa34f406683ed1c7e03fc3df410180f201f469c40ff89fe075c69a40c181820f843168c0100e2027c06c870501fe2164422883310c60b242ea86990ada14f443b40ff8c5a01ec03f848709621bec3bf80ff10823e3c2008605103d03fe03d807f090e1c74365807d16ca1e6a060c62d0181036603d807d20a603644228b6510650366389807b00fe121a06bcfcf0bd6302422b82ff01960712060c1690b12361403f807900fa0f840608b91011a2e62060c3e10e32027c0608241040a01bc066839e81830f8403f807d183243d47388c1c814720142f28ad6813720ac40d88470ff10236588845a8087010c3e5405180a2253c5198bea8113009c017844920350146130862d1f4217b47b282291c0e09bc7d180510136172412481f90112118c2538d84811317b43168fa11eca08a404d84e11f46042c7038459011a022204dc26f020207ac1a9408d8c5a3e842a18f651c0e05cc29a40898a862c84589841f1615016e28085f5012a03d4112825b0016016c252808d0ada026c01e8c030102320418e84af093211ac1fa80890bf9026e046804900b6002c0518a0d0e46176404d40a38bbe2fac04dc0f5147212642b684a506460fd42fc80898eae1bc41dd808911090236024825b011a))) (q (q (ReplayFast.packedGroup 6 0x2b1c2bf800900061f0c3ab872d00c62af202bc06703722b1c00180670f861d5c55a80571579019e0dc80030012019c164813b00d214e4164800300e210fc490856d127d019e2bf800900061f0c3ab872d008a2bdc480806715ca018e253809f01e6031465a405f85923bc416185b504da09ac0a5868d0d161a9403980790b26017c2914045808a028c00180950a321f0c3ab872d0a020024379805900c6086c03e40a38006011404a8501014602d4003c2b1003e097c5f280ab000d02d60048003008a02541588b17097e11e46968edd0a5a28ca051c003008a025428084d9037a069c4a085f109b207cc7924045927e0484004401780d2005a021c60b03660c5a011c60d01fa3122004c0090a86008a004c0090005008e00480030152007c03488e1113214dc16d81d9128201140e18e1280130024034853f0f861d8436a80b5004600b402488ca805b27f45638a5315862bda011c00904de01a401680b5056218c43c282f51abd002607a802300122a44563805d0c92010a004c53f01460754004402381ea00b42be80b50ba2276c3ff89d113ae27f413381bb036a13543bd8bb713f627fc30584f1004614fc0bb80f7001100b61fb80c1005a19ea060c0b500fa06d406080690146002429981dc818302d429f807c816b02d417287c30ec21b542fa8899008a197c01040b5872a240a004c01f00d201ac01685330012278c4af871b13ad00260dc87c30ec21b54004897d14e6351c50a4009837200b405a8009049e1c6c4b640098bea002457c40b58f861d8436a90a705d2189a021c52d16a500b60698de501aa0b344ed8aa100862b3405a802d0a6e127c533404381aa0b340698ac71bca2a8441a80d1019a183c2ec80f5176a136406081b31e621bcc5658c8f09c22b242bc804301af1eb42ad40d581a2379406986110c1e1f944cd89b701aa26f42ec80f50f8609bc5da84d90eae042c0d9872d1e621bcc4ea84e1137226ec13285f10c1626cc2e7873f006e26c206ac95f01a602d4016853712fa070c4dc40d383720346066896d059a288a066c2cb05a62632060c7c30eae1cb44ea8ac70372288a05cc2cb01b901b61258059017201b44848bc1138a365c3e140b98ace23d42b380590496241484f86d317821d643e189c080fb0bec390856f1481017614180f50172263c5518267050600e42ef89e50c922bfc38881e70f1217e2002c6b70d4a01f4002805d051102e614180f50bbe17e45f587610daa339425889b6814f1a0c2c286b1096227f45488649158d029664c804918d1028e00f8069007100260e18008813719e422a8816811b090c5e488188113150c03440878a7e01a203fc5190386065c75e4005800a1fea03ec005027d01e6002815c80ef001485f4073800a163a037c005200901a6035802b80d20acc015806f0b8a1864039811108fd01ce0158069056601bc30c810d18b631541b28c6480df00ac0378e0106ed01be03482b3005609bc23e847f00221f7400f847d08fe01cc70082f90a1e01ba034c02b00ab380429a402b80ee14cc03b802b0be201fc14a829900aa170c1868d5680ab01fc159827f00aa17c41378313020e09ec034807d094616841f281bd00f22aa203fc0550be2152413782290626041c081808907ca01f40194079802211f2034c05500d101de28b8545056618b40b981ad04c101be0bf80d1009225aa015c079056600ac2f88286805701e4159828700aa01e413f854904de007c14185190a2e01dc09b834d068e029c10781b10056160c30a866509da101403784690cce1db407782210b52072c095866e80ef145c03c805504fe0acc2a4807d00ee00440d9803700fe0c4423e83fe80ef015413f826f003e07cc0de8cd7055e13e425185310b46091410587190eda01da03fc0790a2e01f413f854904de007c0d9807f0cc6212430c806f08d23d443b6816f17b901fe01b82b3002211f43f9407d80aa00a44c281bd0946160c5f7407984de007c03c85f117ea0aa46c581d30be21524114826f1b86041c1a2808880f309bc03c82a90bda0a1a03cc28704de17b41a94077836605bc050406393aa2d5c1e28a56808b0654481403b9bfa2de401d8323166500ee2638b7916ad00de0db8798805b0adc29b80628007000c03e8087127a00dc016803a806f01b403e890b126601fc2ea8079000600dc2bc806d00fa242c0ef80450242249c4a580770ada0e24365835f0ef20ed43608df4810f000c03e890b03be01b421e83cd02fe00b402281211266378449382e1129500de001806d00fa242c01b8933005a00ec49e817f079900ee00882db057205fc714403792a21754001807d1216077c01d894b006e159c02284f7114100ee03e81210a6605fc4a7858701a9000e01d894b000624cc03e890b00da38dc03fc8a105ae251201dc003126601f448580a900da234c56186d11b9212444a2400380fa242c054806d11a62b0c368802d1142000c4a585d30ade3a044a240038076128c469807d121601b405487cd0b020d040dd81b50006038c1fe8117010e254201dc07d121602a403688d315861b54368824f03be249c2b8803b129601fc499802d1142034c2508baf02f216ac0f382d5107219d44a8407f8baa082201dc92700fa242c054806d11a62b0c36885011b9200ec24e893280fb01f4296894e80fb11ec4a5807d124e) (ReplayFast.packedGroup 6 0x3600685ce8033021401b4015802a001c000802b003203ac00d877b15c5006e00d80b2803303d4000802b002a016447f401585ca000400385010bea00ac01e8a36800f001c3e187570e5a009400085ff0089001e3e187570e5a2754003860f126200ac3e187570e5a141c2d984e10afe09e400440078f8600043ab83891239000612d87c30eae1cb40158583074a081c2fa800f04de0d8c0058007004e0064018802f06020cbc4ea80290e7a2ed4011851514a205442c68015028e0f1c81e861d0b52048c29c82eb0476007421e8c9b09c2024c28480010dea1bdc81786ab04a638540ce8e1e803b002c2fa80e708f238ea00ac01d00620c6400a831708f100a619783f280331f0c3ab872d13aa00ac007800b04b6001c0138029003217d4003802b001e096c0138029036600ec04e803302a614040218a510b1a002c29c8bab08f20e1201dc0070056003c00585f504b6009c0148501003201c401d861d0086268433d804904fe160c0a3886501962f242d38fe700d90126007800b0056096c0038027005200640218a5104de081c23181470a3e030a021c059005500ee2c183d0803300ac0db87c30eae1c1c396831d0032142428580e70b66183420c8930805306dc04f84a703660a82013c7c30eae1cb44ea87c48047160c0ff821f196a0d6c0a386190b522f240e481f0800f008c003800f0056002c2fa84790a72009c2c18029043e0d6c0a3808d0b5100a628a8384804f05041c24023801e001c275802b07e6096c013800b057e06cc29c837b0be6182c0db827f004600cc097823109ba115a013c02b001e096c00384eb07e609bc2c183c7028e027481e861d0a7217cc2c180430b52172427e821d1ab604bc3738456800f003c015800b04b609bc28085f5067600ec29c8007001201240148027017a02fc6c581d7052e036c3a7827f178636ea024c32f06760064253809f02ea09fc0454019803214aa01dc00f001618dc007831d0f861d5c383800906c200ec1c3800b0eaa3c74024858510a10126015831d0f861d5c39685830ab61384284403b801e002c00487c30eae1c5478a89288057012401580950a02136480d8309007615cc3d6882880770e0c468402b80762ab4015804907122312025c4a501c900ee01d800b0a020294022c74f001100ee034805a8073002c007402d8a72003a015c5f500423a1c6b440258ada17ba00dc01b0282186430a82fd02a62e8200dc229015a186430a86170c16081c1728ba105e2302c1198065013e087c321814f1f8241a47fc839d0cde360c03783df0ccd00561bb838500d5003e034800e8017150c29f82f502a6097425f8015004a002c01c84a3003600ac0b5402580720054251825d097e1c2401282f5005a12da01cc3a9023a005412e84bf0056078416d8038805700ac384403985723afa016c1530cdd00ae0058b70804b0ae40bf8e34803701742134015802a160c1718153066e05841c240158946005400d82f50796051429f80bb0196406c02680a1023a137a00dc53f1739005600a83370aee0b8c01282850096006c08b8828804b00542e48b930037128c3058244802b0cdc2518577079e00b421c840d176a005410b81a30fbd00562518337087210342bb83c7079e0b8c1cc802b04ba00540fe80c9013500562df801b0352028405b8015004900b619b84a30aee0f1c1e7839903462b72015c5cd0f56012c1424015802a04d420684388047172414e401f8bf60022007c0050bea145c00f806b05720152002c05b000a007c01c800f00261294601811d010615e45c181750cc60264027821d01ad003e00f800f00270174471400f803e17d404b8005800a17d400f890505920082002c01f00d6317c2fa85fd0ec21b543aa86bb1e3a0ae401c854711c624147c786450dd60ba405483e7045e391406f800508fe01fc2c94009801e0024481400f8026007a004c00f0a7a002449f40138a86003a004c00f00ae00241b1802b11c100260548023021e250c00982830012008c28c81d90386003c17282db0c5a182c6c6857f016216242808543045a09f47314023928214dc0074013801e18b4009848d005a2d844e8802314ad00b6009828305ca00b414786d10e5a1234007862d16c214dc022800f0076015e2a1806a808b1504652402d8026003c0048071023a0ce433e841d16d20f22009c5d30026232c06780a8804714dc0878a548027003c004856f0ace15b44658943011e2482007c0630006016c00185d9001e32fc00780230006002402280b9005a004c1d48070805b008c1038003005a1f0a022c0091c6e2b1a011c023001e000c3e187570e5a06e44ea893e8047288c0228a31001e000c3e187551e3a00241648e4f17363e9c2c38a5509a219646e58022801f000c3e187610daa1d5478e875d0dbe1d5c36182830bb20114004815500ae019c518881514460b24727909f17363e9c0be822f01be0f9c02f80771c4e3fdc007819f02962dda033c0030f86015c0048e37009200b63b086d5008a00b2031c0091c6e24fa02bc0030f861d5478e80090372015c075806320fa2d2a031c00900ae018c04f82f500d1018e004805701d6000c3e187551e3a300c031808120fa2d3a031c7c30eaa3c74031907d165d018e00484a50f861d7c37e875d0d9a1d5c378872d0ada0de40358cbd1941015e03381b900ae)) (q (ReplayFast.packedGroup 4 0x112003c039000a17d471b804a800b002c1ca8007001600140dc8001135600043e1875f0dfa25ac004801119e62dc426d4009800225ac0048c99159d002e0068573000e0014007800b09b214fc5ce8309037a13f4029400b800e003c29f81af0031001e0028001001e002c29f892d0002003c005853f19321f0c3af86fd002a25ac5678008800b00140008013000e006c00080a6803700040168946800f003c00d800b005a000400e89bf000e2d2200ec001001e006c005801d12fe001c546401d815219242fa8020803706bc00087c30eae233400085d11aee226a00cc001007d0036002800c802b2ed4085801e800f001c004400d800201044a4400788ce17f43af86fd0eae1c5438381e2800b14fc00740018056000400380050b92102c006857903660064029400d80361f0c3ab872d001a27543ac8009002a17444d080608037010c02d400d802a1f0c003802b0eae1cb42b6807b0a1500160038501001a0244002400d802a15b4003802b0a021f0c00887570e5a09bc2838b7909c2006c7d180510be20034057401b8056001c00a856d0f861d5c396800f0036010c285831d0a0e139c27484e116f20d8c13787550e1e3c74008828304fe32f421b8b870c32002422c85cf0be20a6c01a89391466386c63380750889006e2528cbd192d) (ReplayFast.packedGroup 3 0xd000e00040088e010012062c005840f001e303c0014001800a180400040118002181c0024009802e0012003c0890001001600080890002150c0c58eb70316380466281271d75000e003800319aa001477740038006002466d40079dce334c0038ee2801f14f4000400d8a860002005c00108de002c2f580e1001a32ac30c846f138614f42f58409008e32da006c46f0bd603c4005c087081200442f9800b023e000427a81f8801717cc008840900d21fc45d88619196d00261b4806a800f0dbc035400586ea01aa001c36700d500060018005037200040634005800a048400380011932))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28220 : (runProg 6 (evenMask 217) (s28220,get4 s28220 0) p28220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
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
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h31 h48 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4171 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1073 u93 93),(R (R Z5170 u84 84) u109 109),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2089 57),Z6420,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3106 116),(R Z7372 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4680,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5452,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2310,(R Z6741 u99 99),Z2310,Z2310⟩,⟨Z3428,(R (R Z7643 u28 28) u31 31),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4828 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1659,Z5645,Z1659,Z1659⟩,⟨Z2560,(R Z6892 u31 31),Z2560,Z2560⟩,⟨Z3691,(R Z7803 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z720 7),Z4961,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1860 116),Z6016,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2815 126),Z7112,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1114 82),(R Z5225 u93 93),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2163,(R Z6496 u28 28),Z2163,Z2163⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7428 u80 80),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z294,(R (R Z4749 u12 12) u76 76),Z294,Z294⟩,⟨Z1385,(R (R Z5513 u93 93) u109 109),Z1385,Z1385⟩,⟨(R u62 Z2368 62),(R Z6782 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3512,(R Z7701 u31 31),Z3512,Z3512⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4851 u12 12) u76 76) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1723,Z5693,Z1723,Z1723⟩,⟨(R Z2635 u52 52),Z6929,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3758⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4987,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1922 u109 109),(R Z6112 u80 80),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7162,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4431,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),(R Z5260 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,(R Z6572 u31 31),Z2204,Z2204⟩,⟨Z3326,(R (R Z7463 u80 80) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4771 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5546 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6833,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3589,(R (R Z7741 u28 28) u99 99),Z3589,Z3589⟩⟩,⟨⟨Z606,(R (R (R Z4878 u12 12) u76 76) u109 109),Z606,Z606⟩,⟨Z1755,(R Z5762 u109 109),Z1755,Z1755⟩,⟨(R u116 Z2706 116),Z6986,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3806⟩,⟨⟨Z922,Z5045,Z922,Z922⟩,⟨Z1959,(R Z6216 u104 104),Z1959,Z1959⟩,⟨(R u121 Z2957 121),(R Z7251 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4033 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4548,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1228 120),Z5308,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u48 Z2248 48),Z6664,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3378,(R Z7594 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1604 u127 127),Z5598,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2507,(R Z6858 u104 104),Z2507,Z2507⟩,⟨Z3642,(R Z7767 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z663,(R Z4919 u84 84),Z663,Z663⟩,⟨Z1791,(R Z5918 u31 31),Z1791,Z1791⟩,⟨Z2770,(R Z7048 u104 104),Z2770,Z2770⟩,Z3864⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5116 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z6300 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7303 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4199 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1078,(R Z5208 u93 93),Z1078,Z1078⟩,⟨(R u121 Z2112 121),Z6440,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3120 u122 122),(R Z7383 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z247,(R (R Z4734 u12 12) u76 76),Z247,Z247⟩,⟨(R (R Z1362 u28 28) u31 31),Z5459,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R Z2320 u61 61),(R Z6749 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3445,(R Z7654 u31 31),Z3445,Z3445⟩⟩,⟨⟨Z436,(R (R Z4834 u12 12) u76 76),Z436,Z436⟩,⟨(R u1 Z1674 1),Z5657,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2584 u18 18) u52 52),Z6901,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3710,(R (R Z7824 u99 99) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z746 71),(R Z4968 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1873,Z6036,Z1873,Z1873⟩,⟨Z2837,(R (R Z7130 u28 28) u99 99),Z2837,Z2837⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4356,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R Z5233 u93 93),Z1129,Z1129⟩,⟨Z2169,(R Z6516 u104 104),Z2169,Z2169⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R Z7444 u28 28) u31 31) u80 80),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1390,(R Z5522 u93 93),Z1390,Z1390⟩,⟨(R (R Z2396 u109 109) u112 112),(R Z6787 u80 80),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3522,(R Z7712 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4859 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1731,Z5711,Z1731,Z1731⟩,⟨(R u116 Z2644 116),(R (R Z6939 u80 80) u99 99),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3763⟩,⟨⟨(R u65 Z849 65),Z5000,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1927,Z6160,Z1927,Z1927⟩,⟨(R u120 (R Z2928 u104 104) 120),Z7182,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4482 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),Z5266,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2221,(R (R Z6584 u31 31) u104 104),Z2221,Z2221⟩,⟨Z3339,(R (R Z7474 u80 80) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4775 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1504 62),(R (R Z5561 u93 93) u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z6841 u28 28) u99 99),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3595,(R Z7745 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z620,(R (R Z4890 u12 12) u76 76),Z620,Z620⟩,⟨Z1760,Z5774,Z1760,Z1760⟩,⟨Z2723,(R Z6997 u28 28),Z2723,Z2723⟩,Z3830⟩,⟨⟨Z938,(R Z5061 u84 84),Z938,Z938⟩,⟨(R Z1972 u104 104),Z6244,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2961 121),(R Z7261 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4576,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1250 57),(R Z5426 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2256,(R Z6688 u104 104),Z2256,Z2256⟩,⟨Z3385,(R Z7602 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5606,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2516 57),(R (R Z6864 u99 99) u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,(R Z7773 u31 31),Z3649,Z3649⟩⟩,⟨⟨Z687,Z4926,Z687,Z687⟩,⟨Z1822,Z5964,Z1822,Z1822⟩,⟨(R u62 Z2780 62),Z7062,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3874⟩,⟨⟨Z1027,(R Z5128 u84 84),Z1027,Z1027⟩,⟨(R u71 Z2018 71),(R (R Z6312 u28 28) u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R Z7333 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4212,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1097 u18 18),Z5212,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u121 Z2125 121),(R Z6460 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z3193 62),(R (R Z7413 u28 28) u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z270,(R (R Z4739 u12 12) u76 76),Z270,Z270⟩,⟨Z1368,(R Z5482 u109 109),Z1368,Z1368⟩,⟨(R u62 Z2354 62),(R Z6759 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,(R Z7667 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4840 u12 12) u76 76),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u65 Z1692 65),Z5663,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u82 Z2596 82),(R Z6917 u80 80),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3722⟩,⟨⟨(R Z754 u80 80),(R Z4974 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1894,Z6056,Z1894,Z1894⟩,⟨(R u63 Z2843 63),(R Z7142 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4387 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),(R Z5239 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R (R Z6536 u28 28) u31 31),Z2180,Z2180⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1421 90),(R Z5532 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6792 u80 80),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3545,Z7720,Z3545,Z3545⟩⟩,⟨⟨Z538,(R (R Z4864 u12 12) u76 76),Z538,Z538⟩,⟨Z1740,(R Z5726 u109 109),Z1740,Z1740⟩,⟨(R Z2665 u99 99),Z6959,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3780⟩,⟨⟨(R u65 Z856 65),(R Z5013 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1936,Z6184,Z1936,Z1936⟩,⟨(R u57 Z2941 57),(R (R Z7197 u80 80) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4500,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1199,(R Z5277 u109 109),Z1199,Z1199⟩,⟨(R Z2237 u99 99),(R Z6609 u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3353,(R Z7578 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4780 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1516 62),(R Z5575 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u48 Z2461 48),(R Z6845 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3615,(R (R Z7751 u28 28) u99 99),Z3615,Z3615⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4899 u12 12) u76 76),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1764,(R Z5794 u109 109),Z1764,Z1764⟩,⟨(R Z2744 u61 61),(R Z7006 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3840⟩,⟨⟨Z943,(R (R Z5065 u84 84) u109 109),Z943,Z943⟩,⟨(R Z1976 u104 104),(R Z6256 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7278 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4592 u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5434,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2276,(R Z6716 u80 80),Z2276,Z2276⟩,⟨Z3412,(R Z7612 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1637,Z5613,Z1637,Z1637⟩,⟨(R u121 Z2538 121),Z6870,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3661,(R (R Z7779 u31 31) u99 99),Z3661,Z3661⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4932,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1829,Z5984,Z1829,Z1829⟩,⟨(R u62 Z2792 62),(R (R Z7073 u31 31) u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3878⟩,⟨⟨Z1038,(R Z5138 u84 84),Z1038,Z1038⟩,⟨(R u48 Z2032 48),(R (R Z6332 u80 80) u104 104),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z3059 121),Z7340,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1102 u18 18),Z5218,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2157,Z6472,Z2157,Z2157⟩,⟨(R u126 Z3198 126),(R (R Z7418 u80 80) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z290,(R (R (R Z4743 u12 12) u76 76) u109 109),Z290,Z290⟩,⟨Z1375,Z5504,Z1375,Z1375⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6773,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3498,(R Z7691 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4845 u12 12) u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1704 65),Z5678,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z6925 u99 99),Z2613,Z2613⟩,Z3738⟩,⟨⟨(R Z779 u12 12),Z4981,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1903,Z6080,Z1903,Z1903⟩,⟨(R u120 Z2855 120),(R (R Z7153 u99 99) u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4404 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),(R Z5250 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2187 u122 122),(R (R Z6549 u28 28) u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3320,(R (R Z7455 u31 31) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5538 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6812,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3550,(R (R Z7735 u28 28) u31 31),Z3550,Z3550⟩⟩,⟨⟨Z545,(R (R Z4871 u12 12) u76 76),Z545,Z545⟩,⟨Z1750,Z5741,Z1750,Z1750⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6973 u31 31),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3787⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5031 u109 109),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1948,(R Z6200 u31 31),Z1948,Z1948⟩,⟨(R (R u57 Z2948 57) u61 61),Z7232,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R (R Z4020 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4523 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1207 u56 56),(R Z5290 u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2242,(R (R Z6636 u99 99) u104 104),Z2242,Z2242⟩,⟨Z3372,(R (R Z7590 u28 28) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4801 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1600 u93 93),Z5587,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R u48 Z2475 48) u64 64),(R (R Z6851 u31 31) u104 104),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3632,(R (R Z7759 u28 28) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z654,(R Z4909 u84 84),Z654,Z654⟩,⟨Z1777,(R Z5830 u109 109),Z1777,Z1777⟩,⟨Z2764,(R Z7022 u104 104),Z2764,Z2764⟩,Z3860⟩,⟨⟨(R Z967 u84 84),(R Z5100 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1986 7),Z6272,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7297 u28 28) u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4080⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4628 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5444,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6726 u104 104),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3422,Z7622,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4822 u12 12) u76 76) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1654 u94 94),(R Z5627 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2548 121),(R Z6877 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,(R Z7791 u31 31),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z707 7),Z4954,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1839 u52 52),Z6000,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2807 126),(R Z7078 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3882⟩,⟨⟨Z1049,(R Z5155 u84 84),Z1049,Z1049⟩,⟨(R u48 Z2048 48),Z6408,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7359 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4135 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4176 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u93 93),(R Z5181 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2095 57),(R Z6424 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z3114 116),Z7373,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4696,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,Z5454,Z1341,Z1341⟩,⟨(R Z2316 u61 61),Z6742,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3430,(R Z7646 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),Z5648,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2566,Z6895,Z2566,Z2566⟩,⟨Z3696,(R Z7808 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z723 7),Z4964,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1864 116),Z6020,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 Z2818 126),Z7122,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4339 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z1115 82),(R (R Z5227 u93 93) u109 109),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2164,(R Z6500 u31 31),Z2164,Z2164⟩,⟨(R u63 Z3228 63),(R (R Z7437 u80 80) u99 99),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z295,(R (R (R Z4751 u12 12) u76 76) u84 84),Z295,Z295⟩,⟨Z1386,(R Z5515 u93 93),Z1386,Z1386⟩,⟨(R u126 Z2391 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,(R Z7705 u99 99),Z3517,Z3517⟩⟩,⟨⟨Z493,(R (R Z4853 u12 12) u76 76),Z493,Z493⟩,⟨Z1724,Z5694,Z1724,Z1724⟩,⟨(R Z2637 u52 52),(R Z6934 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3759⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4991,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1923 u109 109),Z6120,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7163 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4001 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4435,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),Z5262,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R (R Z6576 u31 31) u99 99),Z2207,Z2207⟩,⟨Z3328,(R Z7464 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4772 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5549 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R Z6834 u104 104),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3591,(R Z7742 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z609,(R (R (R Z4879 u12 12) u76 76) u109 109),Z609,Z609⟩,⟨Z1756,(R Z5763 u109 109),Z1756,Z1756⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6993 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3823⟩,⟨⟨Z926,Z5047,Z926,Z926⟩,⟨Z1968,Z6224,Z1968,Z1968⟩,⟨(R u121 Z2958 121),(R (R Z7252 u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4035 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4559 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5418 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,Z6672,Z2250,Z2250⟩,⟨Z3380,(R Z7597 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4807 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5599,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6859,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R Z7769 u31 31) u99 99),Z3644,Z3644⟩⟩,⟨⟨Z667,Z4922,Z667,Z667⟩,⟨Z1818,Z5950,Z1818,Z1818⟩,⟨Z2771,Z7056,Z2771,Z2771⟩,Z3866⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5119 u84 84) u109 109),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z6304 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7322 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4200 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,Z5209,Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6448,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7385,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z267,(R (R Z4736 u12 12) u76 76),Z267,Z267⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5465 u109 109),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2321 u61 61),Z6756,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,(R (R Z7655 u31 31) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z440,(R (R Z4836 u12 12) u76 76),Z440,Z440⟩,⟨(R u1 Z1675 1),Z5658,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6908 u31 31),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3712,(R Z7827 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z748 71),(R Z4969 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z6040,Z1879,Z1879⟩,⟨(R u63 Z2839 63),(R Z7131 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4371 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),Z5236,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,Z6524,Z2173,Z2173⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7445 u28 28) u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1391,(R (R Z5524 u93 93) u109 109),Z1391,Z1391⟩,⟨Z2401,(R (R Z6788 u80 80) u104 104),Z2401,Z2401⟩,⟨Z3524,(R (R Z7713 u99 99) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z519,(R (R (R Z4860 u12 12) u76 76) u109 109),Z519,Z519⟩,⟨Z1734,Z5712,Z1734,Z1734⟩,⟨(R u116 Z2646 116),(R Z6940 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3775⟩,⟨⟨(R u65 Z851 65),Z5006,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,Z6168,Z1928,Z1928⟩,⟨(R u57 Z2933 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4484 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,(R Z5269 u109 109),Z1182,Z1182⟩,⟨Z2222,(R Z6592 u31 31),Z2222,Z2222⟩,⟨Z3341,(R (R Z7479 u80 80) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1509 62),(R (R Z5562 u93 93) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u48 Z2455 48),(R Z6842 u28 28),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3596,(R (R Z7748 u28 28) u99 99),Z3596,Z3596⟩⟩,⟨⟨Z621,(R (R Z4892 u12 12) u76 76),Z621,Z621⟩,⟨Z1761,(R Z5790 u109 109),Z1761,Z1761⟩,⟨Z2735,(R Z6998 u28 28),Z2735,Z2735⟩,Z3833⟩,⟨⟨Z940,(R Z5062 u84 84),Z940,Z940⟩,⟨(R Z1973 u104 104),Z6245,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2962 121),(R Z7265 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,Z4584,Z164,Z164⟩,⟨(R u57 Z1253 57),(R Z5429 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2259 48),Z6700,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3386,(R Z7605 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z4814 u12 12) u76 76) u93 93),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5608,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6865 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R (R Z7776 u31 31) u99 99),Z3651,Z3651⟩⟩,⟨⟨Z696,Z4927,Z696,Z696⟩,⟨Z1823,Z5968,Z1823,Z1823⟩,⟨(R u62 Z2781 62),Z7064,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3875⟩,⟨⟨Z1028,(R Z5129 u84 84),Z1028,Z1028⟩,⟨(R u71 Z2019 71),(R (R Z6316 u31 31) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),(R Z7334 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4216,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1098 u18 18),Z5213,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2136,Z6464,Z2136,Z2136⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7414 u31 31) u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z271,(R (R Z4740 u12 12) u76 76),Z271,Z271⟩,⟨Z1372,(R Z5486 u109 109),Z1372,Z1372⟩,⟨(R u62 Z2356 62),Z6760,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3470,(R Z7673 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1694 65),Z5667,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2598 116),Z6920,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3733⟩,⟨⟨(R u48 Z768 48),(R Z4975 u93 93),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1895,(R Z6064 u28 28),Z1895,Z1895⟩,⟨(R Z2848 u56 56),(R Z7145 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4391 u93 93) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1145 7),Z5241,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u122 122),(R (R Z6544 u28 28) u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3317,(R (R Z7449 u28 28) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1424 90),(R Z5533 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2406 48),(R Z6808 u28 28),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3546,(R Z7723 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4866 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1743,(R Z5727 u109 109),Z1743,Z1743⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6961 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3782⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5021 u109 109),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1937,Z6188,Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z7217 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4508,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,(R Z5286 u109 109),Z1203,Z1203⟩,⟨(R Z2239 u99 99),(R Z6612 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3355,Z7582,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4782 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1520 62),(R Z5577 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u48 Z2463 48),(R Z6848 u31 31),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3616,(R (R Z7754 u28 28) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4904 u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1766,(R Z5823 u109 109),Z1766,Z1766⟩,⟨Z2755,Z7010,Z2755,Z2755⟩,Z3854⟩,⟨⟨Z958,(R Z5069 u84 84),Z958,Z958⟩,⟨Z1977,(R Z6260 u31 31),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7283 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4071⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4600,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5435 u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2282,Z6723,Z2282,Z2282⟩,⟨Z3413,(R (R Z7613 u99 99) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1641,Z5615,Z1641,Z1641⟩,⟨(R u121 Z2541 121),Z6871,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R (R Z7782 u31 31) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R Z703 u94 94),Z4933,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1831,Z5988,Z1831,Z1831⟩,⟨(R u126 (R u120 Z2800 120) 126),(R (R Z7075 u80 80) u99 99),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3879⟩,⟨⟨Z1041,(R (R Z5140 u84 84) u109 109),Z1041,Z1041⟩,⟨(R u48 Z2035 48),(R Z6340 u80 80),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z3060 121),(R Z7346 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4315 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z1103 82),Z5220,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2159,(R Z6476 u104 104),Z2159,Z2159⟩,⟨(R u126 Z3201 126),(R Z7420 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z291,(R (R Z4745 u12 12) u76 76),Z291,Z291⟩,⟨Z1376,(R Z5509 u93 93),Z1376,Z1376⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6776,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3501,(R (R Z7692 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z484,(R (R Z4847 u12 12) u76 76),Z484,Z484⟩,⟨(R Z1706 u99 99),(R Z5681 u109 109),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2630,Z6926,Z2630,Z2630⟩,Z3739⟩,⟨⟨Z811,(R Z4983 u109 109),Z811,Z811⟩,⟨(R Z1919 u109 109),Z6092,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2857 120),(R Z7154 u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4407 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1163 71),Z5253,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2188 u122 122),(R (R Z6552 u28 28) u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3321,(R (R Z7457 u31 31) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1455,(R Z5542 u93 93),Z1455,Z1455⟩,⟨Z2412,(R Z6813 u104 104),Z2412,Z2412⟩,⟨Z3572,(R (R (R Z7736 u28 28) u31 31) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z599,(R (R Z4872 u12 12) u76 76),Z599,Z599⟩,⟨Z1751,Z5748,Z1751,Z1751⟩,⟨(R u116 Z2700 116),(R Z6975 u99 99),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3789⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5032 u109 109),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1950,Z6204,Z1950,Z1950⟩,⟨(R u121 Z2954 121),Z7242,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4524 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1217 120),Z5299,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u48 Z2243 48),(R Z6640 u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3373,(R Z7591 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4802 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5588,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6852 u31 31),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3633,(R (R Z7760 u28 28) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z655,(R Z4910 u84 84),Z655,Z655⟩,⟨Z1787,Z5858,Z1787,Z1787⟩,⟨Z2766,Z7023,Z2766,Z2766⟩,Z3861⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5107 u84 84) u93 93) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1987 7),(R Z6276 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R (R Z7298 u31 31) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4632 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 Z1317 90),Z5445,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2292 u76 76),(R Z6733 u80 80),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3424,(R Z7623 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5628 u109 109),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u121 Z2550 121),Z6878,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3675,(R Z7795 u31 31),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z710 7),Z4955,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1844 u52 52),(R Z6004 u99 99),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7097 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3883⟩,⟨⟨Z1056,(R (R Z5157 u84 84) u109 109),Z1056,Z1056⟩,⟨(R Z2053 u56 56),(R Z6409 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7364 u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4195,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1075 u93 93),(R Z5185 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2100 57),Z6428,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3116,(R Z7377 u99 99),Z3116,Z3116⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4716,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1355,Z5455,Z1355,Z1355⟩,⟨(R Z2318 u61 61),(R Z6743 u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3441,(R Z7648 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4832 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1666 1),Z5653,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u52 52),(R Z6896 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3707,(R Z7811 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z742 71),(R Z4966 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1866 u99 99) u104 104),Z6028,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2825,(R Z7123 u104 104),Z2825,Z2825⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4347,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1121 82),(R Z5230 u93 93),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2166,(R Z6508 u99 99),Z2166,Z2166⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7438 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z296,(R (R (R Z4753 u12 12) u76 76) u84 84),Z296,Z296⟩,⟨Z1388,(R Z5516 u93 93),Z1388,Z1388⟩,⟨(R u126 Z2393 126),(R Z6785 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,(R Z7707 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4855 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1726,Z5703,Z1726,Z1726⟩,⟨(R u116 Z2640 116),(R (R Z6936 u28 28) u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3760⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4997,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1924,Z6124,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7166 u104 104),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4439 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1172 71),Z5263,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,(R Z6577 u31 31),Z2210,Z2210⟩,⟨Z3333,(R (R Z7468 u80 80) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4773 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1472 u61 61),(R (R Z5551 u93 93) u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R Z6839 u28 28) u31 31),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3593,(R (R Z7743 u28 28) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z615,(R (R (R Z4881 u12 12) u76 76) u109 109),Z615,Z615⟩,⟨Z1758,(R Z5764 u109 109),Z1758,Z1758⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6995 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3824⟩,⟨⟨Z930,Z5052,Z930,Z930⟩,⟨Z1969,Z6232,Z1969,Z1969⟩,⟨(R u121 Z2959 121),(R Z7253 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4560 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R Z5419 u93 93),Z1235,Z1235⟩,⟨(R u48 Z2253 48),(R Z6676 u104 104),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3382,(R Z7599 u31 31),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4809 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1606,(R Z5600 u109 109),Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6860,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R (R Z7771 u31 31) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z676,(R Z4923 u93 93),Z676,Z676⟩,⟨Z1819,Z5956,Z1819,Z1819⟩,⟨Z2772,(R Z7058 u28 28),Z2772,Z2772⟩,Z3868⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5121 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R Z6308 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7325 u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4203,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1080,Z5210,Z1080,Z1080⟩,⟨(R u121 Z2119 121),Z6452,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3191 62),Z7387,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z268,(R (R (R Z4737 u12 12) u76 76) u93 93),Z268,Z268⟩,⟨(R (R Z1364 u28 28) u31 31),Z5467,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2348,(R Z6757 u99 99),Z2348,Z2348⟩,⟨Z3447,(R Z7657 u31 31),Z3447,Z3447⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4838 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u1 Z1677 1),Z5659,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2589 116),Z6911,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3713,(R Z7843 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4971 u93 93) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1885,(R Z6044 u80 80),Z1885,Z1885⟩,⟨(R u63 Z2840 63),(R (R Z7132 u28 28) u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4379 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z5237,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2175,Z6532,Z2175,Z2175⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1392,(R Z5528 u93 93),Z1392,Z1392⟩,⟨(R u48 Z2402 48),(R Z6789 u80 80),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3528,(R Z7718 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z532,(R (R Z4862 u12 12) u76 76),Z532,Z532⟩,⟨Z1735,Z5713,Z1735,Z1735⟩,⟨Z2652,(R (R Z6941 u80 80) u104 104),Z2652,Z2652⟩,Z3776⟩,⟨⟨(R u65 Z853 65),Z5007,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z6172,Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R (R Z7195 u80 80) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4492,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1187,Z5273,Z1187,Z1187⟩,⟨Z2225,(R Z6600 u31 31),Z2225,Z2225⟩,⟨Z3351,(R Z7568 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4778 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1510 62),(R (R Z5564 u93 93) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u48 Z2458 48),(R (R Z6843 u28 28) u104 104),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3613,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4894 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1762,(R Z5791 u109 109),Z1762,Z1762⟩,⟨(R Z2740 u61 61),(R (R Z7002 u31 31) u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3835⟩,⟨⟨Z941,(R Z5063 u84 84),Z941,Z941⟩,⟨(R Z1974 u104 104),Z6248,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2963 121),(R Z7267 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4590 u109 109),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1254 57),Z5432,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2270,Z6708,Z2270,Z2270⟩,⟨Z3388,(R Z7607 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z387,(R (R (R Z4815 u12 12) u76 76) u93 93),Z387,Z387⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5609 u109 109),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2521 57),(R Z6866 u99 99),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3656,(R (R (R Z7777 u31 31) u99 99) u104 104),Z3656,Z3656⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4929 u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1825,(R Z5972 u80 80),Z1825,Z1825⟩,⟨(R u62 Z2789 62),(R Z7070 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3876⟩,⟨⟨Z1030,(R (R Z5130 u84 84) u109 109),Z1030,Z1030⟩,⟨(R u71 Z2023 71),(R (R Z6324 u80 80) u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z7337,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4221 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1100,(R Z5214 u109 109),Z1100,Z1100⟩,⟨Z2147,(R Z6468 u99 99),Z2147,Z2147⟩,⟨(R u126 Z3195 126),(R (R Z7416 u80 80) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z288,(R (R Z4741 u12 12) u76 76),Z288,Z288⟩,⟨Z1373,Z5495,Z1373,Z1373⟩,⟨(R u62 Z2358 62),Z6761,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3471,Z7675,Z3471,Z3471⟩⟩,⟨⟨Z473,(R (R Z4843 u12 12) u76 76),Z473,Z473⟩,⟨(R u65 Z1695 65),Z5670,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u82 Z2599 82) 116),(R Z6922 u28 28),(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,Z3735⟩,⟨⟨(R u48 Z774 48),Z4979,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1897,(R Z6068 u31 31),Z1897,Z1897⟩,⟨(R u120 Z2852 120),(R Z7147 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4392 u93 93) u109 109),Z35,Z35⟩,⟨(R u7 Z1148 7),Z5242,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u122 122),(R Z6545 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3318,(R (R Z7450 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1427,(R (R Z5534 u93 93) u109 109),Z1427,Z1427⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6810,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3547,(R (R Z7733 u28 28) u31 31),Z3547,Z3547⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4868 u12 12) u76 76) u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1746,(R Z5728 u109 109),Z1746,Z1746⟩,⟨(R u116 Z2695 116),Z6965,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3783⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5024,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1942,Z6192,Z1942,Z1942⟩,⟨(R u57 Z2946 57),Z7221,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4516,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1205 u56 56),(R Z5287 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2240 u99 99),Z6616,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3357,(R (R Z7588 u28 28) u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1584,(R Z5579 u93 93),Z1584,Z1584⟩,⟨(R u48 Z2467 48),(R (R Z6849 u31 31) u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3619,(R Z7755 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z652,(R Z4906 u84 84),Z652,Z652⟩,⟨Z1768,(R Z5826 u109 109),Z1768,Z1768⟩,⟨Z2758,(R Z7011 u104 104),Z2758,Z2758⟩,Z3858⟩,⟨⟨(R Z964 u84 84),(R Z5071 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),Z6264,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7284 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4076⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4608,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),Z5437,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2289 u112 112),(R Z6724 u99 99),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3415,(R Z7618 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1650,(R Z5617 u109 109),Z1650,Z1650⟩,⟨(R u121 Z2544 121),(R Z6874 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3665,(R Z7786 u31 31),Z3665,Z3665⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4952 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1833,(R Z5992 u28 28),Z1833,Z1833⟩,⟨(R u126 Z2803 126),(R Z7076 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3880⟩,⟨⟨Z1046,(R Z5146 u84 84),Z1046,Z1046⟩,⟨(R u48 Z2041 48),(R Z6348 u80 80),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3071,Z7347,Z3071,Z3071⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4316 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z5222 u93 93),Z1105,Z1105⟩,⟨Z2161,Z6484,Z2161,Z2161⟩,⟨(R u126 Z3202 126),(R (R Z7425 u31 31) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z292,(R (R Z4746 u12 12) u76 76),Z292,Z292⟩,⟨Z1379,(R Z5510 u93 93),Z1379,Z1379⟩,⟨(R u62 Z2365 62),(R Z6780 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,(R Z7693 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4849 u12 12) u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1712,(R Z5683 u109 109),Z1712,Z1712⟩,⟨Z2632,(R Z6927 u104 104),Z2632,Z2632⟩,Z3741⟩,⟨⟨(R u1 Z823 1),Z4985,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,Z6100,Z1920,Z1920⟩,⟨(R Z2877 u127 127),(R Z7158 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4425,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),Z5256,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,(R Z6560 u28 28),Z2189,Z2189⟩,⟨Z3322,(R (R Z7458 u31 31) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4769 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1464,(R (R Z5543 u93 93) u109 109),Z1464,Z1464⟩,⟨(R u63 Z2413 63),Z6815,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3575,(R (R Z7737 u28 28) u31 31),Z3575,Z3575⟩⟩,⟨⟨Z603,(R (R Z4874 u12 12) u76 76),Z603,Z603⟩,⟨Z1752,(R Z5753 u109 109),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6976,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3803⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5034 u109 109),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1956,(R Z6208 u99 99),Z1956,Z1956⟩,⟨(R u121 Z2955 121),(R Z7243 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4532,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1222,Z5303,Z1222,Z1222⟩,⟨Z2245,(R Z6644 u99 99),Z2245,Z2245⟩,⟨Z3375,(R (R Z7592 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4803 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5590 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6853 u31 31),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3635,(R Z7763 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z656,(R Z4911 u84 84),Z656,Z656⟩,⟨Z1788,Z5886,Z1788,Z1788⟩,⟨Z2767,Z7024,Z2767,Z2767⟩,Z3862⟩,⟨⟨Z969,(R (R Z5111 u84 84) u93 93),Z969,Z969⟩,⟨(R u7 Z1990 7),Z6284,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R (R Z7300 u80 80) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4084⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4636 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5446 u109 109),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6738 u28 28),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3425,Z7627,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4826 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5630 u109 109),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u121 Z2551 121),Z6882,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,(R (R Z7798 u99 99) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z714 7),(R Z4958 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 Z1858 116),Z6008,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7101,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3884⟩,⟨⟨(R Z1070 u93 93),(R (R Z5166 u84 84) u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2083,(R Z6412 u28 28),Z2083,Z2083⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7367 u31 31),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4197 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z5188 u84 84),Z1076,Z1076⟩,⟨(R u57 Z2102 57),(R Z6432 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u116 Z3117 116),(R (R Z7378 u99 99) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1361,(R Z5456 u109 109),Z1361,Z1361⟩,⟨(R Z2319 u61 61),Z6744,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3443,(R Z7649 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4833 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),(R Z5655 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u18 18) u52 52),Z6897,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3708,(R (R Z7823 u99 99) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z745 71),(R Z4967 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z6032,Z1871,Z1871⟩,⟨(R u63 Z2836 63),(R (R Z7128 u28 28) u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4348,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),(R Z5231 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2167,Z6512,Z2167,Z2167⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7439 u80 80) u104 104),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z298,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),Z298,Z298⟩,⟨Z1389,(R Z5517 u93 93),Z1389,Z1389⟩,⟨(R u126 Z2394 126),(R (R Z6786 u80 80) u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,Z7708,Z3521,Z3521⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4857 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1729,(R Z5709 u109 109),Z1729,Z1729⟩,⟨(R u116 Z2643 116),(R (R Z6937 u31 31) u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3762⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4998,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1925,(R Z6136 u31 31),Z1925,Z1925⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7181 u99 99),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R (R Z4003 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4476,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u71 Z1174 71),Z5264,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2219,(R Z6580 u31 31),Z2219,Z2219⟩,⟨Z3337,(R (R (R Z7469 u80 80) u99 99) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4774 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5560 u93 93) u109 109),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6840 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3594,(R Z7744 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z618,(R (R Z4889 u12 12) u76 76),Z618,Z618⟩,⟨Z1759,(R Z5766 u109 109),Z1759,Z1759⟩,⟨Z2719,(R (R Z6996 u28 28) u104 104),Z2719,Z2719⟩,Z3825⟩,⟨⟨Z932,(R (R Z5059 u84 84) u93 93),Z932,Z932⟩,⟨(R Z1971 u104 104),(R Z6236 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2960 121),(R Z7259 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4568,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5423 u93 93) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2254 48),(R Z6680 u104 104),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3384,(R Z7601 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4811 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1620,Z5603,Z1620,Z1620⟩,⟨(R u57 Z2515 57),(R Z6863 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,(R Z7772 u31 31),Z3647,Z3647⟩⟩,⟨⟨Z683,Z4924,Z683,Z683⟩,⟨Z1820,Z5960,Z1820,Z1820⟩,⟨(R u62 Z2777 62),(R Z7059 u31 31),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3873⟩,⟨⟨Z1023,(R Z5127 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R (R Z6309 u28 28) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z7326,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4208,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1092,Z5211,Z1092,Z1092⟩,⟨(R u121 Z2123 121),(R Z6456 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z3192 62),(R Z7388 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z269,(R (R Z4738 u12 12) u76 76),Z269,Z269⟩,⟨(R (R Z1366 u28 28) u31 31),Z5475,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6758,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3451,Z7661,Z3451,Z3451⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4839 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u1 Z1678 1),Z5661,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z6912 u104 104),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,Z3716⟩,⟨⟨(R u71 Z751 71),(R Z4973 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z6052,Z1893,Z1893⟩,⟨(R u63 Z2842 63),(R Z7139 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4380 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),Z5238,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,(R (R Z6533 u28 28) u31 31),Z2177,Z2177⟩,⟨(R u126 Z3303 126),(R (R Z7447 u28 28) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1393,(R Z5530 u93 93),Z1393,Z1393⟩,⟨(R u48 Z2403 48),(R Z6790 u80 80),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3531,Z7719,Z3531,Z3531⟩⟩,⟨⟨Z535,(R (R Z4863 u12 12) u76 76),Z535,Z535⟩,⟨Z1739,(R Z5717 u109 109),Z1739,Z1739⟩,⟨Z2657,(R Z6942 u80 80),Z2657,Z2657⟩,Z3778⟩,⟨⟨(R u65 Z854 65),Z5008,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1935,(R Z6176 u80 80),Z1935,Z1935⟩,⟨(R u57 Z2940 57),(R Z7196 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4494,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z5275,Z1193,Z1193⟩,⟨(R Z2236 u99 99),(R Z6604 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3352,Z7572,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4779 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 Z1515 62),(R Z5573 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u48 Z2459 48),(R Z6844 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3614,(R (R Z7750 u28 28) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4896 u12 12) u76 76),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1763,(R Z5792 u109 109),Z1763,Z1763⟩,⟨(R Z2741 u61 61),(R Z7003 u31 31),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3837⟩,⟨⟨Z942,(R Z5064 u84 84),Z942,Z942⟩,⟨Z1975,Z6252,Z1975,Z1975⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7273 u99 99) u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4056⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4591 u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5433,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2271,Z6715,Z2271,Z2271⟩,⟨Z3390,Z7608,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5612,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6869 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3658,(R (R Z7778 u31 31) u99 99),Z3658,Z3658⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4931,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨(R u62 Z2790 62),(R (R Z7072 u28 28) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3877⟩,⟨⟨Z1032,(R Z5136 u84 84),Z1032,Z1032⟩,⟨Z2031,(R Z6328 u80 80),Z2031,Z2031⟩,⟨(R u121 Z3058 121),(R Z7338 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4224 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1101 u18 18),Z5216,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2151,Z6469,Z2151,Z2151⟩,⟨(R u126 Z3197 126),(R Z7417 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z289,(R (R Z4742 u12 12) u76 76),Z289,Z289⟩,⟨Z1374,Z5501,Z1374,Z1374⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6764 u80 80),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3472,(R (R Z7688 u28 28) u31 31),Z3472,Z3472⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4844 u12 12) u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1703 65),(R Z5672 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u82 Z2602 82) 116),(R Z6923 u31 31),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,Z3737⟩,⟨⟨(R u48 Z778 48),Z4980,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1900,Z6077,Z1900,Z1900⟩,⟨(R u120 Z2854 120),Z7148,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4399 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z5245,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2186 u122 122),(R Z6548 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3319,(R (R (R Z7454 u31 31) u80 80) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1433 90),(R Z5537 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6811 u99 99),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3548,(R (R (R Z7734 u28 28) u31 31) u99 99),Z3548,Z3548⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4870 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1749,Z5739,Z1749,Z1749⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6972 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3784⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5030 u109 109),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1945,(R Z6196 u28 28),Z1945,Z1945⟩,⟨(R u57 Z2947 57),(R Z7222 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨Z88,(R Z4521 u109 109),Z88,Z88⟩,⟨(R Z1206 u56 56),(R Z5288 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2241 u99 99),Z6620,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3359,(R Z7589 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4800 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1585,(R Z5582 u93 93),Z1585,Z1585⟩,⟨(R u48 Z2472 48),(R Z6850 u31 31),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3620,(R Z7756 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z653,(R (R Z4907 u84 84) u93 93),Z653,Z653⟩,⟨Z1773,(R Z5828 u109 109),Z1773,Z1773⟩,⟨Z2761,(R Z7016 u99 99),Z2761,Z2761⟩,Z3859⟩,⟨⟨(R Z966 u84 84),(R (R Z5094 u84 84) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),(R Z6268 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R Z7295 u80 80),Z3018,Z3018⟩,Z4079⟩⟩,⟨⟨⟨Z194,(R Z4627 u109 109),Z194,Z194⟩,⟨(R u121 Z1277 121),Z5443,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6725,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3417,Z7619,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5626 u109 109),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2547 121),(R Z6875 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,(R (R Z7788 u31 31) u104 104),Z3668,Z3668⟩⟩,⟨⟨Z705,Z4953,Z705,Z705⟩,⟨Z1836,(R Z5996 u31 31),Z1836,Z1836⟩,⟨(R u126 Z2806 126),(R (R Z7077 u80 80) u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3881⟩,⟨⟨Z1047,(R (R Z5149 u84 84) u109 109),Z1047,Z1047⟩,⟨(R u48 Z2045 48),Z6404,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7356 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4319,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1108 82),(R Z5224 u93 93),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2162,Z6492,Z2162,Z2162⟩,⟨(R u126 Z3207 126),(R (R Z7427 u80 80) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z293,(R (R Z4747 u12 12) u76 76),Z293,Z293⟩,⟨Z1384,(R Z5511 u93 93),Z1384,Z1384⟩,⟨(R u62 Z2367 62),(R Z6781 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,(R Z7699 u31 31),Z3505,Z3505⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4850 u12 12) u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1718,(R Z5685 u109 109),Z1718,Z1718⟩,⟨(R Z2634 u52 52),Z6928,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3756⟩,⟨⟨(R u1 Z828 1),Z4986,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1921 u109 109),Z6108,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7160,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4427,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),Z5258,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R Z6568 u28 28),Z2198,Z2198⟩,⟨Z3324,(R (R Z7461 u80 80) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5545 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6823,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3579,(R (R Z7738 u28 28) u31 31),Z3579,Z3579⟩⟩,⟨⟨Z605,(R (R (R Z4877 u12 12) u76 76) u109 109),Z605,Z605⟩,⟨Z1753,Z5759,Z1753,Z1753⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6979,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3805⟩,⟨⟨Z919,Z5042,Z919,Z919⟩,⟨Z1957,Z6212,Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R (R Z7248 u28 28) u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4540,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1223 120),Z5305,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2247 48),(R Z6652 u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3376,(R Z7593 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4804 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5596,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z6856 u99 99),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3641,(R Z7765 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z657,(R (R Z4913 u84 84) u109 109),Z657,Z657⟩,⟨Z1790,Z5890,Z1790,Z1790⟩,⟨Z2769,Z7026,Z2769,Z2769⟩,Z3863⟩,⟨⟨Z976,(R (R Z5113 u84 84) u93 93),Z976,Z976⟩,⟨(R u7 Z1992 7),Z6292,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z7301 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4644 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5448,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6740,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3427,Z7637,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4827 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5638,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2556,Z6889,Z2556,Z2556⟩,⟨Z3690,(R Z7799 u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z716 7),Z4960,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1859,(R Z6012 u104 104),Z1859,Z1859⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7102 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3885⟩,⟨⟨Z1072,(R (R Z5168 u84 84) u109 109),Z1072,Z1072⟩,⟨(R u57 Z2086 57),(R Z6416 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3105 116),(R Z7370 u99 99),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4160 u84 84) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28220 ok28220)
