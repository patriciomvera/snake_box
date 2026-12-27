import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s22089 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123152013983755) (lf 155653) (lf 155653)) (node (lf 1044931881915957412) (lf 8855392018564662329398) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449862223) (lf 6051252709085342334988) (lf 7449862223) (lf 7449862223)) (lf 2007253)) (node (node (lf 95118293082253) (lf 8265096193911231774748) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 123159530176596) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288983) (lf 107757508788244) (lf 6510288983) (lf 6510288983)) (lf 3309867)) (node (node (lf 270357) (lf 11275108392) (lf 270357) (lf 270357)) (node (lf 4094124077) (lf 6493884492663606050824) (lf 4094124077) (lf 4094124077)) (node (lf 15504007363) (lf 7231844337501482516506) (lf 15504007363) (lf 15504007363)) (lf 3506547)) (node (node (lf 12013887651) (lf 7822284277342989189172) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 7305703361494888349704) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040878251) (lf 8191210143922015158310) (lf 16040878251) (lf 16040878251)) (lf 98965375107124))) (node (node (node (lf 1597579) (lf 1117019160754192486) (lf 1597579) (lf 1597579)) (node (lf 11068316684945203691532) (lf 13690830906) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6107603027) (lf 7453340366678639755276) (lf 6107603027) (lf 6107603027)) (lf 136905775456473)) (node (node (lf 1695883) (lf 7084324435803647606824) (lf 1695883) (lf 1695883)) (node (lf 4094074917) (lf 123152013983834) (lf 4094074917) (lf 4094074917)) (node (lf 136903762043093) (lf 7231817313704694988822) (lf 136903762043093) (lf 136903762043093)) (lf 3211583)) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (node (lf 105565935550638) (lf 74772159561736) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407277777123) (lf 7231862355198526914592) (lf 131407277777123) (lf 131407277777123)) (lf 3383707)) (node (node (lf 810742502202319010) (lf 7896161325630509187124) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973352517) (lf 7453376393276635529224) (lf 5973352517) (lf 5973352517)) (node (lf 13503521126143398363182) (lf 7453367404769078444074) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 954863185889493046))) (node (node (node (lf 882795696314450053) (lf 774704904525938716) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 4228259887) (lf 116561118134336) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 909811792090447892) (lf 119311307530437) (lf 119311307530437)) (lf 3514795)) (node (node (lf 11879456909) (lf 7084369471799921393704) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 1117024657037197412) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804045) (lf 6494019608349008805910) (lf 14832804045) (lf 14832804045)) (lf 3342673)) (node (node (lf 2214846491) (lf 105564659515436) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 8191029983444245594120) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 8560181050895361425440) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 10470121500)) (node (node (lf 6715398561535624495238) (lf 1116991671688183860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175256455500754599946) (lf 8781650052977196253192) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657386792259289136) (lf 7305793463174249873470) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1138746))) (node (node (node (lf 92368171745412) (lf 7822239228152575868956) (lf 92368171745412) (lf 92368171745412)) (node (lf 16040452263) (lf 116561923440716) (lf 16040452263) (lf 16040452263)) (node (lf 119311441649815) (lf 909817289648668692) (lf 119311441649815) (lf 119311441649815)) (lf 3391773)) (node (node (lf 46732801187861) (lf 8265060171711282511912) (lf 46732801187861) (lf 46732801187861)) (node (lf 532533) (lf 82471224475670) (lf 532533) (lf 532533)) (node (lf 53332690018385) (lf 8560172038198548529174) (lf 53332690018385) (lf 53332690018385)) (lf 3490145)) (node (node (lf 123708011454609) (lf 7896026217641687826484) (lf 123708011454609) (lf 123708011454609)) (node (lf 6778691653) (lf 7305649318299359805448) (lf 6778691653) (lf 6778691653)) (node (lf 7047258153) (lf 7969786163542802956324) (lf 7047258153) (lf 7047258153)) (lf 918828891312324652)) (node (node (lf 2751766537) (lf 7896071254737473241142) (lf 2751766537) (lf 2751766537)) (node (lf 1062970472097464516) (lf 1071933684510261260) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023669) (lf 8560262135479863541828) (lf 2023669) (lf 2023669)) (lf 1117009264881107028)))) (node (node (node (node (lf 548899) (lf 15033524320) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 1080963973643976758) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 7231844329804901122060) (lf 14966972615) (lf 14966972615)) (lf 8121147479)) (node (node (lf 112711552966797) (lf 9150539909450900865052) (lf 112711552966797) (lf 112711552966797)) (node (lf 7084346957107568115856) (lf 8855473099850629562452) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120901719) (lf 1071964470836232212) (lf 8120901719) (lf 8120901719)) (lf 3178801)) (node (node (lf 270345) (lf 131952670539816) (lf 270345) (lf 270345)) (node (lf 4362575901) (lf 7453115184498247565320) (lf 4362575901) (lf 4362575901)) (node (lf 55531981545509) (lf 7453232287984164061210) (lf 55531981545509) (lf 55531981545509)) (lf 3449251)) (node (node (lf 29140078370853) (lf 864790091213045812) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575865442438) (lf 8781442887394336833544) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 130857723248810) (lf 891803991053746214) (lf 130857723248810) (lf 130857723248810)) (lf 963869285364187188))) (node (node (node (lf 7158066364012550996100) (lf 16644137080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 6711623738) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 720658405899026452) (lf 14295916691) (lf 14295916691)) (lf 136905574121688)) (node (node (lf 927837190414745734) (lf 94569274638376) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 134152566751396) (lf 15435874394) (lf 134152566751396) (lf 134152566751396)) (node (lf 123159866687700) (lf 8191048005539336503318) (lf 123159866687700) (lf 123159866687700)) (lf 3350935)) (node (node (lf 15944730714125) (lf 7896026213243641315372) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819284142) (lf 5682272789415183171592) (lf 12819284142) (lf 12819284142)) (node (lf 131407277777095) (lf 7453277327278972731424) (lf 131407277777095) (lf 131407277777095)) (lf 819740903416971292)) (node (node (lf 810742502202318980) (lf 8486457135990288580660) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973254153) (lf 8560181037701221892104) (lf 5973254153) (lf 5973254153)) (node (lf 16175194287) (lf 8560199070791429079082) (lf 16175194287) (lf 16175194287)) (lf 1008906381418037302))) (node (node (node (lf 581639) (lf 7084360458003596869660) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 105559827890240) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269854716114) (lf 765699900402040852) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3293453)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 136354877866086) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826911) (lf 7453277321781414592534) (lf 1826911) (lf 1826911)) (lf 3473749)) (node (node (lf 6375596059) (lf 8486457131592242069548) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 7453178234893030866952) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 8191327234213792120864) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 92368037249064)) (node (node (lf 8486322024707295297670) (lf 123157382692916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 738667307118788620) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1085498367919587504) (lf 891817185193279550) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 954875280517398604))) (node (node (node (lf 221195) (lf 9150404801462079504412) (lf 221195) (lf 221195)) (node (lf 91882494649641645491191848) (lf 1035940071327170636) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 135804653068439) (lf 909818389160312852) (lf 135804653068439) (lf 135804653068439)) (lf 3277089)) (node (node (lf 100065692762246) (lf 954855486690852904) (lf 100065692762246) (lf 100065692762246)) (node (lf 991285) (lf 909820591069544490) (lf 991285) (lf 991285)) (node (lf 1585320401457250336) (lf 8560181045397803286550) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424613)) (node (node (lf 123158188531856) (lf 100067638165556) (lf 123158188531856) (lf 123158188531856)) (node (lf 116561924366530) (lf 8191093033839028895752) (lf 116561924366530) (lf 116561924366530)) (node (lf 136905372803303) (lf 891802891542118436) (lf 136905372803303) (lf 136905372803303)) (lf 94564040146955)) (node (node (lf 7046766601) (lf 9150449851752004452406) (lf 7046766601) (lf 7046766601)) (node (lf 8707854107422429315212) (lf 6493929530858903093260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 8560262136579375169606) (lf 2023651) (lf 2023651)) (lf 1117010364392734806)))) (node (node (node (node (lf 1204357) (lf 131950724382820) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 1080963973644058678) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62127843434573) (lf 7453223273088327909388) (lf 62127843434573) (lf 62127843434573)) (lf 16712130791)) (node (node (lf 7527046286980976582794) (lf 8486511165991677591580) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 111056043720724) (lf 8120901717) (lf 8120901717)) (lf 3375413)) (node (node (lf 50031738724379) (lf 7527082324569524437036) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 720650709317615624) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 7453340374375221149722) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3219847)) (node (node (lf 88253503491431971867082756) (lf 7822338320538517733428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047012421) (lf 855758701360300040) (lf 7047012421) (lf 7047012421)) (node (lf 1974509) (lf 8560199068592405823526) (lf 1974509) (lf 1974509)) (lf 1116991672695062580))) (node (node (node (lf 2483134469) (lf 7084306414808068325404) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 1117015860944044090) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 82468740972564) (lf 46734814781461) (lf 46734814781461)) (lf 208915397509180)) (node (node (lf 5435957261) (lf 7822230227550390878248) (lf 5435957261) (lf 5435957261)) (node (lf 4228309031) (lf 15033204832) (lf 4228309031) (lf 4228309031)) (node (lf 136354476007636) (lf 8560009908611962896406) (lf 136354476007636) (lf 136354476007636)) (lf 3490121)) (node (node (lf 10478020865789331144716) (lf 100067101294636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738356162593) (lf 6272568599774962565128) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 7231979448788838760480) (lf 131407143526599) (lf 131407143526599)) (lf 954848892238331932)) (node (node (lf 88859811084653856798556166) (lf 963869282344288308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094281) (lf 8560199052099731406856) (lf 7047094281) (lf 7047094281)) (node (lf 1080995317645164718) (lf 7453340386469849055280) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1080963975187660854))) (node (node (node (lf 1630343) (lf 810733700873879580) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 12885721152) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 909815090625380372) (lf 1761367) (lf 1761367)) (lf 3260687)) (node (node (lf 12013723795) (lf 7896071247040891846696) (lf 12013723795) (lf 12013723795)) (node (lf 4362526773) (lf 134699569807372) (lf 4362526773) (lf 4362526773)) (node (lf 12913153249393488019486) (lf 855766397941694486) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408215)) (node (node (lf 6509830175) (lf 11543461932) (lf 6509830175) (lf 6509830175)) (node (lf 15235342531) (lf 7231844327605877866504) (lf 15235342531) (lf 15235342531)) (node (lf 7047274597) (lf 747687703466000420) (lf 7047274597) (lf 7047274597)) (lf 11274616843)) (node (node (lf 22542605918217) (lf 12080414772) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 855760899175251980) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 8191264200311683235902) (lf 1007735) (lf 1007735)) (lf 1080976068271767563))) (node (node (node (lf 1269899) (lf 1008892084880883740) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 9150621000632472748108) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571222) (lf 972870983906312212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227943)) (node (node (lf 2214780949) (lf 117659019165736) (lf 2214780949) (lf 2214780949)) (node (lf 11511308769138041061416) (lf 1103509466550960216) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 123709958095064) (lf 1044917583902015510) (lf 123709958095064) (lf 123709958095064)) (lf 3285391)) (node (node (lf 2886000675) (lf 963869282075623476) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366468) (lf 7305658325498614562824) (lf 116561924366468) (lf 116561924366468)) (node (lf 136355549880550) (lf 972867685371740196) (lf 136355549880550) (lf 136355549880550)) (lf 1080958476085461003)) (node (node (lf 97318121824393) (lf 8265060179407863906358) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465223) (lf 7969669056758351577100) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 1071975465952673872) (lf 1859763) (lf 1859763)) (lf 6711623691)))) (node (node (node (node (lf 1335431) (lf 819211) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 136351656640566) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 7453250294686092181516) (lf 62128917192781) (lf 62128917192781)) (lf 16577781943)) (node (node (lf 1187975) (lf 136349911810076) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 14362116182) (lf 12148170899) (lf 12148170899)) (node (lf 794713) (lf 999917870841004052) (lf 794713) (lf 794713)) (lf 3522869)) (node (node (lf 85232590957989897410068490) (lf 810742497637990444) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 855758700151996424) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 57731273252903) (lf 7969903251635556663322) (lf 57731273252903) (lf 57731273252903)) (lf 3441021)) (node (node (lf 99517413531813) (lf 8486421107193269551156) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436399625) (lf 882780299124572168) (lf 5436399625) (lf 5436399625)) (node (lf 16175177901) (lf 8560262118987189125158) (lf 16175177901) (lf 16175177901)) (lf 12080021515))) (node (node (node (lf 13221568645) (lf 6641602571436743295004) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693858444) (lf 16643981370) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974708232082422267924) (lf 765696601867108372) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3227907)) (node (node (lf 5436088337) (lf 8486313014205142695976) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841255) (lf 136354475212896) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844702937114) (lf 7453232285785140805654) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3440973)) (node (node (lf 120957017759898) (lf 1008900880973905964) (lf 120957017759898) (lf 120957017759898)) (node (lf 12953567408) (lf 7305586267904576503816) (lf 12953567408) (lf 12953567408)) (node (lf 135805726941351) (lf 8560145022098342395936) (lf 135805726941351) (lf 135805726941351)) (lf 85771235917852)) (node (node (lf 100617059377319) (lf 8855401024664405458996) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532535098593280008) (lf 1044909887320621064) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 62129856716849) (lf 999895880608383024) (lf 62129856716849) (lf 62129856716849)) (lf 12214919222))) (node (node (node (lf 92918464454789) (lf 8855247889082935050268) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745452199) (lf 8265096220299510841420) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 792723697592205332) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195163)) (node (node (lf 1946329107) (lf 8486367057400671240232) (lf 1946329107) (lf 1946329107)) (node (lf 532535) (lf 16442327060) (lf 532535) (lf 532535)) (node (lf 15034212558) (lf 7305793441184017317910) (lf 15034212558) (lf 15034212558)) (lf 3277151)) (node (node (lf 87046201075363972919820304) (lf 1116987273641754668) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 6125057697579801018376) (lf 1613893) (lf 1613893)) (node (lf 7047274537) (lf 7453250307880231714852) (lf 7047274537) (lf 7047274537)) (lf 819749699509993516)) (node (node (lf 2751782921) (lf 131953475846196) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920055308) (lf 76971182817292) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1007699) (lf 7969885260326791331908) (lf 1007699) (lf 1007699)) (lf 116554273030155))) (node (node (node (lf 42334217805837) (lf 10469457948) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390276241) (lf 8265105231896812109908) (lf 97318390276241) (lf 97318390276241)) (node (lf 1777753) (lf 909831583300042772) (lf 1777753) (lf 1777753)) (lf 3162411)) (node (node (lf 270359) (lf 123156577386536) (lf 270359) (lf 270359)) (node (lf 94905178124558541550665770) (lf 5903588682303826657288) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6913040483) (lf 6051252716781923729434) (lf 6913040483) (lf 6913040483)) (lf 3441009)) (node (node (lf 15235063971) (lf 1080962874132086836) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 8560036922513145774088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549880488) (lf 792724799251415078) (lf 136355549880488) (lf 136355549880488)) (lf 11543085067)) (node (node (lf 128104984289445) (lf 9150503894947532996662) (lf 128104984289445) (lf 128104984289445)) (node (lf 6375989323) (lf 7010456379322219577356) (lf 6375989323) (lf 6375989323)) (lf 958565) (lf 737287))))) (node (node (node (node (node (lf 286725) (lf 123154631262304) (lf 286725) (lf 286725)) (node (lf 1044928033423917192) (lf 116560447045686) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893198023) (lf 6125039685380314759180) (lf 13893198023) (lf 13893198023)) (lf 2007221)) (node (node (lf 112710479126669) (lf 954848889621086236) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751733905) (lf 1080980466318475348) (lf 106114751733905) (lf 106114751733905)) (node (lf 66526963769431) (lf 972885277557686292) (lf 66526963769431) (lf 66526963769431)) (lf 3440941)) (node (node (lf 172041) (lf 9150620980841263448104) (lf 172041) (lf 172041)) (node (lf 4094124061) (lf 7010393326728413020168) (lf 4094124061) (lf 4094124061)) (node (lf 15504007331) (lf 7305631313796454940698) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 15235113123) (lf 7896071253637961613364) (lf 15235113123) (lf 15235113123)) (node (lf 963883583311200390) (lf 7453277314084833198088) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040681643) (lf 7305793449980110340134) (lf 16040681643) (lf 16040681643)) (lf 864790093830291508))) (node (node (node (lf 1335443) (lf 1117024658043895920) (lf 1335443) (lf 1335443)) (node (lf 11068316686594672459788) (lf 1117009263874179130) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107619411) (lf 909804095912099852) (lf 6107619411) (lf 6107619411)) (lf 136905708437736)) (node (node (lf 1433735) (lf 8264916056523206393896) (lf 1433735) (lf 1433735)) (node (lf 4094074901) (lf 131948912345178) (lf 4094074901) (lf 4094074901)) (node (lf 136904298930391) (lf 7305604289999667413014) (lf 136904298930391) (lf 136904298930391)) (lf 3244351)) (node (node (lf 18143888236565) (lf 7084369473998944649260) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886466742) (lf 972852292208459784) (lf 12886466742) (lf 12886466742)) (node (lf 128108608643271) (lf 7453223284083444187168) (lf 128108608643271) (lf 128108608643271)) (lf 774704907143184412)) (node (node (lf 774711505958748292) (lf 954862083089530932) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047094341) (lf 891787498379329544) (lf 7047094341) (lf 7047094341)) (node (lf 1648378493358686254) (lf 7453376411968333201450) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 963870384875814966))) (node (node (node (lf 73735) (lf 8855211860285916020764) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 963875880085143616) (lf 7449485359) (lf 7449485359)) (node (lf 121510330785989) (lf 972862187813158932) (lf 121510330785989) (lf 121510330785989)) (lf 3178765)) (node (node (lf 10805715081) (lf 8264961092519480180776) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322647) (lf 16107044964) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832803997) (lf 7453250300183650320406) (lf 14832803997) (lf 14832803997)) (lf 3375445)) (node (node (lf 2214846487) (lf 8265060173910305767468) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 8559964864919107715080) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 909815091028377632) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 810740300963545128)) (node (node (lf 8486285992611741450374) (lf 12080332852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 675616911396077580) (lf 13893214411) (lf 13893214411)) (node (lf 132507192074417) (lf 882809985938522174) (lf 132507192074417) (lf 132507192074417)) (lf 1116998270033264704))) (node (node (node (lf 92368641532038) (lf 7896026204447548293148) (lf 92368641532038) (lf 92368641532038)) (node (lf 16040583343) (lf 1008918473428697164) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415255) (lf 90165322481684) (lf 135804250415255) (lf 135804250415255)) (lf 3440925)) (node (node (lf 83418980840616371454885892) (lf 918826689671823400) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120705077) (lf 1103492969715548186) (lf 8120705077) (lf 8120705077)) (node (lf 53332689952801) (lf 891795194960723990) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 105563922071696) (lf 819754094939258932) (lf 105563922071696) (lf 105563922071696)) (node (lf 55531042086981) (lf 7453223270889304653832) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121098345) (lf 8191147092427720228900) (lf 8121098345) (lf 8121098345)) (lf 954857684640038923)) (node (node (lf 7046766629) (lf 864791190724673590) (lf 7046766629) (lf 7046766629)) (node (lf 990904631520952460) (lf 5682272791614206427148) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 972886377069412422) (lf 2007267) (lf 2007267)) (lf 117657073041494)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 12214550582) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 7305631306099873546252) (lf 16040714439) (lf 16040714439)) (lf 8121147447)) (node (node (lf 6346382602072256233604) (lf 116558702215196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8855234388183685070992) (lf 9150621005030519259220) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6510288981) (lf 108857020432404) (lf 6510288981) (lf 6510288981)) (lf 3211569)) (node (node (lf 729121) (lf 136350717116456) (lf 729121) (lf 729121)) (node (lf 4094074925) (lf 630578719991365640) (lf 4094074925) (lf 4094074925)) (node (lf 13134604255219359170628) (lf 8191102050933888303130) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3473785)) (node (node (lf 55528357437477) (lf 8486367063997741006900) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 7231979435594699227144) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130857723052202) (lf 8191246172719034187814) (lf 130857723052202) (lf 130857723052202)) (lf 98965107015732))) (node (node (node (lf 872488965) (lf 6346436651858344083484) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 136347495645242) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 855766396733407252) (lf 14430134467) (lf 14430134467)) (lf 1007707)) (node (node (lf 1187857) (lf 6715425583125804515368) (lf 1187857) (lf 1187857)) (node (lf 16376045746) (lf 16107044954) (lf 16376045746) (lf 16376045746)) (node (lf 1117015867454570708) (lf 7010483406417541988374) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3547567)) (node (node (lf 18143888187405) (lf 819749696892747820) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 5903633718300100444168) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 792721500716531744) (lf 131407277777063) (lf 131407277777063)) (lf 918820095219302428)) (node (node (lf 1368103) (lf 8855392017465150701620) (lf 1368103) (lf 1368103)) (node (lf 7046995977) (lf 909801896888844296) (lf 7046995977) (lf 7046995977)) (node (lf 132507192058063) (lf 8781559999676346351658) (lf 132507192058063) (lf 132507192058063)) (lf 100064618643510))) (node (node (node (lf 1122439) (lf 7527082315773431414812) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 12885639232) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109380) (lf 855771894291628052) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162383)) (node (node (lf 1812111379) (lf 864783491727310888) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161174) (lf 134699301371912) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690034775) (lf 7969786155846221561878) (lf 53332690034775) (lf 53332690034775)) (lf 3490133)) (node (node (lf 6375596055) (lf 9150539918246993887276) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 8559982879317617229832) (lf 15235326147) (lf 15235326147)) (node (lf 1908841) (lf 8560262115688654241824) (lf 1908841) (lf 1908841)) (lf 92368305684520)) (node (node (lf 1384489) (lf 1035926877187637300) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 747674506507747340) (lf 1679437) (lf 1679437)) (node (lf 132507124990128) (lf 8560181067388035842110) (lf 132507124990128) (lf 132507124990128)) (lf 963882479772155980))) (node (node (node (lf 352267) (lf 100066027552796) (lf 352267) (lf 352267)) (node (lf 91882494582086001678942224) (lf 1080976068271964236) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804116066455) (lf 972868784883023892) (lf 135804116066455) (lf 135804116066455)) (lf 3227941)) (node (node (lf 117657878806662) (lf 116559507521576) (lf 117657878806662) (lf 117657878806662)) (node (lf 532521) (lf 909820591472197674) (lf 532521) (lf 532521)) (node (lf 1585320401054597152) (lf 909809593470238742) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457381)) (node (node (lf 1335331) (lf 864790088797077556) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 8560027915313891016712) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132506789404841) (lf 7969885242734605287460) (lf 132506789404841) (lf 132506789404841)) (lf 1008900880973791243)) (node (node (lf 97318121824421) (lf 105565330604086) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062970472097415308) (lf 7231799293808627335180) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023635) (lf 8560289158177139441734) (lf 2023635) (lf 2023635)) (lf 14362402902)))) (node (node (node (node (lf 1335429) (lf 136348502524004) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 12214632502) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192783) (lf 7969732107153134878732) (lf 62128917192783) (lf 62128917192783)) (lf 16712130775)) (node (node (lf 7527046286980775231620) (lf 123155772080156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959857203) (lf 1117010363385856086) (lf 3959857203) (lf 3959857203)) (node (lf 729173) (lf 1071967769371164692) (lf 729173) (lf 729173)) (lf 3424565)) (node (node (lf 50031738740763) (lf 7822230229749414133804) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 738665108095533064) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604255219358924836) (lf 882790194729222170) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3375485)) (node (node (lf 88255274414891845003001860) (lf 7896125296833490157620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294601) (lf 8560145008904202862600) (lf 4765294601) (lf 4765294601)) (node (lf 1941709) (lf 999890383050244134) (lf 1941709) (lf 1941709)) (lf 1116991671687872523))) (node (node (node (lf 2483200005) (lf 756690506016423964) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693907620) (lf 819258) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 972859988789870612) (lf 48933972254741) (lf 48933972254741)) (lf 1941725)) (node (node (lf 3288473609) (lf 810740297943646248) (lf 3288473609) (lf 3288473609)) (node (lf 4228309015) (lf 126458870415456) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 6272631657866327261206) (lf 52232909840411) (lf 52232909840411)) (lf 3195211)) (node (node (lf 10478020867438799912972) (lf 864785690750566444) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362477601) (lf 6493929528659879837704) (lf 4362477601) (lf 4362477601)) (node (lf 131407143526567) (lf 7453340377673756033056) (lf 131407143526567) (lf 131407143526567)) (lf 963856091493089308)) (node (node (lf 88859811120685952419553286) (lf 8265105214304626065460) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159817) (lf 8781559980984648679432) (lf 7047159817) (lf 7047159817)) (node (lf 1974385) (lf 7969849220534656024624) (lf 1974385) (lf 1974385)) (lf 1080963975456096310))) (node (node (node (lf 1122313) (lf 8264952078723155656732) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 126456722931776) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 972865486348091412) (lf 48934106488855) (lf 48934106488855)) (lf 3293455)) (node (node (lf 14161207443) (lf 864783493472190504) (lf 14161207443) (lf 14161207443)) (node (lf 3691421737) (lf 76974068498444) (lf 3691421737) (lf 3691421737)) (node (lf 123710025162959) (lf 7969849206241004863510) (lf 123710025162959) (lf 123710025162959)) (lf 3490135)) (node (node (lf 4362346525) (lf 1008900881242652716) (lf 4362346525) (lf 4362346525)) (node (lf 14161633475) (lf 7453205256490795139080) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642343) (lf 8191102056431446442020) (lf 66528037642343) (lf 66528037642343)) (lf 11275427880)) (node (node (lf 3288670247) (lf 9150620987438333214772) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 882782497342128140) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 1044939574134571070) (lf 974947) (lf 974947)) (lf 1117004866834595916))) (node (node (node (lf 1400971) (lf 85768618328092) (lf 1400971) (lf 1400971)) (node (lf 106114751783081) (lf 126457528238156) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076770979996205891734) (lf 882802288551657492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260711)) (node (node (lf 1543675913) (lf 11275026472) (lf 1543675913) (lf 1543675913)) (node (lf 34638710399019) (lf 630578715964833800) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709958095008) (lf 8191327228716233981974) (lf 123709958095008) (lf 123709958095008)) (lf 3309935)) (node (node (lf 11208532131) (lf 98962086772788) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 7453232278088559411208) (lf 1630279) (lf 1630279)) (node (lf 131957033582760) (lf 999889283538616356) (lf 131957033582760) (lf 131957033582760)) (lf 1116987274648551468)) (node (node (lf 128104984289447) (lf 918834386253217846) (lf 128104984289447) (lf 128104984289447)) (node (lf 6376005711) (lf 6051225687487578062860) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 1044957166320730192) (lf 1728691) (lf 1728691)) (lf 9328951386)))) (node (node (node (node (lf 1597575) (lf 1138788) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 105559827677242) (lf 26941055131661) (lf 26941055131661)) (node (lf 7584096337) (lf 7969759128750899150860) (lf 7584096337) (lf 7584096337)) (lf 16577650871)) (node (node (lf 1433745) (lf 6641602578033813061672) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 126458199326806) (lf 12282388643) (lf 12282388643)) (node (lf 8120967257) (lf 1044953867785797652) (lf 8120967257) (lf 8120967257)) (lf 3211577)) (node (node (lf 10470252682) (lf 8486313016404165951532) (lf 10470252682) (lf 10470252682)) (node (lf 11732417495893667069982) (lf 882780298318872584) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808136231) (lf 8191264180520473935898) (lf 61029808136231) (lf 61029808136231)) (lf 3473789)) (node (node (lf 95119098552453) (lf 8855355988668131672116) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047159879) (lf 7969876220142187741192) (lf 7047159879) (lf 7047159879)) (node (lf 15906480301) (lf 7453277332776530870314) (lf 15906480301) (lf 15906480301)) (lf 12080734260))) (node (node (node (lf 11074117765) (lf 774704901707366428) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 7822338327135587500096) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 855768595756695572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3318163)) (node (node (lf 5436219409) (lf 8855247895680004816936) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841239) (lf 1080990361923141732) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305045) (lf 7969741119849947774998) (lf 15101305045) (lf 15101305045)) (lf 3457357)) (node (node (lf 990879889489084556) (lf 94564711350316) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953567392) (lf 7453160220494521352200) (lf 12953567392) (lf 12953567392)) (node (lf 131407143297191) (lf 882793493264105504) (lf 131407143297191) (lf 131407143297191)) (lf 1080949681804935196)) (node (node (lf 127005338443943) (lf 117659824472116) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 8191327221019652587528) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 8191327243009885143088) (lf 62129454063665) (lf 62129454063665)) (lf 12214951990))) (node (node (node (lf 756683911430455428) (lf 9150395794262824747036) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12819226795) (lf 8486457149184428113996) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748119) (lf 855774093314916372) (lf 119311441748119) (lf 119311441748119)) (lf 3277083)) (node (node (lf 3557007381) (lf 9150449844055423057960) (lf 3557007381) (lf 3557007381)) (node (lf 8120705079) (lf 134704670638100) (lf 8120705079) (lf 8120705079)) (node (lf 123160269340878) (lf 7453367393773962166294) (lf 123160269340878) (lf 123160269340878)) (lf 3318163)) (node (node (lf 106113677893777) (lf 9150620983040286703660) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021443) (lf 6272631650169745866760) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642341) (lf 7969759141945038684196) (lf 66528037642341) (lf 66528037642341)) (lf 94567328596012)) (node (node (lf 7046766631) (lf 136351522422836) (lf 7046766631) (lf 7046766631)) (node (lf 121509793849541) (lf 972854491231715340) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 8560181070686570725444) (lf 811091) (lf 811091)) (lf 116557561413716))) (node (node (node (lf 80999653353768227677749252) (lf 8486367050803601473564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030833321) (lf 9150548947436481200212) (lf 132503030833321) (lf 132503030833321)) (node (lf 5973401685) (lf 1044939574134423572) (lf 5973401685) (lf 5973401685)) (lf 3195179)) (node (node (lf 188425) (lf 1035920280117870632) (lf 188425) (lf 188425)) (node (lf 94905178124558541550665754) (lf 6051162634893771505672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778806339) (lf 6125039693076896153626) (lf 6778806339) (lf 6778806339)) (lf 3457393)) (node (node (lf 11476983971) (lf 1116991671687921716) (lf 11476983971) (lf 11476983971)) (node (lf 118211393151171) (lf 6494019600652427411464) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040960227) (lf 8560081975002093977638) (lf 16040960227) (lf 16040960227)) (lf 11543863340)) (node (node (lf 128104447385737) (lf 112162400469046) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731147) (lf 7231817308207136849932) (lf 7449731147) (lf 7449731147)) (lf 958549) (lf 1106010))))) (node (node (node (node (node (lf 286731) (lf 1117015862219309152) (lf 286731) (lf 286731)) (node (lf 1044931881915957384) (lf 8855401025763917086774) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966972619) (lf 6272613637970259607564) (lf 14966972619) (lf 14966972619)) (lf 2023543)) (node (node (lf 112711552868493) (lf 8486457122796149047324) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607913) (lf 1117009263874310228) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288983) (lf 999906875724562452) (lf 6510288983) (lf 6510288983)) (lf 3506477)) (node (node (lf 5972860937) (lf 126455112319016) (lf 5972860937) (lf 5972860937)) (node (lf 4362575925) (lf 7231754255613330292744) (lf 4362575925) (lf 4362575925)) (node (lf 1859779) (lf 7453205266386399789082) (lf 1859779) (lf 1859779)) (lf 3408249)) (node (node (lf 8338730055520019054755) (lf 864790090541957172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 792708306576998408) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15235375275) (lf 882796791798988838) (lf 15235375275) (lf 15235375275)) (lf 954862086109429812))) (node (node (node (lf 1597587) (lf 1117024658312331376) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 14227767354) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 8560262104693537964044) (lf 14430150867) (lf 14430150867)) (lf 136905708437720)) (node (node (lf 1695879) (lf 774711501595705384) (lf 1695879) (lf 1695879)) (node (lf 3557072917) (lf 819290) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930389) (lf 7453178242589612261398) (lf 136904298930389) (lf 136904298930389)) (lf 3277119)) (node (node (lf 18143888236557) (lf 7527091331768779194412) (lf 18143888236557) (lf 18143888236557)) (node (lf 12886466734) (lf 999873890375335944) (lf 12886466734) (lf 12886466734)) (node (lf 128108608643239) (lf 7453232291282698944544) (lf 128108608643239) (lf 128108608643239)) (lf 810733703893778460)) (node (node (lf 810740302977712260) (lf 8265096207105371308084) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436383241) (lf 7969885227341442498568) (lf 5436383241) (lf 5436383241)) (node (lf 16175194343) (lf 909820588586516522) (lf 16175194343) (lf 16175194343)) (lf 100064886997046))) (node (node (node (lf 188423) (lf 6715425576528734748700) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 8486466149786613104704) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 738678302235164692) (lf 121510599237829) (lf 121510599237829)) (lf 3195149)) (node (node (lf 11879456905) (lf 819747497869492264) (lf 11879456905) (lf 11879456905)) (node (lf 135801968320663) (lf 16643981412) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832738461) (lf 7969759134248457289750) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 6375612447) (lf 9150503889449974857772) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 8781325793804024987656) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 1044923081460154400) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 810740301231980584)) (node (node (lf 8486322021408760414342) (lf 1008905279289163828) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980291) (lf 693631310173995020) (lf 13758980291) (lf 13758980291)) (node (lf 132507057856689) (lf 8560172060188781084734) (lf 132507057856689) (lf 132507057856689)) (lf 12886007872))) (node (node (node (lf 92368641532036) (lf 819740900799725596) (lf 92368641532036) (lf 92368641532036)) (node (lf 1450033) (lf 9150593979034708475980) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 999889283538255892) (lf 122609976631495) (lf 122609976631495)) (lf 3490077)) (node (node (lf 5838921751) (lf 8855355982071061905448) (lf 5838921751) (lf 5838921751)) (node (lf 434217) (lf 1103489671851704356) (lf 434217) (lf 434217)) (node (lf 1585320401457315920) (lf 7969885235038023893014) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375461)) (node (node (lf 123156108116112) (lf 8486322028001467220020) (lf 123156108116112) (lf 123156108116112)) (node (lf 117111747289283) (lf 738665111048454152) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584161833) (lf 7453340379872779288612) (lf 7584161833) (lf 7584161833)) (lf 954857688331354156)) (node (node (lf 3288670217) (lf 8486367065097252634678) (lf 3288670217) (lf 3288670217)) (node (lf 1062962225558880396) (lf 6051207673089068548108) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 1044943972181082182) (lf 2007251) (lf 2007251)) (lf 1008923973604081750)))) (node (node (node (node (lf 1106053) (lf 131950455947364) (lf 1106053) (lf 1106053)) (node (lf 10994466657705893576714) (lf 8855446061760190873654) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 7453205258689818394636) (lf 16040845519) (lf 16040845519)) (lf 7986798679)) (node (node (lf 7526974222789667537028) (lf 8265105201110486532124) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8855301943827497320592) (lf 9150666041026793046100) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769429) (lf 972886377069330452) (lf 66526963769429) (lf 66526963769429)) (lf 3244337)) (node (node (lf 729097) (lf 6715425585324827770924) (lf 729097) (lf 729097)) (node (lf 4094074909) (lf 675614712372822024) (lf 4094074909) (lf 4094074909)) (node (lf 13134604255219359170596) (lf 7453250302382673575962) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3506553)) (node (node (lf 55528894308389) (lf 8855301945472603127860) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436399685) (lf 7305766411889671651336) (lf 5436399685) (lf 5436399685)) (node (lf 129757540335786) (lf 909818389563260966) (lf 129757540335786) (lf 129757540335786)) (lf 98965375451188))) (node (node (node (lf 1409359877) (lf 6641584557038233780252) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 737338) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 882787994900283412) (lf 14430134419) (lf 14430134419)) (lf 1007675)) (node (node (lf 2214731789) (lf 810740295796162600) (lf 2214731789) (lf 2214731789)) (node (lf 16376045732) (lf 16643981402) (lf 16376045732) (lf 16376045732)) (node (lf 136354006221012) (lf 7231844335302459260950) (lf 136354006221012) (lf 136354006221012)) (lf 3227975)) (node (node (lf 10478020867438799962132) (lf 8486322023603420708908) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362592305) (lf 6051207670890045292552) (lf 4362592305) (lf 4362592305)) (node (lf 135805324288199) (lf 7969786161343779700768) (lf 135805324288199) (lf 135805324288199)) (lf 954848891969896476)) (node (node (lf 56628540153895) (lf 9150539922645040398388) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047159889) (lf 7969903241739952013320) (lf 7047159889) (lf 7047159889)) (node (lf 16040911055) (lf 999892582073499690) (lf 16040911055) (lf 16040911055)) (lf 100064887078966))) (node (node (node (lf 1237127) (lf 7822230220953321111580) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 123158187999296) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653364932) (lf 882793492458504212) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211535)) (node (node (lf 1812127763) (lf 11274764328) (lf 1812127763) (lf 1812127763)) (node (lf 1107986125593821334) (lf 1103492968507588616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690034767) (lf 7231979443291280621590) (lf 53332690034767) (lf 53332690034767)) (lf 3539285)) (node (node (lf 6375858207) (lf 116559775957036) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 6051252706886319079432) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 6494001601647080685604) (lf 62129454243941) (lf 62129454243941)) (lf 1116985075625295912)) (node (node (lf 26940786663461) (lf 1080962874132430900) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 765688905285664780) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506990739632) (lf 909831583702794302) (lf 132506990739632) (lf 132506990739632)) (lf 112159514902604))) (node (node (node (lf 614411) (lf 864776894657544220) (lf 614411) (lf 614411)) (node (lf 91882494649641645491159056) (lf 1117004865827799116) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061571270) (lf 792726996127137812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162407)) (node (node (lf 963870385950048390) (lf 8265105207707556298792) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 991297) (lf 999895882152001584) (lf 991297) (lf 991297)) (node (lf 123710025179297) (lf 972859988790345750) (lf 123710025179297) (lf 123710025179297)) (lf 3506533)) (node (node (lf 2617548835) (lf 918833285130829876) (lf 2617548835) (lf 2617548835)) (node (lf 112163408068740) (lf 6494001586253917896712) (lf 112163408068740) (lf 112163408068740)) (node (lf 136904835915945) (lf 8560181053094384680996) (lf 136904835915945) (lf 136904835915945)) (lf 94567060504620)) (node (node (lf 92919941079177) (lf 7822338321638029361206) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 7453160222693544607756) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 999917870841004112) (lf 2023603) (lf 2023603)) (lf 14362435670)))) (node (node (node (node (lf 1597573) (lf 136347495727115) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 126456051843126) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510223437) (lf 7231871351402665394188) (lf 6510223437) (lf 6510223437)) (lf 16712130743)) (node (node (lf 81605370723245044590002182) (lf 10469802012) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282405043) (lf 9150593984532266614870) (lf 12282405043) (lf 12282405043)) (node (lf 8120901717) (lf 118753162035220) (lf 8120901717) (lf 8120901717)) (lf 3473717)) (node (node (lf 85231410240267290920763402) (lf 7896017206044386557996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211743) (lf 765686706262409224) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892455) (lf 7453376403172240179226) (lf 1892455) (lf 1892455)) (lf 3391869)) (node (node (lf 95119098552483) (lf 8265060178308352278580) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973352519) (lf 7305793433487435923464) (lf 5973352519) (lf 5973352519)) (node (lf 1941677) (lf 1044926379995037734) (lf 1941677) (lf 1941677)) (lf 1116991672963498036))) (node (node (node (lf 9463472261) (lf 9150341751067296202780) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907596) (lf 15435874362) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486623812) (lf 738675003700232212) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16376496348)) (node (node (lf 5435957257) (lf 8264952085320225423400) (lf 5435957257) (lf 5435957257)) (node (lf 3691307031) (lf 9150666047623862812768) (lf 3691307031) (lf 3691307031)) (node (lf 12765696389844703002698) (lf 6493992586751244533782) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3342667)) (node (node (lf 121506840682637) (lf 954857684640153644) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691323553) (lf 7010438362724686807048) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 855771895499833376) (lf 127008828350631) (lf 127008828350631)) (lf 85771235835932)) (node (node (lf 88859811120685952352403462) (lf 963869283015376948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532535098593296452) (lf 972852292208951304) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 62129856913489) (lf 909823887121399856) (lf 62129856913489) (lf 62129856913489)) (lf 1116992772206690358))) (node (node (node (lf 139273) (lf 810733701544968220) (lf 139273) (lf 139273)) (node (lf 12819243183) (lf 131954281152576) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 999887084514967572) (lf 52232641372183) (lf 52232641372183)) (lf 3326223)) (node (node (lf 12013756563) (lf 8265006128515753967656) (lf 12013756563) (lf 12013756563)) (node (lf 450613) (lf 134703462531092) (lf 450613) (lf 450613)) (node (lf 123160269340878) (lf 8191210135125922136086) (lf 123160269340878) (lf 123160269340878)) (lf 3359067)) (node (node (lf 6509830173) (lf 9150593961442522431532) (lf 6509830173) (lf 6509830173)) (node (lf 15235375299) (lf 7969714090555602108424) (lf 15235375299) (lf 15235375299)) (node (lf 7584161895) (lf 8560036937906308562980) (lf 7584161895) (lf 7584161895)) (lf 810742499986800684)) (node (node (lf 26940786663433) (lf 126455917625396) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104460) (lf 891789696731086860) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 8560262132181328658494) (lf 974931) (lf 974931)) (lf 1117004867103031372))) (node (node (node (lf 1663115) (lf 1080949679992553500) (lf 1663115) (lf 1663115)) (node (lf 132504104607919) (lf 9150666036628746534988) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061472918) (lf 909823886718533652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309863)) (node (node (lf 188437) (lf 1008898682219397160) (lf 188437) (lf 188437)) (node (lf 34638710399003) (lf 5534653800828964536328) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709823844512) (lf 8560262110191096102934) (lf 123709823844512) (lf 123709823844512)) (lf 3342703)) (node (node (lf 11476967587) (lf 1008905279020417076) (lf 11476967587) (lf 11476967587)) (node (lf 6912794691) (lf 747672310303211528) (lf 6912794691) (lf 6912794691)) (node (lf 136355080093864) (lf 7453250308979743342630) (lf 136355080093864) (lf 136355080093864)) (lf 1116987273641295883)) (node (node (lf 128104447402121) (lf 8486421108292781178934) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449747535) (lf 6125012663782550487052) (lf 7449747535) (lf 7449747535)) (node (lf 1108019663920054450) (lf 8560289168072744091736) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 136348502523994)))) (node (node (node (node (lf 1204363) (lf 1080990363466727526) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 12885426234) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 7453277316283856453644) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2039929)) (node (node (lf 1695889) (lf 6715389554328785485864) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 131955757547606) (lf 12282388627) (lf 12282388627)) (node (lf 991321) (lf 5903651740395191353366) (lf 991321) (lf 991321)) (lf 3277113)) (node (node (lf 85772310036618) (lf 8855247897879028072492) (lf 85772310036618) (lf 85772310036618)) (node (lf 11732412989545260630046) (lf 891787497707831304) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214782563847118798918) (lf 8560262112390119358490) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506557)) (node (node (lf 99517145063557) (lf 9150503893848021368884) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973270537) (lf 8191237149027105013768) (lf 5973270537) (lf 5973270537)) (node (lf 1957999) (lf 7969786166841337839658) (lf 1957999) (lf 1957999)) (lf 918834388602028086))) (node (node (node (lf 13221601413) (lf 7084324429206577840156) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 9150503900445091135552) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486509076) (lf 882790193923571732) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3416479)) (node (node (lf 9731940489) (lf 9150395800859894513704) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 1117019159478976612) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 8191102048734865047574) (lf 15101305037) (lf 15101305037)) (lf 3490125)) (node (node (lf 120956816408716) (lf 1116987273641410604) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953452704) (lf 675614716265152520) (lf 12953452704) (lf 12953452704)) (node (lf 135805189808295) (lf 8560172043696106668064) (lf 135805189808295) (lf 135805189808295)) (lf 1116978478555529244)) (node (node (lf 127005875314855) (lf 1008905279020679220) (lf 127005875314855) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 8560262102494514708488) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792662138960) (lf 8560262124484747264048) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 136348502523962))) (node (node (node (lf 79174032212100) (lf 98966515908636) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 8855392030659290234956) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881991) (lf 882795691481792532) (lf 122610110881991) (lf 122610110881991)) (lf 3293467)) (node (node (lf 5704491029) (lf 105564391079976) (lf 5704491029) (lf 5704491029)) (node (lf 450601) (lf 118755510910996) (lf 450601) (lf 450601)) (node (lf 14967029966) (lf 882787995705966614) (lf 14967029966) (lf 14967029966)) (lf 3408225)) (node (node (lf 123705863938193) (lf 136350985551916) (lf 123705863938193) (lf 123705863938193)) (node (lf 5704884293) (lf 6493992579054663139336) (lf 5704884293) (lf 5704884293)) (node (lf 7584161893) (lf 7231916400593078714404) (lf 7584161893) (lf 7584161893)) (lf 864785690750451723)) (node (node (lf 57727112241161) (lf 12214288438) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871693) (lf 999876089398591500) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 972885277557784644) (lf 811059) (lf 811059)) (lf 1008922874092453972))) (node (node (node (lf 81000833945388945089052676) (lf 8265060165114212745244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 1008922871475208276) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 891820483057057812) (lf 66526426882133) (lf 66526426882133)) (lf 3244331)) (node (node (lf 729111) (lf 1080956277062664232) (lf 729111) (lf 729111)) (node (lf 4362575931) (lf 6124949611188743929864) (lf 4362575931) (lf 4362575931)) (node (lf 6778806307) (lf 6272613645666841002010) (lf 6778806307) (lf 6778806307)) (lf 3482023)) (node (node (lf 12013854883) (lf 12080070708) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 7453250292487068925960) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040960203) (lf 7453340380972290916390) (lf 16040960203) (lf 16040960203)) (lf 819754097288069172)) (node (node (lf 128104984289417) (lf 7896161326730020814902) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989319) (lf 7305604284502109274124) (lf 6375989319) (lf 6375989319)) (lf 958517) (lf 737291))))) (node (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (node (lf 1044931881915941000) (lf 117659958689846) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040714443) (lf 7010483400919983849484) (lf 16040714443) (lf 16040714443)) (lf 8121147495)) (node (node (lf 95118293049477) (lf 8855392004271011168284) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607889) (lf 14227898452) (lf 132504104607889) (lf 132504104607889)) (node (lf 729175) (lf 1044942872669356052) (lf 729175) (lf 729175)) (lf 3522861)) (node (node (lf 729109) (lf 9150666016837537234984) (lf 729109) (lf 729109)) (node (lf 4362575917) (lf 7305541231908302716936) (lf 4362575917) (lf 4362575917)) (node (lf 1859747) (lf 7453223280784909303834) (lf 1859747) (lf 1859747)) (lf 3424633)) (node (node (lf 1351717) (lf 8265006135112823734324) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 8560081958509419560968) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130857723248842) (lf 7453376409769309945894) (lf 130857723248842) (lf 130857723248842)) (lf 954862086377865268))) (node (node (node (lf 1597603) (lf 16644104312) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 14362001466) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 693636807732150292) (lf 14295916739) (lf 14295916739)) (lf 1121531563521933528)) (node (node (lf 1695919) (lf 8486276985408123666472) (lf 1695919) (lf 1695919)) (node (lf 93091568025196665124454420) (lf 1117019159478976602) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117015867454570708) (lf 693636811356061718) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3309887)) (node (node (lf 33537319477275) (lf 7822239236948668891180) (lf 33537319477275) (lf 33537319477275)) (node (lf 105565935550638) (lf 1044909887320129544) (lf 105565935550638) (lf 105565935550638)) (node (lf 135805726957799) (lf 7453250305681208459296) (lf 135805726957799) (lf 135805726957799)) (lf 810733704162213916)) (node (node (lf 810742502000967812) (lf 954862083760619572) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7047159877) (lf 8191246156226359771144) (lf 7047159877) (lf 7047159877)) (node (lf 16175194319) (lf 7969903260431649685546) (lf 16175194319) (lf 16175194319)) (lf 1008906381149601846))) (node (node (node (lf 319495) (lf 810733698726395932) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 117660629778496) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 747685501624123412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244301)) (node (node (lf 11879587985) (lf 9150404808059149271080) (lf 11879587985) (lf 11879587985)) (node (lf 855784546461073558) (lf 9150666050922397696102) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008927826794610844) (lf 8191120063133374562326) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3424597)) (node (node (lf 4228112411) (lf 112161729380396) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 5903651732698609958920) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266164902) (lf 1071944679627030560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 819747500218302504)) (node (node (lf 8486322024707362447494) (lf 9150593965840568942644) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13893198019) (lf 720652908340871180) (lf 13893198019) (lf 13893198019)) (node (lf 132507124990184) (lf 7453376422963449479230) (lf 132507124990184) (lf 132507124990184)) (lf 12886040640))) (node (node (node (lf 106507) (lf 8486322014807327686684) (lf 106507) (lf 106507)) (node (lf 91880723694654925561987088) (lf 123158993305676) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976533143) (lf 882796790993436692) (lf 122609976533143) (lf 122609976533143)) (lf 3522845)) (node (node (lf 118209782145171) (lf 112161460944936) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120606761) (lf 91267317497894) (lf 8120606761) (lf 8120606761)) (node (lf 1585320401457315872) (lf 8191246163922941165590) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391845)) (node (node (lf 123158188531868) (lf 9150404814656219037748) (lf 123158188531868) (lf 123158188531868)) (node (lf 117111747289221) (lf 7969732104954111623176) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032745) (lf 882795692287361060) (lf 8121032745) (lf 8121032745)) (lf 963864887586111532)) (node (node (lf 7046832169) (lf 8855301946572114755638) (lf 7046832169) (lf 7046832169)) (node (lf 1062970472097464460) (lf 6272568601973985820684) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007219) (lf 8191327255104513048646) (lf 2007219) (lf 2007219)) (lf 117654455762955)))) (node (node (node (node (lf 1138821) (lf 131948912345099) (lf 1138821) (lf 1138821)) (node (lf 10994520702001000833034) (lf 123157516910646) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1071978770998051014) (lf 7231862344203410636812) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 7986667575)) (node (node (lf 7527046280383705464964) (lf 1008892085149630492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8855301943827497287824) (lf 131955623329876) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6510288981) (lf 1044943972181000212) (lf 6510288981) (lf 6510288981)) (lf 3309873)) (node (node (lf 1269787) (lf 7084360466799689891884) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 693629111150739464) (lf 4094009373) (lf 4094009373)) (node (lf 107598678058756990325784612) (lf 7453277323980437848090) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3187075)) (node (node (lf 55528894341157) (lf 105565196386356) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973270597) (lf 7453340364479616499720) (lf 5973270597) (lf 5973270597)) (node (lf 130857051963562) (lf 7969903258232626429990) (lf 130857051963562) (lf 130857051963562)) (lf 1116991671687872519))) (node (node (node (lf 1409392645) (lf 6715371533333206204444) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 123152013983802) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 891795194289242132) (lf 1744981) (lf 1744981)) (lf 1007677)) (node (node (lf 3288473613) (lf 7084360464600666636328) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 1035951066443448416) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 7969714098252183502870) (lf 136354476007638) (lf 136354476007638)) (lf 3408201)) (node (node (lf 10478020867438799962124) (lf 9150404810258172526636) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362592289) (lf 6124994647185017716744) (lf 4362592289) (lf 4362592289)) (node (lf 128108608413863) (lf 8781442900588476366880) (lf 128108608413863) (lf 128108608413863)) (lf 954848888546885643)) (node (node (lf 88858040197222780681601030) (lf 116560312827956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352457) (lf 8191264170624869285896) (lf 5973352457) (lf 5973352457)) (node (lf 16040911023) (lf 8560262121186212380714) (lf 16040911023) (lf 16040911023)) (lf 1035927978913873974))) (node (node (node (lf 1368199) (lf 7896017197248293535772) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 1116998268758032448) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269854716100) (lf 891800691847462932) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3244303)) (node (node (lf 10403111059) (lf 7822284270745919422504) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220062870) (lf 76973665845260) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690034719) (lf 7453340372176197894166) (lf 53332690034719) (lf 53332690034719)) (lf 3359063)) (node (node (lf 1318945) (lf 1116987273641672748) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 7010483398720960593928) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 7453232293481722200100) (lf 66527500755045) (lf 66527500755045)) (lf 11274616839)) (node (node (lf 2751782949) (lf 1116991671688265780) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 792710503452540940) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 7969903271426765963326) (lf 974965) (lf 974965)) (lf 1008918476045942860))) (node (node (node (lf 1155211) (lf 954848888547131420) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 13691027532) (lf 106114751783085) (lf 106114751783085)) (node (lf 8191327264458147414166) (lf 909820588183601172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211559)) (node (node (lf 117659959222406) (lf 963862685945610280) (lf 117659959222406) (lf 117659959222406)) (node (lf 991273) (lf 107760394567748) (lf 991273) (lf 991273)) (node (lf 123709890961569) (lf 999881586957221910) (lf 123709890961569) (lf 123709890961569)) (lf 3359079)) (node (node (lf 2885984291) (lf 954862082686664756) (lf 2885984291) (lf 2885984291)) (node (lf 116561454579844) (lf 7231871349203642138632) (lf 116561454579844) (lf 116561454579844)) (node (lf 136905372803241) (lf 909817290051633188) (lf 136905372803241) (lf 136905372803241)) (lf 94564711235595)) (node (node (lf 128104447402149) (lf 7896125297933001785398) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465227) (lf 675616915288408076) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 1044953867785797712) (lf 1859795) (lf 1859795)) (lf 123154631229530)))) (node (node (node (node (lf 1204359) (lf 136348770959460) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 131953610063926) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 7453232280287582666764) (lf 7583965261) (lf 7583965261)) (lf 16577781975)) (node (node (lf 1187979) (lf 9150666010240467468316) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 1117010363385938006) (lf 12148170915) (lf 12148170915)) (node (lf 8120967257) (lf 127550328799252) (lf 8120967257) (lf 8120967257)) (lf 3506485)) (node (node (lf 85232590831888008332066826) (lf 8264952087519248678956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 792708304429285384) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616103) (lf 909811792493494298) (lf 61029942616103) (lf 61029942616103)) (lf 3416479)) (node (node (lf 99517145063587) (lf 918833286741590068) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047094343) (lf 7453367386077380771848) (lf 7047094343) (lf 7047094343)) (node (lf 16175177933) (lf 8191327237512327004198) (lf 16175177933) (lf 16175177933)) (lf 12080701492))) (node (node (node (lf 11074084997) (lf 92369446043676) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 1117024657037197370) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623764) (lf 747682203089190932) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3195139)) (node (node (lf 3288604689) (lf 810740298614734888) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 131956428636256) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 7231862349700968775702) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3375437)) (node (node (lf 87971467575436) (lf 94564040261676) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115624206496) (lf 7231799291609604079624) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805726941383) (lf 7969849211738563002400) (lf 135805726941383) (lf 135805726941383)) (lf 1008892087766876188)) (node (node (lf 100616656707747) (lf 8486466143189543338036) (lf 100616656707747) (lf 100616656707747)) (node (lf 12101532535097922191368) (lf 999873890375827464) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 62129856913457) (lf 972874282441506864) (lf 62129856913457) (lf 62129856913457)) (lf 1116992772475125814))) (node (node (node (lf 335881) (lf 8486313007608072929308) (lf 335881) (lf 335881)) (node (lf 16040468655) (lf 136352327729216) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 765702099425329172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227925)) (node (node (lf 945853788618670227) (lf 864783494143279144) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8120623157) (lf 134703730999316) (lf 8120623157) (lf 8120623157)) (node (lf 15034212566) (lf 8560145016600784257046) (lf 15034212566) (lf 15034212566)) (lf 3391835)) (node (node (lf 6510092321) (lf 1080958476085919788) (lf 6510092321) (lf 6510092321)) (node (lf 8338874188302428700867) (lf 8191075019440519381000) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121032807) (lf 7231889378995314442276) (lf 8121032807) (lf 8121032807)) (lf 810742500255236140)) (node (node (lf 57727649128487) (lf 9150666023434607001652) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495237412451287052) (lf 909804095509004300) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1007715) (lf 891820483728162884) (lf 1007715) (lf 1007715)) (lf 963886877818667092))) (node (node (node (lf 1155085) (lf 1116978477548388380) (lf 1155085) (lf 1155085)) (node (lf 106114751766697) (lf 136353133035596) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798001593970114710) (lf 972874282441244692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326247)) (node (node (lf 2214780937) (lf 8855446054063609479208) (lf 2214780937) (lf 2214780937)) (node (lf 34638576050203) (lf 5682227753418909384712) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 8781650060673777647638) (lf 1859683) (lf 1859683)) (lf 3408241)) (node (node (lf 12013838499) (lf 98962757861428) (lf 12013838499) (lf 12013838499)) (node (lf 6912925767) (lf 7969741112153366380552) (lf 6912925767) (lf 6912925767)) (node (lf 1117024664621465768) (lf 7453277330577507614758) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 1116987274916986924)) (node (node (lf 97318121808009) (lf 8855355989767643299894) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302214727) (lf 6272586616372495335436) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 8781695132953935151192) (lf 991349) (lf 991349)) (lf 136348770959450)))) (node (node (node (node (lf 1335435) (lf 1117019160485757030) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 954875276826345530) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 7969786150348663422988) (lf 5839167571) (lf 5839167571)) (lf 13872496543863466164312)) (node (node (lf 1433739) (lf 774711498777133096) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 6051225692985136201750) (lf 123709622509781) (lf 123709622509781)) (lf 3359035)) (node (node (lf 10403070090) (lf 9150395803058917769260) (lf 10403070090) (lf 10403070090)) (node (lf 106115691372719) (lf 909801896485748744) (lf 106115691372719) (lf 106115691372719)) (node (lf 108203214755541699262988326) (lf 6125057710773940551712) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539325)) (node (node (lf 99517413499013) (lf 112162266251316) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047012361) (lf 8560172030501967134728) (lf 7047012361) (lf 7047012361)) (node (lf 62129856897103) (lf 7453340383171314171946) (lf 62129856897103) (lf 62129856897103)) (lf 918834388870463542))) (node (node (node (lf 13221798021) (lf 7822194192156302082076) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 954868680830386240) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237843) (lf 891797393312530452) (lf 121510599237843) (lf 121510599237843)) (lf 3482023)) (node (node (lf 10805715085) (lf 98967321215016) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 15435874404) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 8560036930209727168534) (lf 15101304989) (lf 15101304989)) (lf 3539277)) (node (node (lf 120957017759884) (lf 11543199788) (lf 120957017759884) (lf 120957017759884)) (node (lf 1597507) (lf 7969669054559328321544) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 7453376406470775062560) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1116978478823964700)) (node (node (lf 127005875298467) (lf 98962758123572) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500821782538) (lf 8560289124092278980616) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1657386792662138928) (lf 8781623053369664536624) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 136348770959418))) (node (node (node (lf 756683911430455428) (lf 7527091322972686172188) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12819226791) (lf 9150539935839179931724) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881943) (lf 891802890870751252) (lf 122610110881943) (lf 122610110881943)) (lf 3375389)) (node (node (lf 5704687637) (lf 7822338313941447966760) (lf 5704687637) (lf 5704687637)) (node (lf 991287) (lf 134705744510996) (lf 991287) (lf 991287)) (node (lf 1843297) (lf 7969876227838769135638) (lf 1843297) (lf 1843297)) (lf 3473761)) (node (node (lf 123708011454621) (lf 7822239241346715402292) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778626117) (lf 7231862342004387381256) (lf 6778626117) (lf 6778626117)) (node (lf 8121032805) (lf 7453277329477995986980) (lf 8121032805) (lf 8121032805)) (lf 918828887084204043)) (node (node (lf 3288670245) (lf 7822284278442500816950) (lf 3288670245) (lf 3288670245)) (node (lf 130305886822541) (lf 1044912086343385100) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395718072385586) (lf 1044942872669454404) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 116554944118795))) (node (node (node (lf 81000834017446539126980612) (lf 7896161312436369653788) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 9150593983432754987092) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973401685) (lf 909834881834975252) (lf 5973401685) (lf 5973401685)) (lf 3260715)) (node (node (lf 2214764553) (lf 1116985074618499112) (lf 2214764553) (lf 2214764553)) (node (lf 4094124085) (lf 6272523563778688778248) (lf 4094124085) (lf 4094124085)) (node (lf 1892579) (lf 7010483408616565243930) (lf 1892579) (lf 1892579)) (lf 3506545)) (node (node (lf 15235080355) (lf 7527136372163099492404) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 7231916385199915925512) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040878283) (lf 7969849215037097885734) (lf 16040878283) (lf 16040878283)) (lf 819754097556504628)) (node (node (lf 792726454291169416) (lf 954863183272247350) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731143) (lf 7453178237092054122508) (lf 7449731143) (lf 7449731143)) (lf 2040053) (lf 1138778))))))
set_option maxRecDepth 524288 in
private def p22089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x363233ac0bf00de02340458e0502c90c76064801105ee01ac120806f0422197433d81210e22022c3458ed4800301fc0008d0f063a35da329c04d01d10c766cd824b00d205c417b82110cf61c443508147063a0ac47708ec8863b013432980e90242032432e400180fe000433a831d0d47349c0808c6e8ceb09040358171063a01743518bff1a0a086c106867b0e221a2c0e98674994b3294092812317ad3296606812918a119d612086748d4705c4035804704820bdc108867d0e0619c41588eea8ceb02dc19882668cdb086c10c8c108cbb01ac0a382f71d6e0452329c3391c4900061208d751a1201ac0a382f7063a349405b805d182e086c092820f0d021b6c324865d00011046742867a863b01340748011009a38ba03fc6a300fe333c07a8c7880ff01fc6878d771b363324034814705ee092c0b882b70422033633d87110d420c7203fc2411d5a03346528d0d198630640348147056e01fc6ac826b01f2349a135c0371c3101fe057804702da073410f8031035e19d433686db0e1e194c3248689012a01fc13584111b493296120806b02e23bb476f8ca4800301ec00081149ddb05c4035804704820adc77782b702e201ac023824105ee3bb41084eef97fe086c1068eed9dda19f2066c2411aea342465c8c1700d6051c17b80cd0436083c34086db0cba04540948c689ddb1c0c3388eea9dbf0bdc108867d0e0619c402382411dbe3bae0e98e709dd3009c0d34ee7802e00941c24e9b80d601bc108820f02de085c74d8d4e9dcb03cc6344edd89da05921c5c05107153ade108865b9d6e196a351cedd1dca3b7c3518b7301f632e2353c6db0d4d1a8e77186a3170603ec66446a3865a1a8c66180fb16f91a8e1258047028e3b243518e709dc7074c7714ee5971e03ec66746a38ce21c0c3514ee383b22e0a770c32d065e34a276fc2b1056632e276ecb4901f6329235ac6a90d693b6e012801106dd017e01b805e9cfb39f41084ed1808e3b42328c65101293b6601a8e1880cb00e40fe80649daf13b42394ed5842e099a347c68f01293b4e1228e708d671c443594ed1856206d2140c28101513b3e06381649d9b0304765c04f04a602a2352c02b00fd0c6604a86510de21a9419683188cab195404a464b8c9602520d4c1a903613b2617b83169d8f0cc4136468f8d1e06ca762c6f10d493b0e12a83289d8311842a44ebd828e01a475e4ebf82ea08d275ec317022a1a9c36d865c9d77193404a44b78846132c25b4e67809e399a75cc2550649082e035820a9d6f1bc433f4eb5841a01ec759c6810db61922758c06f018208a474d4eaf84a60702320c6410d95399e1298e668daf1c5c36b47078e121c1a71bc65301291b1638b86c48cf319e471b82669d5b00d405e8e169d5700dc0304ea9881a1362747c0bd1d1d39f604a8e7d0cf53a9e38786789c7f00dc71f4ea582e2146c0da4ea38e0619c234fc7210d3d3a8633d8e8504d5191638886449d3f39b41354e9d82f2143238cc7190c613a6e01d808a80bb013401a805c9d3301ac02381711d1608343378e978e2219ea347c68f0ce13a560af833c9d27011c7454e9186be38a202ec0bd00b93a3e037803501153a3601a813c8c9f193c04a46ad8e061ab2745c17103613a2601a804d00b939d60258e749c1f00dc7074e8780f6099c3228e858e221a2a347c7030c9d18ee31d868e9d071bc432d4e818666099a73fc70f0cd9016e025805a8cb31c4432c4e7d8e22193273dc2551cf30cd4192411b80e2046a73bc0b71cdd39d601a805c9ce718ec33a41a98cea025431d86528343068400981a8823f01c408f4e7182e206ba08fc0cf023d39be1338e6d812a1a24387864a9cd7026c1944e69809e097c733c1730381018602580608df7013c12f8173038518fe31f86fa9ccb01c408f4e49881213c2312c601094218920bfc17d02fe17d2386c4c51c911906320870c9cc7180431a4e61822204b272fc61f0bee18f438247158c061c52389c7130c61395672c84e488af18341bb84568e2b0a5415544e98c6213a472a87149cbb18547294e5b89ce396636e863d8c7a1c543184e578bfe109425084489cab1c5c36e4e538bfe1892331c6630d8f1c243634e518bfe15a430886228dab1c8436a4e4f818e0a22726c15f09e91b3e36187210d9d1a4e38486929c970a1c13a80a89c93056c041813a9c8f178c7054e4584b60852721c5fb08f6107c21a446588ce119406b4e418976059271fc04b03f6018271ec4bd02c911d61a684748553180c1544e3b9c762ed41cb8ba49c7738cc5dc839b174538e63368e378e1e1a2271ac09d02c938ce1d68395175138c602883850c2e0e0a717c0c300b938b61c285238a4614b42fa4e2b814202940144e298bf2144c0bcc6310dd21c2438c417782ee05e42fa4e2780a2100c1c14e258186058a711c40d0151388625e83e69c3f18443134e1d87de107270dc0c302c938660618e178096017270ac4bd07d5384e2cd86348c5317fc3144e118af215cc308862480bf012c06281f700bd383e02581fb00bd383612b85b088eb01d420183c888df11d42f5846e9c17131431a4e0982f60852703c7050dcf1c5c37345e58bca38162cd8e03897a18d2700c427085200a26ffc17b04b207226fec62b0996108c25a4dfb890210546fc461f8bee187a532c417083629926fcc3770769) (ReplayFast.packedGroup 6 0x644335867c8003000415780ff000e36c46878d9b048e0bdc0a38171019a084208bc129041d001e20980ff00020abc388859f1b3e349c08a800702122df2003cc191a4e0cc468681250e363564057814700d22ba457582c70a32049419881d3015e08fc00180071d7a0bd40a3806903661a3c33786731cfe191432c86690d1201f408b81590dea133420c810b1ca9146628a810b1b4e38fc6d485170a3236ac6d1840b0cfd0b1e0e98331047e011c0d786731ce639fc3348e370d12056416386f48e3708fc0e680af0062087c380471181fe074c00080ff0b3e104c60c82af0e220c5238bc6bd0cf11c4606187098e123564387c0371c2d1c26057823f006205b410f81af0cde39fc322868900f6099c090832b1c49167e07f823f0826000415781710b3e2ffc10d87090419167e0b8823f0b3e1c2633e8ea303a606ba350cea30cb5167e108820d05ee086c610441381fe3ab42098db10b3e343a209cead08260c5618a8b7c8cff11840a6441381fe3ab40008413171e19c60818c7888270abc7718171047e196c3378e9704220bdc5a482cf82063102163c4131b49083e065865c822b0b1c2f682ce81ff00041578d091afa35d46bb82f7048e03fc60b821b041e19fc762832d0ce103fe6be8d751aee00041578ead16e603fc6348d0905ee051c08a80bf048e058c74d832b062f19fc7628316822b34240658ee5197202cc0218147048e0bdc0348121022a19643508ebb01d60fb401281051b0e13741fe83991b2503a611e80e88e070054774470180ce3a1a0d4c04703511a3e023868e8dfb0144716465d848e197237ac2411d8d1bce0248ea48de3152c71d46ef898a38f2375c4c31c811a9603386a48dd3091474c46e3875e38ca25cc62b097112d631584b48a1f17e428745118bf2144208ac069022906be02381ae841b01ac106411780d2045a08cc069023101ee033807a86f301241bc41b5808e06d20d8c047036106ce02381b2877b01b41de43bf80da0efa03ec06700f90a9e2fe82a6887317ec21c443d8bf610f221dc5fb087510de2fd8436842301ac10843c180da0f0217cc62d05f10bee31682fa886b17ec21a420f80d6083a289c5f90a25142e2fc850a8a1b17e428646ab8e121ba2330c7170cc1002e381800a8cd71c0c33546578e06195a325c70f0c951a6635586988d0f1aac34346678d56199a370c6e30dc11b4e37186d28d971b8c36546bd8dc61af2358c6e30d61199637186648d771bf435d46db8dfa1baa36cc7210ddd1aa635486f48d831aa4360469d8db61bca340c6f10db119ee378869c8cd31bc433446378e2218da318c71f0c6119e638e86308c731c6c31845df8e02177a005c639001518de31b800a8ce30bdc0a38247062d196e0238ed28c9b02f401a805a8c93013c75744b78c5612da313c4c31cad189630986248c4701cc722444f8bfe387a1e4c0750791024e0378092811f01bc04741c1809e07020e4c04f0391071602781c48387013c0e141c7809e071a10ac073042911360398e0888931804224438580a20e12077c04d01dd018e0258062811b01bc046408b80de022a048c06f012103b602680ec81d70134075444b8c02113a223c60108950e263008446870f180422642ab8c060aaa156c60305590e0e2ff862286eb17fc313411d80e2047218ec051070d05360288388820b01441c14095869a389a03fc0391c3101760278dfe800301fc0008d7d1b6234446cf823f00d205c404a8d33016e0174610821b03a60ccc074405d812a34cc02e8109171d03a633c820c812b367c0b88d1100d236c411f8c79012a3084057821b005e04a475a409598f234440748b8f1b62367c02680ef012a05246e8845f020a373a04ac02d03aa02cc065817100d208fc02381051b9e118422f8dc7012a3742074c0bf1d11000603f8001029a3324074831c862b040c637409587fa02540d4864d0e2218dc1ba800a81d30904026806b0cb631046848b4917fe00b402381710166075410d820d0cfa19ec34087030e221b6c338868b0c9239c4133807b01b20c5407480251b19196e0358241028e0bdc32d8171042219f43818cce8cb701ac60b8c690436032c094820f0cb604520a6c001029a33266878d770b3f366c03482f7049605c42cf414d800201fc0a6831d863a2df2649c50500512b8e2c98634863b013463780ef063a04146d3431d88c2368c1cc8da4829b000403f814d0639167e108867d0e062b8a18eccc9063a2d240848d04863b013418e824100d605c417b82110cf61c44326867d0e0619c431c8147008e032c32e812316a602cc0ea802d012a3a2c00583ed0a2a0cfc1ba83851a7d0c76120806b02e20bdc108867b0e221a2c326867d0e0619c40a38047009a2c7c62880b303aa0cc404a8e8b1d8e0fb428a85b30b3e324c2d8809b063a03a2664cb7301ff349407f8c68829b000403f814d1991333e1208ae38ce2011c1588ee31ce105360b8806b0482013407480ef0046004401280c901a2333c5718b49188202cc0ea802d029a363410682ab042e08640d38d06829b053468d846708be34541ce8d189b1b05c4023806b0cfa19ec38187110c7219c4326800b1d1602541ba851507da0e1468a4ccf817e01bc32e8121011a022c0b2859b097a18d42f1858c9993000403f8b73009a03bc63486a1820a363c2308d870732)) (q (ReplayFast.packedGroup 6 0x83e2ca8634832701bc05f80a881ff13fc2c340e9897e04fa071c0350119032e0678652815b033c08e40658b360fa202ac2550e120a2a005c0d50239001e0628064800706840d182970555000600080031aea0c543518da5000e02c43528c18800f017c6ac816d008e34346d281cf18de017c6ac8069019600cc152807f1b421a9460c812907a601f432386570cd6002c07480e28007000c02a8006806309140b882f7056e1072003c007000602b40558e75041d001e00180ab01fe091400080311692310402f80068063000473d8003000203fc17a80b1048a064c02f80311822073c6644031800203fc0c98031024204d432e403196e63892001c0310a62000a29bc507192514c6084859e859f14c429b85f48063000c167800101fe00c400146598982398a018ce7b048a31e43384003800600c41074317898618d2107c67b16a500c600080ff006234140808c408063017c06282451cea3294107803118c20404691420f97ae04046064193848a05c45c78c7505ee051c15882eb062d000e00080c701fe05c402382f500062d2458f80f5020e2cec5d6804d0cfa048410783350326196233ec0c71dba058c5d7833502920fcc2ef8b8e8007000407f80c7048a017c0018c41000f341c01981cf000e1bd403f821717fe00d4747813515d2023a001c00100be03fc063871b0cfa000c19a86588cfb305c000465d800219340e5803500be031c07f824502e22ecc065865d1aca00cc33e808f00fe2ba62c983e08e37017c0638c1715d2000e1228cc919721c6c61080031ac91c6e0b881cf0e35305e0638e7485eb031c1228bab1a2e324402f8d6f0066073c00386f5042e308c03f8e8f006a0bd409a808f1b9a0f8412a83350b2e0a3208bc351069e17d207fc11701fd177e035824705ee39f208bcc69022e040469241178002017c6a78c691a1205bc06286a5182e045c6be83350bbd31e60ec8cc2976705c45d98c78815b333c05680b91845333e60680b11a8533266618c7918421bd46b24cc382e22eca107cb8f041e2c7a65cc1cf18c12dce5b98e8e98eb05c45c78bb385ee0ac420ec41d042119f60b88217041a19f4751865b0562001c6b24ba188160e125b1c29505512b36204838a8e37304408b8c608dd304d431a43218b2616320c9c335159a0954122806f0e3602a45b183ed039e0c840a48baf032610245d98ba10a361ba474982170cee0a3435485b30b410c86122817100d6011c3278ea30641314612b85c3051530760e5805a97070ac432d4b7d809a02a25b9c2770c990c5e18b821095d7130431a471b866a09540608eb1007608a438d4ae9866a058a11bc599046d2b5e2d8872189fe163238fc0c51c2d1bd601786f48e3b169c054471b811e0a3409a87098b2e18d2352c0c51ce90bd60b78247019600cc32e82f5000d00060008d0f0d4a2e0c0818c748d4b1a9475687088d4b366c7568c1d0d4a34a40808c748d4b35dc12286a51c311c4628a83848e1330740588db48deb087400346a5806e31d46af8003825200c2000c00300020c543518ed91832030c0e986a519861c2406182af0da7194c0088e168d4b03d463746a1881a03321adc2c3057617d20c9c2631c4503a61ad819280f716442c64001800608fc03581710002086c057820d0cfa3a8c0e980e905b2196a000c00300f62ffc0e986a1000204247568b488d4302fc62081031cea2d2203dc07b0d4204045eb46a180f63ab4084867b82022c7a339c67b0ce500c610e803085f30a4c17c467f89821122001cd09000635d233ac467020919b61a2836a8cd3009c1b6400180023412321c5ff0c69033613185b080f7000c0e98001819a00040018171047a19a410d807b1d4e083203dc6430166086c01586a500f6104c094841719210c860d782af064119a60818bd68bbf05a42ef8162819b0004066859f82063142066c0010006040c05f80b315ae1a84630803b0cea04d431a822f18fe0e946484001800605c411e806b00020334606821b015e19a2066c59f015602bc584870f182203345eb459f82e208f4035859f0cda2c222cfc0c30e1e167a336c21b0cd1167e0b8823d0b3e19b433f400180023ab45a946a182e208f410c81910cff083416c841d8d4219f2000c00101763b645d54001817e000403780031db22c7c0668b63007619fc10b808f01ea2cec02683cb008e08f40358bab0dea0abc32d86771ce639fc36086890e222ecc2dc83f504da1b4c20e471184c602a41f6840d1c6e05245d746f582b2194a369c4df065605a233fc171047a01ac334c20d01d219f475182d9035d19660b485df897e04f22cfc06b032203a410d8c10882708f4750820c82b3008c06882ab034d000e00181590825146636985de82b3079c0ef8d911c7e353a001c1591a4a000c0848b728007056469280b71d5a305c0928333043608f40358701000603a2266c595046900c6018816f00f63acc10642f5842e0484747419180d608640b780e882b308f40ac8c17043602bc0c884130396030c6348129005e01ec3218ea7041a05bc6a7803700b5064660b81911a9e31a413582f4832302bc10d823d00d600c40b7820d01d219f433582e10321104e0f28b7286930d2c1a485f4845f00ec11783df011d0bd60818b72858f052432541599d5a03fe5b9810318d1033611e82190066001e0b782a5041a) (q (ReplayFast.packedGroup 6 0x1bd2288c5db0862144235dc30f0d751cd631981388d7701e41ecc6390d760f62399c61b08d91cae084810d09d51ca62cd808904691c8603a80730e411be62b983828ccf1aac37c42b780de01cc13b8199046103c63e087bb056e03c43bd87390e82199c0908d250ffe044439487271ca51ca6038806f1a9e01e4252874b09de13b43948097001e385c03a802100e601c46b2800106de1f2c07287a88e4f028404f807500e617a43088c9e896b037436640f1856e1ce43dd80f10eee1cfc25a84bd0b2630e225acd25013e01bc03887d500f212d43fb472385aa1e5225ac11117c60acc1948bf8856f03c441487bb1a4a01bc010800f0cce1c9c15b8c9d0e561c6c23c880906d61c8c3ee87ef0f9e10841ae84350e6a1b0c36a84b5079e2fbc15a8d848e4734943dd8667056e3274010800f10120dac39183010eca1cec3b047238e5634943dd86670e4e0adc64e871b101211e431687230e651cee20a835d0e6f361415a8cdc8e671f2420a84e50dba18f457082b515cd1cc60c585128e571dfc39382b7193a18b43b387e50fae0c0424787238bf601bc0388d591cb50ade393877f0cce1eec69282b70c4a1d6439942b78e4e1dfc31682b70e461cdc39983010e3611e439885fb1caa01d40378021001e106c20a873b0e56165c1b783e4856f199c3dd8d25013e025c0b28329056d1d6605080710fc613543ac473597d60ad460a47278efe1eec69280970042003c3e687ed0e4e1fbc39a87e30c4a1f6c0b2836f0fe6055406e836118991c9e333807500e201cc0008383012e003c25981650e961c8c39382ad067a07e4001474b80e201bc6a78cfd056a1d2c61347ed9a8618cc3bf87cd0706027c03a80730b161fb42e18c068fdb028404f807500e62b5a3e6c6130fd91ea6037807117de1f342598b29194e0e94650477f8efe1ea25f7cca917de0f345f54ca9879e0f4466e47a98f521eea404c4c51ac91ea622886671a4a028404f832909b61ea2333c09f003e072433387b38c220e0a3d4c07300e21ca43d282f701ca331a3d2ccd5056a36023bfc7ff099620223acc1110e5332a415a8d0a8ccf027c00f81c10ada0722098c28b06790486251871a81e334943ac81211a4e0b7c39487a90efe1e9418085f70c5a01bc03881110c62199c3d9879f00f22f8c09880f1025d1ece25e8d648eff12ec30082e90efe18d46b783010c5a16442c987ad0f661e7c2ad8e909adf061c1564d6580ea01bc010800f0b2630126afc3630a15353e5f182b517e9349e39c82df0f51137e365843482431d640908d2505be137a3d0c4c507cd137e26f83010bee18b43948c9d1a4e1e8433c86cb0dc201bc0388d4f1ab3053c09b4d4f80ea01bc2758d43098a1e7c3d284211a7e10d41e983cd01ea2fb26a1c06f00e204f264ec06f00e204b6261813c82431d6418085f70c5a349416f86310cce1e94088812109be025c038816502aa04b407a8c9c993f16342c785910b61301e19483388eb30b7c3ac4c0586de0fa215bcc05180e0bdc15b46958db61a52624c06f00e609fc625473980de01c46a1467b897619ea393c727042e003c00f8071034e1ce40c78c3519f203c464f478d988a04945e442b780de01c415b8c068e9704ac64e47458e8a06240c7874a8e8b1d140c5878c987301d403783e6980b01cc61c8c05024a04a46244c05987201bc0398bcd024630126a1c4bf02be04ea69fc48f1a67108421b4d179a2e037406d87869a2f1c9c06f87308d9b107c23f84368d331a643664cff80de01c409b42b799fa0adc6138c9d02562f8a290c5210be933f6037807119f630dc0958bf48c7f18e431f85bc9897166411a4c3b8c721b6c2854c3980de01cc0388bf719fa04ac61c47c78f760c4c3e34c0780de01c461d8d17189604a46034c3b987633fa694c05f0679349e3d0848d0f51349600e86528c83190421b465f8cbe1c62691cae90869346e2fb861f0e0a3466373863d0bae143261dcc3b02562fe268bc123024a2f4268ac25902f6070a688c25302e607ac0e14d0f807a023a46fc8e906be237a0c0c181030617d2270c6d70dba139a268c4e109a13436205814c844b09441128d0982ea08525c3cd09170e07646bd4d0983ce074c0f28b789a0f12fc33dc49f0cf534161e783cd17a51c2e2df863f0e15337e2c785930791333e05f8bd8999312cc1de4cc3875e0e9466f4cbb8a76072265cc07304b602a2652c4751927164c2c440d581aa399263cc03f005131d613e859b010a08d2208c23d04ce1044105420d847a05bc10c820c98df029c04e8c698386004c02d4c618b7209b222ec45d081205325b9c40316e531061168c238182023a610c40d1c193066182897c982f25f4185893e98230acc65d4c0d89f214325ffc6d90dc92ece2f682aa975f12ec31a4bad89760e22330c6610db92e3e2c8863496e70d341c24b538bd6394a1b8c59b06d30da400a8370969318e459dc63f0b812ba636586788e37184c72947098d760f5237ac6c50dce142c2ed84348d4b186c23b46a38c360b2a2e4c2850b9119f621284468cf7109422446718c0618d2335c15f0675197e36384368cbb0a1419e42818cce18c2138c271050105760ae80a88caf1afc34382208c8f122430f459f8afa18d2298c27f0679107634f865e883309fc2e542f580da019c17a431584ee0ce217ac41907a9) (ReplayFast.packedGroup 6 0xc3443c446d8c2611b221dc43b0ffb1b2c37647f18d9610ea3f3c4f90a9a30ea3efc41b1add1f6637b85bc8fa3059419e47998c2214fa3bcc3830c52184c25446f1885a17d2371c6f10dc51dd621680e70d491dc601f836e8edf101c2e5476b8c3e18244dd476986c2390a3b1c1050a911d8617f830d10e11d7e42c830312f11d76382861e8d7f1afc4b583031091170620d85c08e5f106c5a4471784fe0ce2384c55d112d1c0617f830d10dd1bce17f830d060a21b236ac9770606215235fc30905fa211a16dc2db12d1177e0a385de8d7b02bc38046b981763182268c3f309a11ade05b8e808d0b0c0c7304683873e2d1a08cc1490231195e30087608493092437943bd87de0ef21f5c4c507d512e62a68c0c889b098465d43d78a4a361a1eac4a115cd0bd612c844c825f1644097880f0f321a0c033806d00d6165435e87708443103412e80a8825f04bc3cc868300da019c035859507aa12e431587690fe20bd40c7836304421a141eb42f587aa1654033806b0ed21fc43ec818f0cae0bd2342c6870d7d0f562ca84c900d201b4185868507aa1ada342c6850b2a1a0c036806707ae0bd41b1876289731e642fe87170f321a0c033806d0ebd0bd603680670d060f5c1ac82f50ed618cc3ba844a87ab1b5425c8768825f1e6409786830bfa01b403385950d721cbc31c83d50e111cbe182830b0eb91ae631587fc87ab105c341412f8f3204bc3b5868305ea1afc34385950ef20c2c033806b0ef20f5440c412f8f3218cc09784f087ab063c110412f8d061dd4097847900da019c20b835d07aa1ae436388828d0b16543b7412f8c6601a4033806b0b2a1d8c3ef830b031e0884342866509e6053c0af812f0e5d1dd623c868300da019c252849f0fa216542ae841706be0f5435c87070d56142c28985d3031e187c3ba47d180da019c40a87e7082e158c30483d50c3e1c1c35c476b8d0601b4033806b0b2a1dac40086bd8616063c11086bd0d091d7e20b83d48eb3057c3ac468390321a0c2c985910fa11b3606f86cc8d071a0c2ca85930ebd1a0e2ae85fd00ce01ac0c7830b04421a0c34386ab0a1a175c31846bd8d7a0d7c1eb4db58ada1eca6d8c35f0a1536ae2f8854499bf337c2c44da98be60b326d3c1eb1ccd36960b681cf035d06d60b881b49b4712ec224460d8c1a18245644b0d820e2c326d0c55d0aaa158c55e4d0387323592378cbfd0de11b8e5fe8bb90dc62ef25fecd0317f9367e2b2856311fd29ce1af8a729b3705b412581ae81c702f407145038a0600a21dec341079a0ef26c9c5291741364612582b10d1d018e06180629b1f101426c4d8d8b2614141e2858699cf339c6c68839031a21026c6c18903162152673c82b1066063c4164289818e058c0b48289051e12fc6734d8b82e607226c3c5e90bc617bc0f9817f04a6070a6c0c03d011530ce59180fb186535f623f84851af7122453f4d778072385a3ebc0c50fad1f2e28d87ca9a9f01346a78393073233725dbc38d176d35d62108434981705b46054d6f9cb213aa6b2cd65074a0eac6f24d659bae0ec46ed436b8036003425d836a9ab308fc3474d4f809a012c59b8d27871a2cf25a3c397168d342e2f985ed08ed340e1ce8399073e37ba67ec171035133be1228e9286d712f41b54ce78b3218d2605c1cd0fa92eae5d583d116152ff65fe83af076237a25fecde3076637925a3c39117312c463018e0a8a8f17142bc45438a8e17a42a14af995f2340c0948c0a95f304ac0918bfc87d7166c04483ea95ef2bdc5888af3024a2c3a57bcaf715f204a45a34af78256048c57b4c29831e144a3d3cc290f4d3356152850e995313e428547ed87320e9460a8d828fcb1fb4028804d00961f9460a8beb020632a41c68cc781ea2ce2654c04d009603d459b4beb80a22fac653c399074a31f25f5c05100962d0658e838d16351ffe026804b0ffd1f963f287ed014a128426d8beb009a012c1cc8b4101ea2c92650c399020603ec6174c2988361ec2613c39919b1305600d800d06dd2fe61cc8397177d2fae028804d00962e9c07d8ce697c7184c1c1488381be10f23f2c7e50fda0144025888317760e646f347e58fda220c729804d00a211bc30a87e5075e114a3f2c7a3072a1f92595c6150fb52b9e3098051009a10942394ae182ca314a229c051009a012c5dd8b4108a62e9a441c0a50e36136a3f7c0fd16551fb63f787ec8fff1fcc3ff8101101303e458647ff809a1fcc02587f7965603d458847f38212040c07d8c288fdf029426c47ed8096013467780fb176d1f96028804f009a339c15a8d8a8edb18541c14755801a00642cd81a68e931d243aa8189031a1db23f1c27f03451f763ee82d505ba1d0a3eec74705ca1df23edc04f009a0a541664519809e14640f281e11a991466027804b16da077c5ac44578c1a146422b47d783fa018a3eac23f03511f3e23080ea8f9b05b43e5c24d03611f2601c80608f7738ac1c247a989fe163a3c5c34707911e160bf81c0823312cc08c414b808a052c71b477f88560d561aa85f4836b09140da477b8c06384a396c72d01b6037c441472d90aa03744d347258ef61c9406f872c8ef7037406d87848e931dec3a481890f151dee0c7818b0e851d9e02680eb003a02a23b2c6070c3d1d86212861b0be91d6625f84f28e970d7c2af850a8e83122c2ae873b86c2)))) (q (q (ReplayFast.packedGroup 6 0x1ac11e82191cdd21ee2ca8efe82af22440ab887a9ebb05ec12c81c09eb7033c0754f5988060d341c544e588020fd42724f578802168a7aacead03fd3d4e2cc823289cf132c2734f51807e069a7a7c50106fe151268dc5f91a36174c2e88e9c9e9b17cc2f684708ccf164c32145bd882e0d7c2de86670a1519ce1588d190ce60bc27a5c1bd0229150627f85409e931dbc2d385869e8f169c2c44f4580ba08027a1c03f18353d063168155060635ba79fc17f0389060e10a81830b0d3cf636286ae95d7165c5754cf385aa1e8a3fdc7fb0fc9114e3fd84530fca12ba229c7fb0fca3cf43fd80a509b6201c0268453090a03ec6794f3d8f120ba43f444b7822212da17dc29305fe0bea79dc3931bbd32f615982b119793ce673087909e6f038421e47db8c361f6a6cdc5f10bd20b326b0c62d1cbd1906320861e8de718643ed46bf8de61afa35cc2430d710dd6309837487cb16446b04065811201921f1c3e50c660f8a68cc2b11b3509f62fc8d1884df09f413780a88947037432f437589460dd2323c6090c8d3c6e0cc82a89ce30a6415546638842037421b86630d0925ae17482ef1161103e207896b09ad356e038806f1ab536ce037807507d111ce073847315cf3c6c23847c381ce0b322d5c3810b562b9a197c7c305c21e5205ec0bd011d0b6e1978db3066634da168c2d11ce20b6a29cc5390be93cd60ad833c9e670a747324f199e32295a77bc42b06ad18363068ef6937b26946ba89bc9e630bbc796c2df11813ca62d48f2d0b9528b6315862d1459367626c84769ac316942c446f18c2e1bc26adc0971ce9307e732813a983701d47944c139826367460f821d1ac1304e6098219043e306a609cc130436356a797c5431dea0252796c25104ae1622795c2510429259e16e82e512cd30ce619810301ea2cfa794c34700513b1e1748ec692730c2c17f89389e4f0c0417f89209e4b09fc11c42f985fe0be2791c35307913c861c38f1f8be60aaa78ec25f03853c6e20483849e3328e41898a18943b0c041838a1c9e2f186477d85f49e2b0d147844f139192233418988dc9e230b346f9c0d30be937ae04d832497f337ac5fc8df29e1f186c3784f0d8b1a16a410a4f09852e0a640144efb85363c22051c04f01463bea785c46308b617d2784c29d005111565a1845517513c1e13081c29e0b105427547fb900e1fec26587ea9e07186c216829d0be92a066fc849115011e8604487a08e671ccc30d8e258be60b2240ccf031c4a2062781ca5705d2263a712c2e31c4937e6548848b157134b620b8df8865f0cb41978d2c970f0b8445f48db91b60b6417588c691b727a416e88da83cf2e1c0f481e703b62db2780c6151df93bfe25f86429dfb0a741644065898a01922efc1710bbd398e20a8e629df7013419281149df3020409d4ef78c0e2a6a731c35d091637723cbce630f2d3ade75b8a4094f7124c53d4ef58c2e150253dc48714f5220e1748882984f33746138b369c9b12fc7264ef38ca611ca778c60b142d3bbe25f863496a72d4c6d1432781360c9a776c5ed1ca53bae1a2831c9dd308143878200958f15445634ee594aa0b8c4ec4ee39d7a0aa23bfc42b0efe0d5a770c2df13cd25760c7895c9dbf057c25f81389db3027426e4ed589861122769c6170bea140e28085029d930d941c34ec785de22fa762c2d513b5206640c89da9d7b065c0ce802885af22fc16b88c89d770b7c50b4eb785c626ba168c9db14ae0b4450c4eb5870215224efc2ed13bd38160c78e04949b293417089c89d670b545004e3d8d621bb2702ce05124137f62628e3c89c3132c0ab84e094c30d8453044e1890a13846fe4eaf9d5e2942758c2e1134d3abe17089d09d4f0b844e14ea581d60b32524c2e114913a8616a8a109d370d843a0805708363a6a3ecc41b0aba1d043ec4e9b8d5e0ee274cc6ed0d620ee2749c7fd0a253a46238847308121362747c2610f093a2e744803d807a04f2744c139027a02fc0474d7d8baa348a540c49b150135ee6bd848b093635f453d4d7b9af612447444d7b9af629e2744c47b15293a1e07581149d0b270c26589ba9d0322bc183889a9367126c24489b29cff03041454e7d812e05a467f49e18c1618244f04e7582d204ea738c2e105d20b544f44e67827204f405f81689cc70b5c3dc4e6185aa1ed272cc54b0f65374624c8dd0889f15b42274e57831e0c2c7144e238c56388a722c1551cb511b6212846c9c83194c23b4e3d8b2e190a451c18f031a228a236c4a108d9177634985dd054d38ee185895c901f0ba440742db85b6263a420c30d06162102719ce070c3d0e6e1d683a70736375a4fcc2d513f110662cc84189c5f063c4a544df89be1bb2716c421083e2a4a713c48b06c210d2572c36115c93896176898e9c4710846914e1f86c61bd2045c0bf011538266058bca98c331843764e05831a22a26ffc615059137460ab8d6e9b9f18641664d238bf6348a366c5fb0cf21b2c3664dcd850a172a6e3c6151b8d0d561a983549b8f15bc1c14d87861e248265dc03b01193186365843c968f12c43994ae995d210f2573c6170a7d223623e888c92f318442a448fb8ace155c47d496b8c2e152244bc6090c16281a441c2df12d10d9e2608367070d21e60af80e890e30bfc50e486f802a069240cc2e114ad205613b8238901f0bb44c4480185fe) (q (ReplayFast.packedGroup 6 0x31a45e5816d00c506be1068bcb035e3e1c5ec420d81860864106805a84330864106c1f5041a2f7a10cc01304be070c1068bdf0a5e14ac5ea8e3917c108365ec807f07462f4a036c06d035d082e5ec83a317bd02ee05d8bd882db030c7078bc903963464751868d0cde3a5c0fe8bcf065a092c0b68e3917c2082c5e6825d00e6030c0258bd91f0e02a2105ce390186383c5e4854b159e2b4c10c820b04d2099c17980bb0c7d06be02580c319722f347078bc900c607f45e7824502da072c0d586d3035e19bc74b820c80db01b45e581f50a5e31ba036c40308120fb402580c318f22f840368ed7179d01b612680c31c1e2f240b681ab008e2f5c0368bdd17b2074c05d85b900fe2f4c68286d3035e19bc33b8ea30d661b0432783bd099e387263cc2631b26102c01080a88da70abc0618bcb056a1b4c5e147d59c2e2bca3e6c39f17bd192e0688df288bb14bc63783848693012c06280a8847b0afc0bdc0f9178505161a48c78828701241f7806d01720e341ca814517a62f6c5ee8007179e05ec0a1864f0c963a8c11e4143828605045e18bc508be3d6a11ec3ef00da38fc5e4845d17aa33f411e8bc688bb117428a852f1c1108f671f8bc907de01b4344823d0f9232ba11ec17b039607d43e68bcb17c20ccc68c8c0b04da2f4428a85b30d410516036839717be0e345e98007179e05ec67e8bc701720fc402481451c6e192c73987d5013a35da0bdc23b047a08fc1218bcd17962f840bd81f51ec91f5667e8bc7028a01b41c68bd3072e2f7c0038bcf007202e41f8868900c238fc0e581f50f9a2f245e58be102da0ccc68c823f0faa09b45e885150b6603327c3c09d071a35dc5e94c699c722f8406182610a5607d46344ed783fa018a74fc7d7179d38e63eb8bcf17b20e5c5ef87cd00c533f61cc838d15e601fc5e947cd8f9a32d61cc8af2995f0e345e941a9808e19540d486b500120f02035c06b19f907360e686a997922f641cb8bdf073238fc57941b19c7206ca002c5b70a2e075c11f816b000a06c433b86a90b4105ae11f804703523a7c0b58171042e188c5e64c1981f62f0a3e6c2430b72072c05d81f503f62f2c5e4851b0f9a0e347518bd30d1a01fc1368333178d2fa6077845f17b60e545ec441382e2383c5e481cd0432104c5ec4be5804a194a209c5b908252d562da8bd88a4f3b5c23b45218a4e148251eca3d17360e646ee4a3d871a0e4c5da487190e20bf460c487190e2263a4bfc97f05d20b8451e497f92fe0bb44ce4a518b3209ec7c34a3594a628d41898a149283284c5288313146524fe4a08931062624fa209c0bb0825071e7c481c68fdf1fbc5aa80fb195d1fbe08687ee843b2f9410e821917d12f965f2821b19693e266c582069aab11ac2fa4cbd997a20fc06f8838997b036c06e8912995b14ec6864c91821203ec6564b799a0a32021e8cb7919220f445ec4b7987a60f345eb4a278bc2179c16645418072016a0f4c5a50a81078e0f18d5503d22d620f1c1e103c62de23d2ccbd0f49215e44280df10ad202606f80dd10b91fde5138a070626291a3f9c7f310121fda72cc0c51aed35161cc838d173d20a667880f91a891e061d18de28eb7027c04b8203105208123abc75b0f020c043ab407b80ea01cc03d447d883e11f421b4e0b8842037421b475b85fe0c2c3ad423780de01cc11b478385da0ba43c147279036157c393428185021a126b2c0eb059533e60378073099920a60cc828c9043087410d8c588e43165439048178b36382a15bc2b701e11c9e40b88290a961c9c41047a980ea01cc3d44c4b8bda17c429f4c45837a0812601c06f00e6312a600c54b073e35923c6c78d186904a66008cf90252311257cc1291805258e57c89629b5701bc03987b78f6e36ac57d8219160136ae10d821d16b9327e2f68daa96f72ecc1c14b5b8142027c03a8073193d20a672c882895ff06f42a285f105911ede57f8b5b043e2dea391c7230f6d205e7c48551102d3e262a587278e4e0e0a7c3c199046516f62ae85bc87af34541eb85889f0b152404a85869f0706ac0ff4e079c0e143a7c0c1bd0ae1254e2a485708973381c25c48f5912a063441b48b5916a27140c589169147228c4a9818911e901f6094807c9eff13e461d4f7d9112037c42d4f7b81be274a208c0bb08213bd62bc8ef49ef31304333427984f208e2040c08104710c5e30083168f0b15243c282b90be905f612f8e69038205f4154478584be1e127bbc601059a3c4432b80ea9eeb17e40bc46f58dea1d726b4cb65073a35a2334c0130cd10116021804500922ce209dc63302753dce25f811c817b18cc11a4035806a02f21f2c4ff07c9389626183869a03169407f4bf58256048c5fa4c478bd6389261fc1bd040130262b7862897f72fec094812318112fee5fd812b1a01258e4b18bd4925724ac5e54c37987a04946264963989e049461f492b986e0494623490d921a258c0c4892a921b06340c5890c920f3dcc47f855d120d3dce2b2856115813dc640b8777031e1e527b7c0a9003e07027b6c0f90212042c59f4f6b8c022eba7b4c02106d93d9e0c082149ecb14ac0e14f63843608f41334f6186960db27afc1810c4530be1cc8c2e9cdf00447374e6d804a00442c9836c901304040a787f310112fde035806917ed10461218e6d0d7105be0b78219082139be012836c9123) (ReplayFast.packedGroup 6 0x2ec28d8c0b0d5100160d780470176032400480cf178a01a406980d102da009471b8e73000a2f4406480cf178a01a400480a7004a19d45ea851b1b21001605d80a70136096c0028bcd17be05c420987cb15e602dc5ea40c98012029c0678bc501a60344012814902822f745e3806d15e602dc5ea839d17b6117c26e40b795a20ef42338bdf0a460e2a004c0cf178a009406481a917aa00240a4867517b9002600e8017019202a40a38bc7199e044c5f08219179e16e41fa8119015600245e880b71796033c5e28069038205aa0a3c11317c206bc0a341c183522f5406480250e21051e0678bc5028203240d48bd5004a1c4405b8bcb008e033c5e2806902da007400b80c9015202ac71b869d03522f540a38bd702262f8408c80d301a20094568806b179a16142d085f516aa11ac5ef852d071506a60898be1003a005c06480a9015602dc5e58047019e2f14034816d0a360ffc0eb8bc7028238dc34e85a2828f00245e8814701ce0ca20a3c14717aa044c5f083fb0232007400b80c9015202ac0048bd1016e2f2c0678bc502da00941c585150382092a0a3c11317c202dc5e5851b0399044e08c801d002e032405480ab00122f4405b8bcb008e033c5e2806901a603440b6802515a208f45eb8241028e082c2fa858106522f3415780e702e2196c3378ea31d2e1acc3278211022606a20a3c009028e2f42120cad101a2034c0048bd1047a2f5c28a82cf039a2f5211ec57f028e17d20e6c119003a005c06480a9015600245e880b71796033c5e2816d07ee07045ee81cd02822f1c0ebccfd199d0736034868f055e2fa20e0c06902921a3c1578328835313fc1e082f306862f5208cc01d019202dc5e580d301a2009456881d717be046437e8bd48233007406480b7179607345e783490231051e16183288233076457940c9816e2f2c0e083ed008e033c5e2806902da04645ea840908062f745eb81490966195435a80c882332f64008809d07321f52064c3ed004a00441e083bf06820f2c1b68bd2801302dc5e58047019e2f14034816d028e00240e080c907da102c20684070caa2f545ee8bd70d6a12cc1a183c0819300240e080cf178a051c05b8bcb00d2034c068816d003a2b440648515059e14845ea8bdf03ae08f45e681190b062f745eb83fd096606a211ec16d02e20bdc67781f18cde077674b821083af075c0ee8bcf06922bca08cc581023217d2064c025001203240e080cf178a02dc5e580d101a6082c0238ad1023217d42c0823c823311a426e40c9801207040678bc500d205b40a380b71796011c01280d101a6082c32a86b503e23a0c0648ad117ba09045eb84b302320bdc5e685810bea0f041a18bd508d60bca120cbc5008e160c11ec5df1799082e568820b17ba0ff41fc8bd517ae0bcc2bf8d548417082c5ea83f117b1082e23382f283e300240e080cf178a051c05b8bcb008e01a406980d102da0094568865103e22f745ec83f107de2f545eb8467059e3d620f8cad107fa2f541678ba0801307045f080cf178a051c05b8bcb008e01a40b681f1041638dc328864f1ce61a04356823d08a209045ea851b06f20024768424188a2033c5e2814708ce11845ee8bdb09a22f6211ec0cf178a01a40b68147016e2f2c023820b1c6e1a74012823d17ba090428d831d17a909060b68f56847b02dc5e58047019e2f14034816d028e082c71b8e73004a2b345ea851b056236446d281cd03b22f245e7805f15e5082e06880cf08020ffc1fd8bdd17aa2f5c2328f5883e307c430b861901dd07c606980d115a213fc2fa41af87ea2f6205bc0d301a22b4405b82c50bea13fc0d741c1816a2f620d7c023038607045ea8bd9035e32d20e0c0cf178a02dc15f8bd1028e03440698ad1058a17d407382af00d205b401280230a6a070c1798f5907162f845eb83ed08122f645ee80b5041612cc3fc8aab1c6e371c3538aad05da0c6a05bc0d301a2008c56881c9016e2f5405cc5350a7a17d205bc0d301a2008c0e481c1019e2f140b68ad1049a02dc0f88af2816f2f841ff804906e6072c034806d017207d45e38bcf17be050419980b71c6e18ec13641f195a203bc30b85f50a4a1f320b6c02315a208ec122823d17c207c40e4816d17860344069824c83e308f45f081f117aa0914120852b17be0e5c5ec4241848a08ec01181c30cee2f3c12084ce847b090c5e7859d03e2091411d8023047a07240e080b903e614e211ec24f17a208f4122416d81f605b20f8c24503e2133c14e8245004a2b44127824717c22f3429d85811e1e0bca0f8c2450476008c0e481c1089a14bc5f08bdf04862f3c0f885328cef07cc0f8853997be14ce1de8af2899f2f4411ec2bf178608f407d84ce849b14cc29c424b89ba2f72122cbcb048a2f3411f8bcf04962f441268be104762b441948e79053a2f1c2c08f11058605ea05cc1fd03e2150a05ac0b50172133a0b6c16d15e5133e5e3806d15e509b6121826c88bb12ec1c3426d8b6e09b21dec3b117b10cb602d8af285e7102c1c5426982da2f0a10cc0c716f9082e2da85b917be07cc5e741af83ea0e5c5ef416d80da03e45e3406d80fe2f4c105806d17aa06bc0b68bd080db030c0368bcb03ea117400a805a80db030c0368be11b26083600a8e1680db030c7078bc900c6072c0368bd11a323a8c34681fd179e0cb435c8bd882db))) (q (ReplayFast.packedGroup 6 0x29c19445df9a06177c5d445bb914622d2091c1230f1916d62da85bb1b7d04a62ae8a36824704a4095812317e5104674289c887eb0fd420847c981860cf23d0c2ff1269159e483855f1b3e159c47e478187221e023c1cde11bd20e346f741ed83da3aaa3b1ce01070d0b2e14a82ca84972fbc1258bed07a633aa3b0c9c7066228c23afc30305fe216a3a5c62d1471115622a8bbe8e3b03ec07a8b188e2330ac0818b348dfb0664156422180e60882163c069058d1bd652d836114d11b7e17f883a8da713d4367c8bf0d83062c0c689208d730014638821b18ed1ad638a83228d5b208400246a985d224822dbcdf10b6e36da353c92f05aa247a09bce65026d1a762f9842708523b8a1f3c36318c2357a1f0c3e71b020f8223dc47b1c863cf41da44578aa213e46d844238902108c2658456830b141c0c2448f82aa123c33146998c5618b44b9469582ee0692347cefb0052141c32b446b8abe11aa342c00f1ed11a06404888b01b626ba33bc5f10bde039c06b4675832a066c014466f9efa037406d89ac8cb7196c69585b71a8d196e2dd85b51a5d195632d86548cc310f434c83308cb70bac17088b68cab262417288d68ca3203c52782e1139d193e3af82ff061a21d2307c30d060625c2306c76110a61d8418189748bd30bfc31e45e18c022baa2efc3971a8916a60578f628b4716447a443fb89760fea08bc5e3022d075625e81d482e3185c0b845a189823b222c2c06f1d9914ee13f8f528a73185c7a745358c3a1832299c5991e4914b62c88d0080cf019c5fb4523853a3c42290c5911e191406308876289eb0a7c702415980220562273c5911e510cbe3c1832e89bb127453d44d18abe23ea1a7c345069e0e1a267c4bd09e90e762f58da88227044c51e839d072a0e3c5cc41138226133c1d483a11745133e6eb83af1729044e0898dd8822f17a42f8811689470d8c24686f488d717dc38c8e5f0d56174c3a544698dce17dc3a585d70c79119e71e8dfa88c7118c27544658b320c5a0d6c5610c1e0ddc27c81ad0a3d118e59d86de88270a0c79a44018c0e153c72f41db8b3209fc0ed8f2487ff36c41af8e9887fb17ec32f43fb894a11221fcc3bd0ed10fde2cd831687db17ec25143cb86121c621e0c36919050efe367845882f317e42a884f902f236c21dec7fd0a150e2e3088e5287130c3c38c43798c322bfa089c1131bc50d26286869506610d0e2ff86131e4617d21a0c58d0b0e09742d843338932124c2438a78849f13041c4421d849e08745f3433185260bfc153406b85960b3412f806a865b07fc18dc25f03910c66342866109cd0c1e77682a885e7129431442cf82ce1fca0edc1a1034a166475f41d783b6075a162c36106be2972161c48109963952140c281107a0bf441d4281860e0c04436426d861e0c0c49e426980a23c5212cc5fb15d109465cc83cf172d092e5f78cda848f091c12588e2849f01dc10e8cb3043e3302126c09b02c503de5af8d2101ee32da125c35d11bd092610f821b1aad091e1b088de848b15b43b6424190ae037406d89a8847b00ec09e42118e32175c285420b8b2a190a0f8c3030501078e16a89ba822f045c18e41dd8836105c53341db83b6078a0e6cda1039a157c2ab8aba839b36840e68ac083af078c0ec81cf16d507562f08e12839b368456340b98172157c71941c5804e085412e8d8c8383008c00881a2836b165c70141af8b3209fc2e641a98b521c720bdc5d50ba2197a0b8c50106fe14fa0b7c59b047105b625d84f482d705ac06e80df10b105ae44380db1355051e06e80df10a1050e0a18c3102062cf20a1c0f501f62c820a0c4cb1539046671a84da822728f41d28ba4821b13fc2b840d383e60ce2068c5911ec2161a067cf6d0fdd032613b833c81770c044ba40b98abe144a05bc59b0f4102d661980fd021a2c32036c263015101262d884070b1900165ec800500da2f52002c04915e60ebc5ed8c19000a1f3a036cbd9009232d2035c17f038501265ec806d178e05ec036804917be01ac1cb8bd4809309a45ec806d178e001402481411cca2f12024ce9f00da01245ea806b978e0014075846102162f6a024c06d178e050c5eb8005071a2f4c025803918360fc402480b515a20ccc1ca8bdb1c7e1f240758bc90396118c22d889103022f32023c5290ae1002612a83351c9d00160048af300da2f1c002817a80133064002c009000a2f8412b8bcf04c22f2c0e9826317a209745e68b83001200145f082611796033c5e2826317a209745e682f702e205b40f84005801200145e7825504a2094c5e88bcd1796011c337806b0a2a0ac40da406b808e19bc0048005179e094c5e5825517a209445e6806b17aa0ac4124406b8012029c7734047819e2f140048005179e09545e88251179a0bdc1298bcb02e205b40ee40058012029c06980d1004a008c56880051796011c5ea806b01720e2c07381c480d7011c5ea800517960024053802503760e12023c0cf178a00240028bcb04be2f4412c8bcd05ee032405d806902da011c579804307fe0c62023c0cf178a00240028bcb04be2f4412c8bcd05ee026c0088c1d17a201b45e38331017609940b78bc903da0cdc46540058012026c00880050396075419640058192002405380cf178a01a40b68025000a2f74200804717aa1c4405d806b179a096c6c88bd0808f) (q (ReplayFast.packedGroup 6 0x5c30a804d009e012c31082030fb9003600b8e530ffe00340288017094a028c00d815f0e4a0dbc046405180a201341564051802e006c006845307aa0dbc1b5404d802e013402881210fd5014604c80170fca132402888df0555075e20d81428133013404c81d7002e0f5424541d799e61e2204cc0171cba2cac44380990566075a04cc01716561f941698452809b013402580b50916005c25284510132151c26187b9055619c411780d50279151e04c81650ffd11462458451002e114c4438b52891730541b5c08d01ea122a159c0170146003477f84bf02be3a5409f87551881049e1c98d8480a31fec00bc0a300a2049c00b4019988204fa00bc0190146005c1428827009e013402582df0ffe0cd408a87a70285049e0af87fe80a3049c0288099009a012c15580b50ffe3b7446f4127824e0ba400c80a3009e013416f87ff0aca1df2028c2b3009a013c051801900a21ffc19a81150f2d0ace02881278f220064051804f009a1ffc19a81151cc1014600c80a3002e0a14028804f009a1c5415682ab03f2327c09388230fd21ed440987ff01ca207c19a82b319ad049e00c801701460ab40fc804f00a20aac64f81870e2a0a142a787ff066a049c15987b10f561ebc25c836a824f012c5c9810318f5005e00b874d0a8e049a2b2c3350229151e2b280190146013c026804b0a8e1f6c08a84af1169159600b874d0032028c027804d0096151c16f874716c61f6c08a8335019e23ec25d84ac8aa717442ec86408a9f028c142854f0aca154c2a7c54f0ab620722b2c0a3050a20322a3c0170a8e1d3228cc04d009602d21b5c2df0c8e1e8a136c593097a19c2093c2df0e8d006600b80a3009e012c093801909760dac3a68e95040a07fc39e854b030e146444582ab10261ef413685f30c5a0e1c1ac8e288a3312ec300804f009a3ce42b2839d070d0dae33d804b09761804027804d0a320dac16f81ff0aca0e1c1ce82e90ef9159600d800d06da1d5431a436b893a013c02587150ce207fc0c3836a8a33151c16f87150e8d122e028804d0096353c61388a319c50dae16f87f90f5602e41af85930f3900660938017009e012c1b5848b084a14642a381ff0ffe026400d800d003205947128f5107ee0db22a3c2e90e8514662a3801b001a14641b64547814602643dc87d08a331c54026804b0982050c16f88d70f4d122e026804b095e02d21b5c127100e013402581430836105441185e10fa50b4e26487c4824f049c026804b096202d2093c0510096049c60a8112824f028c74a812703af1c9460a808c824f028c028804d05560cf42f985ed0a4e12b2052c4b102250236028804b17d6322c64083931641005e051809905de005c403808d014a0cf409384150dde1f4a052c08d002e201c1778051009e0b4c20a87d3098202940ec87ec814b005c40382ef011a0b4c20a87d309821f84245804f009602942588b76814b005c40382ef011a0b4c20a87d309821f84245804d0096073c0eb8b67165a129c15a80a50f69075e05181d704fe072c006801903450b4e05181d704fe072c027804b001a00641698b75039e068c5b242d38396013c006801903c207640d18d5083af005c40382ef0396013c411841b0aca075c0ec85791b29075e17788230aca005c403841b0396012c2bc8bb8824f1bcc027804b1af207645c2408d8396013c025808d03ce14644838578811b072c027804b001a006404686710a8e238c0eb408d85de072c027804b0f22232c16981d70f6a151c45b401781460bbc0e5804f009a012c0468017125e21d417281150f220cd42bb81e6802f0bbc04688230aca24d439e80510096005c7b984bb06d612f43fa87e10fa6044c31585fb082e0d7427786f3169234ec0938d12811b0bbc49a873d01460264028804b001a1d2425d836b097a1fd43f087d3011a1aec3b9853109de044a35dc35d0bf618ac025830f00f21aec71183af16091d2605182ef0396006c0068813120e1f8c28c854704fe3dac33886350fc20dbc3a48ae4926b028c17781cb0036003400c84bf02be0cf449785310ee6204c0d187e30316151c7b586350fc20dbc572492f8396013c025800d003215e40eb88fb0349029605284d90f8921d616e8874923b0aa42f98448920f003400c88cb10a6068a47dc0a3001a006447d867092073b0c19d48fd83c207646a948fb867a238e11581a291bf01440268d0a91af165c33848b7916e18d23a4c1cb0e91232e0068019034922de027804d144d22d619a80ce90eb0bbc3da451990ea076428c46f3809e012c0f286f28fc7028c027804b001a00640f387e303ad222e051804f009609dc44548a3874a2ce21fcc36109f20fe2448c4c70c69202e2f98da28aa7154c405481f8ab6153440f416f811205ba445c19903fd1f16028804f009a0e7435247b99e3e3892051c0a30f720b643e24887894a0f5422946f383a62dd22bbcb2b0de615da43ac04b0a32073c436c1d316b9215e6488b3701f22d42429c5990ce10ace027804d05660ac465f4843895e033a420c4f90a9a142a41ec15b1df11f9e2fc87e69077210448c830f10a92086421830d12391fe6304860b0f451fbe31987ca8ac31fbc2ac856115791fbe47f85511205177e2ef8bb91e7637923eac03f000515162f885ed0be615147478c4a8f9b07bc4a947cb8b0e163412e8f668f1b) (ReplayFast.packedGroup 6 0x146c37a42b1948a0ad41588cd2948b30446bf4a3d989201b420c49df856a0ac46668b3503b2091a016c02d13bd28de6d38e69067128c66a580f919e91bce50d86f2944f026c0b24a1f84d634a250dc7151145284625689ff8e2a228c05a49f183ca07840ec8d4c93c32d845b2838d16bd277e4ef8b7480071c5415585f10005277e5b7838d16e1000e734800301e200543c6806d0a0126de254812789de18d2016c02d074a0e646c1402d824e3622015c02d005600124b9cb0516160e3458346b3829a044a341c20506360ce22efc6830bbd1a2e5d98e528c8b0dbc08945a981f60cb461343ef95f62bf43398b02865b0e941c98ce281630cb419c407d8b5212ca017c9750966050c05885a90d161acc322802f163e0fbc4b9402f81ea00bc03e8b2892e72c7c5928cc9161d16a64b980f5166216a45994977807e0ab24bac10301f630bc0a14973962a16a458b44b395ea03d400243f1871a0fc4613814b173901fe03f833c88ab2ec422a8b4b09662a4a4a9c70f055912361b2848c927712642438a94926b3aac15645b58b6a37dc6de85b91bdd04c6053809d1c6a04c20a0c141156d24ce20b841b13e124be2f88356925717c415543ff882e0ffa45dc0571175247636c86c2920f105453a414182822aaa47dc3611d261da245dc4171175238e2fd86390db60d8428585db1a45237e20d8f4088f7105c23d48d792060cf2465c54d07cf13e41f348bb86ba03741dc8f3d087911ee1ae837708f509c63038609148905ee0bd8e5e846f18242418e5e84231c1438386e70421020611b8271010202a2246c48d055522de2588ef2915b106c20b899487d70fac28c80b6831b0c340c688308cbf06642cc827b00b9094e12981c880bb08cc11c805d1ea915860298f82891b17cc32f42bd8bda0af2169c48d05a5134626885608feb0c043fa487f898624722e7cc9d0be9168621385a0842317e410841f18c5a07c2161c62b058505ee2e7817a87af07cc1eb4673839e19ca239c473091a120c43f48a39ce203b213ccf1f1da902162cd808504f1217e30b85f110be128a385c70b0c3d22867568238913f0d844f6488d86c20d7c50f488b813e0c9242fc37f0a91197e1b384a28bab222c72f40a38bee1c64355863d0e0a187c2e985d50c16028c4ef8d5f0cbe037442f40a38c1617544ff80a310c9222e17689e0860b3a041858305114116de13b82068b6b16d42db47a18f42244c180896e8f430c2c3d042fd85fa286c17f89888fc71f8c114c2291845211e07684291b4520e66c388390602211a443c15509d515162f385449103071c102487592562fd457c8cfa905721d4186830b105521d6416830f113521661428207040a362c12f83388017002c15548279e4e305a411c2ad033a1fea410c5f305323bca3f2c7e512ee0c0448c481f852e0aa240eca51033209ec7a247c58f8a08ca409c59b0cb1203676c84f28e4b1804392468398021a0c5ca83a31745201e55284cb15311ffe1768f2c8ff7128c15547e190421f8418788588ff3176421a47f5861e0c2c42347ed86ba29aa3f5c09b03763ba23f4c2df14211f9617f830b12751f8e01d813e80d717c40354157885a055a3f0c29f061620823eec2771d291f6e17488ba8fa7345478385888fa318b45124473911a22020abc61b08e5054e0a981568f8b32ec11a47bd9a220ce2184c2e913150bf617e830512ed0b8e17189b685030a041848303061e24ca3c8c027002a068a2abc7910abe155a3dac2e913a91ec6008808e8f5f098477447ab8f3a32623d3c2e911711e8e21284768aaf155c55f41838306162a3cbc79706160bfc44f479d85d210423cbc8ad0602226a3c8c7910e2a157c3cb45478c020dac2a3479792020b9c4e842bd8be60af423b430986120a023c8c7910f461e740de86190a961e5a3d1c54b050a30fc622826b0cb91e762af880e8f2f0a541648deb1d723ba23c8c55f0ac62b0a1f6c41f07d91e2614183368efb0ba44da477b8a463a922b2c42b0ac91dce0b08283067916962d285c88ec739ac0b2475d8b2e1732278c4bb093e13c2225c2771eaa20521e6c44b01120f323aac4bd0ef51d362d685af01511d262fc8c3a8e8f00fc1b54743831e0cc239ec28304e602a2392c4250ac91c7e07d80f5164d1bbe04e8162879b130c2248429027908763db80fb0439092e12580fb002f005c5d583cd07a62c2209ece650279112e2618449089610a42138e650ddd1bce5de80fb19e908c614782308ddf00f41b646bb89ee30ea100c2030e3e080234ec2031cb20802065c0cb1ccd1a3e03f8ead01d119d67c082068c970304048400d801a1d8a110c00d04411906006868e8beb003434e4577801a19d2281c00d0a0515960068ed2835300340d44145801a05122a7c00d1e8501b6006806c8a8f003478b4537801a3dba137c00d04dd14660068c1a89470034784448b801a3bea229c00d1d7911460068cb884e300341384193801a064a0aec00d02b90f560068e4a815300340544029801a00a21b5c00d1c010bd62548e5c8567063c1a442518ab60d8c159825085a70d8c25182b38ba6175426f850a84a3387c3ae417586220bea051c49507d902662628666811b17d4028c00d0a6d013e0ba8622809b2d440808b1a8097192c075401b89fe16542c782f512f1005e1288b04801b0134156800d0a32))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2c1cc8dc0809f013c5a1412592c62bdc1c98bfb000a0a540928c3c86fb0da40e8436d8de21594014433f994e32041c98c8a858f2d0459042c187a22de463f4295989a0e4c627422f83a208bc1d483a1177108be5cf83af1bbd03ce2c885cc81ab00645dc8c9701e633c200cc019082a106c472401991ee105c470400384d60ab2000c003000227fc00c84c5045e12a40af82ab01aa04e2117cc9d091a1ee200cc00100323a5425f815f055a1f8c43c4019800227fc25484c30f720ab473786710032056c117813c8033130c33887b912ee006419e426d99da330c59f41eb828a0da4342866910fe1d1c22441d194ce07441d183a5177907465da83ab1bdd052e64e848c828b130c2628368821b17841b6407d8246074443a404f99e20e94670402f971a0e345c840018002000e4a9893505061f22000c0030c0601f40008591171e19741428f6b0dd629ac04b819d0b9a1fec2b78025095e03ac05a4001855a01f40008715056d000603e8001009e065c067802f040a25dc3fd810d0d061fac603410d804a180c14a810d0289033e4bb8075068e1fea017c07d005e000402781eb0e2a228c15b89770ff60d1406781cd0a0a0094112858f023a1b8c23c859d04ca30840a585350e163aea0a5cbf912ea1152067cc9f0555013e156800100fa065c067804f0e2a1a0a086c2c10671013e03e8001019e08140ce804f000631143f582b70bea1fec0a584ff0c060d5c29e8cad1ece163a067c001029601f41418273032e0674000804f00061c5415b85f50ff614141ab80cf1e560252067c50506ae0df4054404f833216da017cb7b000301f40278977000200bc5b182a9056e17b41348571021a07fc19c833d019e1d8a086c571021a07cc141874d0a9100be001807d009e0004017810d12ee180c0cc8715056e1fec2fa8347055611242f687ee805f0434257844504da19c43b982ad0e2a1bf43428e6d032e07e42a783390f1a002a000c2ad009e25dc03e80031ef20db419f8e6f0d0a17d433485191b6a3bac0e5832b033207bc0fc871501260cf4451868b1cde180c2528621144e38d47b3811d09aa00044ba814309660f3c01742b586ae15f42a440cf8ee607cc53a404f856a000c0278003019e12ba15ac2b50559025604a8a4e856b000c03e8db5033206740cb81f90e2a03c41b5833d11460ad45d68e350d650ad62528e35029a02c6196897501ea2d040a1407d855a000c301807d0b222e3c0588443088a0aac2f685f105320a5c729854f0a5a1f2c2ba81ae816301f400185911ed602c45bd82c6816301f400185911ed60b1c001807d0b223dac728871501621e4418e81130b2217843018b8f0c4210fc15585f109ce1f2c7b38f47079102c629887630e2d01f61f887d500060ad41f88b7b007e180c2ca8baf00fa159c05882ab00ce1a141348bfd17790fc600183f1019e0b1a1f8cb7b056b1c5400182b50af215cc1c583f1088a082a15ac5790e2a0ad4001857307e328dc27f838b094a1e44098850111ae1d8c19c80c718a10ad600187151146180c2ca8baf0af215cc7bc84ff0c2228dc7c2852909ae0cb401685a9056a29a40a0893302850cb6613832d07e1146e37d87bc87e3349c59c42c7895e013a131cbc101f633da12ec097013e0a2a11dca27066d052e04a85de819f12ec79040b189820d9461c87fa80fb2dec2574067893a24ea027cf1f088d000e1568a1f0005002e311806d0b1d000e301800300161974067859114d606640ce89b7032e01142e6856b0b963434089400b819e000c2a1800b16c6207c10380b10ae1002e001819d032e0664005804586d20dbc1a385931b1a141412e858c8017000c0678543033201140058112808b025468681170b1e013c19c400b819e1c5419c8a45019e0cf40018199033a0ce4254826d0126065c27687150636286c0e5832b008a00b4194823b04b6098c00585a900ce25cc534851b015e01f40a186890c760fcc163814b07e2328a379c5951029150e0018db51421033e1568003050a07e453c84ad09ba033c0e686f2819f29e42568003116a0adc0fc81eb04e60a0c27f80cf01521d342a18f2f01fe0df43198a5a819f033c53cc00303f22dea45ac00303f207ac50d876d022a12b445a4a75837602a43c68338816336d40584a4f9a1a163a001c935000524ae5328a75151a398c55a4003855a293c00185910b9a293c0018591044a2dec1f2892b095a3434371492b92561622527c00314f2293c535cb6305520ce42f88a92949f29ac53c881f0006164413f8a4f060e3cac53d4a6b94f2207c00185910a620cf415485c31e5629aa53cc0030e2a0aac2f88a7906722a4e273832894f329e40018591044a293c3458a7a94f329e40014a7b87ca15d253cc591067a170c155822514d717c42c4400380060ab2324c9790f0a192419c404980921622534cb9d176e2e9a44fc89f13e5000e0018b7b09ba12b42b386f284bb097410a42cb8b12162c03a8050800715e43018e1114d20b2c19c8573095213bc0b0820b00050b2e11285790ae6184450d8e53066a031c254862109de0b2c1058da718a215cc27f8979012a163a534c71511ad033e25680ce94cf37846ee83b11735033e50d80ce94bb2d9c6b883991ad5296e0828e491c69293e25684a90c8713bc3214a458f1a053228dcb7f170a2e045c48b0107a6) (q (ReplayFast.packedGroup 6 0x334c07c8d3680630ab4067803102a60562167ca350aa2250210dc5f91d39067e1c28ba116e6029c0c1415980020b3c0fd877882a7056432940cf8002059c1568031033a024c1e8805f950212c435a82ab0bda17cc30187f312a6017c0f6809b05b60ac47b3821b124500c615680310b22033c02f81fb0b99033e018819f055a06743fd80250002059c0a980ce833f15bc5bd415380620ab40cb819d0ff6141401280f1078e0d3415585ed076503c62c885210b0d034628c852101a100c6156819d0ff60df401840cf81da210a018c02501da065c000816703960c8c08e83d312a6017c0fd81ed0136027410a80311b6a085401280ed0b6205340e883bb019e135c19183ad09ae059c078819f0aaa196c3d2815313c900c603384af05b60ac401889e913ce156c4f143d3804a03b4167437d80020ab40cb819d0ff6059c15583d10fe6254c04d809d042a13641be43d197ca1fea1d9c65309b21e8a1d6c1410f4a279c5068a0909c228121d3ccd701f234e21bec5f10bda1e8c1a6837386fe16c42c743299c5a0ff215bc5f103ae128a137c62b0c5a28a212dc28501e5067e0cf81408497085402442298806163a10dc6b901ea2fc4665821b1989089628282cb1c5616c20ebc3c506410746282858e83832a0c6998aa2833f067c0e0854d100d070655484cb1535067e559854d156105f655c8aad09962a7a018cd991b5e33d468e80311ba904de2ca823880030ab4000805f00060cf2078c82901aa03e46a0838d1a790356670838d19d1000638a8000818f164c0244001818e000400cc66b00173b0c74a4001818e002c000885304fe14c438b8135017a096c19440018016031c078807300de000405e8d428003000406a80c70016180c40b862706d203c46928137029e0adc04b80a1013e14dc0378be30a961c6c23c832b053e099419a817d030e0eb40cf837300321eb4401881108361cda0cfc0970142027c29b807500de0da401685a913be005c3cf417d86d20f4a09bc0f119fe031a078c0c700020354313800b0c06205c1b48be30c2604dc37e8027004a005421585730a060dfc3248ef7080e235c0ad806d04de0ce206ac0c7000203540078021056e32742bc836f074d035600581370dfa03c406a4137855a067c3fd40d5818e0ea40058001004e009400a83eb0856159c2bc8603055617b41f28f3f03ce0352078c00b0dfa031c301881706fa0ab411583168077106c4fb400b8076002c19c80f1018e0cf40ad878d00da16442e5400b85560a642f685f301e2031c000813700162f8c45b83b3074d002e2f885ed0be600ec07880c70002180c0058573067a0ce40ad8f5f02fa1e34036885f002a337a00cc1d70a2638f400c400b852e00ec07880c70002208c19e815b07520ce42f8878d02960d34005414b8bda17cc6ce41378532031c26187b902963994745403b855603c401d82ad050a1e441ea85f10bda17cc0e082290002194c09b85ab17c612c457388b6826f00ec2f9860304ea17b47b385f10b8617142c4403b85560ab411280f1045207443ea8297034600ec1f18da70bda17c414c813706e6061c132800106fa1c6c1c1847908c2152c46b814f075a006435786b10dce1bfc289824b0b822b0a112c2ad0bda03c411481d10faa031c000822507060e9a112c2ad1b4e17c414c80f1045207443ea8297034600ec09b8791044a0ed66c98ca480330ed41db805700310eb60eb83ad07a2106c23143d18fda2a0a1d6ca7d06ba298a0ebc2c503ae0eb209bc0c70bbe15e42b9897918a2056c09b41d1853217b4000882303f20e0c0e84229818e130c3dc82ab12ee052c14c82290279092e1f1824b14c50eb61af836114b107462f685f3150212c445b83b306fe15c40e840c78e2a0fbc06383d106720cf40b083ad0f1a28f21d6c3ef07a20cf40b08603018e06d419c83a90966000415585f30bda17c414b85270f1a0eb400543d187de031c000827f01e2240c1ea84d30752180c1558f4d09de2e3a063c3ef0002048415680c70eaa066451b85790ace0f440f383a90cf60da429e43d180020fbc09082ad018e06642bc819f0eaa180c1158baf120619c42778294818f0ab41f7800101e2031c19c833d07520aac2f985ed0be20a6414b852707a21e3451b8791070a0584090878d00da3bd21e8c0010242114c1bf83f0818f0aac14c80c7066a095e32987f2818f03c42a182ab0be217b42f982ad07de00046d381210676031c14583a904ae149c77a83d08a8700041f782ab0ee609cc156829908a63b0c2f685f3067602a41d4837b0a4d14f61238ce101f62e7a1f7c71507dd123e47588cd11f223cc247883689cf00841b7806f00ea0f8a26ac0bf07c512ce60180f0891b081c29781fe87df235c3b1848d06710f4e30e84b30886015c16e83ef07a62e2c5b7867316bd110e22181e103b23542259c61d048e00646e18d670ce636121e9c3d3113d123676788d688ab0da42ef444995ee076443a444396ca073c5ba43d187260f421bec4b115020df21f8c5710d050f961bf854487a31e441c243cf8c2e140c2a443ad9e460d341d68e311ebd0ece4bb8268875b0f945b943a99ce2194a1d3c3a7096208ba1bec57906f90e9e2128e248727029c04e828a80fb01f457b42958dc619b4117c22f03a20ecc1d383ad173100be14a802f07260e946e442959b86) (ReplayFast.packedGroup 6 0x19401a8db5005e12fc00082ad00be0d3c26e84ad016a07dc001809a80bf019401a8047005e0ab464f81ed18960984010829901da16b402f409b86460b6c1918a31019e3c644a0855b1dc10196023802f0ada0194411800f012e028464e8953020a12b432240658ada0a64023802f00ca08941a2852f0a521ee4256809b03f604da04dc2970be217b47c281d10b2a0854795809b12a61232032c0470ada17c42f68035005e0ab40fd87cd053203b401085ad0b5e017e0ae87f2808f0aac01780350c2e011c14b800100be208c032809712a61d6c22687a880bf00bc01a804700be00540108159078a02da02fc37f02e2341c25f860306d2167c02f4047806a00bc25f8047011f350c4114047808e00d409085f10c2e0dfc3e682ac808f185c01a802f0a5214ac03280150042048414c85f30c2e341c3018047045e149c5888e6502763ab41ef83dd02c501962f984bf104601bc6928527027d011e1b485f10be6185c25f82b50c6900d601780351046000473e4035811e011c01a85910a0a01942c38f1b103a0d34625408f808e00d40478065802a0094013859100ca0b2a047c56b0cbd019679585ca808f00d46c6804680bb13e428e8bff0a19011e0178035008e08941a88001002a0094013805c80bf17cc4974047802a00940138035005e0004282804700bb161c0e886330b2a085404d808f1cca39d2023c05f006a1414023805d005e0d1c3dc85df00ca0664062406580020c8c03280a5856e0a046e083a31b910196516893f143a05ea02fc047068e017c08981fb060d017e30180470c420d5401783470f72017c254405d8ada1e62023c347006a00bc023805c80bf0f1c0128653029501763dc857109620932023c3470a0a1ee402e80470a7d01763dc80470a9207d405240478bda185c15484a702cd00d6000802f00ba089401a84c51ab6208c1a28064806b00bc02e8225000200d44118d5b00e6027c205863315ae14b41c2403580ba08940138351006a14b432f80f0806b0174017803506a20054112840b000236d40f583410c66165404780ca806b011c02e8027089a005401a8199040100d6023802f00ba0d143dc8027089a005400084b104020a5401a8be50006017a023c04700b9089603a834d1045080e31c82591a461b6c28840658b2613146d980651046071628280b9838a075a02ec02f00ba13143018ae280bb02e45bd86fd005e01744bb81451cde03467328e8880bb02e42b6805d01a107ae04d809d0b61034606882aa82d301442c0857b013e0892068c5f30be203420b3c1eb059d03461ab8b5b104502e601780b901a1054e28280f081a309e41b482cf055902e6000802f1cfa208c37e80b9002a0094013802f09621ee41a580d0819705a409f40b9817200bc00084b1095e130c2e785710556032c2f68477081a30842d8809b0f5d02e60008015004a0084191859d005e12c425787b9055a130c3928359019602e464f81ed02ce250478c89750abe1c7c5a140b9830e11e41918e3f02ce250478c80b90ba63bc430585bd13f501760a9858314a2066420382031c1a165402e42039b6a054c017807510460d1c0cc87b9096203140894153805e01d441183470f720004191858302a603bc25482b082a7180c2bf802f00ea208c12982a9068e1ee410184b102a50b3e08981fb0499054e0a98ea908dd080e1a3820284a700bc03a88230bda094c41080ef0b060d1c3dc800106460ac6199800102260934756800303fa07d40fd82db0562304c49142539d5200bc03a8823068e1ee412984a8856f374c15b8dca84a717b403a882306a60094720424d84a60e6c1268ddf072a376a12bc62b1415094e3c187811bba0e5c6ec424d87420e3c6f242038c261dfa051cb931ba60e646e5405980b2028c5424197840e094c101417b928228d47ba82cf062505b62fc87190d5638a46068a7281470d741b08a6c80b30d7c1b08a5e808b154c0bd40318bde2d6c1b5402f800200c401789531d5a000c02c8327014605b41568197033207ec02284cf06d1011631482ad02a6011412b849d1e3105b6018802f000605b4051c2ad033200bc4a9800100b2093415681fb032e0c9c756800300622dec05142b7871a3712140c3970722370a051c479008b0ab40a980a3008a09a62c98e1481470a041b480a304af0adc1d383a3199a03e4698424d805e254c0188003093e12ec40641638bbe0d5c2818570805f00bc000809702c60df2017c2ab005e02d4117c2990ca504de11781130ae20dfc07680b4805f1bf409b80010062095c37782ad0556061c0cb819d0bda0a6401483a9005e04846da8383029a152c058835905020c8c0b38a2d1c522502017c3a909de17cc30185f10bda093437784ad0a4e09a45718d0908f22e3c1408323014600bc23a837284af0aac14c8256862713e4285845706c222344f683131475028e51689411e32157c05141378dfa00c409b880b055504de01884bb0002180c23c849f094a0ab41558f21030e067414c84a306b20d140768b8f05020c8c09b8f1902cf1c740a18ca1166904de516889701721fa42b185d48063000401880971116254c6928167026e1f1c3e0437d9a4a1fca15bccd101f234d2018c6fd006104de09b810901f22cd209bccab01f62d3a062c9531d5a031409b4031855a067401882ab02b3128c0e282b6819f))) (q (ReplayFast.packedGroup 6 0xad40018297059f0ba43cd42b5837a1654225429781660d04212861d0ae209dc0cd829701ce140c300835b06710a5e0ca86010ae206f430d8dcf1b3609c614e8571033615dc014837f1d520c4a112c48b0f85059e39583b8816702cc11280b302ce09c413b827b8e5201cc0444271893a02cc0b3859b0006155c17683f71d6e0d8414b856b04f609c415a816f0c3e13e40c38e06852f000c30e85711dca18640de87d90b3a05c20b3c0b302ce08963ee834082cf000c2ab8167045d06d62f185a282cf02cc30e84af079902ce001861d068202cc0b38619037a06d4112859b0c3a12b426e81710b5a136c34087aa836b0b3c0d8c4c10b3606f422584af18721864110819b06d619fa0b3c59b04ee000c30e857110261374256868115b606d414b87aa81670d0430e82af02c607bc0fd83530a2a18640b380b309ba06c4112c7730b2a1c843a681708363058c0c38557044902ce00182770656072c10b82cf0c3a1274257879d09ae365c6dd8bbb047e02cc0d8826686a7058c0fd83410aae18742b8835300da09f21a9c5310b3209dc00182cf0c3a127425782971c6a1e740a68de717760e646f643459c360cf2112c2251a350d0600183218c3a2062113c00f09cd02f6039800f004201bc03a80bd1809075e26081d706ca0f1411383e884fb000c117c2e9045d094e29a85570c3a35ec30f87050d8a12ac1a0827d135e094c404847c84fb0a8436286e7181a143413e85db061a0a8c21b8884844b000c327832110020892190c60d08e6120c30742ed85da0d12110c023053606dc75240838b2638842c383210106088205bc593062d022604484c5016e04fa109c7190bba086a05bc15b04ee1ca410980a9078602da121c02710dd05460a8824286a318b42f442a99dbe0aa4732434d89721d92183c4f9060d0c3e4e4830f0836221a0acc5f90c7a09f434c818f02b10b4631588f280db312420c87170a62169c0b0806c8463127468d41678ad606ba0b1c2d102c6203c0b38b6302c61afc16881630c3a08c44bf434585d2261a118c167093a155c11842d196c6059e0b1816702c6187400182d086072134181896e83d71b3c68d416383d6058c5b18ec682c707ac0b182d6849b063c316821a83d707ac001834683d707ac126800309360ba44e4430f892e2722126c24d10020934001885d060625f2121c2431ced09362af824c84a31644128424d85d20932169c18f1a3509462b585a4849b000c4cf823188d6174430f84690e0908be4e489af05a6267a112c003135e09444cf41f789ea346a0f5c34516c63b1c0f583450c3a038c0fb421182c21e220fbc2e9044a0d142ab8b630bee084418786470e0e07da108c34516c608942ab89d1133e26ec1088646844b0d145b18347068a2d8c33d81eb049a1f84117823104a20892126c34516c619ec2ab82e9093a1a0402289ae83d70d145b181eb1d8d0896174822483d70d142ab8b63050a0d2c0f5824d068f0ba44e8424d85d2127429a899f13760b8c4ea835f06ee1b9437684f90db21ac428f8561076d07ae1a2855716c60d1c1a5867b0532093417489a703d6265a126c557145a0ba41268681135e267c1f389d4849b093424a81791321038e13b80e30cea07fa071c0e30de50d2e142856b187d0d1e624877303521062187c915061e213a0fbc1f710b90b6e16d86d4818b175c06243458002220a1a0ce5f0d022b72108c35f04210cce0b18882864f073c12342d785de0b5a05dc9390175055e012815683af14140eb43138f9a15e2184c47f07d90c1e315842285cf15741fc401b803603fa171c99f08ae2752116c879045a3bba006c359001902fe29887171c6a02fc22842db861a0bfc43942cf8c0216545d742cb93320d8c4d441eb89220d740f542b78c36039c2168e90856b0bb418441eb8bee07ac382861f0ba235f20f5c6c503d5051e21e8d75028d09c6304860705c609c20aec9b305ce0572035c5ef00d50ac626182ad802204f2154c7b110f10a6641c87f5061a1b7a014c36d005217cc1bf8476852f136c20685ca852b1d943da4281892a25aa13cc911060225b2130c9a5132a0d744de40bb8176245a129c60f109d093624a89a884631254117c22f061a0c2c41f422f92260c3c426422590960c3c18689108447176421a87d083ef18bc1c4830d124107b66ba8f37116507ae3fc863c83a3000c17682ef11b9058e0008162833b06fc75241999e160b320bdc07300de025c04f823081af046c06b417189fe3e120b4c8db02cf0bb4798416385de000c3ff415d8936122447641598c5618b449b4153894a39720a5c4bd15c504de0c3821a822f126446f408f86d22a04258808e80bb0ddc02e4113945a29dc0bc8ac8820b06dc0dc824a81fb106c20b887c81e3088c49e40d197f630dc00240b980a202e401440c58c5a176451080c51449033e2b8820080071c5400140cb8b261962062c3630876357a05acb931b8a0e946e94095822e025204dc1411be9023e49580591bb9019668685c6806b2dcc0cf802702a500c60188386805f01440b480730595000e01a8603000606d4017405f87560ec46e1402f806a0ab401782ab033a066425f829901a1011e51880fd021632c200ac71d0e21000e155802f000617c45ad8823002a00d425f82ad03320a640ac80d080070aac01a802f097e023c14c804701da) (q (ReplayFast.packedGroup 6 0x61620982a8830307342b88c9a8107164c74a8e470e7a0f0c0418758817310941b385930c022e3c30d80b9004a0a74073819f0d4611dc10a8d8f0d42162a067c5930c02186c21281770006033c0d381d7044a19020bbc29b036e05dc0c0818484fb27045538a2b129e13e415942738ae20734257806709ae05f46fa42718ae207342578067021637ba129c4ff06fe0f14129405d831e0172129c36506ad08de30a85ff0bde17cc3bd41f79b8e07dc1394203846e371c101812100060a04312827104fa0d842ae825310821bb435886e1149a059e249841b02cd0a061228236840708dc30a8dc700060a04729824508f2094c13e820305ce26ea101c2e101be291c1b0841f040621020fbc00304fa07dc5264281846e185400182811ca612941384281846e09ee0018a4d0006371c2fc827b0c5609f420d82c31ba2291a13ec9d905c2295213dcea7149509ce0018271935e0b84520425393aa0b84529405d8aa20172126c35f08ce115a11bc003103107de1b081f6846b275c2a689d28407080c37642318e020c0a117c75f12f60c3443b42279c76247c180897a84472a2c54689ad1296288c27c854d049907761b489491512077472b40478c3206f40234213831e086a0fbc5f903ee19e438c86cb0d56389c2ed855d0a15080e3658438840313e42fc850b1efe1bb42ec87f083ef175c2ec8e270aba0ef20f5c5f904b20a9410141e984360a941fe41dd83ba2bba0e8ce2f135906d61af8a60834b0b8c1af818f128d068e28986ed0d96088c714419586be1bd20aec74b0089042e5328907156902fe1498306817b17e47148f7f054a274a057c5f90c721b6c606816313a5011604d80450bf218e436d809b181a02bc1af8944813717e404d8f7f12b502be0c785091b62267204dc5f91cae3dfc4e9404586be29c201bc037008a003c00f809b03462d8c02280370136155c0d287450eae08c204dc04500060b3a022c0af0002011405e809b015e11e472685f905d2042c0838495109a268c0f8896e808b3b1c05e80370aae02fc1748044817f02f4057809b0c3a3a54726841304e602a43ac84d3095902f604d80af017a11e472685f90cf60ba408581070912213c4d881f112e102f6174809b015e00dc2ab85f9017a19ec14c89bb032a25f205ec5571c9a127c3b58a2d0e0a209c31e409b815e000424e809a808b1a044d782990089026e04d82e9006e155c05e862b0aae00dc41381568137127404d80370aae0bbc05f882b02b902fe2ab8037013602bc17485f910ba270c14c862b1a3618f420081870dba27541a5830f13b1026e24e80370d52155c04d89c30c5600dc2fc8827017e397c31c84250ba61b6c28583591c49069617482ef113502fe41382e9017d06563048d6082df063c0b1c5f9042505760fb81ea82af238c4d740bf939226ec4be862d046d02f64a8809b138502be0e8832081370c2c169408d8dce1b1421a843d0bb63352040c3771ad901463a68c92808f15ac0f44037806e00040e880379d8e165401b832104ee3a540288f6b067a155c3408adf041e13bc24e8c9a806f0c8404d8ec7064202fc04680510aae011c01b859b045d00de0238c3f188a00dc10b80bd010206f40e585150656155c30e82af1af612ac5788dbd1b3208fc0d98ea30d1a099c35b80af1a961ba46124047987e311402380970e1d011e2618c3f188a00dc0de85570c3a3ba4040826b095e20f47ad8046817f023419080511d8e0d14622408d8642026c763808d00a2081c2ca88a0813709dc763408d86423b1c13b808d064209ec2ca808d0aae0c5c13e408d80a20c840d7809b04ee014419081af0136023405f8253067a06bc5138e350b620c542cd80bd02ca030c1028d8d057e0ae42bb842d01ad02fe409808c817b01cc0378234811b014419081af01361654046409b830e155c05e809b069a11e40ae861b0502180433e8425007e1a5204dc2ef0f4d023604d8557011a09f204dc073012e1f12046c0510642026c19e819b032a09ac10283390c360dac30082b90cae023408d867681370144190833d035e289c71a85b10232155c30e849d095e16d404d4081837a14e4100848b010215da043c087056100360c3819503360034289405180a200040e8805180a23b1a05ec2ef0fb502ce00f800f0349014602880b300da0d02059c0510166000c30e8571037a0d0413b87731d2a0c5418f80bf0b3612f422581fb0cf602f405483810d0218d45658ad907322b5205fc315063e09dc74a87730006187407182cf033606f405484d307021dd43a683ce8103039c6e7405181660d0413b82270102014429d853302de02fa028c717189215ac30d80030c3a06540cd85e1150212c40ab857707d610ac3408e9115b601441ad40818682089c38b831f0a62166413b827102c614cc04081b50dd109c6113856b01660d0430e82950962055c38b831f189216642ab8577085609c420980a906f62d1c7548dcc84e3061c30e8a81000609c214ac227052a11940b142958682089c05984250c021c5c624856b0b32186c2ab818703360a5407382bb01190a5621280031d2211e418b8271852a346c38288010dce0b8a113c3410166000c2ab861d0ae206f414b822f0b36089c225819b04e2039c2bb842b06fe2d1c75483ce84e306542b881bd0c36373c6cd85e704e10a5e1a0861d0ae2) (ReplayFast.packedGroup 6 0x1c4c349869f1472276c13b833105f2061c10482330b36038a019c59500660cc40c38239046601dc1048133083a0be2019c6910d2e1a7c33282f90266082403b84cc8053021401b8203001a0cac00181cb0bf20abc014866f0cf618043a5803d0e3218640de84ff0d5608843bd85f308ba0d647a8869d0a96023c3a482a5006613ec27e87930f1e0bc442d869b01b218da01ec0030cde1d2c01e8359013608d406d8708807b1d2c25d8003070e00f42f585ef0be6164c0828f768053021401b80950e9600dc00185f90e321a4c0148493016d02560428037001a000c2fc80950e961c6434989db037a180433d84ff0c321dec148895d054d0256042803700060734065815c811f18640de84ff1eee17cc289835908b902160068203010a02260af80c901320612042c00d040639742ff8085019213bc1074085801a397425280030d02397425284790eda152c0428069018a238a042ce5d094a11e43b6854b1b6a17fc00187d10296035c4a6818f02ad01a62ff814a80a3040408387de805326b45118743129500360068203006e025401482850b22014420980598352172a028cdc7000619bc0288a8109620162028cdc71502000c33784b115b6186c02887170a62021471a84d9085614141ad847080a3371c001866f1b8e1d2c1288285000601442a580f280a302bc03481d08053080c014800d006e033c04782030052003404a80cf006e000c044805101ce2a4405e80df046902f67bd84f90e9602f4219843103d2276a028c4c50b2613fc0e284b102160adc732870d0e9a014422883c301fd042e0de861b1e960b2408f848b042a3a3411e81fe81cf080c00680290086033e2ff8db50eda397404c854b145a033c2ca80c90dd21bcc0c380d79c52086c27c8194819f28b423c854b000617e406387190d56033c0ca8c0d054a0b8a067c5f91c523dfc15288e31351031e51685f90e321aac0638749034a086a063c5db09f20ff44d4819503b9011619f82c6805300340018095040600dc014866f008a2a04258810b192901163a580030cde011454084b118a6033c05bc36104b101a62fc87190d2602dc33c86cb1a7e09f2022c5930e96000c3378045037a13fc54084b115b632547818069089609ac2bb8b2306fe0e64646406989fe2b6c781811d188601a40de8c6b1c6a325428a8a27029e164c00181cb0bf2071438c8693016e396c264814907e6035c7a580c71c36086410240d7855e0cd40b28c7701563562063c61b188e1ccc3e58f670769011671a8a27000619bc2d88d8d008a02160b28085033615dc245842d01ce035a022c1cd0e9617e433c86cb04fa088c6fc8d3280872a042588180805300340018095040636d472e8029145a03240218369067a192c0da811b01a2224c0898c4d1902138c64280f908be30b2021c33b063e397423c876d0a96000c19e82650e7a0f0c2c981830b3a28b40ac86f70b7e238c547402f89ee1d22014c2031b6a0034001832b0396289c71a85b1005e131c1b4820b008a04bc014833509b228b40b2811b018606d40898c8118e630f46448c851636052402183f4805f080c6da8a271c6a16c43b6854b0bfe02542c98d8d070a050419a863509b205940c98775018600bc2bb86f2805f28b42c98a271c6a16c40c183db018e13dc283802f026e0102063c593018e041468481fe828300a4101411382d61f9c12040cf94fe0554444405980b20f0204ac00d05ea12ac6bd803709ae05f404a8d490e962a440808328812b053c17a8d7b02fa1d2c2fc80ce801b00347bc809481a731940818b68812b044c006861504061894110876d0a96371c6da80d3063e0254516833d1c6a064c0a086f3030e05b20a0c31f0b62152c31180450c6605020bbcdb91ae606446d6414182ee05041c341778bde109c66f4141945a17e41ac878b0d76163a07ec1b702810256110854b0bf2099413b864b066a3cac0fe809509ae046c516817701fa06e60dc810902022c920dccc5502062d5a07ec141024a03f45a441779cde03ac3f940d38eda034c31281d68227003430a82030c4a08843b68db509860264209820b0226188c09ec095050204f4712823703ea02c209ece6f1a1e04f2089c76d01a6075a006c0cb0019033e72d8ab8816f271c4aa818f0ec1019e0e68571095e019c6fa40458b62060c1e480270a0a092a006c00d040600dc05b8045006e044a023c591015206a43b78182808b180402284250c3606f402384ff042a0d6c085833d02ca030c0a140b78406003401440458e9605f42fc8ab911322a7c2428e44807b0734022402986720cec71a873c801b02dc1018037001a18042618b8f005218042618b8f006e1d2c00181cd041e0112014c6010c3206f427f85231eee39942f9829b057602e401e802909b210147548409081d00f6261803d1c4902e626b817d0216019c2578dec810f0cd439a8634801b003430084c3171e021c112861b084a05dc1b380cf03720fdc05c4225801a021c30084c3171e09ca043c6010c3206f427f8f4b188e3bf4025836704a61902006c4c3044a1d2c2fc8601171e1c643558003039a15c40228277066e056c0438e17001a081a140c4c3023e03ac2148e8b1c49089630c81bd1e963bf40758339042b13fc141873d0e9a3ad20ebcf011d0d06de0a1841b1942105c3db8942833f164c04e83c307c1)))) (q (q (ReplayFast.packedGroup 6 0x9d42e187d707ae0f540c183c700120cec017802d013604244f0402d839e00b2017c4a9145a0da40068797048e215c0178076801317fc37480090082012a014c33d0672056c18f8046802f006c2c8876d0bfe005c312802904ea170c0c183d507862242025c48b1bfd00a6014833c808b35740f28b5e80533b3c0068063034200a4028800d002e18942474029801a018c00b8625003639442c88035034234540148013004e022c1b7848f008a1a04047404580b200f60ef81e1162d005e00d8e510b221db401a800d0342397430a85ff0952005c01e82750b861f5c1eb82371ece16245c7865900d6111426b864b015a0114221807d19ce026c02584e31125012e47e8b68808b06840228123106d01160928ce6807b006c2c8833d002f39742548e51001a068430a85ff144e018c71a803d066a18d40c98659087e11142e58f5f008a014447380170afe012c10e88a8802f0b040818016808b05fc014403d8c2a00f40e181d6807b008c14d8d648037003472e84790eda152c2ff801b0f2e0a6404c857309fe00f431287a106d20d8439d86dd008a053c19e833b0fae01dc42b404581763c141728278807b17fc72e876d001a006c14c857309fe00f425484c3008a0cf419d831f0516030460f40458eda003400d8797053215cc0d0815b00c600c419a804500a30144036404589fe02ba018c33903ae0e4c765401b801a068472e876d0c2a17fc0228099006213fc0588625003602dc3eb80bd067601dc06280c7012a026a063c369048e03da062c369034216ec42b8247058a106c22140bd8012056c08a8c511d8102de27f833d0672056c18f874d1d6a02a200dc0b1006213fc02280990eda0034295852f003602dc1c98ecb0686056c15c833a816f1db401880b10c4a17fc72e84ff008a026400684790a960cf419c806300ee1b4c0a181a3048e0b1417288ac816317fc72e803109fe011430a84a9062e02c411b8f7703ae3d7c18f80b702b60cf40608f33027502de27f874d015208a42a440b1808a397401884a9062e17fc27f803d001a02bc1c985851d96056c732813a815f1db4297852b0c2a17fc0258e5d0952003419e833900c61e1422080b08137347c0ec8b4c812b03e40848b2c80db27c44368b5880a3077c0e781e116d901162ff8e5d006213fc30a8051013602bc01885ff1cba13fc028809b001a3b3c3b683930c2a3cac022806d0a52025419d4045808a0cea04dc61509fe17fc0258ecf0eda1f5c3f94051806213fc72e86150bfe014404d80af853606fc0cc409b80a217fc72e803109fe00343b686150672188c022806d0b5a14a404ac077073a1364352408f98be318c1c68c5c810b0da467380d1064e21d203bc45b06b501b627f8549194a163a022c76d0c2a17fc0224059997a040c3db40518bfe397401884ff007a1854028829b0339014672e8031095217fc27f800d08f21db430a8339063e188c025804502620cf47bc814f00c6064c028852909ae068407e80d3145a17e472d85ba80a313fc0b885010a9218cc1a7404589fe14ac2978c930b1e1e140988f22807b008c00880251e06151c25440318eda00342b9402983863c7411d400d806e000c00680290f2a0cbc3df80310e721cfc06d804500de003c039801f00e23dc43bb81a70246315c61a86ad05ee0cd462d4031806e003401487bf100a000c197804500060cbc3ca8727012e003c00f8f710eee069c0188825050a01ec27b83491c2e040c6d5403185fe18b439385f900a2058a014c00d00420074007801f0c2a00c4006802900061d5c01e804584ee33e201ece7d0d7d00a630a800d00420074007801f005200c672982450f761294007802106de025c04f80a102421d9c70b803101ea0cb2014c029001a027c022832500790116014800d003a003c010801f0f7607dc014800d014209ec26c846c8053003405080970042003c0018db51cba0e1470b80290e7212941b78d17008900c604b800f1c2e0112014c00d00de01cc0148277099900a600680031b8e028472e84791b6a027c03a80730b62162c3198d4300e601d4050809f0b62162c2c986850c661c9c007801f0062345c063400d806e00340148dc70006276c17f8a38807b06f4227856d022a3c043e783788053000c0068871006e00340148003007a089c13b8e95045d00f60018e5d01120a64064802b89de082a014c003005200dc4ed8029001a0bfc01b8a38805300a42ca800d000636d43b68e5d0c2a082c18a80c90a9611e40a7802b007a026418b81350de6061c03680590dd901b660682cb0a25016636586e104c23c14275841b133500f60a7831f0006193c3068e3502ca106c0c980c309d6050c37986dd05760afc0c386e70e76143411884f71eed00ae064820b0b2a09dc10b832b03960bfc151830d1002026418b8135028a1bcc0fd81ef111a001458d8c7318ce00ac11f86bc805300340018826801b080c006802900da00a4101800d050a00f418f8773008d00f62c8828504220162014c203001a000c01b85f9010a00a40af8e950cd612fc064826506221d2c38986310d3e1a1c01e8879027201dc08789db054a0bec078403d8006276c0af874b019217e4389869f007a24f4094816e807b19ac18882fb021e3b7a014c085000600dc014889901b6276a014c0370406021401483150e960c4400185f90e32) (q (ReplayFast.packedGroup 6 0x2401940459d6228fa020c00d0082048402240418082371c0224041801a0024020883b0112089a020c00913a201b4004806f008200243b68db50a962a645618a8714de11ec55f406f801a020c004806d001a1cb403484ad152e13745428add0d9901b6006800902a601044e74049809223fa02dc00900b301044e8404d8c3e1c1436b8a99112a28cc25b8aa480930b944e7404580122b12006c00913a20034004804185d22b1201ec0090ca900ce3158a49137d0036004800d1d5d00864da82e114850036004800d1b6a24040048020801b00340198dc7034100ce00681a10eda00340fc833d001a00240a78e5d08f200cc13787e5006d00ce3b681f906720c7c68481ef1cba18542508221046e069c7a8801101d60e1c6cd8633009100360068dc7005f0024480802185ca274200ec021005d00360208e5d08f21db42a580090fca09bc00684a1007a099400e87190d8e2ac43978032807b397400684a1001209bc3f28479067a053c01bc01d0e321b1c5588d6f083600ce4e681c101be2a0a006c76d001a07cc0fe81d71cf600cc17a84c30eda07cc0eb8e7b0c2a17fc01b82cd1e66021a01bc11f027100ce0048e5d08f2135c00781b8801b0bd430a832b1cba11e419c833d063e003426184130442188c3b686670279007e72d85fd13a100360a782210c46072c00481191c6a059406681930156030c0ff82bf003e09bc3f2800f04c605dc2dc8aed1ac6396c006402f824a20ca00bc03d002d008622482e510a9007e10e8956803b17ec2fe89a6801f104444a80db112a28cc5588aa51532055418c400d938a223c5508a2f0bfa0a940f84009801e0024006803712160bac52b400f8002003c004803705ca276a007c009001a00dc48540098e2a0024006800f0042007430a85ff0066007c09080eb1ca60e0c252836f00da00bc1b080450ad201ac03d40458166025c007805b013e05ec147808b0e8a0112017c0090066007c30a8e53094a01b40178c49013100be00f86151ca6002439c8033094a0134036401f8012003c019800d0166025c02d809f00ea01cc00f876d005e39440e180510b8a170c2c5402f80121db400685730e4200240078059012e02843b6800d0ae6397401980b300b617fc12e80510a4a14bc26c86c1057a005c785802e80b3397402c84a880db0b943c340598c4a002404b800d001e016c0378071025a028404b809f0ece05943f94033801200343a940098c2a002472985ff00661c5402c806d0132025403b40998242003430a8e53070615a438a854b08f202c41b084350d921b6c39886d30a1e13e4172891a80db18540048e53094a1c5405b8059801200340198059015a18541c18e530bfe01b404ac599024e14c2036c5690a9611e42ff806d097e2e3a036c361028e1b2436d8ca9117230a445340598c2a394c252809880671c5403680090066025405785ff00b20132058c421083e0b944d8404d812a18541c1854b1ca6129423c8361028e1b2410586db097a13bc2898369067a07843eb804c815f002430a8e53094a02da04ac7150c2a0e0c2a58e53094a11e4090800d017a02ec0458095031602bc21088fb06c202c426f8c28815f0b9405740bd8c2a394c1c1854b094a11e4516829911c602de17289ae80671c540194099801a23aa019c009013221ec0194059845a3a52019c0090c2a394c1c1800d0a96129423c81210bf202dc02c8095006618ac1b081ed0d921b1c36d83cb0a2622bc468818d0d9902de00486151ca6129423c800d11d623cc41b88bf119a382c33181110d86053c34f81750675026630a83830a96394c2528479001a026405d809500660c1405b40bb8cd63a5443c831f1cfd02660068098816f18ac47140998c2a394c1c1854b094a11e441582d111c623aa04ac09505ca0bac4c2409591a60b84459405980b220b41708830806700cc458408d86c20ef2020c6150df1002638a800900d900ce17088ce801300240208615012a0e0c2b4800d0e2e14c40318033011a0da4172827f135e0d8402b8b7f03be074c022851b16dd023618f84190b4e06a40c98c7503b614cc2c1803f09a900ce47c88bf0a62053c38b831104fe394c1c1854b08f223ac1b0808d0dba3c1406f88cd11ce0bfc3308099006623d2057c2eb13010256020800d1cba11e404a80af001a1db42a58e5d08f2025417289af1d36276204ac8bf11d623341b0862d05fe07aa020c7150012010404a40b185d6260a020c615070615a42a58625001a010405782e513aa26ec1268813133d010602088f8812b00240068095015b01dc5c388dc812b00343b68e5d0a9611e404a80ad05ca2762056c00d0eda152c72e8479012a02b4057c2e5139102b62fc82e512fa045c42e809b8986082a04ac9090bf2025445f88f9119a106c31682ff1ade04040b140958656085c2fc88bf11f21d443a788cd08360a8431683510c7e2d246b786dd09ca0542047c6af0dba059a004c715001201b603b806c81170bac172890e80ef0bac172898e80db003446e800d170d016617582e51091012e1b08200808f37f41b440418bf2233448288f311e202fc45f400980020022017c10301ea2cb2016c0c1027d00a61b482471aba0924607401b80b20014356821f18d9005e62c81e51625002600681a11cba1db42a585ff003639442c88035002e026418b83690052) (ReplayFast.packedGroup 6 0x446a400f800a00245078013001e005600488831431003e0048a130f662854009800f12d2005450b854d0706184c50380050ef209347bc89fa802b002400583830c26281c30287b3142a06bc4988551049a01744fd859d0b2e1722009c0010015003e004896905ca00aa006c4150075002e00489eb05c20bac4b4800311910016007800d06ea002400a8723001a0dd4007801700321dcc00d8ead1c2e00e4134800d06ea003c00a801700321dcc33d800b1d5a001438780130012009403c86f30d4d006e0068375001e005400b80190ee6002c004802700360c5413b8205040e05cc18d81bb0152134c1c084f108a9009e0068375001e005c00c87730016002401380c9062a09dc0ea85e5040a081c0b9831b037602a4269838109e2149c2ef8edb0ca5009e013873d097a067a013c77300120ce4102820704be362c0b980a91ea20e042ef401b80121a9c0098091004a01e400d4025801227e44ce401b8cf6001633780048033002416b896700120b5c00d400f801a0dd40008016801b003c000800d002a3b140048015001a286200ac0090665004e00982d505be0b7442d80031069004e004886905d20bbc4228003105d0036007800b00120bcc3d9800100260054433886310c221141bb80df001a323c2a88864802b004c0048a0700121ecc0098a150012003c3d9800105e6004c00c8029002a0ddc0068c8f0aaa285a006c0091dd600340a6831d1a1a029c01380ef0392050c01280fb0e3e0e8c58d402980120bcc0078001002600643d9802912ca2584455855906ee015c647800d164d00a600482e5119100560d78009050a21643ae8ead001a00544928929124e24b41ae837700fe31f200cc0dd01b6257a00ac2850eba001403c89ef13ea0ddc647855113e5004e16a800f000226ec179800f00020b544d782d5001e00043d9801306ee2752009c41f01ca002c179800f000218a423c83830c0a0b5422c86d10d8a12d44288d330ed21cb2007c00b0012005c31482f30706184423c86050026000c00a82d905ba20c446888d9119e003c25a8377083e0efa00ac0130006002446482eb13d5004e0098009002a0b844b44015801227aa009c2d505b221244c089831316107c25a80e506ee0efa008c011001225a416c898e8023002416a82e113d5002e00880130016005a009c011097e19ac74a815f0e72095401680a8802300641c18611005e19ac004837501de029c00a8029038e22040f38f1300223bac0094029870618441ba800d0d1e00a200ac0190bfe12fc31a80190706029c017866b0bfe12fc00a84f30512000c308800906ea03bc179803300520c740068027032e08ac38140298cd600a42ef4033813a029c02383710519005600c862900120dd407784bf09da00543f940198012006400bc017103100be004878c802b3ab409f400b801200540058322802b0dd400480ef0cd600d41c1862905e600bc1ba814d0012050c00a87f7146a0ddc6508cc71639004605180111b920e7c5c84029801200a405280f5146a25042a88032806b3ab425f80e9055a3862019cc97191e0e343478c86806304343b8402f8c22185c256402b801222fc16a88c8802f000c00b4029805200ac06a8cf080570e441cb8cdc805333a467183a319b100960278025165e145c5a2402587620eac66e4023801a3bac18e802501da09b2010c55d0aaa272a00fca5d1ad20ebc1ca8b60803b030c2a0401b918e0b5445e4017801205a2009c0b500be2e441d18b8a80230ec41cb8b8c801f230407288d0801b053418e809d0419002600680091035003638a802f00260034004800f02420162006c01100da0024562800d04ee003c0048e5d04de11e4250833d029e00dc4e882ff1465003e00780139b8e016a007c00f0012004c328800d10f6004c004800f0ca20bf40108153008a185472984790e5a00ca009c00f001a002402c8277067a00ac72e400f80120164006800f01360bd2007c06d002600340048347001e36d405c400f84ee00241388e5d067a11e40a782db04de003c00f8ab08027004c0068277042e0bd46bd84ab0656072c00482af0e5a010c63b8515037a31ac11f81b31d461a3413386b701562b82009c5a1001a005c18e8009002618742ab849d0a6a1df425785711bd20ddc0268aae8027003400980179b6a06c2009c4d7002639740be80668027130433384ae801b0034008c61d00b50036020800d00120044090804880230044020803d0012012400680090eda39740a98e510a9611e43f2826f002e02ec039801305ca27344cb88bb10a9005e728800d0176003425e800902a601cc13787e51ca21db42ff81a10e5a004c00b833d06761f5c02a80c10fe60b947ad82bf00fa215200bc16100c600c473d8016802723bc18488328023010401e804100de002403280490b2200340088e95050e0aa2008c00d006a054c004807506d21db400885c30fae0f5c325811b00390046006815300121cb403a80710c2a17fc0d083370b96004408e80eb00d61fcc030864d00261ab43e98623010a315a008c1a100460044783862300c2024c028801b005101d63218e5c80cb010403781a10012165c03a89cf12b22a5c47f8575157a13440c48065010101d6034800c80e723a417289a680e32294172891880df00242b9876d15890106020806d80123aba019c41f07fa))) (q (ReplayFast.packedGroup 5 0x1400382d505be005c2b689d4800f0074015800f002a15b400380091429006e3a08361011d001e00f80150036001c00e802b05c200cc090800f001215bc50980db001e152c00484f9006a2814500808d096900d61868009006a012c4fe4035801200da019c009094a00344f5402986be115c71e8028800f00542ff8515003e003c00e80090036001c056882f1d2a12fc31a85c50ae5001e0048a1305c200244f5800f0ade00cc0908009000e129401b8a068067002450b401b802a00c400f82e1001227ac007854b0066002450989dd126218b400d40338bfe002418a80c90ec6205c50989fb13ba18b417f817880630074015401f801225a200ec2dd00120b944b4401b861600ca006c001000e39744b48007003a00341c5871b1cba26ec0728377090e008c646401980022762003c0071ca617ac223803500321c6c72e801f05aa006a00fc0350032001c0068e5d1d42320c1b08eb28037281423f8a0080330b943148e5d05aa007a003c0351cba0b5450b82d5053e18a472e856f000e006438b827f0b32006c00f8051007e090c018401f8ade232200cce5d0e3618a416a856f000e0e2c775829f0342006400f403585aa007472e8a1309f200d41ac86290a96142c37286d91ca6181438d8a0706ee147c0d585b30bfe384437686b10072007438d8e5d140e0ddc314854b00a6121c1db40399cba284c01c8187031e07fc13b89308073397400e8a1309f20034314854b0692277201ac01d1ca617ac38d8e5d05aa281c5098035141e2eb401bc2e7140500d601689fb05ce093c501401d803a0e2c72e82d514290076000838b13a9003672985ed07160aac006803713a9003638d8035001a394c2f682ab03c5001e003801d067900d601a80371ca617b415585eb07161c6c1bb89af07f6111c4e484d708223bac2408de6806f0b54006403581be003472985ed05561c6c4dd8037139200d445f841f13a206b448e8e26806b1c6c01a89ba806f394c2f682ab085e393434040359812276417389d0801b394c2f682ab0bd60e2c314871b1cba281c50a8969001a15bc509803514060384012886b1bfa27ea01ac3fb0cfe00d401689fa801b394c2f682ab1cba25a42fe871b140e17ac01c886b01c20c3450183fb0cfe111c50789fb001a095c1ac803707b204ac27440399ca617b41558e5d12d217ac76a80df140500de2658a0a806b0b9446140278206009a019c4f9042500be2b7825a805b154412640298aaa34b2013c55d07fd00963b487fd08ad006e7ae8e690465006648688ab113a063c4624017802e006c00080188037000c4ed4005801e0b5400289c90006003c00282d905ba) (q (ReplayFast.packedGroup 3 0x5c0028031005e0042002c00705aa0b644c7800705aa006400382d513a20024002800705aa0b7c00b80311b6a006c4d7862513aa26ec0168f79133d002600382d505be005c0188db50041001600382d5003a22fc002800705aa0b7c00b89c902420b64004856f0ada003c006898d1312260c243837701ca00541738980802b1294423802319c90036006800705aa0b7c00b80691391003600382d505be005c4e4800d094a0014007856f0a96048400a89cd136a269c23d8996802b001c16a82df002e27242528479001e00142b7812109f2005400f89a11326009c465401f85ce00a44c84015935626e4012899a801f) (ReplayFast.packedGroup 0 0x50002001c00188dd05b2002a003c2dd0026001600382d505be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22089 : (runProg 6 (evenMask 217) (s22089,get4 s22089 0) p22089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h74 h76 h79 h93 h94 h100 h104 h109 h114 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22089 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4651 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1018 u92 92),Z5470,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1997 7),Z6932,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z287,Z5014,Z287,Z287⟩,⟨Z1224,(R (R Z5773 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u36 Z2247 36),(R (R Z7147 u74 74) u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3524⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u62 Z1509 62),Z6720,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2547 121),Z7299,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3840⟩,⟨⟨(R u65 Z854 65),Z5342,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,Z6832,Z1808,Z1808⟩,⟨(R u117 Z2758 117),Z7602,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u54 54),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2089 57),Z7003,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3105⟩,⟨⟨(R u71 Z326 71),Z5060,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1299 28),(R (R Z5817 u109 109) u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2271,Z7180,Z2271,Z2271⟩,Z3608⟩,⟨⟨Z652,(R (R Z5207 u63 63) u127 127),Z652,Z652⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z6743 u74 74) u104 104),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2640,Z7403,Z2640,Z2640⟩,Z3881⟩,⟨⟨(R Z912 u114 114),Z5373,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1829 36),Z6863,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2848 u53 53),Z7661,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4332⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4931 u114 114),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u7 Z1137 7),(R (R Z5616 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,(R Z7062 u74 74),Z2164,Z2164⟩,Z3337⟩,⟨⟨(R u71 Z363 71),Z5089,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1385,(R Z5860 u114 114),Z1385,Z1385⟩,⟨(R u126 Z2391 126),Z7227,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3696⟩,⟨⟨(R u7 Z707 7),(R (R Z5246 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z6761,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,Z7472,Z2661,Z2661⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z964,(R Z5395 u109 109),Z964,Z964⟩,⟨(R Z1897 u53 53),Z6882,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7769,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4956,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u71 Z1174 71),(R (R Z5716 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2224,(R Z7089 u74 74),Z2224,Z2224⟩,Z3452⟩,⟨⟨Z459,Z5141,Z459,Z459⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z6213 u104 104),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2459,Z7270,Z2459,Z2459⟩,Z3762⟩,⟨⟨Z804,Z5318,Z804,Z804⟩,⟨(R u36 Z1726 36),Z6799,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2682 36),Z7518,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z4212⟩,⟨⟨(R u28 Z984 28),Z5434,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1971 u104 104),(R Z6900 u74 74),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2949 121),Z7813,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4672 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5485 u109 109),Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z6938,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z293,Z5019,Z293,Z293⟩,⟨Z1229,Z5780,Z1229,Z1229⟩,⟨(R u12 Z2252 12),(R Z7151 u74 74),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3545⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R (R Z5191 u63 63) u127 127),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u62 Z1516 62),Z6725,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2570,Z7326,Z2570,Z2570⟩,Z3861⟩,⟨⟨Z875,(R Z5346 u114 114),Z875,Z875⟩,⟨(R Z1816 u100 100),Z6838,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7613 u104 104),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4732 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R (R (R Z5560 u93 93) u109 109) u114 114),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z7038 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5072 u63 63) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7185,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3613⟩,⟨⟨Z657,Z5213,Z657,Z657⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6748,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2645,Z7438,Z2645,Z2645⟩,Z4064⟩,⟨⟨(R Z916 u114 114),Z5377,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1833 36),Z6867,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u117 Z2855 117),Z7676,(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4939,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5626 u109 109) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2185 u74 74),(R Z7070 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3378⟩,⟨⟨Z387,(R (R Z5101 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1389 u92 92),(R (R Z5868 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2401,Z7242,Z2401,Z2401⟩,Z3712⟩,⟨⟨(R u7 Z720 7),Z5272,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z6773,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z7483,Z2665,Z2665⟩,(R Z4166 u114 114)⟩,⟨⟨Z969,(R (R Z5402 u63 63) u127 127),Z969,Z969⟩,⟨(R Z1919 u109 109),(R Z6887 u74 74),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2926 u128 128),(R Z7777 u104 104),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4516⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4964,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1204,(R Z5738 u114 114),Z1204,Z1204⟩,⟨Z2234,(R Z7101 u74 74),Z2234,Z2234⟩,Z3472⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5151 u114 114),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6469,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7276,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3778⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z5326 u63 63) u127 127),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6803,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2697,(R Z7547 u104 104),Z2697,Z2697⟩,(R Z4223 u109 109)⟩,⟨⟨(R u28 Z990 28),Z5441,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1975,Z6906,Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z7828,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4684 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u53 53),(R Z5496 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2033,Z6953,Z2033,Z2033⟩,(R u121 Z3046 121)⟩,⟨⟨Z297,Z5037,Z297,Z297⟩,⟨Z1235,(R (R Z5788 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u36 Z2256 36),(R (R Z7158 u74 74) u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3563⟩,⟨⟨Z609,Z5197,Z609,Z609⟩,⟨Z1553,(R Z6733 u74 74),Z1553,Z1553⟩,⟨(R Z2585 u54 54),Z7364,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3868⟩,⟨⟨Z885,Z5363,Z885,Z885⟩,⟨(R u36 Z1821 36),(R Z6851 u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7621,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4908,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1123 u94 94),(R Z5570 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,(R (R Z7048 u74 74) u104 104),Z2145,Z2145⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u7 Z338 7),Z5078,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1346 28),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7200,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3658⟩,⟨⟨(R Z677 u46 46),(R (R Z5221 u63 63) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1614,Z6752,Z1614,Z1614⟩,⟨Z2651,Z7453,Z2651,Z2651⟩,Z4084⟩,⟨⟨Z940,(R Z5382 u109 109),Z940,Z940⟩,⟨(R u36 Z1837 36),Z6872,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2876 u127 127),Z7699,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4358⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4944 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R Z7076 u74 74),Z2189,Z2189⟩,Z3386⟩,⟨⟨(R u65 Z427 65),Z5118,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1395 28),(R Z6030 u74 74),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2426 u63 63),(R Z7260 u104 104),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3718⟩,⟨⟨(R u12 Z765 12),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u65 Z1701 65),Z6785,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u36 Z2669 36),(R Z7496 u104 104),(R u36 Z2669 36),(R u36 Z2669 36)⟩,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z973,(R (R (R Z5407 u63 63) u114 114) u127 127),Z973,Z973⟩,⟨Z1931,(R Z6892 u74 74),Z1931,Z1931⟩,⟨(R u57 Z2938 57),Z7784,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4543⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4972 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,Z5745,Z1212,Z1212⟩,⟨Z2238,(R Z7114 u74 74),Z2238,Z2238⟩,Z3501⟩,⟨⟨(R u12 Z547 12),(R (R Z5164 u63 63) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u28 Z1416 28),Z6694,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7285 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R Z5331 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6811,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7557 u104 104),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z4243⟩,⟨⟨Z1002,Z5457,Z1002,Z1002⟩,⟨(R u7 Z1984 7),Z6913,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R Z7845 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4627 u109 109) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R (R Z5508 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2044,Z6976,Z2044,Z2044⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z5056 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 (R u12 Z2260 12) 36),(R Z7167 u74 74),(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3570⟩,⟨⟨Z625,(R Z5202 u114 114),Z625,Z625⟩,⟨(R Z1577 u63 63),(R Z6739 u74 74),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2623,Z7384,Z2623,Z2623⟩,Z3876⟩,⟨⟨Z901,Z5368,Z901,Z901⟩,⟨(R u36 Z1825 36),(R Z6858 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2813 126),Z7628,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4921,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2160,(R Z7056 u74 74),Z2160,Z2160⟩,Z3321⟩,⟨⟨(R u7 Z343 7),Z5083,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1378,(R (R Z5852 u63 63) u127 127),Z1378,Z1378⟩,⟨(R Z2319 u46 46),Z7221,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3674⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z5228 u93 93),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6757,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2657,Z7459,Z2657,Z2657⟩,(R Z4100 u114 114)⟩,⟨⟨Z948,Z5387,Z948,Z948⟩,⟨(R u36 Z1844 36),(R Z6876 u104 104),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2888,(R Z7724 u104 104),Z2888,Z2888⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨Z179,Z4949,Z179,Z179⟩,⟨(R u71 Z1167 71),Z5710,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,(R Z7084 u74 74),Z2213,Z2213⟩,Z3443⟩,⟨⟨(R u12 Z441 12),Z5122,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R (R Z6150 u74 74) u104 104),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z7265,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3754⟩,⟨⟨Z782,(R Z5301 u114 114),Z782,Z782⟩,⟨Z1712,Z6793,Z1712,Z1712⟩,⟨(R u36 Z2676 36),Z7506,(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z4196⟩,⟨⟨(R u28 Z978 28),(R (R Z5416 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6896 u74 74) u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2943 57),Z7799,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4559 u109 109)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4978 u63 63) u93 93) u127 127),Z267,Z267⟩,⟨Z1220,Z5754,Z1220,Z1220⟩,⟨Z2242,(R Z7139 u74 74),Z2242,Z2242⟩,Z3517⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z5177 u63 63) u127 127),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1469,Z6716,Z1469,Z1469⟩,⟨(R u57 Z2509 57),Z7293,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3828⟩,⟨⟨(R u65 Z847 65),(R Z5337 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z6816,Z1791,Z1791⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z7583 u104 104),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z1009,Z5462,Z1009,Z1009⟩,⟨(R u7 Z1992 7),Z6923,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4645 u63 63) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4652 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1020 u92 92),(R (R Z5472 u63 63) u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2016 71),Z6933,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z288,(R Z5015 u114 114),Z288,Z288⟩,⟨Z1225,(R Z5776 u114 114),Z1225,Z1225⟩,⟨Z2248,(R Z7148 u74 74),Z2248,Z2248⟩,Z3530⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5185,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u62 Z1510 62),Z6722,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2548 121),Z7300,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨(R u65 Z856 65),Z5343,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u100 100),Z6833,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u117 Z2761 117),Z7605,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u54 54),(R Z5549 u93 93),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2095 57),(R Z7022 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u71 Z328 71),Z5066,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z1300 28),(R (R Z5825 u109 109) u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2274,Z7181,Z2274,Z2274⟩,Z3609⟩,⟨⟨Z653,Z5209,Z653,Z653⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z6744 u74 74),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2642,Z7405,Z2642,Z2642⟩,Z4056⟩,⟨⟨(R Z913 u114 114),(R Z5374 u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1830 36),(R Z6864 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7667,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4934,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5619 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2167,(R Z7064 u74 74),Z2167,Z2167⟩,Z3372⟩,⟨⟨(R u71 Z365 71),Z5095,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1386,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1386,Z1386⟩,⟨(R u126 Z2393 126),Z7232,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3707⟩,⟨⟨(R u7 Z710 7),Z5261,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z6762,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,(R Z7474 u104 104),Z2662,Z2662⟩,Z4126⟩,⟨⟨Z966,(R (R (R Z5396 u63 63) u109 109) u127 127),Z966,Z966⟩,⟨(R u117 Z1900 117),(R Z6884 u74 74),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2911,(R Z7771 u104 104),Z2911,Z2911⟩,Z4464⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4957,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u71 Z1175 71),(R Z5732 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2225,(R (R Z7090 u74 74) u104 104),Z2225,Z2225⟩,Z3454⟩,⟨⟨Z465,(R Z5142 u114 114),Z465,Z465⟩,⟨(R u28 Z1407 28),Z6270,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2463,(R Z7273 u104 104),Z2463,Z2463⟩,Z3763⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5321 u114 114),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1729,Z6800,Z1729,Z1729⟩,⟨(R u36 Z2683 36),Z7519,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4215⟩,⟨⟨(R u28 Z985 28),(R Z5437 u114 114),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1972 u104 104),Z6901,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2951 121),(R Z7823 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4592 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4674 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z6939,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z294,(R (R Z5020 u63 63) u127 127),Z294,Z294⟩,⟨Z1231,Z5781,Z1231,Z1231⟩,⟨(R u36 Z2253 36),(R (R Z7153 u74 74) u104 104),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3546⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z5192 u63 63) u127 127),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u62 Z1518 62),(R Z6726 u104 104),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2581 u54 54),Z7329,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3862⟩,⟨⟨Z877,Z5347,Z877,Z877⟩,⟨Z1817,Z6848,Z1817,Z1817⟩,⟨(R (R u117 Z2769 117) u125 125),Z7615,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4904,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,(R (R Z5564 u93 93) u109 109),Z1115,Z1115⟩,⟨(R u121 Z2123 121),(R Z7044 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z334,Z5073,Z334,Z334⟩,⟨(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R (R Z1337 u74 74) u92 92) u94 94)⟩,⟨(R Z2291 u76 76),Z7193,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3620⟩,⟨⟨Z663,(R Z5216 u114 114),Z663,Z663⟩,⟨Z1606,Z6749,Z1606,Z1606⟩,⟨Z2646,(R Z7439 u104 104),Z2646,Z2646⟩,Z4080⟩,⟨⟨Z917,Z5379,Z917,Z917⟩,⟨(R u36 Z1834 36),(R Z6869 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2857,Z7677,Z2857,Z2857⟩,(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4941,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2186 u74 74),(R Z7073 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3382⟩,⟨⟨(R u1 Z392 1),(R Z5102 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1390 u92 92),(R Z5958 u74 74),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2402,Z7244,Z2402,Z2402⟩,Z3713⟩,⟨⟨(R u7 Z723 7),Z5275,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z6777,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2666,Z7484,Z2666,Z2666⟩,(R Z4168 u114 114)⟩,⟨⟨Z970,(R Z5403 u114 114),Z970,Z970⟩,⟨Z1924,(R Z6888 u74 74),Z1924,Z1924⟩,⟨(R (R Z2928 u104 104) u128 128),Z7780,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z4520⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4965 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1205,(R Z5740 u114 114),Z1205,Z1205⟩,⟨Z2235,(R Z7103 u74 74),Z2235,Z2235⟩,Z3491⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5156 u63 63) u127 127),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z6471,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7278 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3780⟩,⟨⟨Z811,(R Z5327 u93 93),Z811,Z811⟩,⟨(R Z1760 u100 100),Z6804,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2699,Z7548,Z2699,Z2699⟩,Z4227⟩,⟨⟨Z997,(R (R Z5442 u63 63) u127 127),Z997,Z997⟩,⟨(R Z1976 u104 104),Z6909,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2956 121),Z7830,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4618 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4686 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2038,Z6955,Z2038,Z2038⟩,(R u121 Z3047 121)⟩,⟨⟨Z298,(R (R Z5041 u63 63) u127 127),Z298,Z298⟩,⟨(R u57 Z1242 57),(R Z5794 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 (R u12 Z2257 12) 36),(R Z7162 u74 74),(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3566⟩,⟨⟨Z615,Z5198,Z615,Z615⟩,⟨Z1554,(R Z6734 u74 74),Z1554,Z1554⟩,⟨(R Z2586 u54 54),(R Z7372 u104 104),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3873⟩,⟨⟨Z888,Z5364,Z888,Z888⟩,⟨(R u36 Z1822 36),Z6854,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7624 u104 104),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z4307⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4915 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1124 u94 94),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,(R Z7049 u74 74),Z2151,Z2151⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z340 7),(R Z5080 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1347 28),(R (R Z5846 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,Z7203,Z2310,Z2310⟩,Z3663⟩,⟨⟨(R Z678 u46 46),(R Z5222 u93 93),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1623 28),Z6753,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2652,Z7455,Z2652,Z2652⟩,Z4088⟩,⟨⟨Z942,Z5383,Z942,Z942⟩,⟨(R u36 Z1838 36),Z6873,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2878,Z7701,Z2878,Z2878⟩,Z4360⟩⟩,⟨⟨⟨Z141,Z4945,Z141,Z141⟩,⟨(R u71 Z1161 71),(R (R Z5646 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,(R Z7078 u74 74),Z2198,Z2198⟩,Z3388⟩,⟨⟨(R u65 Z428 65),(R Z5119 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1396 28),(R Z6031 u74 74),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2432,Z7261,Z2432,Z2432⟩,Z3722⟩,⟨⟨(R u12 Z770 12),(R Z5292 u114 114),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1703 65),Z6787,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2671,Z7498,Z2671,Z2671⟩,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u28 Z975 28),Z5410,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,(R Z6893 u74 74),Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z7789 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4546⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4973 u93 93) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1213,(R (R Z5746 u63 63) u127 127),Z1213,Z1213⟩,⟨Z2239,(R Z7120 u74 74),Z2239,Z2239⟩,Z3503⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5171 u63 63) u109 109) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1449,(R Z6713 u74 74),Z1449,Z1449⟩,⟨(R (R Z2504 u104 104) u128 128),Z7287,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3824⟩,⟨⟨(R u65 Z840 65),(R (R Z5332 u93 93) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6812,Z1765,Z1765⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z7558 u104 104),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z4246⟩,⟨⟨Z1003,(R Z5458 u114 114),Z1003,Z1003⟩,⟨(R u7 Z1986 7),Z6918,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7846 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4628 u109 109) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R (R Z5515 u93 93) u114 114),Z1079,Z1079⟩,⟨(R u36 Z2047 36),Z6978,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z321 71),Z5057,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R (R Z5810 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2261 12),(R Z7168 u74 74),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3582⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z5203,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R Z1578 u63 63),(R Z6740 u74 74),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2632,Z7385,Z2632,Z2632⟩,Z3877⟩,⟨⟨Z902,Z5370,Z902,Z902⟩,⟨(R u36 Z1826 36),Z6859,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u126 Z2818 126),Z7637,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4923 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z5598,Z1129,Z1129⟩,⟨(R Z2161 u46 46),(R Z7059 u74 74),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3326⟩,⟨⟨(R u7 Z344 7),Z5085,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1379,(R Z5854 u114 114),Z1379,Z1379⟩,⟨(R u126 Z2386 126),Z7223,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3675⟩,⟨⟨(R Z702 u94 94),(R (R Z5229 u93 93) u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6758,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2658,(R Z7463 u104 104),Z2658,Z2658⟩,Z4112⟩,⟨⟨Z950,(R (R Z5389 u63 63) u127 127),Z950,Z950⟩,⟨Z1871,Z6878,Z1871,Z1871⟩,⟨Z2897,Z7727,Z2897,Z2897⟩,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4950,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u71 Z1169 71),Z5712,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2219,(R Z7086 u74 74),Z2219,Z2219⟩,Z3446⟩,⟨⟨(R u12 Z452 12),Z5125,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u28 Z1401 28),(R Z6154 u74 74),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7266,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3756⟩,⟨⟨Z798,Z5305,Z798,Z798⟩,⟨Z1720,Z6794,Z1720,Z1720⟩,⟨Z2677,Z7508,Z2677,Z2677⟩,(R Z4200 u93 93)⟩,⟨⟨(R u28 Z979 28),(R (R Z5417 u63 63) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1955,(R Z6897 u74 74),Z1955,Z1955⟩,⟨(R u57 Z2945 57),Z7801,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4560 u109 109)⟩⟩,⟨⟨⟨Z268,Z4986,Z268,Z268⟩,⟨Z1221,Z5759,Z1221,Z1221⟩,⟨(R u36 Z2244 36),(R Z7143 u74 74),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3519⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5178 u114 114),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1470,Z6717,Z1470,Z1470⟩,⟨(R u57 Z2515 57),Z7294,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3829⟩,⟨⟨(R u65 Z849 65),(R Z5338 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1802,Z6818,Z1802,Z1802⟩,⟨(R u117 Z2746 117),Z7586,(R u117 Z2746 117),(R u117 Z2746 117)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z1012,(R (R Z5463 u63 63) u127 127),Z1012,Z1012⟩,⟨(R u7 Z1993 7),Z6924,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4668,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1021 u92 92),Z5478,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2018 71),Z6934,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3018⟩,⟨⟨Z289,Z5016,Z289,Z289⟩,⟨Z1226,(R Z5777 u114 114),Z1226,Z1226⟩,⟨(R u12 Z2249 12),(R Z7149 u74 74),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3533⟩,⟨⟨(R u12 Z561 12),(R (R Z5186 u63 63) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u62 Z1513 62),Z6723,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7301,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3859⟩,⟨⟨Z859,(R Z5344 u109 109),Z859,Z859⟩,⟨(R Z1814 u100 100),(R Z6834 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2764 117),(R Z7607 u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z7032,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u71 Z329 71),(R Z5067 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1302 28),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2280,Z7182,Z2280,Z2280⟩,Z3610⟩,⟨⟨Z654,Z5211,Z654,Z654⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z6745 u74 74),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2643,Z7417,Z2643,Z2643⟩,Z4058⟩,⟨⟨(R Z914 u114 114),Z5375,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1831 36),Z6865,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u117 Z2852 117),(R Z7673 u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5620,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,(R Z7068 u74 74),Z2173,Z2173⟩,Z3373⟩,⟨⟨(R u71 Z366 71),(R Z5096 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1387,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1387,Z1387⟩,⟨(R u126 Z2394 126),Z7234,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3708⟩,⟨⟨(R u7 Z714 7),Z5266,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6763,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,(R Z7481 u104 104),Z2663,Z2663⟩,Z4128⟩,⟨⟨Z967,(R Z5397 u114 114),Z967,Z967⟩,⟨(R u117 Z1903 117),(R Z6885 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2917,Z7774,Z2917,Z2917⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4960 u114 114),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1182,Z5736,Z1182,Z1182⟩,⟨Z2226,(R Z7092 u74 74),Z2226,Z2226⟩,Z3456⟩,⟨⟨(R u12 Z503 12),Z5145,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6370,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7274,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3775⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5322,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1743,(R Z6801 u104 104),Z1743,Z1743⟩,⟨(R u36 Z2685 36),Z7533,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z4216⟩,⟨⟨(R u28 Z987 28),Z5438,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1973 u104 104),Z6903,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2952 121),(R Z7825 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4682 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u53 53),Z5491,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2023 71),Z6940,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z295,Z5022,Z295,Z295⟩,⟨Z1232,Z5786,Z1232,Z1232⟩,⟨Z2254,(R Z7154 u74 74),Z2254,Z2254⟩,Z3547⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5193,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u62 Z1519 62),(R Z6731 u74 74),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2582 u54 54),Z7337,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3863⟩,⟨⟨Z879,Z5349,Z879,Z879⟩,⟨(R u36 Z1819 36),Z6849,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7618 u104 104),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4905,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1118,Z1118⟩,⟨(R u121 Z2125 121),(R Z7045 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z336 7),(R Z5074 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u94 94),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R (R Z1340 u74 74) u92 92) u94 94),(R (R (R Z1340 u74 74) u92 92) u94 94)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7194,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3645⟩,⟨⟨(R Z675 u46 46),Z5217,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1611 28),Z6750,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2647,Z7440,Z2647,Z2647⟩,Z4082⟩,⟨⟨Z926,Z5380,Z926,Z926⟩,⟨(R u36 Z1835 36),Z6870,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u117 Z2863 117),(R Z7679 u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4942,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2187 u74 74),(R Z7074 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3384⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5114 u63 63) u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1391 u92 92),Z6006,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2403,Z7257,Z2403,Z2403⟩,Z3715⟩,⟨⟨(R u7 Z725 7),(R (R Z5276 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z6779,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,Z7490,Z2667,Z2667⟩,Z4182⟩,⟨⟨Z971,(R Z5405 u114 114),Z971,Z971⟩,⟨Z1925,(R Z6889 u74 74),Z1925,Z1925⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z7782 u104 104),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4966 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1207,(R Z5741 u114 114),Z1207,Z1207⟩,⟨Z2236,(R Z7107 u74 74),Z2236,Z2236⟩,Z3498⟩,⟨⟨(R Z543 u76 76),Z5158,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6521,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2487,(R Z7283 u104 104),Z2487,Z2487⟩,Z3782⟩,⟨⟨(R u1 Z814 1),(R Z5329 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6807,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2701,Z7550,Z2701,Z2701⟩,(R Z4230 u114 114)⟩,⟨⟨Z999,Z5454,Z999,Z999⟩,⟨Z1977,Z6911,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z7843 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4620 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4687 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),(R (R Z5502 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u36 Z2041 36),Z6963,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1265 121),Z5800,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2258 12),(R (R Z7163 u74 74) u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3568⟩,⟨⟨Z620,Z5199,Z620,Z620⟩,⟨Z1559,(R Z6736 u74 74),Z1559,Z1559⟩,⟨Z2613,Z7377,Z2613,Z2613⟩,Z3874⟩,⟨⟨Z891,Z5366,Z891,Z891⟩,⟨(R u36 Z1823 36),Z6856,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7625 u104 104),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4919,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2157 u46 46),(R Z7054 u74 74),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z341 7),Z5081,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1349 28),Z5850,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2316 u46 46),Z7204,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3670⟩,⟨⟨Z693,(R Z5225 u93 93),Z693,Z693⟩,⟨Z1640,Z6755,Z1640,Z1640⟩,⟨Z2655,(R Z7456 u104 104),Z2655,Z2655⟩,(R Z4092 u109 109)⟩,⟨⟨Z943,(R Z5384 u114 114),Z943,Z943⟩,⟨(R u36 Z1839 36),(R Z6874 u104 104),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2884,(R Z7718 u104 104),Z2884,Z2884⟩,Z4362⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4946 u114 114),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u71 Z1163 71),(R (R Z5651 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R Z7079 u74 74),Z2207,Z2207⟩,Z3390⟩,⟨⟨(R u65 Z430 65),Z5120,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z6142 u74 74),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R (R Z2449 u79 79) u109 109),Z7262,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3733⟩,⟨⟨(R u12 Z771 12),Z5296,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1704 65),Z6789,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u36 Z2672 36),Z7499,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4190⟩,⟨⟨Z976,(R (R Z5411 u63 63) u127 127),Z976,Z976⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6894 u74 74),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7792,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4548⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4976 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1217,Z5750,Z1217,Z1217⟩,⟨Z2240,(R Z7122 u74 74),Z2240,Z2240⟩,Z3505⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5172 u114 114),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1450,Z6714,Z1450,Z1450⟩,⟨(R (R Z2506 u104 104) u128 128),Z7288,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3825⟩,⟨⟨(R u65 Z843 65),(R Z5333 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1768 36),(R Z6813 u104 104),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7572,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z4247⟩,⟨⟨Z1006,Z5459,Z1006,Z1006⟩,⟨(R u7 Z1987 7),Z6919,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7849,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4642 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4698,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1082,Z1082⟩,⟨Z2054,Z6986,Z2054,Z2054⟩,Z3071⟩,⟨⟨(R u71 Z322 71),Z5058,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R Z5815 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z7173,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3585⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5205,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1579 u63 63),(R Z6741 u74 74),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2634,Z7393,Z2634,Z2634⟩,Z3878⟩,⟨⟨Z904,Z5371,Z904,Z904⟩,⟨(R u36 Z1827 36),Z6860,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2825,Z7639,Z2825,Z2825⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4924,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z5606,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u46 46),(R Z7060 u74 74),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3331⟩,⟨⟨(R u71 Z361 71),Z5086,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,(R Z5855 u114 114),Z1381,Z1381⟩,⟨(R u126 Z2388 126),Z7224,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3677⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5233 u93 93),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z6759 u104 104),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2659,Z7466,Z2659,Z2659⟩,Z4114⟩,⟨⟨Z952,(R Z5390 u109 109),Z952,Z952⟩,⟨Z1893,Z6879,Z1893,Z1893⟩,⟨(R (R Z2899 u54 54) u64 64),Z7728,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4951 u63 63) u127 127),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1171 71),Z5714,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2220,(R Z7087 u74 74),Z2220,Z2220⟩,Z3447⟩,⟨⟨(R u12 Z453 12),(R (R Z5126 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z6155 u74 74),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z7267 u104 104),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3759⟩,⟨⟨Z799,(R (R Z5312 u63 63) u127 127),Z799,Z799⟩,⟨(R u36 Z1723 36),Z6795,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2678 36),Z7514,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4203⟩,⟨⟨Z980,(R (R (R Z5430 u63 63) u93 93) u127 127),Z980,Z980⟩,⟨Z1960,(R Z6898 u74 74),Z1960,Z1960⟩,⟨(R u57 Z2946 57),(R Z7808 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4564⟩⟩,⟨⟨⟨Z269,Z5005,Z269,Z269⟩,⟨Z1222,(R Z5768 u114 114),Z1222,Z1222⟩,⟨Z2245,(R Z7145 u74 74),Z2245,Z2245⟩,Z3521⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5180 u114 114),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u62 Z1504 62),Z6718,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2516 57),Z7295,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3830⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,Z6823,Z1803,Z1803⟩,⟨(R u117 Z2748 117),Z7599,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4254⟩,⟨⟨Z1015,Z5464,Z1015,Z1015⟩,⟨(R u7 Z1995 7),Z6925,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4670 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1022 u92 92),(R (R Z5480 u63 63) u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2019 71),Z6937,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z290,Z5018,Z290,Z290⟩,⟨Z1228,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1228,Z1228⟩,⟨(R u36 (R u12 Z2251 12) 36),(R Z7150 u74 74),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3534⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5190,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u62 Z1515 62),Z6724,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7314,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3860⟩,⟨⟨Z864,Z5345,Z864,Z864⟩,⟨(R Z1815 u100 100),Z6837,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7612,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4730 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z7037 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3121 u92 92)⟩,⟨⟨(R u71 Z332 71),Z5068,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1313,(R Z5830 u109 109),Z1313,Z1313⟩,⟨(R Z2289 u100 100),(R Z7183 u104 104),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3611⟩,⟨⟨Z655,Z5212,Z655,Z655⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6746 u74 74),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2644,Z7428,Z2644,Z2644⟩,Z4060⟩,⟨⟨(R Z915 u114 114),(R Z5376 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1832 36),Z6866,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u117 Z2854 117),Z7674,(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4938 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5624 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,(R Z7069 u74 74),Z2183,Z2183⟩,Z3375⟩,⟨⟨(R u71 Z368 71),Z5100,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1388 u92 92),Z5866,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2396 u109 109),Z7235,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3710⟩,⟨⟨(R u7 Z719 7),(R (R Z5267 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z6764,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2664,(R Z7482 u104 104),Z2664,Z2664⟩,Z4130⟩,⟨⟨Z968,Z5401,Z968,Z968⟩,⟨(R u117 Z1909 117),(R Z6886 u74 74),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2925 u104 104) u128 128),Z7776,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4961,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,(R (R Z5737 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2233,(R Z7099 u74 74),Z2233,Z2233⟩,Z3458⟩,⟨⟨Z535,(R (R Z5147 u63 63) u127 127),Z535,Z535⟩,⟨(R u28 Z1409 28),(R Z6429 u104 104),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7275,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5325,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1756,Z6802,Z1756,Z1756⟩,⟨(R u36 Z2686 36),(R Z7541 u104 104),(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z4220⟩,⟨⟨(R u28 Z988 28),Z5440,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1974 u104 104),Z6905,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2953 121),Z7827,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4599 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4683 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1047 u53 53),(R (R Z5493 u63 63) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z2024 u104 104),Z6951,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u57 Z3034 57)⟩,⟨⟨Z296,(R Z5036 u114 114),Z296,Z296⟩,⟨Z1233,(R (R Z5787 u63 63) u127 127),Z1233,Z1233⟩,⟨(R u12 Z2255 12),(R Z7156 u74 74),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3550⟩,⟨⟨Z599,Z5195,Z599,Z599⟩,⟨(R u62 Z1520 62),(R Z6732 u74 74),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2584,Z7347,Z2584,Z2584⟩,Z3866⟩,⟨⟨Z882,(R (R Z5351 u63 63) u127 127),Z882,Z882⟩,⟨(R u36 Z1820 36),Z6850,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7619,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4305⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4906,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,(R (R Z5566 u93 93) u114 114),Z1121,Z1121⟩,⟨Z2136,(R Z7046 u74 74),Z2136,Z2136⟩,(R u62 Z3183 62)⟩,⟨⟨(R u7 Z337 7),Z5075,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z5838 u114 114),Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u100 100),Z7198,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3653⟩,⟨⟨(R Z676 u46 46),Z5220,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1612 28),Z6751,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2649,Z7443,Z2649,Z2649⟩,Z4083⟩,⟨⟨Z938,(R (R Z5381 u63 63) u127 127),Z938,Z938⟩,⟨(R u36 Z1836 36),Z6871,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u117 Z2864 117),Z7683,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4943,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5641 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u74 74),(R Z7075 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3385⟩,⟨⟨(R u65 Z424 65),Z5117,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1392 u92 92),(R Z6029 u74 74),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2405,Z7259,Z2405,Z2405⟩,Z3716⟩,⟨⟨Z758,(R Z5290 u109 109),Z758,Z758⟩,⟨(R u65 Z1700 65),Z6784,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,Z7495,Z2668,Z2668⟩,(R (R Z4185 u63 63) u127 127)⟩,⟨⟨(R u28 Z972 28),(R Z5406 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1928,(R Z6890 u74 74),Z1928,Z1928⟩,⟨(R u57 Z2933 57),Z7783,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4528⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4969 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1210,Z1210⟩,⟨Z2237,(R Z7112 u74 74),Z2237,Z2237⟩,Z3500⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5159 u114 114),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z6611 u104 104),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2493,(R Z7284 u104 104),Z2493,Z2493⟩,Z3784⟩,⟨⟨(R u1 Z817 1),(R Z5330 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6810,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2710,(R Z7552 u104 104),Z2710,Z2710⟩,(R Z4231 u114 114)⟩,⟨⟨Z1000,Z5455,Z1000,Z1000⟩,⟨(R u7 Z1981 7),(R Z6912 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R Z7844 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4688 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z5507 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u36 Z2042 36),Z6965,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z318 71),Z5054,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),(R Z5805 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2259 36),(R (R Z7165 u74 74) u104 104),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3569⟩,⟨⟨Z621,Z5201,Z621,Z621⟩,⟨Z1574,(R Z6737 u74 74),Z1574,Z1574⟩,⟨Z2620,(R Z7383 u104 104),Z2620,Z2620⟩,Z3875⟩,⟨⟨Z892,(R Z5367 u114 114),Z892,Z892⟩,⟨(R u36 Z1824 36),Z6857,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u126 Z2812 126),Z7627,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4920 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1127 u94 94),(R Z5584 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2159 u46 46),(R Z7055 u74 74),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3319⟩,⟨⟨(R u7 Z342 7),(R Z5082 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R (R Z5851 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2318 u46 46),Z7207,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3671⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5227 u93 93) u109 109),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6756,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2656,Z7457,Z2656,Z2656⟩,Z4096⟩,⟨⟨Z945,Z5385,Z945,Z945⟩,⟨(R u36 Z1842 36),(R Z6875 u104 104),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2885,(R Z7723 u104 104),Z2885,Z2885⟩,Z4364⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4947,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u71 Z1165 71),(R (R Z5652 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R Z7083 u74 74),Z2210,Z2210⟩,Z3415⟩,⟨⟨(R Z436 u74 74),(R Z5121 u114 114),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u28 Z1398 28),(R Z6146 u74 74),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7263,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3735⟩,⟨⟨(R u12 Z777 12),(R Z5300 u114 114),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1706,Z6790,Z1706,Z1706⟩,⟨(R u36 Z2674 36),Z7504,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4192⟩,⟨⟨Z977,Z5415,Z977,Z977⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6895 u74 74),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2942 57),(R Z7798 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4556⟩⟩,⟨⟨⟨Z247,(R Z4977 u93 93),Z247,Z247⟩,⟨Z1219,(R (R Z5752 u63 63) u127 127),Z1219,Z1219⟩,⟨Z2241,(R Z7124 u74 74),Z2241,Z2241⟩,Z3506⟩,⟨⟨(R u12 Z551 12),Z5175,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1461,Z6715,Z1461,Z1461⟩,⟨Z2507,Z7291,Z2507,Z2507⟩,Z3827⟩,⟨⟨(R u65 Z845 65),(R (R Z5334 u93 93) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1773 36),Z6814,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2717 u100 100),Z7582,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z4248⟩,⟨⟨Z1008,Z5461,Z1008,Z1008⟩,⟨(R u7 Z1990 7),Z6920,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7851,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4702,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R Z5532 u93 93),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6988,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z325 71),(R Z5059 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,(R (R Z5816 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2269,Z7174,Z2269,Z2269⟩,Z3589⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z5206,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1584,(R Z6742 u74 74),Z1584,Z1584⟩,⟨Z2637,Z7398,Z2637,Z2637⟩,Z3879⟩,⟨⟨Z907,(R (R Z5372 u63 63) u127 127),Z907,Z907⟩,⟨(R u36 Z1828 36),Z6861,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2831,Z7654,Z2831,Z2831⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4927,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5611 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2163,(R Z7061 u74 74),Z2163,Z2163⟩,Z3335⟩,⟨⟨(R u71 Z362 71),(R (R Z5087 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1384,Z1384⟩,⟨(R u126 Z2390 126),Z7225,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3679⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1659,Z6760,Z1659,Z1659⟩,⟨Z2660,Z7468,Z2660,Z2660⟩,Z4116⟩,⟨⟨Z958,(R (R Z5391 u109 109) u114 114),Z958,Z958⟩,⟨(R Z1895 u53 53),Z6881,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7729,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4955,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u71 Z1172 71),Z5715,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2222,(R Z7088 u74 74),Z2222,Z2222⟩,Z3451⟩,⟨⟨(R u12 Z456 12),Z5138,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z6162 u74 74),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2454,Z7268,Z2454,Z2454⟩,Z3761⟩,⟨⟨Z800,Z5317,Z800,Z800⟩,⟨(R u36 Z1724 36),Z6798,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2680 36),Z7516,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4211⟩,⟨⟨(R u28 Z981 28),Z5433,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1969,(R Z6899 u74 74),Z1969,Z1969⟩,⟨(R u57 Z2948 57),(R Z7810 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4567 u114 114)⟩⟩,⟨⟨⟨Z270,Z5012,Z270,Z270⟩,⟨Z1223,Z5772,Z1223,Z1223⟩,⟨(R u12 Z2246 12),(R Z7146 u74 74),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3522⟩,⟨⟨(R u12 Z557 12),(R Z5181 u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u62 Z1507 62),Z6719,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7298,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3831⟩,⟨⟨(R u65 Z853 65),Z5341,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,Z6831,Z1805,Z1805⟩,⟨(R u117 Z2757 117),Z7601,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4256⟩,⟨⟨(R Z1017 u92 92),(R Z5467 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1996 7),Z6926,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22089 ok22089)
