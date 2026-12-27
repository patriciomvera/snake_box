import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s22893 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112161729495116) (lf 90117) (lf 90117)) (node (lf 16040452267) (lf 1130488178797658132) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 1071984265803972646) (lf 117112149942421) (lf 117112149942421)) (lf 3391803)) (node (node (lf 352267) (lf 954868686333313078) (lf 352267) (lf 352267)) (node (lf 1581245) (lf 1130514568285077542) (lf 1581245) (lf 1581245)) (lf 15504007363) (lf 3408255)) (node (node (lf 10256632915856606773254) (lf 112163071803468) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412670172895966150788) (lf 134704133767248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407076245678) (lf 954873077803057163)) (node (node (lf 1843393) (lf 8412724220483030745172) (lf 1843393) (lf 1843393)) (node (lf 130306155323595) (lf 127555697999884) (lf 130306155323595) (lf 130306155323595)) (lf 210014640652382) (lf 819738701105381400))) (node (node (node (lf 1597575) (lf 125355869159524) (lf 1597575) (lf 1597575)) (node (lf 1387137825643986964) (lf 1130494776001740822) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568218308758) (lf 936859785516154954) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3195211)) (node (node (lf 1216014782356865030) (lf 8412670160794827784246) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 864796144299262110) (lf 138004279935018) (lf 864796144299262110) (lf 864796144299262110)) (lf 9003074085041039229124) (lf 109962706608200)) (node (node (lf 12416393367) (lf 125357211336804) (lf 12416393367) (lf 12416393367)) (node (lf 48933166964805) (lf 7674512142180183867400) (lf 48933166964805) (lf 48933166964805)) (lf 2023651) (lf 1026937269984591883)) (node (node (lf 8338730055520019054755) (lf 1026943867457142880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 1044943975133790228) (lf 7449747535) (lf 7449747535)) (lf 3383707) (lf 8265042148516679974936))) (node (node (node (lf 4630814725) (lf 12885639220) (lf 4630814725) (lf 4630814725)) (node (lf 105015642742935) (lf 1130507970409906202) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905995) (lf 999906875724726340) (lf 52232909905995) (lf 52232909905995)) (lf 3391845)) (node (node (lf 9731940489) (lf 1116998273187381306) (lf 9731940489) (lf 9731940489)) (node (lf 14161584323) (lf 1130514569895690302) (lf 14161584323) (lf 14161584323)) (lf 9076870068535266394310) (lf 9328869428)) (node (node (lf 1269909) (lf 1026930672914874440) (lf 1269909) (lf 1269909)) (node (lf 128107132035269) (lf 747672310840082440) (lf 128107132035269) (lf 128107132035269)) (lf 974951) (lf 1117015860944044043)) (node (node (lf 127005875298467) (lf 1130494775062216712) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040845519) (lf 1044957169407737878) (lf 16040845519) (lf 16040845519)) (lf 3293455) (lf 9150611964845915668504))) (node (node (node (lf 1237127) (lf 1008922871206674484) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 1130514568150859812) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 3457393)) (node (node (lf 14161207443) (lf 8412724206189379584058) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311491) (lf 1130514570432561222) (lf 125907840311491) (lf 125907840311491)) (lf 1630363545428901930) (lf 102263641948218)) (node (node (lf 1302679) (lf 1008918473160212556) (lf 1302679) (lf 1302679)) (node (lf 99740291179273090748661770) (lf 1044943974328483848) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9445854497302812360888) (lf 819738698689445912)) (node (node (lf 6862972516324592599178) (lf 1130525561388253192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 941365585509941392) (lf 828755801064947750) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260711) (lf 102266124976186)))) (node (node (node (node (lf 286739) (lf 116559776006228) (lf 286739) (lf 286739)) (node (lf 1466419) (lf 1130494775867523092) (lf 1466419) (lf 1466419)) (node (lf 134154714382484) (lf 1044943976610185258) (lf 134154714382484) (lf 134154714382484)) (lf 3547567)) (node (node (lf 1400971) (lf 105565330948150) (lf 1400971) (lf 1400971)) (node (lf 4228341791) (lf 137999850078246) (lf 4228341791) (lf 4228341791)) (lf 195719848542276) (lf 94568201674776)) (node (node (lf 12282159251) (lf 1026937276158738516) (lf 12282159251) (lf 12282159251)) (node (lf 98531217785703672605851654) (lf 1103512764549021776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974947) (lf 1117002668079775816)) (node (node (lf 2885984291) (lf 1026937270387376212) (lf 2885984291) (lf 2885984291)) (node (lf 130305886871693) (lf 1044919785877618708) (lf 130305886871693) (lf 130305886871693)) (lf 17249018081) (lf 7379535382582227583000))) (node (node (node (lf 1335443) (lf 900819985864507444) (lf 1335443) (lf 1335443)) (node (lf 34638307581975) (lf 1130514567211335702) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 127557308973136) (lf 66526426865737) (lf 66526426865737)) (lf 3178833)) (node (node (lf 1433745) (lf 8412724203990356328502) (lf 1433745) (lf 1433745)) (node (lf 12953575609) (lf 134703463465030) (lf 12953575609) (lf 12953575609)) (lf 9003074085041038983332) (lf 123156845821959)) (node (node (lf 101715094446217) (lf 136352327729258) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933166964745) (lf 7305586267904576503816) (lf 48933166964745) (lf 48933166964745)) (lf 2056403) (lf 123154362794074)) (node (node (lf 6778429477) (lf 1117019159479009382) (lf 6778429477) (lf 6778429477)) (node (lf 6375989319) (lf 127553281654804) (lf 6375989319) (lf 6375989319)) (lf 3260681) (lf 9150485864056349065240))) (node (node (node (lf 13221568645) (lf 12885770292) (lf 13221568645) (lf 13221568645)) (node (lf 9076626847213796245654) (lf 1130517866014703642) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 745549) (lf 1044949476047454278) (lf 745549) (lf 745549)) (lf 3359079)) (node (node (lf 1712273) (lf 8265042167208377647162) (lf 1712273) (lf 1712273)) (node (lf 15235342531) (lf 1130525565012131902) (lf 15235342531) (lf 15235342531)) (lf 128108608659657) (lf 9329000500)) (node (node (lf 1220749) (lf 1008916274808094792) (lf 1220749) (lf 1220749)) (node (lf 1044949476249747652) (lf 891813890416492552) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2040055) (lf 126450951569419)) (node (node (lf 1035927981531652230) (lf 138001058430984) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6510223437) (lf 101165405241370) (lf 6510223437) (lf 6510223437)) (lf 3227925) (lf 109962706092084))) (node (node (node (lf 4899151881) (lf 7114276916) (lf 4899151881) (lf 4899151881)) (node (lf 1414164371814629402) (lf 1130525563267301412) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15101321425) (lf 3252619)) (node (node (lf 10182981044251920580612) (lf 918844288031883336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 112713432342661) (lf 138001997561926) (lf 112713432342661) (lf 112713432342661)) (lf 15906480301) (lf 116561118134279)) (node (node (lf 12819095707) (lf 1117004865827717196) (lf 12819095707) (lf 12819095707)) (node (lf 927853687049044106) (lf 127552476348424) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056379) (lf 918817891967991832)) (node (node (lf 837765199679471754) (lf 1130534357481406472) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 909828290939273254) (lf 1728595) (lf 1728595)) (lf 3260715) (lf 12886311002)))) (node (node (node (node (lf 1106053) (lf 123156845822042) (lf 1106053) (lf 1106053)) (node (lf 12550856883) (lf 1130514567077117972) (lf 12550856883) (lf 12550856883)) (node (lf 16577716423) (lf 127556101013566) (lf 16577716423) (lf 16577716423)) (lf 3342661)) (node (node (lf 1207006482449645572) (lf 8412616117599299239990) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 106115691405487) (lf 1130534359494672422) (lf 106115691405487) (lf 106115691405487)) (lf 195719848296484) (lf 1008889888743620632)) (node (node (lf 13745439023113) (lf 123158187999322) (lf 13745439023113) (lf 13745439023113)) (node (lf 13490512067) (lf 134706147213400) (lf 13490512067) (lf 13490512067)) (lf 679987) (lf 1008918475777507404)) (node (node (lf 11476967587) (lf 1035951066443415642) (lf 11476967587) (lf 11476967587)) (node (lf 936861435992506508) (lf 1044928581970771988) (lf 936861435992506508) (lf 936861435992506508)) (lf 3187075) (lf 954868684320047128))) (node (node (node (lf 1089541) (lf 100062672109620) (lf 1089541) (lf 1089541)) (node (lf 101717107957927) (lf 134705744887830) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287234073) (lf 130857454469230) (lf 53332287234073) (lf 53332287234073)) (lf 3473749)) (node (node (lf 1695883) (lf 1035927976967716918) (lf 1695883) (lf 1695883)) (node (lf 1153027620231151800) (lf 138002669437008) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13208400242012121219110) (lf 11543592971)) (node (node (lf 50031738740763) (lf 918844282260521032) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933703852041) (lf 693629115311538184) (lf 48933703852041) (lf 48933703852041)) (lf 1728691) (lf 7114276875)) (node (node (lf 125355869642914) (lf 1130484879457419272) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448519) (lf 127555698081814) (lf 14027448519) (lf 14027448519)) (lf 3244301) (lf 9150503878454858579992))) (node (node (node (lf 13221666949) (lf 1008916274136809524) (lf 13221666949) (lf 13221666949)) (node (lf 136901614297241) (lf 1130534358689366042) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 1071984267951456326) (lf 1826911) (lf 1826911)) (lf 3359083)) (node (node (lf 5570207763) (lf 918836584605384762) (lf 5570207763) (lf 5570207763)) (node (lf 55530505183301) (lf 1130514570298343492) (lf 55530505183301) (lf 55530505183301)) (lf 136355080093924) (lf 1008906381149601846)) (node (node (lf 1302559) (lf 9150620998433449492552) (lf 1302559) (lf 1302559)) (node (lf 1044949476249747592) (lf 855758701897170952) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2023607) (lf 900814493675225112)) (node (node (lf 303113) (lf 1103490769484300296) (lf 303113) (lf 303113)) (node (lf 123709085573325) (lf 7305658340891777351716) (lf 123709085573325) (lf 123709085573325)) (lf 3227927) (lf 136350985551924))) (node (node (node (lf 684626317392527492) (lf 123152416636980) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 9224227824150620029098) (lf 1130496976098770982) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1859683) (lf 3449251)) (node (node (lf 14295441557) (lf 1026930679088971848) (lf 14295441557) (lf 14295441557)) (node (lf 125908377247941) (lf 138004280164422) (lf 125908377247941) (lf 125908377247941)) (lf 909419) (lf 123158188351584)) (node (node (lf 14966841503) (lf 9150593979034708475980) (lf 14966841503) (lf 14966841503)) (node (lf 1679437) (lf 7453178237092054122508) (lf 1679437) (lf 1679437)) (lf 2105589) (lf 1026904284635496472)) (node (node (lf 846771849111306380) (lf 1130496974353940492) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 127555698212902) (lf 14295916691) (lf 14295916691)) (lf 3424565) (lf 12886311018)))) (node (node (node (node (lf 1597573) (lf 1026943871886327904) (lf 1597573) (lf 1597573)) (node (lf 12550824083) (lf 138004279754772) (lf 12550824083) (lf 12550824083)) (node (lf 122059885166742) (lf 936857586492899398) (lf 122059885166742) (lf 122059885166742)) (lf 3260743)) (node (node (lf 13758734477) (lf 8265060179407863906358) (lf 13758734477) (lf 13758734477)) (node (lf 105015911309487) (lf 1130514568553513002) (lf 105015911309487) (lf 105015911309487)) (lf 125909316706469) (lf 11543863348)) (node (node (lf 10268893333) (lf 136352327729242) (lf 10268893333) (lf 10268893333)) (node (lf 15503843527) (lf 138004683096174) (lf 15503843527) (lf 15503843527)) (lf 2007267) (lf 112157300195339)) (node (node (lf 12013854883) (lf 1117018059967332442) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 7674728321559367811092) (lf 1695823) (lf 1695823)) (lf 3260675) (lf 105563317682200))) (node (node (node (lf 1409392645) (lf 102261695397940) (lf 1409392645) (lf 1409392645)) (node (lf 101717107859607) (lf 1130494776270176282) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210304249880) (lf 7674737355146901635140) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3277151)) (node (node (lf 1433759) (lf 954868686601748538) (lf 1433759) (lf 1433759)) (node (lf 5570601027) (lf 16846225592) (lf 5570601027) (lf 5570601027)) (lf 128108608413863) (lf 136350985707640)) (node (node (lf 85232590957989897410068490) (lf 8412670170690432434248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 110514274869385) (lf 1044925282630533128) (lf 110514274869385) (lf 110514274869385)) (lf 2007253) (lf 1026943869403299936)) (node (node (lf 1368103) (lf 1130488177992351752) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 936831191771381782) (lf 14966972619) (lf 14966972619)) (lf 3162383) (lf 1008889885857890328))) (node (node (node (lf 188423) (lf 1008918473160097844) (lf 188423) (lf 188423)) (node (lf 1116998273120780440) (lf 138001058660388) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12913153249393756454942) (lf 127557308186704) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3285391)) (node (node (lf 12013707411) (lf 954865382698156090) (lf 12013707411) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 1130525565414785092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136355080077512) (lf 954865384912748602)) (node (node (lf 4228112407) (lf 8412670172889455689804) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 7453376393276635529224) (lf 58829979623499) (lf 58829979623499)) (lf 206716307161176) (lf 1008900884732313624)) (node (node (lf 10994736881380117200906) (lf 1103496267042521096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085556881) (lf 127555698196516) (lf 123709085556881) (lf 123709085556881)) (lf 3244315) (lf 1008906383632629814))) (node (node (node (lf 900803498022609030) (lf 8264979114614571089974) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12953559227) (lf 1103489671985922086) (lf 12953559227) (lf 12953559227)) (lf 7181459491) (lf 3219847)) (node (node (lf 1237015) (lf 112163071672396) (lf 1237015) (lf 1237015)) (node (lf 8412670172896167502018) (lf 138002265997386) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449927759) (lf 12885770251)) (node (node (lf 1581209) (lf 1026937269984641108) (lf 1581209) (lf 1581209)) (node (lf 42336231399437) (lf 7453250294686092181516) (lf 42336231399437) (lf 42336231399437)) (lf 2007229) (lf 864791194214252568)) (node (node (lf 8707709974640019669132) (lf 1130514566540247052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973385285) (lf 8191246172719034187814) (lf 5973385285) (lf 5973385285)) (lf 3408183) (lf 1008916279237279816))))) (node (node (node (node (node (lf 155653) (lf 1008918478260535372) (lf 155653) (lf 155653)) (node (lf 12819226791) (lf 1103472078591655956) (lf 12819226791) (lf 12819226791)) (node (lf 134154714497220) (lf 909828291207708714) (lf 134154714497220) (lf 134154714497220)) (lf 3277119)) (node (node (lf 614411) (lf 105565330817078) (lf 614411) (lf 614411)) (node (lf 1548461) (lf 1103496269055787046) (lf 1548461) (lf 1548461)) (lf 15504007331) (lf 3441023)) (node (node (lf 100615582834835) (lf 1117004870659801164) (lf 100615582834835) (lf 100615582834835)) (node (lf 8412670172896167501956) (lf 138002668650576) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407076245678) (lf 1008916277022687304)) (node (node (lf 12953264273) (lf 8486511196778003169364) (lf 12953264273) (lf 12953264273)) (node (lf 114912724082829) (lf 7674755338759085572108) (lf 114912724082829) (lf 114912724082829)) (lf 210014640652350) (lf 8412535036313332006936))) (node (node (node (lf 1204363) (lf 1117018063457157220) (lf 1204363) (lf 1204363)) (node (lf 1387137825643986964) (lf 1130496975025029142) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332425) (lf 127556906319946) (lf 53332287332425) (lf 53332287332425)) (lf 3244363)) (node (node (lf 1187979) (lf 954863183674900534) (lf 1187979) (lf 1187979)) (node (lf 864796144030826654) (lf 1130534359763107882) (lf 864796144030826654) (lf 864796144030826654)) (lf 9003074085041039229092) (lf 109962706640968)) (node (node (lf 101715094462601) (lf 1117018064799334500) (lf 101715094462601) (lf 101715094462601)) (node (lf 40136939708425) (lf 666607517547266056) (lf 40136939708425) (lf 40136939708425)) (lf 2023635) (lf 1035944469373550603)) (node (node (lf 1351717) (lf 9150612004428334268512) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 936830092259754004) (lf 5302214727) (lf 5302214727)) (lf 3178761) (lf 8412616101106624823320))) (node (node (node (lf 9463472261) (lf 123158187999284) (lf 9463472261) (lf 9463472261)) (node (lf 135802505322647) (lf 1130511268944838682) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 1044946177512521798) (lf 52232909840411) (lf 52232909840411)) (lf 3424613)) (node (node (lf 1187981) (lf 7527172404258653405242) (lf 1187981) (lf 1187981)) (node (lf 15235326147) (lf 1103496270666399806) (lf 15235326147) (lf 15235326147)) (lf 9076843046387410583718) (lf 123154362794036)) (node (node (lf 1269901) (lf 109958277054536) (lf 1269901) (lf 1269901)) (node (lf 114912455598217) (lf 1044926382142177288) (lf 114912455598217) (lf 114912455598217)) (lf 974903) (lf 1117015862219309152)) (node (node (lf 819750800901554310) (lf 1103475376321282056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712209) (lf 828753601236353050) (lf 1712209) (lf 1712209)) (lf 3326223) (lf 1116976278525526040))) (node (node (node (lf 1368199) (lf 1117009263874179124) (lf 1368199) (lf 1368199)) (node (lf 34638576115755) (lf 1103496268921569316) (lf 34638576115755) (lf 34638576115755)) (lf 6510338129) (lf 3482023)) (node (node (lf 14161240211) (lf 1008908578226700346) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182403) (lf 1103496271203270726) (lf 125908377182403) (lf 125908377182403)) (lf 1630361895557480490) (lf 102261695397899)) (node (node (lf 1564831) (lf 1026932871938129996) (lf 1564831) (lf 1564831)) (node (lf 99740291233317385788735498) (lf 909801897425715208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1153058410315284664) (lf 837753097467363352)) (node (node (lf 783720904639398026) (lf 134705744773128) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322190992) (lf 855785095410728998) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326247) (lf 109964049088584)))) (node (node (node (node (lf 548883) (lf 1008922876307046484) (lf 548883) (lf 548883)) (node (lf 3691421747) (lf 1130496974890811412) (lf 3691421747) (lf 3691421747)) (node (lf 14967005383) (lf 1044946175633473578) (lf 14967005383) (lf 14967005383)) (lf 3178821)) (node (node (lf 1663115) (lf 1116998272918945846) (lf 1663115) (lf 1663115)) (node (lf 4228309023) (lf 1130525563401519142) (lf 4228309023) (lf 4228309023)) (lf 195719848542244) (lf 83572212269080)) (node (node (lf 12282224791) (lf 1035944475413495892) (lf 12282224791) (lf 12282224791)) (node (lf 12027736542807803314182) (lf 1130534362313244752) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 974899) (lf 954875276826345483)) (node (node (lf 2886000675) (lf 9150611997831264501844) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323589) (lf 7674584206371291693076) (lf 130306155323589) (lf 130306155323589)) (lf 17249018049) (lf 837753100688637976))) (node (node (node (lf 1597587) (lf 954863182198259764) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578662) (lf 1103496267982045206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972287513) (lf 15570763864) (lf 48933972287513) (lf 48933972287513)) (lf 3211601)) (node (node (lf 1695889) (lf 1008906379203444790) (lf 1695889) (lf 1695889)) (node (lf 17248559295) (lf 138001998348358) (lf 17248559295) (lf 17248559295)) (lf 1892455) (lf 123156846141536)) (node (node (lf 12416393353) (lf 7822338331533634011208) (lf 12416393353) (lf 12416393353)) (node (lf 48933703852101) (lf 7674521149379438624776) (lf 48933703852101) (lf 48933703852101)) (lf 2056371) (lf 123154631229530)) (node (node (lf 125905692565667) (lf 1103458883646619656) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 828753600967917590) (lf 7449731143) (lf 7449731143)) (lf 3326217) (lf 918817892907712536))) (node (node (node (lf 11074117765) (lf 918844280247222324) (lf 11074117765) (lf 11074117765)) (node (lf 9076653868811560468630) (lf 137999044771866) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794709) (lf 999907975236354118) (lf 794709) (lf 794709)) (lf 3408231)) (node (node (lf 1204243) (lf 8412616119798322495546) (lf 1204243) (lf 1204243)) (node (lf 14161633475) (lf 134705745215550) (lf 14161633475) (lf 14161633475)) (lf 136904835915977) (lf 105565330522119)) (node (node (lf 1548437) (lf 9150593976835685220424) (lf 1548437) (lf 1548437)) (node (lf 936859236700815496) (lf 936849886690279432) (lf 936859236700815496) (lf 936859236700815496)) (lf 16712130743) (lf 1117019159478976523)) (node (node (lf 319525) (lf 1130507969201946632) (lf 319525) (lf 319525)) (node (lf 6510223433) (lf 127555698114586) (lf 6510223433) (lf 6510223433)) (lf 3277077) (lf 112161729380404))) (node (node (node (lf 9740205143286557491204) (lf 136347495645236) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1414162721943142426) (lf 134705745002532) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 17248821471) (lf 3375481)) (node (node (lf 10268876947) (lf 954873085050912840) (lf 10268876947) (lf 10268876947)) (node (lf 125908377215173) (lf 1103503967784779846) (lf 125908377215173) (lf 125908377215173)) (lf 130307430383788) (lf 116561118584916)) (node (node (lf 14966579355) (lf 8412724216084984234060) (lf 14966579355) (lf 14966579355)) (node (lf 113263389532298) (lf 1071931485487562760) (lf 113263389532298) (lf 113263389532298)) (lf 2105595) (lf 954846689523826712)) (node (node (lf 95119232770189) (lf 1103472078054785036) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 936849888703545382) (lf 6107603027) (lf 6107603027)) (lf 3309867) (lf 123158188621920)))) (node (node (node (node (lf 1138821) (lf 125355869110362) (lf 1138821) (lf 1138821)) (node (lf 12282388643) (lf 1130517865612050452) (lf 12282388643) (lf 12282388643)) (node (lf 14966907031) (lf 909834889216999492) (lf 14966907031) (lf 14966907031)) (lf 3162439)) (node (node (lf 11611021453) (lf 900819988146356278) (lf 11611021453) (lf 11611021453)) (node (lf 106115691405471) (lf 138001058709546) (lf 106115691405471) (lf 106115691405471)) (lf 128108474425541) (lf 83569997447175)) (node (node (lf 48929945346069) (lf 125357211287642) (lf 48929945346069) (lf 48929945346069)) (node (lf 13893181639) (lf 138004682096728) (lf 13893181639) (lf 13893181639)) (lf 1666396739890462770) (lf 1008918476045942860)) (node (node (lf 12013838499) (lf 123152416637018) (lf 12013838499) (lf 12013838499)) (node (lf 1062963875027697804) (lf 101165002588180) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3219847) (lf 105563317551128))) (node (node (node (lf 872488965) (lf 105565598990388) (lf 872488965) (lf 872488965)) (node (lf 101717107957911) (lf 138004279771158) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769369) (lf 1044943977952362558) (lf 66526963769369) (lf 66526963769369)) (lf 3539285)) (node (node (lf 1302663) (lf 1116992771199942710) (lf 1302663) (lf 1302663)) (node (lf 1597507) (lf 16443179096) (lf 1597507) (lf 1597507)) (lf 13208400242012120989734) (lf 11543863402)) (node (node (lf 10404224882845061103626) (lf 9150503904843137646664) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12101460473106039078920) (lf 828752500516749320) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 9224480056518695862450) (lf 136347495645195)) (node (node (lf 1026915284114751620) (lf 1103464381204840456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 1071957876451164182) (lf 14966989007) (lf 14966989007)) (lf 3260685) (lf 8265096191712208519192))) (node (node (node (lf 13221798021) (lf 1026930672914726964) (lf 13221798021) (lf 13221798021)) (node (lf 136902151184537) (lf 1103473179177041956) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510338139) (lf 936859779073704010) (lf 6510338139) (lf 6510338139)) (lf 3391851)) (node (node (lf 1812127763) (lf 8265060181606887161914) (lf 1812127763) (lf 1812127763)) (node (lf 55531042054213) (lf 1103496271069052996) (lf 55531042054213) (lf 55531042054213)) (lf 128108541542600) (lf 1008906381418037302)) (node (node (lf 2080595991) (lf 1117002666804592712) (lf 2080595991) (lf 2080595991)) (node (lf 1044949476249731208) (lf 7305793433487435923464) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2039929) (lf 918828892184739864)) (node (node (lf 1400875) (lf 1130512367248523272) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 747687704002871332) (lf 123709085573321) (lf 123709085573321)) (lf 3277079) (lf 105565331488822))) (node (node (node (lf 7379382255801213173892) (lf 1117015860944044084) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 9224227824150620029082) (lf 134702523793446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6913040483) (lf 3473785)) (node (node (lf 117108257235077) (lf 1035937878343729224) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747289221) (lf 1103512763877933126) (lf 117111747289221) (lf 117111747289221)) (lf 909415) (lf 125357211574372)) (node (node (lf 1581215) (lf 1026932872340865100) (lf 1581215) (lf 1581215)) (node (lf 44535388921925) (lf 7453223273088327909388) (lf 44535388921925) (lf 44535388921925)) (lf 2105581) (lf 1035911484024455192)) (node (node (lf 1062952877763674276) (lf 134702523580428) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728707) (lf 1071957877524906022) (lf 1728707) (lf 1728707)) (lf 3473717) (lf 136352328155256)))) (node (node (node (node (lf 1138823) (lf 1035951071141085280) (lf 1138823) (lf 1138823)) (node (lf 837769598262853778) (lf 1130534358286712852) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135254830104726) (lf 108863999901766) (lf 135254830104726) (lf 135254830104726)) (lf 3342663)) (node (node (lf 7527046280383705464964) (lf 8412634131997808754742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7084410014100092207262) (lf 1130517867088445482) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 130307766132933) (lf 100067101990966)) (node (node (lf 84122774184073) (lf 1026943873228505184) (lf 84122774184073) (lf 84122774184073)) (node (lf 8486430125394151096454) (lf 7305541231908302716936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2007251) (lf 1117004867103031372)) (node (node (lf 15235080355) (lf 1117019159478976602) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 7674737328758622568468) (lf 5436465227) (lf 5436465227)) (lf 3350935) (lf 1116998270905679896))) (node (node (node (lf 4630618117) (lf 109964048269364) (lf 4630618117) (lf 4630618117)) (node (lf 105015642841255) (lf 1130496975293464602) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087627) (lf 891820484265033796) (lf 6376087627) (lf 6376087627)) (lf 3318163)) (node (node (lf 1695903) (lf 105565599252538) (lf 1695903) (lf 1695903)) (node (lf 5033746499) (lf 138004682702958) (lf 5033746499) (lf 5033746499)) (lf 131407143526567) (lf 109960491499572)) (node (node (lf 12550660251) (lf 954873079279550536) (lf 12550660251) (lf 12550660251)) (node (lf 128107132035271) (lf 828753600028393480) (lf 128107132035271) (lf 128107132035271)) (lf 991351) (lf 1026943869671735392)) (node (node (lf 6912663591) (lf 1103472077786349576) (lf 6912663591) (lf 6912663591)) (node (lf 16040714443) (lf 1044949472826228758) (lf 16040714443) (lf 16040714443)) (lf 3211535) (lf 1116976278525394968))) (node (node (node (lf 319495) (lf 1026932871938015284) (lf 319495) (lf 319495)) (node (lf 136351858475160) (lf 1130507971080994852) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321423) (lf 1071984268622544976) (lf 15101321423) (lf 15101321423)) (lf 3375473)) (node (node (lf 14161191059) (lf 1008908577555562554) (lf 14161191059) (lf 14161191059)) (node (lf 117111478853827) (lf 134705745264708) (lf 117111478853827) (lf 117111478853827)) (lf 61030076604459) (lf 102263910252602)) (node (node (lf 6375596055) (lf 8486457149184428113996) (lf 6375596055) (lf 6375596055)) (node (lf 58829979639883) (lf 7674737322161552801800) (lf 58829979639883) (lf 58829979639883)) (lf 25233924184) (lf 1026915283241828376)) (node (node (lf 96218878664867) (lf 1130517864806744072) (lf 96218878664867) (lf 96218878664867)) (node (lf 123709085524113) (lf 7674737337554715590692) (lf 123709085524113) (lf 123709085524113)) (lf 3277083) (lf 900822191598796858))) (node (node (node (lf 1138699) (lf 837769593363054646) (lf 1138699) (lf 1138699)) (node (lf 12685107373) (lf 1130511269750145062) (lf 12685107373) (lf 12685107373)) (lf 15504023779) (lf 3416479)) (node (node (lf 84022336846697872777953286) (lf 1008918479602712652) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7822338331541218279556) (lf 1130525565817438282) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040902862) (lf 136352327852152)) (node (node (lf 1843353) (lf 1035944469373599828) (lf 1843353) (lf 1843353)) (node (lf 44535388872717) (lf 882806691430170636) (lf 44535388872717) (lf 44535388872717)) (lf 1941693) (lf 7379517368183718068248)) (node (node (lf 1062952877763625100) (lf 1130525561656688652) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5973385237) (lf 1044943976341749798) (lf 5973385237) (lf 5973385237)) (lf 3424567) (lf 109962706370632))))) (node (node (node (node (node (lf 286725) (lf 112161729626188) (lf 286725) (lf 286725)) (node (lf 16040452263) (lf 1130493676355878932) (lf 16040452263) (lf 16040452263)) (node (lf 134154714497172) (lf 101166478983210) (lf 134154714497172) (lf 134154714497172)) (lf 3309887)) (node (node (lf 1155211) (lf 1008911881861857334) (lf 1155211) (lf 1155211)) (node (lf 1564735) (lf 1130517866820010022) (lf 1564735) (lf 1564735)) (lf 1035953273856082082) (lf 83571943604235)) (node (node (lf 10268893331) (lf 116561118183508) (lf 10268893331) (lf 10268893331)) (node (lf 1630279) (lf 1130525566220091472) (lf 1630279) (lf 1630279)) (lf 909393) (lf 1035937872303685643)) (node (node (lf 15101075609) (lf 1008922871877861460) (lf 15101075609) (lf 15101075609)) (node (lf 130305886871749) (lf 8781559983183671934988) (lf 130305886871749) (lf 130305886871749)) (lf 210014640521278) (lf 819738702179123224))) (node (node (node (lf 1335435) (lf 136350985551978) (lf 1335435) (lf 1335435)) (node (lf 169328347742228) (lf 138001058545686) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769429) (lf 1071967774337515594) (lf 66526963769429) (lf 66526963769429)) (lf 3342667)) (node (node (lf 1187975) (lf 1008906378532306998) (lf 1187975) (lf 1187975)) (node (lf 860289795624386718) (lf 138001461477438) (lf 860289795624386718) (lf 860289795624386718)) (lf 9003056068993060733092) (lf 116559776374868)) (node (node (lf 10268876937) (lf 126456722964582) (lf 10268876937) (lf 10268876937)) (node (lf 48933703852103) (lf 8191020976244990836744) (lf 48933703852103) (lf 48933703852103)) (lf 2023603) (lf 116555346771979)) (node (node (lf 3557072931) (lf 9150621011627589025888) (lf 3557072931) (lf 3557072931)) (node (lf 6375989323) (lf 1044949472692011028) (lf 6375989323) (lf 6375989323)) (lf 3211529) (lf 8486403077401597247512))) (node (node (node (lf 10000343173) (lf 125357211287604) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925158) (lf 1130512368456482842) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794715) (lf 936857580050448454) (lf 794715) (lf 794715)) (lf 3457381)) (node (node (lf 1187977) (lf 7822320309438543102010) (lf 1187977) (lf 1187977)) (node (lf 13624729795) (lf 1130517868430622782) (lf 13624729795) (lf 13624729795)) (lf 9076870067985174806694) (lf 123154631229492)) (node (node (lf 1548443) (lf 1117002666804461640) (lf 1548443) (lf 1548443)) (node (lf 128106595131529) (lf 765686709349597192) (lf 128106595131529) (lf 128106595131529)) (lf 7986798647) (lf 1035953265466703883)) (node (node (lf 1035923583015338118) (lf 1130496974085505032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523156041) (lf 7453250302382673575962) (lf 44535523156041) (lf 44535523156041)) (lf 3178773) (lf 102266124582964))) (node (node (node (lf 1630343) (lf 123151745499188) (lf 1630343) (lf 1630343)) (node (lf 34638576050203) (lf 1130517866685792292) (lf 34638576050203) (lf 34638576050203)) (lf 53332690018385) (lf 3359091)) (node (node (lf 1220629) (lf 1026922976736215098) (lf 1220629) (lf 1220629)) (node (lf 117111747322053) (lf 1130517868967493702) (lf 117111747322053) (lf 117111747322053)) (lf 15906676941) (lf 102263910383674)) (node (node (lf 1826975) (lf 1035940071327088716) (lf 1826975) (lf 1826975)) (node (lf 113813212455107) (lf 936823495189987336) (lf 113813212455107) (lf 113813212455107)) (lf 1121531563521933496) (lf 105563317239832)) (node (node (lf 837765199746654346) (lf 138004279656456) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1008921229322158224) (lf 882806693175001126) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195179) (lf 112163072344140)))) (node (node (node (node (lf 548899) (lf 116559776137300) (lf 548899) (lf 548899)) (node (lf 3959857203) (lf 134702523645972) (lf 3959857203) (lf 3959857203)) (node (lf 14967005335) (lf 909831590682116158) (lf 14967005335) (lf 14967005335)) (lf 3195205)) (node (node (lf 1155085) (lf 7822320307239519846454) (lf 1155085) (lf 1155085)) (node (lf 1432179320012849182) (lf 134705745018918) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 1603336999258325028) (lf 900803497686532120)) (node (node (lf 6715326495144419672198) (lf 116561118314580) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12027736546106405347334) (lf 138003608223832) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 811091) (lf 112159246467148)) (node (node (lf 3422904355) (lf 1035944469642133588) (lf 3422904355) (lf 3422904355)) (node (lf 114912724033677) (lf 828753600833699860) (lf 114912724033677) (lf 114912724033677)) (lf 17248821441) (lf 900825488791502872))) (node (node (node (lf 1597603) (lf 100061598367796) (lf 1597603) (lf 1597603)) (node (lf 11437512784544503578646) (lf 1130517865746268182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865689) (lf 130854232637528) (lf 66526426865689) (lf 66526426865689)) (lf 3244369)) (node (node (lf 1302667) (lf 8486529194683838267446) (lf 1302667) (lf 1302667)) (node (lf 12953559225) (lf 138002266783818) (lf 12953559225) (lf 12953559225)) (lf 61029808136231) (lf 123156846174304)) (node (node (lf 828746454143238280) (lf 918844281186779208) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 44535120437257) (lf 675614716802023432) (lf 44535120437257) (lf 44535120437257)) (lf 1859795) (lf 126450683035659)) (node (node (lf 125905692565637) (lf 1130480481410842632) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 855785094336987158) (lf 7449862223) (lf 7449862223)) (lf 3178765) (lf 8265060162915189489688))) (node (node (node (lf 13221601413) (lf 954873077803057204) (lf 13221601413) (lf 13221601413)) (node (lf 106115288719513) (lf 1130525562596212762) (lf 106115288719513) (lf 106115288719513)) (node (lf 794701) (lf 127556637098054) (lf 794701) (lf 794701)) (lf 3424615)) (node (node (lf 1543675923) (lf 900822187169611834) (lf 1543675923) (lf 1543675923)) (node (lf 8338874188302428700867) (lf 138004280098878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136904835899593) (lf 105565330522123)) (node (node (lf 1548429) (lf 1026930673317609544) (lf 1548429) (lf 1548429)) (node (lf 8560226109437932765320) (lf 101164197281800) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2023655) (lf 94568200962072)) (node (node (lf 2617548809) (lf 1103489669972656136) (lf 2617548809) (lf 2617548809)) (node (lf 12396644407632502292552) (lf 1044943975536443418) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3162391) (lf 11543461940))) (node (node (node (lf 110511187370117) (lf 1026943867054456884) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015911276699) (lf 1103512761596231716) (lf 105015911276699) (lf 105015911276699)) (lf 17248821457) (lf 3408249)) (node (node (lf 117108257235091) (lf 109964048416840) (lf 117108257235091) (lf 117108257235091)) (node (lf 117111478853765) (lf 1130525565549002822) (lf 117111478853765) (lf 117111478853765)) (lf 1957999) (lf 12885639175)) (node (node (lf 12819095703) (lf 8486511192379956658252) (lf 12819095703) (lf 12819095703)) (node (lf 112163810721930) (lf 1071984263790706696) (lf 112163810721930) (lf 112163810721930)) (lf 2056429) (lf 83568923934744)) (node (node (lf 130303739125925) (lf 1103473177566429196) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 101166210547750) (lf 1745107) (lf 1745107)) (lf 3375413) (lf 125357211877476)))) (node (node (node (node (lf 1204357) (lf 11543593050) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 1130525562193559572) (lf 12282388627) (lf 12282388627)) (node (lf 16577716375) (lf 936856486981271620) (lf 16577716375) (lf 16577716375)) (lf 3211591)) (node (node (lf 11610988677) (lf 9150485880549023481910) (lf 11610988677) (lf 11610988677)) (node (lf 106115691372719) (lf 1130507971483648042) (lf 106115691372719) (lf 106115691372719)) (lf 128108474425509) (lf 83569997447179)) (node (node (lf 48929945346057) (lf 126456722931802) (lf 48929945346057) (lf 48929945346057)) (node (lf 15503794375) (lf 1130534363252768862) (lf 15503794375) (lf 15503794375)) (lf 2023669) (lf 1026932871938015243)) (node (node (lf 15235063971) (lf 1117015860944044122) (lf 15235063971) (lf 15235063971)) (node (lf 1062962225558880396) (lf 127555698065428) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3227907) (lf 1026926278358106136))) (node (node (node (lf 1409359877) (lf 900822184887795764) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091751) (lf 1130534358420930582) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426767385) (lf 1044946176975650878) (lf 66526426767385) (lf 66526426767385)) (lf 3178841)) (node (node (lf 1433735) (lf 900825491073204282) (lf 1433735) (lf 1433735)) (node (lf 4765294659) (lf 138003608961118) (lf 4765294659) (lf 4765294659)) (lf 131407277777095) (lf 136350985674872)) (node (node (lf 10404368998033136959498) (lf 954873078205808712) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 114912455614661) (lf 7674584199774221926408) (lf 114912455614661) (lf 114912455614661)) (lf 2040053) (lf 136348770959450)) (node (node (lf 125355399856260) (lf 1130485978969063432) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 1044943975268007958) (lf 16040730831) (lf 16040730831)) (lf 3293453) (lf 8412670144302153367576))) (node (node (node (lf 1105927) (lf 954875276826345524) (lf 1105927) (lf 1105927)) (node (lf 105565532897432) (lf 1130494776941264932) (lf 105565532897432) (lf 105565532897432)) (node (lf 6376087631) (lf 1044949476315889738) (lf 6376087631) (lf 6376087631)) (lf 3441003)) (node (node (lf 10134659219) (lf 918836585679126586) (lf 10134659219) (lf 10134659219)) (node (lf 55531042086981) (lf 134703328460868) (lf 55531042086981) (lf 55531042086981)) (lf 1117020816129425608) (lf 100064618692662)) (node (node (lf 4228112411) (lf 954875277229064268) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (lf 206716307161176) (lf 954857689203769368)) (node (node (lf 1342104577679573002) (lf 1103492968507588616) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 123709085556937) (lf 1044926384021225508) (lf 123709085556937) (lf 123709085556937)) (lf 3326231) (lf 954863188104085558))) (node (node (node (lf 900799099506311300) (lf 7379535399074901999670) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9224227824150619963546) (lf 138001058676774) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7181475939) (lf 3539321)) (node (node (lf 14295408773) (lf 109964048547912) (lf 14295408773) (lf 14295408773)) (node (lf 125907840311429) (lf 1130534361642156102) (lf 125907840311429) (lf 125907840311429)) (lf 7449960551) (lf 125357211607140)) (node (node (lf 1843359) (lf 9150611993433217990732) (lf 1843359) (lf 1843359)) (node (lf 5436448843) (lf 828753600296828940) (lf 5436448843) (lf 5436448843)) (lf 2105533) (lf 83569997676568)) (node (node (lf 1062944631225090188) (lf 1130507969470382092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 7674737338654227218470) (lf 1728659) (lf 1728659)) (lf 3522869) (lf 918844286689706056)))) (node (node (node (node (lf 1204359) (lf 123156845903968) (lf 1204359) (lf 1204359)) (node (lf 169328347856932) (lf 1130488178931875862) (lf 169328347856932) (lf 169328347856932)) (node (lf 135254024700054) (lf 127556637884486) (lf 135254024700054) (lf 135254024700054)) (lf 3457353)) (node (node (lf 253963) (lf 954863182601158710) (lf 253963) (lf 253963)) (node (lf 864796144299327662) (lf 138000118513706) (lf 864796144299327662) (lf 864796144299327662)) (lf 128108474179749) (lf 102266124582919)) (node (node (lf 101715094462613) (lf 123158188081248) (lf 101715094462613) (lf 101715094462613)) (node (lf 1646665) (lf 630578720528236552) (lf 1646665) (lf 1646665)) (lf 2007219) (lf 116557561413716)) (node (node (lf 12013887651) (lf 136347495776346) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 891794095985967124) (lf 5436465223) (lf 5436465223)) (lf 3482023) (lf 7527172385566955733016))) (node (node (node (lf 2483200005) (lf 112163071557684) (lf 2483200005) (lf 2483200005)) (node (lf 105015642841239) (lf 134702523695130) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087579) (lf 8191246189211708604484) (lf 6376087579) (lf 6376087579)) (lf 3342687)) (node (node (lf 1695919) (lf 1026926280639807546) (lf 1695919) (lf 1695919)) (node (lf 13356277955) (lf 1130511271360757822) (lf 13356277955) (lf 13356277955)) (lf 127008828350631) (lf 112159514787892)) (node (node (lf 12550627475) (lf 9150539933640156676168) (lf 12550627475) (lf 12550627475)) (node (lf 114912455614601) (lf 7305658325498614562824) (lf 114912455614601) (lf 114912455614601)) (lf 8121147495) (lf 1035951066443415563)) (node (node (lf 10847144912192639614982) (lf 1130493675550572552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14966972615) (lf 999881586957287446) (lf 14966972615) (lf 14966972615)) (lf 3244303) (lf 8412724187497681911832))) (node (node (node (lf 581639) (lf 1035940071326974004) (lf 581639) (lf 581639)) (node (lf 1116998273120780440) (lf 1103489671851704356) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321375) (lf 130857453863000) (lf 15101321375) (lf 15101321375)) (lf 3408241)) (node (node (lf 10403111059) (lf 1026922976333479994) (lf 10403111059) (lf 10403111059)) (node (lf 125907571876035) (lf 1103512763743715396) (lf 125907571876035) (lf 125907571876035)) (lf 1630363545429098570) (lf 1008908580441292858)) (node (node (lf 6375858207) (lf 954875278302806092) (lf 6375858207) (lf 6375858207)) (node (lf 58829979607107) (lf 891787498916200456) (lf 58829979607107) (lf 58829979607107)) (lf 141303956185273) (lf 94568201404440)) (node (node (lf 102816082665643) (lf 134699301928968) (lf 102816082665643) (lf 102816082665643)) (node (lf 1008921229322191048) (lf 127554355396644) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3293467) (lf 918836590108311610))) (node (node (node (lf 106507) (lf 900825490804768822) (lf 106507) (lf 106507)) (node (lf 1548475) (lf 1103490771497566246) (lf 1548475) (lf 1548475)) (lf 15369789635) (lf 3359103)) (node (node (lf 10256524826167014998022) (lf 1026932878112227404) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8412634141899923931268) (lf 138004280197194) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040902830) (lf 136352327884920)) (node (node (lf 1581201) (lf 116555346821204) (lf 1581201) (lf 1581201)) (node (lf 12248998395249496195084) (lf 909828289194442764) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1153058959936815292) (lf 7527091320773662916632)) (node (node (lf 11745452199) (lf 1103512759985618956) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 936839987864404006) (lf 48933972254741) (lf 48933972254741)) (lf 3522871) (lf 1117002670294368328))))) (node (node (node (node (node (lf 548869) (lf 1117004869317623884) (lf 548869) (lf 548869)) (node (lf 16040583343) (lf 1103473178103300116) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 127555698245674) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3350935)) (node (node (lf 1269899) (lf 1026926280371372086) (lf 1269899) (lf 1269899)) (node (lf 4228341815) (lf 134701315194918) (lf 4228341815) (lf 4228341815)) (lf 1876069) (lf 100064618266635)) (node (node (lf 12282175639) (lf 1008922877649223764) (lf 12282175639) (lf 12282175639)) (node (lf 12027628456416746422278) (lf 134705745363024) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 24696963152) (lf 1117002667811340360)) (node (node (lf 1008911880251703440) (lf 9150593983432754987092) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 112713566560397) (lf 1044917586854330388) (lf 112713566560397) (lf 112713566560397)) (lf 210014103650366) (lf 9150404799263056248856))) (node (node (node (lf 1597579) (lf 105565330522164) (lf 1597579) (lf 1597579)) (node (lf 1499191) (lf 1130507970141470742) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 114361558040656) (lf 53332287332377) (lf 53332287332377)) (lf 3375437)) (node (node (lf 1302673) (lf 100062672404534) (lf 1302673) (lf 1302673)) (node (lf 12953575613) (lf 134703329247300) (lf 12953575613) (lf 12953575613)) (lf 9003074083391570215076) (lf 11543863386)) (node (node (lf 12416393365) (lf 1117019164310962278) (lf 12416393365) (lf 12416393365)) (node (lf 44535120453641) (lf 1044916486537379848) (lf 44535120453641) (lf 44535120453641)) (lf 2056419) (lf 1117009263874179083)) (node (node (lf 55528894275619) (lf 1117015860944126048) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449731147) (lf 999880487445659668) (lf 7449731147) (lf 7449731147)) (lf 3227913) (lf 900803495471939608))) (node (node (node (lf 11074084997) (lf 126456722931764) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651925142) (lf 1130514567479771162) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 745557) (lf 8191291226307494019142) (lf 745557) (lf 745557)) (lf 3539301)) (node (node (lf 14026940553) (lf 900822186095870010) (lf 14026940553) (lf 14026940553)) (node (lf 14161600707) (lf 138001460691006) (lf 14161600707) (lf 14161600707)) (lf 136904835916005) (lf 126450682724363)) (node (node (lf 10403094669) (lf 8412724213885960978504) (lf 10403094669) (lf 10403094669)) (node (lf 128107132035209) (lf 855785093397463048) (lf 128107132035209) (lf 128107132035209)) (lf 16712130791) (lf 125351439925259)) (node (node (lf 1035927981061849222) (lf 134702523547656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436448841) (lf 909828290133966874) (lf 5436448841) (lf 5436448841)) (lf 3195157) (lf 12886310964))) (node (node (node (lf 1122313) (lf 125351037190196) (lf 1122313) (lf 1122313)) (node (lf 1414164371814629418) (lf 134701180977188) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 141302345490641) (lf 3391859)) (node (node (lf 46732801155093) (lf 1116994970223198266) (lf 46732801155093) (lf 46732801155093)) (node (lf 125907840344261) (lf 134703462678598) (lf 125907840344261) (lf 125907840344261)) (lf 15906676909) (lf 109964048785480)) (node (node (lf 10671579287) (lf 112157300310092) (lf 10671579287) (lf 10671579287)) (node (lf 927853687049044106) (lf 1044949471886704648) (lf 927853687049044106) (lf 927853687049044106)) (lf 1153058410180968632) (lf 900803493190074392)) (node (node (lf 837764100167843978) (lf 1103512759717183496) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008921229187940496) (lf 891813892429758502) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244331) (lf 116561118855252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009267364134996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959873587) (lf 1130507970007253012) (lf 3959873587) (lf 3959873587)) (node (lf 14161600663) (lf 104465953390654) (lf 14161600663) (lf 14161600663)) (lf 3227973)) (node (node (lf 147335430619140) (lf 900819987072614454) (lf 147335430619140) (lf 147335430619140)) (node (lf 106115691405495) (lf 138004279902246) (lf 106115691405495) (lf 106115691405495)) (lf 1603336999258325028) (lf 83572212580376)) (node (node (lf 1253401) (lf 1117009268706312276) (lf 1253401) (lf 1253401)) (node (lf 12027736546106338197510) (lf 16443572312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 811059) (lf 112159514902604)) (node (node (lf 11208532131) (lf 1026943867054456922) (lf 11208532131) (lf 11208532131)) (node (lf 1062963875027697860) (lf 7674593213570546450452) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 141303889002688) (lf 918839887301017624))) (node (node (node (lf 7158066364012550996100) (lf 1008906378532012084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512780695877238806) (lf 1130525562327777302) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 127558248497246) (lf 66526963769417) (lf 66526963769417)) (lf 3342673)) (node (node (lf 1433739) (lf 1026920777712959542) (lf 1433739) (lf 1433739)) (node (lf 17248559289) (lf 134704134553680) (lf 17248559289) (lf 17248559289)) (lf 13208400242012121219142) (lf 126455380754443)) (node (node (lf 1269787) (lf 8265060189303468556360) (lf 1269787) (lf 1269787)) (node (lf 48933166948361) (lf 7305604282303086018568) (lf 48933166948361) (lf 48933166948361)) (lf 1859763) (lf 9060565082)) (node (node (lf 94569074278532) (lf 1103463281693196296) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448523) (lf 936849887629803542) (lf 14027448523) (lf 14027448523)) (lf 3195149) (lf 918817893981454360))) (node (node (node (lf 11074183301) (lf 109957203165236) (lf 11074183301) (lf 11074183301)) (node (lf 136902151184567) (lf 138004279803930) (lf 136902151184567) (lf 136902151184567)) (node (lf 696397) (lf 1044957172628963398) (lf 696397) (lf 696397)) (lf 3457383)) (node (node (lf 1812111379) (lf 9150485882748046737466) (lf 1812111379) (lf 1812111379)) (node (lf 1613893) (lf 1130534361105285182) (lf 1613893) (lf 1613893)) (lf 1117020816129425608) (lf 100064886997046)) (node (node (lf 103364428988556) (lf 1035937872572366920) (lf 103364428988556) (lf 103364428988556)) (node (lf 1044945627757707400) (lf 127555697967112) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577781943) (lf 105564660236312)) (node (node (lf 319497) (lf 1130511267736879112) (lf 319497) (lf 319497)) (node (lf 114912858317001) (lf 828753601907441700) (lf 114912858317001) (lf 114912858317001)) (lf 3211543) (lf 123156845822004))) (node (node (node (lf 110511187435657) (lf 1035951066443415604) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015911211163) (lf 1130534359360454692) (lf 105015911211163) (lf 105015911211163)) (lf 140752589668560) (lf 3424633)) (node (node (lf 14295408787) (lf 1008916280579457096) (lf 14295408787) (lf 14295408787)) (node (lf 125907571875973) (lf 134705745281094) (lf 125907571875973) (lf 125907571875973)) (lf 7449960551) (lf 12886040666)) (node (node (lf 14966579351) (lf 1008918473831350348) (lf 14966579351) (lf 14966579351)) (node (lf 113263322349706) (lf 1044917586317459468) (lf 113263322349706) (lf 113263322349706)) (lf 2056381) (lf 1008889885857579032)) (node (node (lf 130303739125901) (lf 1130494775330652172) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916739) (lf 999900283486847014) (lf 14295916739) (lf 14295916739)) (lf 3391797) (lf 126456723505254)))) (node (node (node (node (lf 1335429) (lf 136350985551962) (lf 1335429) (lf 1335429)) (node (lf 12550824099) (lf 134705744871444) (lf 12550824099) (lf 12550824099)) (node (lf 135254830104774) (lf 127556503666756) (lf 135254830104774) (lf 135254830104774)) (lf 3227975)) (node (node (lf 13758472325) (lf 918834385582129206) (lf 13758472325) (lf 13758472325)) (node (lf 106115691372703) (lf 1130512369530224682) (lf 106115691372703) (lf 106115691372703)) (lf 130307497681093) (lf 83572212711448)) (node (node (lf 48929945329673) (lf 12885770330) (lf 48929945329673) (lf 48929945329673)) (node (lf 15503777987) (lf 134706148212846) (lf 15503777987) (lf 15503777987)) (lf 2056437) (lf 1035940071326973963)) (node (node (lf 11476983971) (lf 125351439925338) (lf 11476983971) (lf 11476983971)) (node (lf 1062963875027648652) (lf 1044939577087213588) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3252619) (lf 1035933477612863512))) (node (node (node (lf 4630585349) (lf 1008908577555300404) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091735) (lf 1130493676758532122) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987481672) (lf 1044949475510583358) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3277145)) (node (node (lf 1695879) (lf 918839889582719034) (lf 1695879) (lf 1695879)) (node (lf 5033730115) (lf 16443572408) (lf 5033730115) (lf 5033730115)) (lf 131407277777063) (lf 136350985551883)) (node (node (lf 10404369013426501148682) (lf 8265096218100487585864) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 128106595147973) (lf 738665111585325064) (lf 128106595147973) (lf 128106595147973)) (lf 2007269) (lf 1026943867054456839)) (node (node (lf 125355869642884) (lf 1103466580228128776) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 1044946174291296278) (lf 13893198023) (lf 13893198023)) (lf 3326221) (lf 9150539907251877609496))) (node (node (node (lf 73735) (lf 112156226453556) (lf 73735) (lf 73735)) (node (lf 136352328261814) (lf 134702523777060) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376087583) (lf 999913472794493008) (lf 6376087583) (lf 6376087583)) (lf 3457387)) (node (node (lf 10403094675) (lf 954865381624414266) (lf 10403094675) (lf 10403094675)) (node (lf 97926090784102505085681668) (lf 138001863344196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136355080093896) (lf 100062672109579)) (node (node (lf 6375596059) (lf 8265096220299510841420) (lf 6375596059) (lf 6375596059)) (node (lf 50033081294923) (lf 882780299661443080) (lf 50033081294923) (lf 50033081294923)) (lf 25233924214) (lf 94568201273368)) (node (node (lf 1342130965958639626) (lf 1130514566271811592) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912724066449) (lf 101166076330020) (lf 114912724066449) (lf 114912724066449)) (lf 3195163) (lf 100067101589558))) (node (node (node (lf 900803497552822404) (lf 837769592289312822) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9224218816401005428890) (lf 1130507971215212582) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 7181492323) (lf 3187075)) (node (node (lf 954846693886673028) (lf 954875284074168396) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377182341) (lf 1130517869235929162) (lf 125908377182341) (lf 125908377182341)) (lf 7449960527) (lf 126456723202150)) (node (node (lf 1253521) (lf 1008922871206723668) (lf 1253521) (lf 1253521)) (node (lf 44535388921869) (lf 7453232280287582666764) (lf 44535388921869) (lf 44535388921869)) (lf 2007277) (lf 1116976278525083672)) (node (node (lf 1062952877763674252) (lf 1130512367516958732) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1744981) (lf 891803991590617126) (lf 1744981) (lf 1744981)) (lf 3359031) (lf 109962706239560)))) (node (node (node (node (lf 1335431) (lf 1117015864433901664) (lf 1335431) (lf 1335431)) (node (lf 169328347856916) (lf 1130493676490096662) (lf 169328347856916) (lf 169328347856916)) (node (lf 135254830006422) (lf 1071965575314260038) (lf 135254830006422) (lf 135254830006422)) (lf 3162443)) (node (node (lf 647179) (lf 8265096208204882935862) (lf 647179) (lf 647179)) (node (lf 864796144299327646) (lf 1130525563669954602) (lf 864796144299327646) (lf 864796144299327646)) (lf 130307497435301) (lf 12886310923)) (node (node (lf 10268893321) (lf 1035953271506518116) (lf 10268893321) (lf 10268893321)) (node (lf 44535120453701) (lf 7305577260705321746440) (lf 44535120453701) (lf 44535120453701)) (lf 2056439) (lf 1008922874092453972)) (node (node (lf 15235113123) (lf 8486529217773582450784) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 8191246162823429537812) (lf 6376005711) (lf 6376005711)) (lf 3547567) (lf 7822320290746845429784))) (node (node (node (lf 4630683653) (lf 116561118134324) (lf 4630683653) (lf 4630683653)) (node (lf 100617327796375) (lf 138001058578458) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107521051) (lf 936856480538820676) (lf 6107521051) (lf 6107521051)) (lf 3375461)) (node (node (lf 7600842271574581133446) (lf 105565599383610) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 13624713411) (lf 1130512370872401982) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 9060433972)) (node (node (lf 837756402512576650) (lf 1008916274136957000) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128106595147913) (lf 7674593206973476683784) (lf 128106595147913) (lf 128106595147913)) (lf 8121147447) (lf 123152416636939)) (node (node (lf 100617059360931) (lf 1103473177297993736) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040714439) (lf 127553415872534) (lf 16040714439) (lf 16040714439)) (lf 3260687) (lf 9150593950447406153752))) (node (node (node (lf 1122439) (lf 116554273030196) (lf 1122439) (lf 1122439)) (node (lf 136352328261784) (lf 1103490771363348516) (lf 136352328261784) (lf 136352328261784)) (lf 123160269275294) (lf 3441009)) (node (node (lf 12013723795) (lf 102261695660090) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289283) (lf 1130534361507938372) (lf 117111747289283) (lf 117111747289283)) (lf 1630363545429098538) (lf 1035930175722176523)) (node (node (lf 1302683) (lf 9150539935839179931724) (lf 1302683) (lf 1302683)) (node (lf 99739700883462732043010058) (lf 8191246156226359771144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1153058410315284712) (lf 1116987275789402136)) (node (node (lf 102815948431523) (lf 137997836812296) (lf 102815948431523) (lf 102815948431523)) (node (lf 8265082710607389065360) (lf 1071984265669754916) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227943) (lf 102266124845114))) (node (node (node (lf 221195) (lf 918839889314283574) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 1130512369261789222) (lf 12953559213) (lf 12953559213)) (lf 15369789603) (lf 3383707)) (node (node (lf 10256632912558071889926) (lf 1035940077366984780) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8412670170696942895236) (lf 1130534361910591562) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040706222) (lf 918844280247222283)) (node (node (lf 1843345) (lf 1117009263874228308) (lf 1843345) (lf 1843345)) (node (lf 114912724082885) (lf 936849886958714892) (lf 114912724082885) (lf 114912724082885)) (lf 7449862207) (lf 7822239225953552613400)) (node (node (lf 12819226795) (lf 1130485979774369812) (lf 12819226795) (lf 12819226795)) (node (lf 12544182333624451366932) (lf 127554489614374) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3359035) (lf 954875282731991116))))))
set_option maxRecDepth 524288 in
private def p22893 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3140388d5d002a339a2d3c6690b4d35f602d85b901420e9c1d581cf1ae3275c65b89d29aa333ec6938d510b0e28846b8815b1516320c6bdc505150935462b4807b00fe020451c8a7102d235426b8cd27144235c42c38d770ad20aa414e82271a8535e602c80fc9aef0e9c1d58d75950232dc53f4d4380b2350a6b8c0cb01a635c26b9c67f0bfd35c66848a389adf02ec15249f7811632dc1b589f707062b926b6ccd10aad34d60418d351a8532b60228cac9ad717bc10e4d698ad214ac28f81631a2209241524d67950212b45704d658cf216ba6b1cc670c7d358657284131609357e2dc86770b5935762b78043008a053a67fc3af19fd356e1d383ab15c1166e30d80a10b36170a6acc5971aaf16f40504d5581420c242de8d538cd2185a67fc08519fd354667381ff1a9f00a40f44d2b8302117a67bc08719ed34a665b8aec9a4f349c68c8d011a5634a45494d4b8196034c6848a3a9a53161c6938d2b1a32080c2b4816305420a9411382411a5132660238c989a5328940318d2902a6034c02c80811a96353c05f83991a85353e0648d4d8a0a2ac26a5c08b0d66136c5564d2980c628fc6738015005205e40be8071035e34a26a4c08b1a5f0ebc05f4d2b84063442693c20300c634ac0c78d2f02c6349a69fcd3f0141351e33485d09a8b174433485bc9a7f16fc65480fa9a4f080c06180851a4e018c2b482a5017e089c12081431a6e34fc51f8399144a01640698d43814216f42cb85d10201350628289da9a7f28940a98a3e9a7b14145164d3b8a0a292269cc15302ae28ba69bc07f010228ea695c1631a5534d651d8153144534ce33b85cc9a57080c2b482a5046a34ac0218d289a63043c0384d2f846a070a696c6590bb534ae10180630ad20a841528235018605e40388d2994b207444e44d278ad2065c0f44ce3824610722c3cce30b0e15bc2b681f303fe344455d4ce382c6338a692c15301f53476101824899c734744f4856919c60a841018d23839e2a4268ecd1d0096326c55d4d21899206d268fc05f00e134762c38d198ade15b42b481f703f602240ff8d189a3707ec68cc19103d1184e33b86129a2f0e7402e8157014216f42cb8d158c2e0c1a689c5d70cf216ea688c56902c60aa41504d0f814234362de8d0b8b2e174407e4d0982d2339a683c0d50219341633c85c68b0f2aec0b185870ad206c453781cb1522341411a82a49a0b161c1018a91039606c45374d03867a105a680c569036f02240db4cff87060daa651c08b194533f665b84208ca719ec3294cf78ad233da0dbc1ff03c906c60d88017036d33ee2b4823719f30aa414e4cf781ba04fa67ac3a9074a33ce57a8cb715fd33c62948c9099db029c05482a499d3018c101818f0385161e2c38569053a338e1548aba80ef017c03b466180c6080c0c781c48b3b167433048258ada149c28b80470092129a35ac53b199a160a2c3cb1919c61ad42c388248d6b338c674856b0a3e145c6658563098e08dc3f18b130d6a2c2c192832b15ea2b7c03282bd19c11ad6589856d0a4e145c35a8af500ca321c67084a7190b006401681ae8d6b0ca419089e915be16860248c848b0f338c40b828519d214a428f86b50a0e196c2d086510cfa161c2c184510a12137420d844302da04246738a508d6b1ad43fe8b130ada0f0c192832b06620f1c57a8adf13d2201c65b80490726030403a4ce999d233b4266880f19df111c40b4ced8ada15ac293851f0a2e12842af82e705ba209440b86b9100e0db41ac8afe99d314a428b8ce899d703140384ce985d6100a673c56919cb021c09f4ce3850a31a629d8c6899c314a428f831b077a106a66fc2bd0ad6321c18d83bd08dd337629d8556853f14a428f841c853b0a7c05c829c8bfb14e417284028b3f167c2fe4cdb84d217fc2d0866b0aad336629c856299af06640cd8532899714d4265855e99ab3314666cccd0cf9334e08382488b0b14ec2c24cd18cda333e33d85ee999b168433585589997152c29a858b049e158a664c53b0ab1331e0ca802e998b150c2c245f78cfe17da661c53907da03c42024cc18416087a2f8c6710be132fe0fe81e2997b1394178838e87cf1604283867d0cfe196a1eec3dd01560f9a65dc537080532e600a802b05f50d9e1628366996f022c1db82c506dd159e2c4856684ef15a413d8276996b15a413b4cb38a921592658c27f0af932be1928b60995b017c062812500e532ae30c8ca98cb2174a653c0b1016e00ba0cac193032a14ca20cc54d083201941db831a994b022c4f08ca387720dba650c5490abd327e1e080be993b1484296841a9937031402f812b00e1326602f834700e9325e2348c9587660f92649c05f068a01d21b3c08b076e0d9a648c51f0835107e20f85230831323e236857c991b0ecc1f280a708bd322e4eb844313c1322620d84190a9a321a63fc08b057e31fa643c3b100ca0cd415e831a98fb0ec463e4c8580be031c1a180749907059423483b308bd320602f80c7068601ca63fc37f075e0d9a63ec33d07c931ee29f84330ab131e627485290a3631de141857c98eb0a042be4c7384020792638c35909c131be2ab848b18db19b4320c67b0c8131ae274857c87a70f4c1ed80be98d3155c2c1866b18cf19fc33e4c658a5a148c26184c1040a070a631c53f0ab131861f783f1005d317e1e383cb12e1) (q (ReplayFast.packedGroup 6 0x18bc30385b6851317ac31d85b4834b17e411380e5034a043c51f824d024204ac50e89b91496016401a8289148236540ac8d7d0b9a19dc2d18a4f00d60cc4194832f1492291452184b9190d0a2611a86e0834b069414489b8834b06943cc811714950a26072805f0ade053c6ae8d34834b17e451f81a505121dd20d2ca3f0bf20694144c289146e072c51c8239143a044c5254289851226e42f38a3e834b0a244dc8a3f034a28e40e585e7146d069634a85690d2e1a4c14489b9147e17e40728227047208d450e8a4102b235f42e986590bd2179c51b81a503ae28ec2f7c19703fa07a22f3c6d719350a262fc8a3f049e03942b486e50f161a543ba87c3051219ec3368cdc8513083402b85f9044e17bc300821d04d209ac0d281cd0512075c51c85e7047219a450e85d11af91b960888a1d04721b860e78a388daf03942b7804b029d1b561918a428bff117c1de841c8bf320e42fc8d9302f21b5c45386e10bf217fc36a8d930dca28040af8ce7005206044558453142a073c22f8a09017a070a372c5f90bfe1b9436b86d51b26044408b8a4b114e33dc0af8ce70052073c0c08a211156070c22980bd08be28ba36bc8250bf217fc14488a70dae364c4dc8cf702be339c4da80cb030222ac22989e108be0e646a148258dc217fc2fc8d93018a05e436a85170a521b9403880470092209420388af1062228c0d480e714091b863708cf71b391b862fc8d930dc2039451f825311651b5614386d4916717fc41c88311166239e106821f119b17d4304867519b920e62ff82870bf11b862ff85f90dc22874372883910f726e402f804519d520e608a8a4a8dcb0a1c3c246e180c2035443d45ff8ad21b842ff86e5143a20e406a811910f7058408648398bfe1b9450e85f91b26145c28f856b0ad214a40c088e3080a292c46c8427084a1e2c47381210ac51b9667b85ff0bf21b9406b8ce7017202ec0b58a2f0afe13fc51a46e58a2e14a42028cf70bfe27fc2b485f91b26236441c80e702f21e2a2ffc56911be17fc661844711b117fe2b4887b0bf208a43708d930bfe1b945008a391b3208146c381c31372063c0e88a368dcb03e42948c910bfe28242b486e10dca237c0af813f005206040e188e3017a114c22f8a148bff15a441c878b0a2e14a407280e70bfd17e62fc8cf91b42290455288cd198a0952466c56901f2367450785170a522b1c20288d907fa2af4466817b11c5233628b851f0ad615a429484250846239c466855f066e10726cec5291923035c673816b192133162b4856f0ada33140a181fb0fc133e62b4829d1b3a05a4152820319f2369453a81cb14b133e62b48cf89b3b0aa451f45ff880a23622fccda90bf217fc15488888bff17e441885f9041a09a42ff867f0cd633746ce88b29b532a942fc88311b4217e4444820d04d217fc33f85ed0cd6087c66e88b304a61e140898ac69b4b28fc68481430052005468c81ae998b021c2b7856d0ad2057c09f81430052007400a817902fa06bc03881f7139607a40e781fd14ed17e66628da90bf133161078543045a03e46d28cc50d0236a633d86010cf9369e19d83e09b4b147c2948451083519be338866e9b4717040504da1948233dc5134d9f9ada087a6cec5170a3e15ac2b14d9b841a087a6c9c5691b253666528857f149a365e6418d3a9b27364c45f4d9594722904295851f0ad22874125822910f6364e14388889b23083410e4d8f95820e9c5674d01810e15a46804d8d82d20a92680c1e703ca00a405c8ce699ef059c67b467d841e0a1c13445c7876a13fa2c2c67f0cfa16122d2c5c70cf2169266dc20d19b52ae651d84db148d02766808d270b0e027453a81cb039e29644e48ab9018a32646a64d8b818a047c0384d01813a14ac28f8569040e058c1528d8b049229d40e581cf14b22724023811f1a01322e64589b89b1715a41038163054a090427e851f0a5212fc6c4c4211ae30f0427f409d813a35c46a84d87808a34026bac3a9074a35d26c2c56902da08dc1524a5583a229526bfc20709fd027604e8d71840e3442680c05f00e202ac27f49cf80c205b44e74151817613fa04fc39909fd027604f8151013a017c67d8ce7002a13e267dcd5d1935273e11b810c89f304ac675409d813e02740a8805b1a0215a427c88150fc2073c4de813108ae27144f289b90316339c0eb8029002a00ac06580d70bce06cc65289b10cd212744eb8595139e0adc01f800e89f3027c2c38d0119f6344405780bd09f2073c4e244f989b6073c0a889b513ae054c1b789b90056339a04fc58700b6340467d809f021e35c40e7812b024e26d44e289b10102062c06680fb0ba6196427c4d7d81f6034c0668a0089f3016c2df85e1014213e40de4d718ad2089c67c4d4b8a52107269ac0c100e1164e2828af68b232a6465b8a96813f35442c38d7f1a2202bc05e8593013e0e841d383ad075635c46be85910b5a177c4fbcaf719062bea2efc36b13ee0dc42cbc0330121164e2b482a9053a089c68881ff017a02bc02d859306aa0dbc0158d091a6e02842de85970bbe073c4e28d71031612b40de45938b26073c4eb45938ad20aa414e82271a2207fc67d808300b602842dd85bd0b26165c2f285d11b0a288c6a58d350282360a6c2c0830316136c0eb4d839446282c4e28d81822203ea4dec1cb039e26f26bfc05f02c6) (ReplayFast.packedGroup 6 0xe742ec8d850bbf320c53445d99b3202322cdc0fd011602341dc836f057e32dc525845f06d60dc4159807f02aa015c05085b90cee18a42de86690c2e166c2d684610bbe2ba419883cc8b37015c183832906462b5a07ec59b04ca0554046807f00ae03f468b878b15c2104c5148af901a604542ec4a09840a28223c5c08d0b3603f468b826507360d6c525839908be11442b488bf030a320c3c58d9d022a2c0a68bc3a3073a36b207ec155011a01fc02b80a10b7a19a42e88d17087e2b842098a2901a603f408a8af89b3b35845164d178b3601fc0aa8057014216f433486170b7619e4132843f1b2a345c1834d9586522be268bc5d700fe002c09945ef878236122cdc155011a01fc68b8355011632dc2cd8a7b0bde364c6ca8dab19e536561d58d2294f70d542c8839d19062a6a2cdc3b901160dbc15f82b3196e015c2cd85ef1b2602842de86690c2e348c6d58057060e0c3c19184ad14f5166e1dc808b06de0acc1aa80570b22166c6ce4d17811a365468b83a1074e36b66418af69a2f0554046807f00ae02842de86690c2e174468b8775153236b46d7ca970826288c06980fd022a2a726d6c7750576367602b830706522a7268bcd9500fe055402b80a10b7a19a42e8808d1b3a288421f8ae10826345c5144a2180ae29fc2098a2101a603f408a8a889b5714146d4cc8315c936760aa813100fe015c05085bd0cd2185c15d8d111b3a0c1a6d2c0890ad207a40c88a549b3b0ca45444d118576015c05085bd0cd2185c6884d95811a357c57f8d95073636666418b0a9b2b2a8c04485ef1522055403f8057014216f433486171b2a2bd42098d171469365615d8d9506522c4a6cac057060d357e1e08d5f1b0b081427f4d5f878235ac6624d5987460e7454c8d7d15ed34a61e0815500fe104c6b58a711446345e06982291a850236046843d1a52354456481cf1a2d354603f8155162a32dc57683ab0116015c05085b90cee16b42828b0519fe0ebc67c89fa9a5310f421f8afa9a2f349c5454d11895a0c3a67cccf90b2d342e6a88a74959f0a9412084209073161c567408d811a20e46858d289073023468585c7011a20e4685c20519fb073c5454839907213fa57ec39b00ae0aec57e4cd180ae2bf619383089073023457d8b05077e2bb457e8ac91072361469c4839864e023457d82bb0736015c41c8afb073601fc02b859a95fb02341df8aed064e0aec1cd807f00ae055405085bd0cd2185c41cc309095613f2046c839011a081405e80af0886055c03f8afd196e0dac1bf836f056613ec25581d900ae0ea46ac80570c2e0c2419181cf14f533160e78a7095fb08140984839811a081405e80af088604c465b836f056620e4534c1cf150920e66af81d9839e29fa098c1cf150102362e3808d1a52110c0ab807f00ae2bdc1cf80a10b7a19a430b81310a0612ac0ec8ae1096a2bf20ecc39f00ae0c9c186413180fe110c57b815700ae0e7c05085bd0cd2185c2dd86790bae0efc57083270266002c183408d811a04c41038a69159104c65348ac91a222ad2046c13100fe015c0ec808d078636541038cd1198a00cc41c808e811b076403f856d19fa022c1dd836b06de0acc15f8397011a36541038cd11a2e342a6cacd2919fb07642218ac1040e344455641d9888615a41328cfd003e006c01080b5016e07a40ec4d859b0a2ad2534c56904ca2a7c04485ef040207a45458191039a29a2694c3bb09fd344e06180be99fb110c2b482651a2633f404485ef040207a40c88d291b2715a46c3c089040207a401683bb06dd34a66948a809a270994221813100fe015c1d48d8707860ed46be8a991a26022c1b5803306e220e40484d878886292c2b68d5b01160eec1b5836f05660afc1cb80c31abe02fc1008a9a9ab715a454c80890bde08046ad4d7d876a35ae10084fe9abf01fc68bc3271a2d356e0f48a81032234a60e68a6099a32b2456289f508863342689ca9f13e22a6c2218cff1531170e2e180a09a172afc5648cb708862b0267ec59108862a7a67cc37106d533d608880fc99e31a4c55ccab914a10d8e26d836286bb089c0e141d986de2a62006c2650016003409c835d03b11b5615982bf0daa0c1a675cd5b15ea0e8c57f4cd199fe2b02662c3a507522b0465b8abe992334a457d4ac78afe2a5233dc4db0cf52af626d88de949705840b28cf08cf70d8c00581348ccf19ec3338512948715a44418287117517660998d0b0bb1287e2558502943b147c2948081010633f454c4a09897e140a502c033006a27bc0a38a08875b0eb467a46038cb2180a500c5c103aa27fe31d85ea914f229c52848b3817a0f92453c2651545183e334860e90f706440fb461b8c0e186a41ccd5f014120c602581eb032206ba412c2650142344c0994775811217ba372c057011e01ac2d3c5a70b611b5e13281d48d2b02040ea4693834a17e434a8cf7010e15bc295851f0ada050c68c86928d2f19ec6b54695834a33dc0e88695143e050450281110eba05e43f84695834a17e434a81af19ee14ac28f8029031e34241254695810e15a400a815f027d1a4e12585ef03ed18be2b7856d03f517be2b485ee8c0319ec30045e78cb217a20d2c5e7034a280443d85e70bf2147c29481cf147e28e411c8a1d1496106c20e811502ca0ef469587988bcf06945008127147d088e66882228b6b))) (q (ReplayFast.packedGroup 6 0x188667a8a0a8b23164451a45e180ae2a645148a110102044468745df8b9a177c28f8cf7060a352a033c569017a07a403345df860a33ac0068a51148e28e42ef8d970119177e0418d108b9b17346c285cd0bbe073c53f84fb096a2a3a2efc3050bbe33dc14f45df8b9a36142e9c00d0dc117361e085cd19ee147c29483bf0841173600683c1011a0ed41df839900ae291c5248a4501062b5a07ec057146a286c5518a9115ea056411480350222062c07e8b130b9a174c33b86590b8a178407481bd07fa12ac56f831b066e2c622e3c569010e292c09f80d7019633dc006869300ae020c1d384db14e2282c5118111045234fa281c00d19e1019e1cc800d0d26015c0338081014216f433485d101fa136c5408a290a06284207ec057146a286c2818a9080cf0e6405e80b100ae019c07e8a711446020c11480a11a8a360a2cdc159146a28a42c8c4db1445140e1148d8086c72a8c2568a7083b333d450941378c26168a04fc00d149615a45208a95010e027a07ec00d149615a45238a99013f353c09f408d82b205745178cf71499003607e800d011a161c69381cf1aed023600680fd073235fa006c0fd011a15a409b809f075a0764006826511be13dc159400d81fa027c1d6800d1b1e20e45648cb7075636a204fc0fd06c6081404f436386c6320c67e80fd039e35d21b1c13701fa0e64006808d0a56147c2b48ac51b0a0994542836315ca32dc57b83a51b3a3584114824b10ed0d8e07e83991b0a00341d485df160904de07e8137075a076415983ab074e320c64842b399062c520ecc0fd075a00345858b0507560e9c6d48cb715ed04de07e813703b216441d28d5f153d07661d48d5914f62a7a09bc3991ad503f609b81d91a4e03f20ecc137040e00345258569054a073c2e3822700fe2a141208a2d0273034c0a98d42826f0034046807f00ae076405085bb0cf2175c3108139026e0acc1b18839157e32dc33d8ac086c707642cd42b3826e04e400681d900fe015c05085bb0cf218842dc86770b5a02341598ac510720d8c560808b19fe0ebc67c89f4856704dc00681d900fe015c1594137827200340ec807f00ae04dc3ba80a10b7a19a42e88a950a062a8c0468dab1579140e09b8775001a2a6c54a81391546076403f8057014216ec33c8621190615fc6a84139801a076403f8057026e02842dd86790bae081409c8629158a0ed428184b7159918a6046859b80fe356a09cc2050eea2a6c1da8503096e2a8209bcb03026e00340ec807f00ae04e405085bd0cd217440e78a911442176209bc00d03b201fc02b80a10b7619e42eb859b143e023403f81368b37003409c81d900fe015c05085bd0cd2185c0e78a9114e2166c54445d98afe2a2a2cdc0bd1b490ace05085bb0cf2175c0468d5a8273003409c81d982aa365466841398272023403f8057014216ec33c85d7039e356c53b4139827235f4662413994d20036046852b0a3e15a40068399073a0e841cd8d6719e61e2c6bf81d9196e104c5608a810272357a0ecc39d03b104e61258a2904ca08a443b40fd839e342a006c505001a04e43ba807f00ae166c0aa80a10b7619e42f285d7025e03f209cc505001a348a07ecaa3114e04e2006c0fd149615a40068207054a0acc6c2823515550ace1598d7e801b03f4046807f00ae17643ba8d8507820eec1df8cd115c22afc54b80a10b7619e42eb85e50c4200341ba835e8bb303f42ec815502a6334455f8413144d1766581807f00ae02842dd86790bca175c2ec82650271176607e82b309f613fc10081d9096a2a82159c3bf03b103f607e8dad01fa0acc3ba8628856703f42ec807f00ae0acc6d680a0856716f43348617056503f62ec8d7f0bb2361407e81551a2d03f603f805701fa02842dd86790bae179409c8a1f84ca2c0a07ec5d900fe015c0508cc51b26080450f80fc8bb317646d68afd0eea1764314c07f00ae02842dd86790bae1794314813904ca166a09cc08d00fe04e400481d48c53141455145d995fa02f45258569078217646688af91a7117661e08afd017a0c14525851f0ad214a456783bb00fe015c05085bd0cd2185c19380570bb218a45604dad82aa166a57ecafd0a0a348a57ec3c115fa055c67e4afd80fe02f41dd8057014216f4334861709fa12ac0e78afd15012b1e5638aa2957b15fc55e4dab80ae36ba55ec56915da2a7c58a8cb704ca2af457d4d51811a01fc58a8a9f1aa20d8c57d4aab877e2aaa1b1c2bb06c533460aa8157159103f62de86690c2e16ec33c85d715fa334407e8ac09b3319e4310436b81160daa159c057064e0aca6b3c39f073632426adc265026d0ace1828307061a0acc15d8ae91ace2bfa2ecc0570b7616f433c86690bae185c18380fd82aa023403f800b057604e41328d5a811b02342ec80fd040635c469345d98bb2177c04640fd811a03f42ec8d9599062b122ecc5d901fa36546c2859a9b2b176407e859b1a2f13fc1038b03839e29da57cc24105492a261d5830500ae2a2415982bb15d2359c6ca830c95d3022c1b74a898756015c183830f065212b454445d981fa02341e083b30bb22b146938a688bb302341e085d895af02842de86690c2e0c9c314c2bb060d176607e859b8a0a20e207ec08d01fa0d5465b83b90b3617643148da90f170e846c28cf28c5332dc0ec45d98b36023407e83b90756) (q (ReplayFast.packedGroup 6 0x19c04f8c8300e20d5c0ea41e5990607920eac067013e320c0f5807103aa2a4c1adc56904ca0dba0eacc8300e233ec0f2407182aa01fc5488b0b00b60e6c05085bb0cf217940ea8abb001a01c44f441d580fe2a8c453818b03a90d5e03881e483d715ac2b782b106b6320c6bd8c8303ca174428281cb14c907960068d40813f019c04f8aff0afe2bea04fc067001a079404f857f13c22ad4038c0c500be02242b4812b0ba20d5c038409f80ce027c1ae8a9f04ca07aa1aec0670afe079600689e915222c5422185cd0ba2079204fc00d0ade15ac158809f13ae2a042e881cb14c1027e2b5856f0562019c04f835b0bb20d6c1ae85bd106226f21aec0890ade15b42b48151016a02a4187812b0ba207ec0f3801700e10c3e006830e86b700344f485d106b50d5e00b80430c5e079a04fc56b0ade0ac403383c50bb2019c1e283a7013e16f41ae409f80b6019c0aa807f06ae164404f80a0878b00342b7856d0ad227a44538b150ba2110c0f987de86b7079454841eb8ad222ec45f844309b62c520f2c1cb14dd0546044856f0ada15a468d81e480cf00342b7856d0ad207ac044820103ca07a400b801f032207ec0a8806713ae172c556415183d608040a840678ada15bc0f58089040215a40f281e9032207ec061801f002e02fc1e0835b0b96019c2e6435b8ad2080404481e9032200344de89c086af16442b7856d03ee14ac28f824b14e22a7c511844304521f5a0f5c15500fe00340f589d715022a6402d818b04ca0d5c0218c9b15590d5e54c800d13ae15bc2b6856903ee27e43ef81d50bca19e42dd80a108aa2bec6418af707260e743ee8ae1078a0dec3ed833915a107ae2cd8c830b7216440f580430bbe0994641815500fe110c545805b0a0619e42dd80a119062c3428b85690a520e8c1ad835715da235419e838d195a2b642038a1507fa2362281c07f0a0507ae641815500fe00344e089e100b60e940f586790b7602822c8c26502aa01fc2b7856d0ad207dc3ef869d0fc2110c1ad859115151706006856919161f7a2dccc83153e110c2dc85cc8b7b010c64d45b9801a33ec4e2459b8b3616e453882650b7a010c64d8a748b7b2a142b7856d0ad207dc1c985c713dd16e62cd815500fe016c2dc85d7008616f4132818b03aa326c2f5863b0b822ac42f0c39b0141175e02d856f0ada15a40fb83930b7a09943f087df0ba70d643ee45bd82aa01fc54d8a9d0736028469485bd152e19a415d83251a2916e602d81550b72174c13285e1160a0e6c2eb45e18b72010c22185df993617322ebc07f014216ec33c85038bae05242818a148ba7010c02f8a9f088617342e5c12b1a6916e62b7856d0ad207dc1c985b904ca177c2e585d31609177e2b7856d03ee15a44fd85d388861f7a2e8c047193517362b7852b0a3e15ac12282b11485172e2b485c786ee1f722dcc56f0ada07dc4f88a9f1536110c1bb88008b37055403f800d1382276c4e2805b073609942c8c18b14020282281c0cf02650e660b0841a86df136c45f4363876602fa1aec00d13d20c3e2bf89e0856704ac6ae8070834b2ae40d242a5821a00546c541eb8bae110c0068d5b139507666ae8d8a813f2a6455183a714e2016c2de86690c2e2b1c04f8a9e8263046c038409f88262a5c15d8363061d0236556806788862ad2006c00d011a027c033400d80ce00340a180fd9a320272046c067149615a4046808b0ba633dc09f802b06de02f46b440d78cb2172a04fc3ad1a4d0036033808d149615a410182a5046a003451f408d801a1a4c03385d3011a07fc1038587198a136c098408d99ee35a4033c00d1496015c2b48067148236840438cf7027e00ac06580d7011a2b041b780bd07320eec1d783b9013e20e4564808102b60764050408d801a019c6d08a410ad2021c525813f01ae283c08880cb003a00a43498083039e29dc3ba8a9509b620e410280fd011a056c2f78ac8811b015c04680a081fb0e641d18a09157d023602b85bd0cd217441ae80fa80cf00345258067196e0acc3ba83ad01fa02341dc845f053e33dc52884691a7503f665b808b001a292c28f85690a5203f40f58a4481fb32dc0458a4b0a3e15a4294859101fa140a0ecc0570b7a19a42e8850503b228b2281c00d00ae140a2c8c00d00ae33dc281cd3714a20eac05085bd0cd2185c28186d515d1140e0068a51075e34ea1d6c3bb1b090ace0338cb70116292c28f85690a52174c0f5ccf701fb04fc015836f07721082033c00d0d26173403387750a0633dc2cd85cd00ce1dd42818569010e292c09f80d7019633dc2ef805701fa28a45088a99022202040f580a107321e2c1d689f683d7015c68640fd8b9a019c3ba85030ad2021c525813f01ae032c67b8057010603f415980a081fb003434987750b22015c2de86690ba203f426d862081fb16f433485d100ae19ea033c5cd001a174c67b806702b2023451a8c831a79019e09885cd0bbe174c0438cf70ad2292c09f80290196035c03380fd03d60ace1d283a707360acc58541eb9a02020c02b80a10b7219dc2d681cf140a023c4f781eb14a903f62b48087149604fc06b80cb0056007467b85c701f9177e2e6800d0d26177c3ba850319ee166c2818569010e292c09f80d7019633dc1828ceb001a1a4c02b85e1010602842de86690ba2164431484db0cf733d450d462980ae) (ReplayFast.packedGroup 6 0x179c2448447059e284a357c5890be90c0e4e5873d13be1d2c2c48303099a17d22f6c4030a5a12821bec1ff05450c0e4ef874b060616241be42c5858a0c6a1bec9cb0e790c0e35785ed06fa277c3a5853506061d14273857d140214a4201872286071c142f689df0e9614d4041807d0d8e15f427487170e920b4418146c786fa1c142948a1108060b4c39145ed940a039436386df0bda35cc46a86ae8dbf366c4da86de942719dc391437d86fa280439182f10e8a0b3c508c74908ea21fc507c4891417179c32a46278442143c247437d8e2e11243964303878e21fc313837c85f30be400c8302941301341c382bf05f528164f487231403111c39649fb8a1e12224efccdd0cda194c041808113bd27de2a8842093eb154412349ef85d610224f4c3ed0809279617884a693c31544083824693bf1d24270c4f109c1189e2e9862693b71544083841a93af11fc01749d38cda15624e5c4450e59272607a8406938b11fc23e802e91ab01fc040827b11a92706041808109c126e613d857c936b09ec35749b182fe05d405f49ad81e2101246cc2eb0805235636f86c704d70834135487f8106020443f48a78cde195243fc47509c520e60ff826f1b1920960428d128fbf00540d747dd86d62ba415f83968fb7013c0da47d79aca18521b1c16501920d8a3c5c53703691b9601b8323061204de09b806a8dc313a41ca46d7815602a427f46d58092324a34ec11d02191a4e20283008c9b00ec326467f890a14ca164c2c9058e14ca33dc081104919e61d8831a8cef0fb42014671866e0c6a334c469030d1996019832d06f6169e03585a70121198e0b7810c8cb30a84151827d042232d232bc293017d081e0b882068ca30fb42fe464f856a0c1a121c243047a14ca103c207193d19361bd80908c93089c14d43df87620f7a322c02d05f9035e1fe80e8801f035c0074643808e347a31ec2b5061118ee0b6863981aa04320fac15301a635e20f8c1f50af607c231bc49d05fd18a615e82fe8c4b0b0c16085328c43031409280451a3d187e19f80708c3b359404746038aa2092a080c0d3020117a62f486030519185e29f8cda8833106420d461181021b5a306c4511439182603e86e48c0f0194670460580ca337a2fdc5351965165e03e85968bf30cc4657406b80ae01aa099c07f0265075e04081d6826b01fc09a430b80ba0c2a184c05d0611023e03e808e86c3020c1b0430780ba0c1a186c05d061906f602d81bc8203016408040ff80b203fa07dc05901f50d7e041835e812301f404845f58a6a3282050c061014117be338864c8bd719c42fd45e78ce2190a2cac6690b29172633485c88bcb19dc30f45e18c1217d22efc6630cad176e331864e8bb3198c30e45d78cc61912289c67f0a25174e33f86508b9b19fc32445cb8c0e18f22e3c6070c21170632c86368b3319e430645138cca144a007c599001d16562ca800e8b7f034c02c8d248b7703040218d1e8b73151c26545af8a9233622cdc089197d159e29a85668b27031c63e45918192325a04dc0850135128e29b84a28387018c0e1436981160da21b6c08b06d9071e03181c6838b018c0e241c980c607220f4c08903d1078604481e083c702240f141e78112079a139c56904e5157e29a855e880b14e4202431b80ca0c6a086c061021901ce02f807280f3017c03c44a18a6e1282254c5370951129629b84a4894f14dc25344098a721022201c5390805101e29c840680eb017c03a45618a6a15822b2c5350ac9158e29a856284eb15a413a42718ad209c22bfc0c71931145e00689e88a0700344ef4501801a276a27cc00d13a50f16272857c86b701840218d8a861f058403081191a0d0a960308161023e0a92159c58d04fe31aa0f2c0a90a01076602180c100be34c20d2c5e70bb504fe31d86048263181c31240a1808a04c2033c0a1155a019c0508aa480cf019c67b80a102be04bc295851f048e17e40d287750ad2021c09f801d0052070c10281e4834b019c097852b0a3e33dc05082470bf215ac2b782b1028615b429481a503b20e4c641841a8143019c043800d0ad2057c09f801d002a13e44eb89cb010605040a18cf7001a26d44d689b100b2056401c808f0b5e19e42dd85e10142276c1d28c8313c107660ec8a42834b069451241eb801a27220f2ca9309b62aea0ecc35910fd06961148a74811b06a4637406780ce1dd404681a5040a13f425b8a4e811b0234552808d00ce00344e580c500c60aca046c50300ce018c0f281eb078a0764046835b15750236102852b0a3e091c5218d71011907ae0f280c500ce018c2b7856b05660ac20f2c50304ca019c2b481e503d622ec00685ef191507ae033856f0ad607ac15841e5801a27a40f2830e83d71dd428b80c3010a0034031856f0ada15a410281eb031e07cc3ef8173193e322a0f5c1eb040a018c28f8529038608e46c44517801a275c2b7856d0ad207dc2e08c830fc21f7c1c985d28a07019c3ba8063152600344e283c5818a0aca1adc35b15590e9e0c781b48367063c0d9436f862a10721aec00d13c90d5e05085bf0cb218e422c41eb877e2822033c067147228fc00689b90ba2072c51b409f811231ca033c06714ee027c55241d58092320204fc00d139617440e58a5a80e3017c023807480cf019c04f8c8300e2164c57f407180ce027c64180711a9a)))) (q (q (ReplayFast.packedGroup 6 0xa7a191c05f16d10a7e1938c58803b2c0c55f829f003a052c191449b844a119e540849086470c74191832915a2119c562849a95a32c8456a4ac586520c8c006831d0afa2c642348c4089370ca41918327001a0c7462c8b01187e15f424d8ac5162900765818abf053e119c032801f15d62c14568801d065e0cc461c8af5039a2f6a00ec065160a003418e8c1b188a2b9c196801d18752bae55f8b03053e11a45754b19816e029458c46718aa219c256bc1cf15ad2bae233800d063a02dc052806518962bac1978331187a311c0a58b1e88cf119c193832908d611b462b446780ca018c0e78bf908ce2b4214fcabf16060c74032805f140a0a7c5928b3d16862d745ad8b6106562d4c235805f00ca274400e4b43967a017c502829f063a2d0c4ee8b6516d20c7c5ab846b00392d0e59e805f140a0a7c18e832506422d9c5aa846b168516162c28cdc9687017c4ec801d824e00740a5857d09362b1259ec06500be2d245a6832516952c9655f8b2388d2281214fc06500c20a7a562cac5158e133a590c021002214e429b82fe963f15f458cc38b07c115662ac8d9a962b008400882ff09ca0bea589c31d09b12c363368ccf19812b46032806317ee2b445fa4b0598920cc46264b039606019402f8b1f160a2e6c1988b9c960b01945818b9f08d22bb2581cb0306522ea4581831d160a2aac191832717322c345568b8a961b018c0e68b8e960b2c0c1948327174e11a45d14b0380be2c94582831d15562c0a582c05f16092c2e289866a960b11a4581cb23064a2c8257fc47b09452bf6296852108392bee0e58b4295f3136426b847b094d2bde239848895eb12743ed4ac58a9a2b12576c31d155518de01080110c6d2ab624e8aac95cb14ec2c04ae189d202641cb4adf85760d7a368c3cb0da12b662d18613060d1f5e3eb80908ac3152c12785608dcb0ad43724ad780ca018c02f8b3d03a22f42568c06500c6017c192833116792b3e032806108392b3638b8ac995020872563c549158b01940308ac187da107255fca05016e02cc22f401d803a004407b4abd816602941408186937315a44dc4ab989e6160255ac4e709512ac623d84c2955b004400f81b4955702dc05283e4800f16a430c8327060e001c0354aa38a5a14c40d04aa1856a0c841834611880603da2eec043018201ca144c39b06e60d7c16b860f0c450996653831a83cb0efc18d413381560792004c2bf06d1001666b81c28007099400281330006002414440058bba34b44ff85b30c2200140474a9d84fa15f2080c15302012a6e0608074952f0bdc02784a6952b11bc50283d289ef09e427b4a9380c6071401280be8c6719b432084888c6315a413c857c8c4f0fb42a885328a231634658450d808a01da247c54b09a6157a1ffc2d30c4e0ffc2868511091e2a0410f46278c6218cc2eb85e10c4d0886287822095230b4c547c475091114262a8841a84472a3c2eb848b0a12143c1118556951f17cc33982210a16155a38fc47b0e3d27ee2a884168be317c42f389fb043d283e2788475141e1372545c4ef08ee13723a1c28309d202640fb471d85ba0bbc01744db97c22fa426d8bf28dbb179c32f45f58b1617d236dc47b062a130a2b0c58b0ac11a3e34786db03021b7236dc4450db51a3e0c0868f0e3a1d0c22287348e3f1324250471d8d4e2a2c38e871f088e1caa38ec6a70e3a2a2e2c585ae8d9f0f1c283468f8d1e1b3a369cc670b051b3e0c086d30a7e06041408085010e053c07286c51ada366a347c6cf02f202140438281029e0394222868f0d822a2c63d471d8896111438e4a8b8cda333c6cd4675843e15662f086750ab12a2629b84e70af92a16042808903ee07c427386fc9503175c2f94a7f810a021c0a7436f8a9a0dba53dc28718d11a9e3538a6494ef19b46678d9094e319bc2ab46a781160a0415480670302162c29a857d14e21a9c22286ac94e3004c0128a6109ce06d2537c475091529a604280230026021c07b814e8d9f11143674a6582f2096a530c085011207c252dc01314ab00940d74a4f8b3a141a526c47b0a651bf600980250369167e116859f0ce91bc61f283928db300cc2d3429b8db2008c056810d02421bf43788023015a0434057817905351bc60bc86f094970214043857b14951bc65268cc30dd610940bd86f0949b02240438bc9180a099460746fd804602b40868121149a15d41408a490df92936042808714970c3c0a746d9804602b40868cc30db205ec22586dc949315242b14a438a92162c2b14a4183fa065c0e24671820e0fb4201841b083a0ef43384a3f833a067c2994a378a66067c65a4a358102368a517c18f038919c615e8670945b15042c14385870a15f2514c0c50c85289e02380728b0b16143354a25892228866368556943f0c440174a0580c2281250ec475091d286e45384de942b16743394a138b121524508c2550ac52816032841e9403110c1af49df809e03da144c08f05121a5206bc03f01ad272e10181c28b4b0cbc1fe806b0b4a03a24dac0591a1d2356029849d03691d2e240854f0a651d2605e80ab038a005c03a42c5876e0b123a2c4df0e7b0a140e9827089ef0a3c108827088ab115427b85808e5b0a1c66a472389e60f2c1f3471788e6122a382c5cd0c7d1b7e2c5857c8d8f13c42c1430386061d14396808301021d2427084750caa) (q (ReplayFast.packedGroup 6 0x11244324bf98a5a148c5fc41e3996a09cc0ff81e291f72ff447d844912212ff6222844d11f12fee4b58449131d2fe60e084c497ef08443134bf588062f6e1678a2097a331b42aa4bc980a20bf2538ca7115152d960728cc0943b0b3c0728b6514392ef62a682ac97730b3c07284068533084414c8270974f014c0278406913f2274222889e97472024222880a973f06a452b4a2194422a3a5cec4470896264a5cdc05305fd2e6627a85410b01274e105866713a52e3e223844f089625821ffc42b07fd2e2e10884f7051e152c12781e1048917362e6866a93af12a425182f513ad2d965408224949b1544526473d8e7a160a5b1c54d062a105a5b0c53d0aad2d7e105821c84f309e4108828f04e52d761dd84c48e2f06a438b4b5b875e0da25acc56904221d2a5abc34900920d425aac47b16a715342994b5186fe0ebc20183ef15d117e62fc841e968b022c6308403080a0afc077802e96872ba41d78396967f2cfc3dec947086a1ef259fc42f08661e8a59ec02b15d12cd617989c88dbf09fc36f45e78caa179c547470780021c1a373c0010dcd2be657c84a8964300a401581e9017a2ba2135c0b901762c820b4c169054104be097826a966300ac00c80f6965f11144834b2d850a08aa595c2e715c10f5e1eb80be816f039c10f4021804202da594c5350b1215f2592c107083d21ae4358872816f02dc5744b238a9a131201fc4770a7a00fa0cfc19f0322128a590c1e9005a2ba258fcab9148b29143414b1d81920f9258dc0f9083d29c629d8a710ca921ae222886a9633194c58ac65d0a0d2c361e585069573150455c4b0b88ea18ca582c717039612c2581c549082d2636279898c95eb00bc10c8aed87ea14ca505c47514162a42573c47501192b5e00c81b48dbf14d436f4ad18172061a505ca0b09c52af62788054955b0f5423746b589e21ad2555c2e9072d2a762f0821e95372c346314a5185ea291e0d684a6948b19bc66e4a3b85ea0e5a51cc53b18dd28d62a684d6914f229c27049ff832e07f40f447758ad22a72396c5430e590a2615b82888c4f14e4313460d81f21832304c0330c1100360068ca4860701fc0418a47196e29140408a3b0eea28e46c98a510a4e147c18149b58b1229224a7c04315351b461298a428d3b02f41b4468780fe020413546858782080405f4303895a1314181467b8d62139c3a34679898e157a324c18f038518de10882448c6706a4245462d89e2141a2fcc9fb061d166e0148015036916660c781c685930b2433c45038a62092227ec17108bd06f60c581bc89f713cc278894e8647153c23d84c0853f0a7c5b385f916d10a7e14f8b04855b14cc3128229890600ba02ac53b00a9079625a81e483c3065c2cd414d80320afc308413981aa08cc34e40fb8a9a1302074c4fb017a13f205ac4f30b061a0c2f585ef0456143c25840b386560dec01d839d056a2a8430a8d530b3218b416b842707990296024834500e5023e29e84730c66155a01fcb0b0aad0006030831d007e00040478329064e2ee45558061000200fc0478329064e2ee457384691779023e030805f165a0c945928b2a80ab33342c0401d81ca27a2008c69513fe28d2000c03f00020c9c1948b2500c6073c5fe4001807e0004190832500be2c945aa8323003a039418e806300be2cfc4f4863703962cd2000c0a5007e007418e805f136a2d9418f839d16ae02cc04780cd00be015407d8d3f0b9e01f404180011a0a2c745b183870021023e18e805f007e26d45b2831f16ae2afc00e80e502a62cc40a2808e816702cc1138aad003a0334052805f136a2d9401f839d01d202d40318b4104520a8c5a840e980c6017c5a0805505522d4411481591a7e1a141268686814b017c01f831d0166029408780e916ae0c7c5b281391646061a09cc181155503a602f801d021e27740318b410a062ab4072831d016602940748b650272061c55e82af05522d44114857d063a018c0308b15080a1b442918531049504e618e801d01ca2ab402f89dd0a0604e415782ad029a15f209cc31d007e017c00e80e501d22d9409c808f811e05364f48b14811f017c4ee8503011e15f209cc39d00be033405a80b300aa007c0a68145050609f458e8b3103c201f40a98b450cf604e43248b50955b26d45684a09819a35e2352c15b1af103a65918aaa807f1a94504803e8023008400880e905f5282603280631412073c5fd4a09955a2b5a352c03f00ca1a944dacb2315d91a963528331065e30e2352cc3b065a311227cc14d0af903a61fb80e8807f019402f801d007e2d72047c46b140900fe18e803f07ee0084008806500be0ff45a982fb06e22c540308b29022603340478b1b007213e459781531af2173c6b2809089f3017c03289d109f205142be8ae700ca017c5af846b157d023e18e802100220bec032805f00c22ca4504838d16b22d6c041839b136a054c352403f80be01940308b290226023c58d803f0d4b050c597403f863a017c03280611652044c06681531af2173c682808f16360394074803f16a6008400889e905f60264352408f8072017c03280611652033407485c90b62023a575c52d080d285650a85068b9719cc2ad445988b2172c2ea401d803a2b9e2288a0495a3019459e8ad106522b561938c2695a3306c562c33118310c8e02f829f06460c945b3429f8652) (ReplayFast.packedGroup 6 0x1114434472f932a207461e872f1732265429c827d0d7615a41f68cc30a7620443558759188a082c3ec844910062cd44ab89d3103531161f68bb90ff219446394bb9886a28845dc8674987b26542c0881e974715342998229890208a2397c995103a023623a872f173214ec0464b998f9e265622289949607330c3ae4995932a2c0c6618b9908661d5a5ccc8150f9a26545c5c47503522d0e2e5848a960731bc4ca87cd149714ec57349d38e9630645a14995888a160440b472f8b022654397485f862a0d22404c3f309022d4a397c5811879179629780fa8b5b17942d645cb8bae172a35fc53f13a5196e2aa8c6d14dd16062c086bf0042196c404872f130120262c086bf00421b4e223898e8cb71afc0108581123517c6369865a8b031afc40e85810d7e11e21ffc0e707fd16062a486bf0a6a1f3c35588110d5a13c4223880b07da19dc59a8405059e0b7c07280ef18d6206c2f88a0f0a821a0c21d85808eeb09f40148b028d7f1afc01088091a1e1cbe5c5858b0a6a008456386310eea13aa35fc8091716162c01086bf10be11146378c450e5e1dd242fcba30352287205bc20b016d1afe01088091716162c2228b9910be1afc3bac5350eea152432883ed0cee2cd42af89e905be134c0778c6b015a292c2ff4d0b89e216046b18a6e90131114404844d1001202640480211a15287633b8a1d13d1202622287cd102a13c4689844b1011344e328867713d21fdc16780e5161a17c432f4a3788ea137a0f1c569146e078a688c2510ac5343e225844512f1343659a82df1429342e222891295932b245374d0788ee151427783d7837612c21e7c3cf07ad341616786769a03031403c4cff8352082c56645ff8bfe106a002c205000933f62508053035d33ee2788c2c99f310c449e4cf588562142679c0c9030e02ec1f142cd87e60c441664cf187720daa675c3f30a6529c61d7836a92af255c538438f86aa0b3c1c74ce19a0a1852629cc5310bf112c222885e99bf18dc66dc04d029d336638e84a086fb32d41be82729747112c5d14cd585de1292668c44b089a2152666c861089e2162664c4f10a861602662c4f1148b29145724cbf87720da2657c47b195d32f607d8cb3840a070a1a8c31506a132c623d84a4995f0c5407d4ca58a76114c278858098a7314c4304637829e030c04d4603820e180a147c28f0c6d2e3e00b802d05f50a2e5c7828b089a11144aa4a4d8a6e2932650c92b089a24da649cc930de1327e2128429085a1e8250dca1b0aad2296223844b1149326665b84169477139404b8a3a992f150c2c142f589ca006404b82f50e21324e213842b129500860108c8d9746112c2238810816b150c05a4c81841614fc1154c53888e21924cac44b088e265261ec6c1130d21ae225844712211bc63df87a908461eda364c0850116028c05886f08037021c00d82748d87285413846c1888a25fa35ec087015a02bc15182748d77021c01281e2804319dc17882eb10d60f74171836d05ee00841f68cc3158e152444c8b430d861b2435e868b0d761b04648843106b2314a361c6c50d862d0a435c0210cee0bc4175886b198630f4640842f191530f66468c3c99230f241e5884a991b1dbc21a8850987b30f44394c8b888a213a640cb99187931f61e48506987b2164438885109e2293c6644a35946a14ca5ccc44d088a215a13ac27304ea022450a4b45814602b40c34b4384fa28540178b03827a078a50ac217043200ba44bc47f03411ee60a780c3030d1d162268445112d1c465a1839488f331cc408445589e22b92010c02108f21d1433b8a1508aa311461c82eb0e21115623c8677142a0bac6618451168a11544ca87b9127e13c421a805488ab2d1401084790e8a19dc50a84551871285617b82e307da152455f840501de22640178ca7015a117a44cc5370ad2085c23f85328e8b32f43288c8c8e1b19441f244798cee11e43a28445089a0bc44b4870d0e1e22623a2c67705d60bc423c8c450e2311142268711125a13c41e58a15199113d623b84f50e8a28b23d5ccc30f391ca626385648e2310cc66187aa8c6f154431b4479968a1c44395872909e219dc17882eb12c224fc1e3847911322652527c673078e293a388c677168a1154178844918721c44389889985ee0bac17185370ad20fb458189e901de22642a4802f042e14ca44cc47f08f6099222ac45505e231ca22ac02108aa2e6429d827d089231f444c820b0aae13c429d866d0cd630f46678c6703a6087c2c180e5050a101c298827098fb14ec27b81d30aae30f6278866d0cd6194c63384e108762b925ccc53b197a0f0c2ab86730b3a18b222ac5530b1e11546394b45932619dc1788c3c92ef13cc283495799ba19ac633843b173111e650a8cdc88ab14dc2728774851725dc2248956804300846238b44802313c42a18cdd18d219b4335828b0ca6319c27084dd08aa11e40084c7b914a112444c4c738892200a5a2c36d005a00645a24b9d973a31be225844512f92e765ce898498d715a401782170559318e2c586308d2f14ec34b4c5785e2100a625c2bf06d92c0e1f68b02988f0bc433b469799ba31bc336850f0d2d31066208c45889a11144b34c41932630f6224896e97ef15a45fb4c3b889a11144b14c399872112422289709873265422689689833153c2418532980b266422289a297fb))) (q (ReplayFast.packedGroup 6 0x99a6acc53f0aad0f061e08d7e9aa313942544d4f831e09044e54d4d840207a26a5cbd903962fc26a2c0c908dd350e0ca87da9a8316a42e084389a6b0aec1d183088c7f00cc0354269841e09a22e3c02d005618fa2dbc5c70b6d32fe02381b5035e139c25049c188f6131c2514197832e07f40e149778c92011c3acc0a91a3d1d5615f8cbe80b7016402d822e8dbb14c4292841a8bd317a43ac84250ea91a56407881f084e1d7a2f4c433085a202a2e1c4f10cea29ba26fc3c705a2122628386dd091112be470828711510d7e630840284c70fd420e413189e214ec23b8cdd18d22914336867302ba194c2ed859d13822a2c26f84af096225dc1d2805d057606ec2e1818d026200fc220837506bd0636131818d0bd21a522efc4750bae177c69a848a96332c6426e4c9999463262697c05317e92a862c4855e895b12b460e436386c60ec420b415f82be021c0648d2e82b7056c50443a987522a8269fc39d154134f61d182bb060d169619783790b4d0aae01a85a4854f0aac153857c9a7706a45664d3985d6139c38f4d3784fa09ca69aca370346074c0f94d3188e61a0434186410bde2c12696c4e715d6129a003c39d000d34a604c86e094a313a452849e589ca279267ec4e719f92e662b48b989a23152c2c48d109a4f32dc033414d85960532692c0591a7d19e62a38678806f0cb401b806a9a4732e407b4d1b80a20bea049c09303f5345e0248076872b021404583949a2b042420e8abd0835344e084824892d324b44b44d0d8a6227d2684c5250bfd006e13e8087011202b4057865900350306060809a9a0b11f417184a098e731cc47c844f12091c0e25484a308fa0bea348c691085e10cc34646918d2210d43814ca18a5e1484123492f9942112c227892e94ff29fc0788b4499fb11fc0d584a299f7036c0a7419f833e07a267ccd1900cd2b460548ad099df057c6724ceb842a3392669c02f027a09d2649c55119d51a8e0d7818f0d4531ce223844911ed236e63988db0892234a639c445089a234259ac3ed16692bb62a68aec98df058c4ca818698db021c0448cb497eb022c5fa4c6b813a019a3f5c7e708961faa301c2450c06097a622c053094130f6297819319f9059e0b380dd02191f7e01487de97eb0afc0174bbd86da11f415f84a6977307fc0f44b99805a00a46728d0901762cce5748066962b0b2c1b44b0384060712563c2c5197e105a55ec3bd063529de2a7892d0a65284601a806a900b201459981cf179d274e0b8841e932b02a405382a092eb08cc20e49698aa22bb2496c213125924c6661825e925b08540174919840a0712460c8c10f3e10cc49b48c1885a10943d0488b82ca1ee2424c8c1050e222a378cc930de233e44c3480583a2072c59d46bf969e1af60e78bf08d771c74359c55107ea085429946ab98c200bc07784048d471544669468981320e4a32bc5510a62091231fc21b0c4903de02880f68c6722e414388808bfb042c4fb40d981b2036c29945d3815602ec0c3458194ee33721c0c3cb079224b2148c2910cad000600881810702000429c827d0d79000635f80010b020e0400080110fce33bc2a8821104fa16242b1825108ea1f1c3a7842b0c661f8c31f85b918ce174c27a87ee86cb0e4c3ee836519450e06000801107021a242fe86a10ff610d458146a18a761a6e1f68bf48d130e0400086bf0b0316043f345cb8d02190454745818a760fe61fc8a2087b3111c3c9438187b21fca104c3810af9078e233821c80031aa42c086bb03c614c4201840501e21a842e58211041214c4172868900021aaa344c69b0d121a8c359853f17711ef620e8663082d1cee49884491285172e2e58805089220520f1c6bb0b021a840f18409059e156c3368641035212420f1c5810e7609f429c81e28eeb341454746a18d76160442485cb88ea0fb420182cf0b9612222fec2e507aa17f420483ef0d4215cc0a483968e0f136461546a188de052465183908003000435044e383a6138a35dc5810a7209f435d86bd842227a40f1c3ed0aa205040f146bb8f7a160435d89190892201a35dc9290a7209f42b486bd0d761dd44f483ed1986194407a840304b21c1c5de895781d233ea35ec27d0a62100c2fe8b3505be1c1c35e8a148f7b160400885890f7a14c42928211135a28423dec5810e76004413e8569165213ac2c4853913d20fb4563865101ea1ef4247473b8b021cec40ec14113d1138e1aa84e2902302a405382a28f7b09f435d856913a51cee008827d02ea0df239cc25f04911cbe23a84dc8d7f2054223880c8d5b060442446a98302004233ac6411629160600884cb83021f9c22387e887b300444da817b04a908662a385890995085e10b84470892257a10bc97f089e25a2010c3d907a202fa008c0210b02004410b89a30cea08645fd8cc30ca21ef233ac0110042085c39c873b0b02268c10c86a90a620824108886d115214fc33a80e5080e2fec355c5311a191aa610c85390022008410b89a10b02268c39c873b0ad21dd44c7844912d60fb459a89571746267a10cc0110042085c3698980842f004401084451025023622689748023265440e89950e5e086410b8531011a30f40088405080603c407a86ab0d5a1d64017843505b61fe2008cb99187a2654397821104c21aa43ec881108ea1afc55e8441002121a616f84029037) (q (ReplayFast.packedGroup 6 0x6a45644db18a5e085466c4daf820a2bf2079c5250a3a14ac2988d8081db03b4079802e962714e4589466982ca19a2049c281012500062438000800705540014adf87462b7a66ac25119a9193e1ce864e9b2715346c9415b8226056a009c02700252ab62c48aac99a70fb46ae4cc784fa334a00dc27f03f5004e009801a9833084c60c42c7857a0b1c203445988b228221efc33507bd148e0278cc68a07148c2814dad8b1211ba6d5c0f501de08a26d4c2030391369608e85ae98bb157462e48719372004240dc48709a11ab6356881b10e1368627985f09b3b13b45224d9785da101a6cac1c103410f9e27983e6957315042798d311571363e18a854d1b070fb420b49b989d226e21ebc47307ad158626385609a8b35141f0846e935313c427989a8876b0ed41f24c85825601e233ac4f10cea2a3a2f8c5f10a0d318e20e80d50f790b0e29a8c6282df091c12482031b0504761f689e90806014417e802b05860afc15e8417083a05bc08e89cf021a04e403386268fff11343ff46a3820e32146c7892d0d4516de01d82d70b6e02420f1c20d03c536362c6858904b135461738d50943f14244fd8109143d30061dc8d8c97bf212c16a884c946f13c451b4a01874a280202ac4c509da0152159c5150a3e0aca246c1a9091a08925b6c04700ed122e4e284a4844319046678221091507366008bdf039a2db266ac54b0ac92a0623d84c919a91236540848c9b27120418b84c09b1f013c023812c9b0f13a40f881fb04f6361c1c94d8d857e2ba2675c81f0792201a46cc5730af60ac22c3c21119d5129e1e08586891311cc24441d789ce129a0d2c52311b104d66ad867d03ae069409a4d8b859e0d546944d898a7215f2344c4e90d1136161c38c4a93a70ebc1a089d29b07335c0e24d6b8092347a3a4c0750e9235aa31ec39d063e18f20f2c2bd03c92fe61098bf9183105160a2827119c9193e18f864e9b0328fc0f449d386fe0f820b6c16d13a535fe2ea861b061935f60ac8c9e86130aec1844d7b867e12e43a4831a993f02046ab48c1868e01e23d9c33916a1079619b81e48de31bc44608c9f086a10bc3d94d77910e0a1c45e46958bd21a524fac92d13e935d608585089567273463b89d4941b02845068ab29adb14dc1d34d6b80320c6a692c0811a493506029830098ef013429b8539057e35d2506c17714192f460bb8b0e973f097c4fa4b5397b22fc40e68b4e8f3f0ff4190879e96a3012403a4b1387da2d4a1cac4e505e20e52389cb130e2611143874b13889211343954aeb85d619da567c085011215cc2ba81f88e6b112439a4acb89d231da554c1b503e12a7629b84e70a211b2627286c905ce0e5213bc089010e084413b49d789ca275a52ec4e50941291e1788aeb13c9142e5478a210c8e142c54e4a3d97a22a3a507c39707260b3c1aa8a0e9463139c17b8a4693e711fc0d589e491670bc45708b511a511b064f18b07064e2bba0bbc6c101ca145428d817713e622cc0968ab713d70cfc20e498786261072459c8b313e605dc29b85150a6a146c4c3841c91671b0409588b302ee043c29a89e3146200d44f549f38d820a6c09587b513c600d436081770a6a0a6c459810f146227ae066806b0b4634cc6b880ff1596089c1548256916705dc4f586c10a2a146c18e841d08360ef414d812b14ba278c1988b1d160d0aae06680fe853714dc29a84d9156d05de360810705361b04090811f138e00d455b89eb021e05dc52e88b30d82048408f89c7021e0aac0678a3d028618244f94a5d8a6e14d458948b3956e22cc557806b0b46184c55b85370a6a297426c4aa7873a0c32459caa7159e0d044594a5d9ada2aa41ce830d095613424f5c17b0d8120660d48818931714dc29a84d0926f0cec26c48639a8201aa3dac5370a6a1362360c7b50d8210b4219811710c624dc4c580c500f216ec29a81811aee097c55b89f3068e0cfc55780b31551262e29b8539130206a44304937818a01e44c589ea90c71ed4360842d086a10cc08b85150a6a14e428d89c713c6097c4318181126e29741a58a5f9906105a52ec5370a6a261e18a84d090c714d43da8117138e097c360842d086614dc29c8181130221840d48a5c8d83045c4318d6b0d82261a52ec9bb0362014c0da802d03221d0c18049eb9a3e28a40248a5c8d8314e429a86c0931716ec51489eb14d60d1c19f8a630166297a431c5370a6a14e40c08d7704be0ff44e38863131628a45cf4d778a6a060412f8ab7154e271c0bf80a4930f14d429c8d6b130d1ed63da85350a720fec3db47b58a721ed41fd876a8f6b2f0429b853907f61ed2305c6130c1535d61c383008faf34f41bb87d69ae7278c19b89cc9ae305645044d6d956e0cdc5534acf87322b3c28a851b06c602fa6b5c535084e039c43943998a2a146c0b28398952b116c54a429b8a3a15e414d4acf8a2a146c567429b98da0a6a6b4c54f0495286e0d4858087af15141eb447788ee13bc50d4d678a7231da11dc533098a335c11d4bd583be09da322c0170c8908ee101823b03852f060d486969673139c251496992d200ba57dcbc115f62ce25e0c1cf03a22f52361c15302ae2f0200fc02d004a007c00b827d0d85358e0c787da9ac30fb42a8810708392b962298ae48183010c0604d5f96660afc03349db87da276a6aec9e900a2100a6adc287041e) (ReplayFast.packedGroup 6 0x23c407381790f451cb64628875106a150c1058d9f0896039c464817b0f11177e27885de8bab223c2ea82870a7e1554336860104d22bc449a843d0e592bc629f85550cd6319c22386c71285223e4468447111d2afe43e828711692a9e51f81e694ef14e463a4a4f8d761012519ca33149e0ddc1b98b7a949f304c1bd8b7c94672dfc61083791829287e677814e942b14e4202840301ea171c17e4a05947e17924ebc851089a212a2f2c2830bc910ee4258449109d0a2621d828887371364587406180c20e6a342c0610d090816030820481c30184070412380c2048a1cec061073927160308d748a47018429140ed80c203b21d2c0610749140e03085028d47018435149b180c236aa245c061091508a6030822892ef01845d1496980c2287a496c0611a9124660308d2e9133018453b482580c2271240cc06115e90d7e030835e86c701841b1474980c2331a38ec06117e90a4603082908d570184355402180c2008237dc06112590f3e03083ce8def018450a427580c209d2379c06113ad0ab603082ac8dcf018438e46e180c22092361c0611361081e0308206817f018405f43d380c20f4a017c061005d1aee0308c608d3b018463246938ca6192a324ca6f0c6f068c22c461f9372000230ec2890a0d057e030809915c234a40af814e8bdb2f0441a45e589d202640fc45d5918a111c46345bf83be02642df82c105961b822dfc06104fa331c017826f19f516d601481df19dd161e527855485af0ad416b4559841603946cf452981ce156225ec1cb137d02d60dd80b480c32afc0c080608977139c6b344818416358222cc283013213a40fd40658506139c594406180c22afa031c1d116810186373806500c2281457e845100c61bec35785890b72133437b8ab90de5018e0318b1f0ded018e03280631b3a2c8a1d6c05119b5001629785250a5614c426180050bc9038e0718636874f1334175855f0ae617b21d0cc9d0a0d0e7629b856911322bd21cdc53901b21004291432388fe063c251430d808a01d2184c8190f9d05162b8846e8073011c01c80f9818a01d2065c07d01062dc202fc5870289016613d82708073063c0658599008e071405480af1606016407c80391ada017c102861f061108162a8841d15fa14a429880e083670e6c1bb83cd0b6a0242081c08100fa020c5bc40ff856a06ca070cc9312d1032e0c780471a4203fa02cc039031e0164065820501c2063c023805f0b32071408181b5015e271465f4205819608142cc818f160600e4184c5d1194232fa102c0cb01fd06ce02e83ab1aa9048e07684068197032c2cc8059020e032c0c78919068e17445d785051765032e02380ca81ff00e40c780e1808e06d423d8cbe8197063c6904059808e347c0548a2f0072063c02c84b7097632fa02cc0cb0e920162065c977008e347c0548a2f031e36dc0da4059808e347c0548a2f0072063c25e8cbe80730d142d0805900722eec2d08123185100e6023818f036a063c0d98919095603fc18e83390c420164065839d01c202141028b87176e2dbc18480390c3a1852102c0470146347c10281070c91038616e81b3040a19240c78919097603fc02c80471ada017c38e830d1a9e03840338a76861b1c7448c84bb14661aca0d9c0471ada063c02f830d0366071458180af017a357c0da84990d750c360c785990672011c0da849901f503fe0c78047075a0c340e180bd036a0afc07f430d857e063c02381b3038a02f40da80ff85ce0da2065cbb50246307202cc6210672168418e818f0196065c0e1897719d21664102810f00b2174460e40598956016407f839d09020c346a98323172235f45cb43239ae2174460840ff974a30dc62d8d71075635fa065c6210672168418e8047031e089c0658ba518b2312408982ab036a175416e82e70c3634f462a8db906461a740e240cb844e0ce418e818f008e017c1d38a41038a2c0c48c80af015202f468f810f036a0b74173871d06d2032c07f8c51181230cc1d081591a4903fe07f839d00b217546a3861b1a7a302c6be8c34874f0c7425583a708b212062ea861b154d11660d984bb044e18840238d6d031e017c0808a29021e06d41558a1909022e221d3c1b3097612ac113862106720c740238d6d031e017c5788c4d174203142e88113036a0b7424f82e708b212045e68d7b02a616fc2ea861b019a313408983a689030b74043871d01c629da22cc2e705ba044c578854f01f202246bd8db10e3a29dc621824701c60e6c1038bcd0d86313c221846508b10e9e5538c0918860e6c69241b38a9e188419c804706460e9c26081b309d214b42408692874f36f402383a69b7b0c8c19c871e8247048c11c8976894f129c03344778a7a11da6ddc04b036936e61dd80089b6f13241914d7b87760da23a4c33f1af612e4016874901520712342c0890d0932761b984dc93eb27d464e43b982d60ee459e8ce69b6b0264274871099eb068c6c841e38352078a430cc570a5a2792213cdb5084e33d44304db58ece1dbc211876a884f10c4213884c93b70fb44ed4d618a7e367a4edc4031ac2276c15e8abc9aeb0fb44f48d6101da347615e840299b303140384aff89922bfa22ec45d1ae927d655e8afc8a0733f466c42039a1a080c28143a5815e24b44fa435780fe110c1d2835693eb154468e89f49183031c4604db3841a))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc05b820f0f2210a43c983eb19ba00fc33687970cce11d44568794841f044c29f85570ce6167410788b30f1e13c43678aeb0f19083e33b8bdb0f29044e29f80b7085a0bb41078333107e22e46cf8557050e044c2cf433385da02dc21a853f0666155c29f866b18ce2bac55f86c686670bb4107853f0aae0ccc3358c670a51083e105820e85db02dc216853f05da20fc21485570ce6176c5738909115a341c54d42ed816e10d429f82ed0aae19cc2ed801315d6341c4c188f285db0a0c29f826705da082c34d884485db155c19982ed0ced0cce2ab866d08ea288433382cf07d102de271888909c61e6427187f109c614fc2aa86730bb219b466786cd0d5a02dc6608b5f121a03940d18d2d148e0b3c1758901066623d2366c53f0aaa19b466789210d5a1b2e0d48b5e89c7138c3bc86cb09c61f4a365c4e30e9e221c2ad866b18ce19cc2ce866d199e1b3436588270a761ad4278845502ba141c1cf8da3027e0a346cd8d91026a03940d1891f11011d3e5c588268b0f11ec58944e390661d3c419853f0aaa19cc2ed8d070f2e138c2ce855304ba13c428383c3185613243c685870f1e211e22c849d15c120ce42388330f8e14fc2aa866d199e02dc3f34833908e255c29f85550cda333c419883e92af154c27188470a7e1554339859d0cda333c12e8957016e23ac03484f118562d343678c2d16da17744608d8711ed255e4ab88ad899222b24ebc069169925b61e389d6908f154c12e84e312da1f1c29f85550ce6176c68388471a7220ec0348b7884b30964336491f93de154c12e828309ce34b468b8805032e07ca199c069078e0cca383c4d71855138e29f85550ce6176c2718d07123e28f42a9825d14ba1c1a271c53f0aaa19b43208a8f059e29bc0d184750ca62dc427181a9107a113c33b883e947b28f44844b7993d214345a6471d948e279437ac0f501de209227acae10e3a1a22176c6f50cd6319c336865314f60b6c176891f0dee13d25b8c7ed14de2dbe0d487c68fb3112c3ec4b6592ba11344c24b4181d230b2419c447108202dc3c9420f841e20ca51ec53f0aaa19b46678795016e211232dc65b08ea28f4591c1a315470b3c27143e987d2100a4a4c6bb03be2a8a1b1c0bd06c5214e23d88528cfb149433e46f381961bca36dc4c90db5036e20080da8cd3032433440cb88fa2522022c07f0195010e00a856f0ad2010c0228a1e903315a440c414d8056053258fc5491b490d8e05883628b4b00ec2d244e38bca138c6944429963e10b4214878c963f1e4421a88ea95fb13942514af598762fea2efccdd0bbe19ca578c5330c4a100468d411182222efa50ac067196e300421048a19142112c45448a580560c5c50a489f914a227a4c0cd0f130114a66bb852881c715b429980d901c52ac614386c6954b1b6c6598cae905720bc212882a915b0c5467e847b197a1b6a44acbad022a2d1a28ec53f0a7a22b2002c51d00091ff62968895104916162c287fd12d52a6e485842d0f2d29ee6618a5d8a9a0c541f68c6313d1292e6688ccc915722ac22588a2942b0fcc3de46db8a9a1b6a381c28309ce11640fd80950e05099e2a982668fef039420247f58fea11243fb49f589d236224c1c47b0a9a0fb4669867705c60e724b6c01d1535256e23d892e81fb03f46af49599086113441e494d85c61aaa4a4c2e114b9250e52081f2909f213c558493b81de03d4245493987ea2232464c2e3119124be1788a5c919f163463a4835906a25b4227898291970fd4084841c81b7036c07b450389ce140a464c47b05ee1c22462c3ed08b9230e07e8066912b03bc20348918212092a447c33900722ac2446c5511a2921d637d8626848f14bc12343238a5e0c8a123c521048d0c8e61e84a2825b3364096424784920c8c123485388fa27d2191c3231605213e01c834e906b112c226895a90530b6c35547fd889e26022fcc3ed0cee27a464385f88f473574017472d808a101a384c5390d76226233ec531047e1082324c5bb05e70a0c0fc40ed87de1aec07682f30811185e29689b1080917b60f98dbb03ed175666982fd0ced081608482048b0b113422589588a531b1c490428987e625da133c28904ce1aa406942c599861d42144ccdd0ce6167433686530c820b1413381810a520fdc1448949088a250a144c53b09e233145108a6f0a0e1cbc02082888a5324bc3248949089624ea21ec25b185510662788c7c858b099c66e88910cd6319c339859d129a13c4664850708c606044a3426791e220ec52588f484b3333c5b289e8845b330441d422b883e106418b82c4826b10b429440d381a604d410dc945088a06044a541358baa330c069829d119e2254143825918222a9426785d507da153406987090a7227a4669867701de2854156821b032628143fe40d3826a099c21e8829050e083c29f8cdd0b0a19b4335860118ce17dc6ad867d045a08ac0ab80d2887b06044a08269888a251a133c5ed1195062e464844d118504d655f8cdd0cda19ac3008c670bee22d443e853f041e09a4133822d0456054c069c0d303161614134853f0d8e10f409a45d58baa2514223893c8bab1cb42ea8939111a21341438cdd0c2e1a5c4738a7b0b0a19b40ab843d034e033c27886010269175639687a3041e14ec2ea844707f6367c42747a38f461cb4414ca1b10511e8e396885311ce) (q (ReplayFast.packedGroup 6 0xc5c210409f8a9e06dc0f081e7013e2a9c0ce8bf9081e35a202fc0630aa6017c14080ad09ce07cc0fd809501121f5417186fb068227fc26b8b3919fa14843ce8bb9112102b623b855300c6017c14084d7022215cc57c84a3048e0bdc0bc80ad01de037466f41118aa6017c14084d700c6060408887130866093223bc55300c6017c0c0828109ae1c4c1268433055e0442219c56d05c60bdc24b8874849b1e0c296893b080d044629b84a30a4e15f202fc55300be135c381405f8aa61c1c0c080110502018c2a9824d07ba135c62c865b09ae2f74534843303ce017c3c188530472072c5ff405f9972348c68b811119be08dc085805e8867005c0148b8f0915091e12384a2857305e43784063801e018c0c082b88683139c1408569068110be0e984768683359c56787d505c60bdc35581df03e50b16518894c83730d0423740638a7e154c2e6820b0ef2003c3d68063058a139c0498bbd0aae19ac2fb87cb09762b3c3ea82eb037211e4219842f089a1eaa23cc53f0aae19ac633847911a62ac44b744798aae19cc2ce84491882034449f42c58a7e0b142ac89ee858b11e4219842f0589018e2e68779001e1eb43e984e7177a14fc2aa866b0bee024c3e58553041612ec56787d50372139c00784bb01262b3c3ea82eb16a20a040f989ff00c51f560eb86f51a5906e625d8acf0a6e0bac17182f70dee06e43ea849314691f565678cfd0d551f4e23c844d088a20023bcc5cd0a7e14dc3bc84e7001e2ef404985570cd617dc3e588cf05151f2e293806703ae2ce414286d5137a32023cec4e7104a025400d47798f5a1de4227844b1005173629f800f0d5a1f4c3e581810aae19cc2ce879d10b21734278885d161a34e4425479d8a7e1f4c00787cb0aae19cc2ce81810d5a1f5469c84190f391f562ab86730b3a25b431647cb8faa1f2a3ecc2eb0f311f563d6844d0f9d1f4e52587ad8302003a3cec5cd10dd1e662648cb08f2f2f5c0e88b4c88c7118c28347958a9a20623c8c5510a66107411b80668f1f15f40bd858e8f0b135c286835d15e102b624980ad10491e0e26b84a48f030bdc171862707f2124c056c0ad014602bc0588a931a3e2bea3bfc025004e1212010c6e100411df60248c9a8cff065433f47798ffe202a349ca8b0d26341a2e6cd590b9a341a34dc3d516b5013650f804d19bd00860108392848b00e412280728cb71a6c32d4245932a09123abc473096109661e18258809b013404d475392a624cc1ac89448137287c04d80a719c91d3e278898c8d6b317c35a4745912a303a2b1c5890ac5059e0b3863b04e51b4e2a08da08d9b136436645f18ada019c6af85f08d9b1bc4615431b81d21aea05dcabd063602ec20d46bb89f630c2002c317000908a62a6822909890f861d983e082232ea40888b688c7332dc3de802b19310a265768289005d08ee2a6823b084102ee05d86388d6b24cc1e4894a8343068434284c48cb71e741e487a08b3f167c32d469b87960f1c3d64327864e2cea333cbed022a2eaa32dcc1b15aa2d32193cbe7064e2faa031c0630396073c59b406380c62f4a30bc05105fd17c61cb836a8bb313c42f8459f8b3e2d2c1928b488b3f0ca4562452985e20f72285c0c700f10f0605e8d6e84770f0411d44e381920f8a216c9a9168110a65818248884b0fb44f485490cee0cdc63143f9904a21d21f4c39505e21ff21c7c5cd0aad0cce3ab84490ea509663208653151e0e3c397422d8e9608a444c40ed8c2e2fda01fc4590e862b8434481910112014c15f89190e922c82007c259001e03b401f8cc3115503c61ea8b2a81db00fc0bd800f007e03b4661833281db003c11683e9113e003c2ad866d199e00fc07680f10022291c0d183f9088a20bc6c8887887f320b46c8887687d30fa4007803f19860fae3ec87d487d308b4007803f07d2330c4508bc110550fa6661855b0cda194c32088a108ea2d0c5918a8e86672214212888085731d1463d408f96ca113c04741f9811202140fb408f889625ba007c03f02f6003c01f8cc3121a112c48e405b811202140fc400f807e05ec01f8cc30fd600fc0bd82b9001e311c435853f0aae19b4667883f0c6e2d7a007c03f02f600fc66182b90a7e043c2ab866d0ca6003c19983f90cb5003e41f820b0a7e155c33585f700b619b4667883f1212241c6cf8b5f001e023a1ecc47514422c8c53743338896246a176c4c915490ae6116825982f600fa116c03f19860a2a107c9811a1e1b4a0d3c94f03f5044e26b8cfc81db0e544f980ed18ad034627886ce816f0a1c35a408f8a7e155433686530cb6112c3f3403f816e00fc0688785086a10b444988a30cee297457582cf1162023c45740d1807e1e6405b842d007e243401f853f07da10142ac86ac807f00fc06881130efe111c3c04113807e03440898c470efa11243c04113807e03443c183ed13d2100c089876081a302dc2168435007e0342089c0e5059e142a068c87d110219dc29d82cf05d62884443403f807e03441ec8790807f02dc21680d1007e1f9a068c0d10a7e044c3b240d181a202dc21a853f13d22bac07285570cda333c11640d18a7e155c3368ccf0c8219dc4f482cf01ca2a3c6608844801f00f42ab866d0ca611d443f8a21034e199c06882b9001e035a0dcc6bb0a6225240ef81b9165a0162089c2590aad00fe08987650416) (ReplayFast.packedGroup 6 0x34a464782cb0ad21872078c3e501320a0c273853701e20f446478d19166503c604c84e707260f9451d849b0c1e0edc1dd80bd01e205fc0398ae102ea14dc00d813508b2127424c874302a200fc59080650546088412f8899053e1aea09ac09909ce0e4c51d849b0c1e2b841788283063e329c09a85e50b6a053a307c4e70fb90f9600d85d307ca026414185370c1e163c4388acb18f231bc57482f51abe00ac30ec611143d183e00d85d307ca0ba4065860e87cb1a2406483e48c1f006c2e98ae885d3133458e8846817f0c7c22c401b81320a0c307801b08b206b424e8d2915c20ebc0bc817d02e602fc3a181dd05d2053c30e802b0596184230ec45900360a9e24e8db484d715a41358ce68037183c04c84e7054e006a307c08b014602c40c083e4854f1d0c0bc8a290132032c0d68cfd0a6e0a0c27382a7017a07fc0fe8b33078a0abc35f43e58d1234a417383e4854f14dc0a8819f054e1d221e7c53f124d025e27483cf012e13d229fc1810a7d182e2688c308a7f266c22289a480c7018c548853e8b5b031464242b7856e0de450085ad012118166758c288be3208c0d487d0818f15a44a780750156031c67685f0800b009c00282888a8f151c39445f987da152405dc677080a0b8c05d8c628bef131c35745cd89e625422e5c1a30039170e57e8054863f06b40d5802e85b3017404183a31aad0ad618f85b10c1e354c15a863d05b212ac40d45bf8ae60e5a2c3cb6f0fd908ee11d871e87e3131c59c404d880a10241f8804c89370214045839288230fb420182cf188e27a44d180e510e606a424d440b8822102c0ca443380ae01745a443a580e6029439642ef818a347a088c1df0221071617782dd038a1b9a138ca41160609c2071c5370a5a149c23e80e2872333f401781ad0de5038e2a886fb01c600ba0e2c10908660e940e242a1929e0e42101c203054110ce2a88432826704cc62c458599e225a22c1c6db0382132418a853710be2d5c10286e68ac72a5405f45598cee0fb44fd8605012915562a585628a7f06a43e442c18516314c5ce84e9013206a41608a0e8a6311d427884de892319d46c58b1888f306a43e644778a62084c1af446383521d32219c2151a25101e08581651a1a27da1afc42106bd0eb607a83ad080d108607a8d9687df0b4c42a43eb89e2172c2c143b5849a2cd435543a18796170a17dc86b05f50b5e30582d6803f077c00f42a1854234321afc82906bd0d5e020800e812f025c55542fb965e241212cc4f10d8e176412c868085d32cf4672413382660ed2020c04119ba0b3c3368641151e02de0318490808319dc140804102f202dc0c08553090e096c3668a69090e1d0c22c859b0682064401782e91b690ae61a08522826b2cc407b8710816f06040088179026a17a417d80b707d504d600886ad0a761d7440681350fc1010602082b900390d060168ad6866706c400e42fb99ba19b43208b0b0f890b061e185c28573068c34b42a9805624e20afc28302bd04462418110849b0fbc43441a5834a0e9a123c4c9109d055e0ab835684770d1444742339b1e17e2110c0890b7d079e0e98c7082df13c42318454803b06040b7805503ce007466e866b18ce08844b5897309e22b944b1422199ba19ac63386730b3a088420c845501a211444a381311b1e267a110c44d1341079e0c08cdd0cda19040b7823302f2088466e866d0c82113c22681e6846701542c24221835229bc11087af01ce25720f3cb0b1309078623a81a7144105be0b7804199ba19b433986410ca616740c086ad151e29bc0208a4b07ee078442c8cc509e2114c586861d0e5d078666e866d0c822a3c32984750ce616740d341b78eea1ab20d3c4f1074105be02a885b030205ba00eccdd0cda06a400e8220833b216c0b7c44d10d902b627986ce81370a0453282b080c706a435640558aa6018c02a80ad02de026c23d8a3103ae0b8c2738a610df62bfc2c38283034e24c40f5416f815a026c3ec816f033a1fd421a8332833b01542a9809b02de097c33b8d170f2d05be661809a824712e433e40e3821205ba056c05511f6026c575855300c6026c66180550aa219dc46289e919a60b8c62580ef015a339407180250112028c05782650cb201cc56080670f0208cc11f880481c70b8c2a885370df620943c240ad8ad2004c1fc409b80aa31ca047c3ed024501560318055011e11ec3cc84c915022bfc59c8181002215b416e82eb0a9e11ec140853702f229a444c86fb01b6038c04d8cde811f0154575808e813f14b437a8406811f06040478131106902561f682e3111a017e17b82e307f1015602f828100aa139c0fd814913d1015602a806302f20604348867713d20bdc17180ef07f215b45de8c6a80bf01542a9818105710156031853700be11ec140805509ce07cc0fd81d7150a02544a7809f05c61bec62580ad03d6189a056c2af0552019c25d409f8a9e2e3c17d82c1057a2d644ff8d4d09890156031805f033a060423d85370aa6015404f8af90ada236414a829702fa1c4c05f83ed0632090c11d409f80c6017c0ce818100221c4c0db405580c6017c0ce81810022154c2a7847b0a6e1c4c0db8af90ada027c08883ed16261acc2038231046603d41fc80ad062e114402a41b788f614dc6258c6b1192027c088419d83020a2a088c2131b2902b6144802f0a62))) (q (ReplayFast.packedGroup 6 0x32dc05940c380121eca059c0b317ca31fc00540b397ce2fb406180731756001c5c680b3001616445f7407397da001c5c680790012047c039804917ca10243cf40c381d6002a059c15b19560ea202bcbed17d2001c5c68b3b006a01e402b8beb066201ac2d485c108ca001c5c6807907f610e202bcbed167600241d7805707c6001c5c6803500f20dc41c1837f16ea2f9419785a680af2cec004805713a61afa02bc46117da001c5c6803500f22f9419783fd10c5002e5f880570016002436a4057967601e4059860880172fac5f2800b06562fb2005cbeb17ca01e40038b8d17da19342d885c907fa035c00580c280770ea467080d6800f001c097403386522fb2003c621167600cc01d8be5000e01e40a08bc300ae2fac06480b30b4e0dc41bb815081672fac0598b3a80af015c230846918fe03c45f740b386622fb201dc03b17d902961d88da6807700240528bab016600ec0038079065e169c33285a506e22fac5f483af08d20c3c2a88b1506ce105a059c0a116750296003803b016618642d980a501222f9c1b8837906ce2fa2059c07902ad029669f83a917d611a45f740758c2634cc183800b1af1001e00d80b317d6035459d8bed014a001c5d5807500f205045e181f5195216a431f812e81ab0294004830c80eb0024195833117ca2cec0288074800f02945f680b317d60024003832b06622f945f88b3b0802046c1d2400797da02cc5f5800717ce029403c841317de119408c87a0800f02945f680b317d60fdc03c832507da001c06a812708ca2fbc65681490232105459d8b75026a00cc0538be501b6037c5f4400781662fac0528bab000e32b459d400780f2001c0abcca903ea05045e1412797da02cc5f58325014a0fdc03c87a10872046c2e08007167502965f88bed00f200241f68651024e2f9c4d68677014a0b6c59d814916ea029c0a8c36d17d104d6327803b06f60b5a093c3370ced02ce33b80b30012049c1d783e2824f049c1a18b3b016600241ef8be717da2fa403c80a7025f05245ba412787ba02ce00480b317ce0ec438640b397da01e433b838d05ca0dfc5ba8be9195a2cec053c32905760e8c56c863e80f30024087807917d602cc59d8bed0cce045c0b08b8d061e154409380a7030e332c37883ed06c62c72053ca7500f22fac0598b3b0cce2fb408b8b8d061e1544093810f01aa052c5398c8f025a05042348bef08da2f0c0538b7500662cc407b8be5056e2fa41048b5a825b11b4234867707da0e2c1b18d44824f02cc59d8bed022e2e340a080b3167601e45f5812708d22fbc2308bed022e2e3402b810f1786055c5f4814d0d35049e087807917d602cc59d866717da045c5c6830f0aa20354093865706c6138c32889df1009049e0598b3b17da045c5c68009021e199c0b081411786061c18780d5014e2dd4019807917d60a544968be919062fbc11982b701ee2f92078c15717d102ce03c8beb016603ae1a38bf0814f0764053407980f2043c2dd8079014f029c0a48b8c814f029c59d40c9967600cc1e182bf057a2fa45f383270fad01e603c8be516ea043c0048d6b167600cc5f68331022e2e3406d80c917e1036e0a682bd17d21f5c5f340c98012043c03c8be51ad62cec5f68117171a199c187855101aa0cc45ba803301920cdc5f387d717d2036c06fc08b14e629d409640c994e629d406486170802201437e82b881931274402407980f22cec5ba80c906f616c42cb40c996760b3c0878d53100a029c5c6804f0192193c5f38667081e1842064cb8d01aa199a03ccb7500f22fc2059c10f014501e6087800900f20cfc5f680b317cd030e1bd85b6814701e4004c0a30011029e08b8bec814703245f580c317ca029c0628b3b006e168c3098d330c9e2f9c2098bab014607d45f18bc31ae203aa053c0c501862f940648beb1676037c5f3864f0c2a359405580a701521b845ba837b0b2d037e20986668147028c07880ab014e02a43708b750c7e168c69980df175607d45e1826d02fa05a206fc0a3047a037c33181831021030e06280c281d705045c640c39676028c35e880503262352051c0a301862dd2051c0c516762fb400480c917d6028c5f281270cce02cc0754127824e031459d80f10db1028e09380c5167603c436c80a30012031459d8bed14e629d43338117171a035420a840d0c4a04b62918804824f0dc400480c917d60ddc5f4837b0eaa2f92004c0c917d62fbc004846517d900265f780c316ea0314004812717d100260628b3b01922fac1cf80f100120f343158d650b2d00260648beb01560dc41bd800917c9049e59d803301922fac0d980f181922fac5f6832b064a2f945f38bf103ca14145f940eb88262f9a06eca19142e15f2065c4750132283c1e184908037323414582fb00360b0410740bf829e074c097401981320a0c27380cb15c20e4c24d82e10032053c22c831f027a2c843a140198032139c0658ae105c2126c07580be8197032c07880cb003205ec36483910032032c04c828309ce03ac0a780dd03f636d4173812d003205ec36480990506139c093814f08b20c7c153813d1b6a0b9c58e80bd033e1d0a078c2a708b1032e00c817b0036026414185370056032c170847d1a52075c1d7857f01e20f14174858e81e315a450f812703d5006604c828309ce14dc1f280f1005a00ac00c82e109ea) (q (ReplayFast.packedGroup 6 0x6dc00d404b8396012a067c3ed06bd03361ac88648197006c0658c4711b5032e4708837035220dc00d8a1d11c5032616881a908ce1b2a061c25f085103063af87d101ce203a053c9e500a9028e3358c670ce616740b740878b8e2f22026c2810d520132036c06d0eee029c051806d81961524043876f0b1226d433b877d01821dc406183c31b5a114455c87730432047412680c900da150c3b08ccb0ec9032622889e90cee14e4006814b070901b635680cb010e1dbc06089b50a921dc406183c31b5a114455c8773043204742c4806c8183021c3b780cb034a032462380c10ecd021e2a480cb07da1a2c04387690792030c3b880cd0ee615041f384530ed9033629c84c70a8e11ec2af8cbb0ad6162c17b82e311320952043c0cb0ca2311c3b387710796030a036c4f100da342c25389f5010d03061e38768814f03043b880a701950026266800881971dac223876c81471ddc06080a30ee103260d2868b0a920fb433b86af19a60b8c24984c7073a1dcc3b186d30a820f9c14384510ab21d82061c677059e19d435640c18d5a1d9423a874d147202fe13f81a30bbe13a400e40b387ae1c1457b40a7814e2bac3b340a799ba19cc2ce876901a21ab2051c0190e99024620f86dd096a0b22047cc450945022e29b8b54811317c452b408788c61d6a03cc5f117b101d612687a280e7077404b407189e213a4065406f925e0bc41ca809e80db15e42b7857515961d3202bc283013202fc2f2404b8a7a0e3c258403d8fe600ce3f685870d2e1f1a015c02b000e1afa015c02b000e0c740c7803309560c541768227086600f404380890116301c6118c1d179634d41d186191aa632a40808bb1048230440aa8c9e807b14dc019847b0056063c176800703d61acc2a683150dce091a019c02b0b32001c0f58a2f015e063c0e280b91482198429b8033094215ec27388d9053200f4101855106a6106c3518668807b154411f8533081e0d3a019c02b0b32001c51780af031e0c74071804b009e2e045a78b950c12045c615402b9aa201540048aeb042d001e004802b1aa201540038089010a1ae427382f2800f001c004803304be04ac003403395d600d2003c02b007a01b400384a909460ce46d78824800f00f4036802b1aa2015400484e70182001c252848b0a5a148423e8105130e098c1b4833d1466201a003c0090056354402a80570db60f3c003833901d200ca02bc02b1aa2139c01e806f00da0154004805706860ce424b807301f6160c0388207054a107a039c02b007a01b402b83390686139c6a8857300de01540048073033201d44f081bf02da158c302407589ce01546d4807080e707140e34057894a1e6423f8056807b00ac6a88055001200f403584a509521e6455a847f160601c646c87f280d703146b5405781c6071a01ec02b1a9500d60c0801a8057011c01e803505ba0bac514802b00120c7c09586a300ae061400d4057801e1fca01ac0390db6015c074803480af011c01eca5500770a0c5424035945200e436d800915d600d400d833d007200ec6418b2480770614007825700760f3a01ac537008e00ac41284a115d60d2418885730ada011c017840b08de006a015c537001200e436d802b006a015c19c8047007a03a412b803a80af011c19c803d001e0f3a01ac5370056127c1758035145100f60118029040900ee0198006806b0ce408282630a3e1f7c288801a806712b4618402b945200ac0148023011e00e42e886db01d230c46158c170e9e0ff40928b94801707e437d40098a920e9c357801a800f00240618009000e0cfc5f84007800e2e345f2803b17d2002c5f5837317da0ff41958033054224aa019c0070811002e004800b02f6164a005c009067a028a004cbe70012002c01980eb00e5002e005800917ce0c740398326801700ec5f48be71a7a186c2d5800b16ea00240038b8d00f228441ad8b3a80132f9c01d8be91756015c03580350b9e366456f8d3d063a00cc0048071179e00f421f8bc2807b001c5c6803d1aca050c0488b7480bb09bc5dc403580762fa45f38bab00ae01ac69e831d05760e8c0198007171a033402e808300f2002415586a503ea35c41138bef17862f8c0388bcf007a00d41b086230b2a062441c8be0806b00240438207007600d2035c007171a033401d8be905760e8c03c80090c2a18646cc8ca906c20aac35281f51ae2089c5f78bc317c6021c10380359072136a019cbe700762fa40038b8d00f22cec01a8033026e34f2019cb3b00662f9a02bcbab00762fa45f3805717ca0de45ba8007171a033401d8be9074601e40a18bc317da054c19080d700ea171202bcbab00ae2fac1b88be7001201ac5ba80a716760d0c1f0841e814f00ec5f48079014e2fb2035cbab00ae2fac01d8be917ce0e8c0038b8d00f2050c5e181530b422cec01a8bed065201ac03a85a280af00ec5f4837716ea050c5e1815317ce00ec5f480571a8e0b6202bc153000e2e3403c8a08807702cc5ba803b00ae2f941c3836680af015c0648bc301aa2fbc0038b8d019e02cc5ba8bed00f2035c2e28d3302b60d6c5d5403b81aa2fbc5f68be7000e2e340648bc3019e02cc5ba8079007636145f2405781aa2fbc1aa805681ab001c0598b7519e20e1c204838914e629d427c846b00350326059814316e902ce1aa80b300ae2fbc641800a8167) (ReplayFast.packedGroup 6 0xc2a88739001a194433b875507da108416d89e901de00bc00e803b0006154429c805b147e1544141825f0c0601ac65a814703e101ae4ca8d6b1009016e2b4808d00ce26540504017801a19dc16d83ed084227a4077800306de363c0858a61005e070400b401d93d20fb42a8805b00d6017c00186270efe0034067819b003a092c20e8509052e0c4c695401d80b60034001806b00be189c3bf80cf033600ec0be80a109a2194400e80a880b70034328855105060fb42b6856b00b610142018c4b00ce03bc0498297052a158c2ff80a1011901ae006865107da0dbc6c78109015e1014678806b018a0282057c00d07da0dbc08480030a7202bc6ae822c815f00341f6836f0216363c0588d2a801b27a402f80030aa20fb429c800d0ada189c0578cd7017212143128676815f02bc05cc00d09d2017c1f680030ada14e43a585d4815f017c01d84cf0a1a2bea054c0e913520732006ccd301520a0c05786770506016c02f80030aa20fb420e8509057a11441de8abd05fa02e4599800d03e607fc27e8171004102e64d8862681530a0c02d805f000615441f68539021219dc02880af011a189417e8a05005d023603582bf193101ae0f589cf00cd017e02f8aeb0a4e28c400c84e700060a0c1f6853908060b8c625806700d6022c3c88237046a0c6428484fd03f21b0c16281db0356225a045c0f903d501ae1f6853913b601ac03b81ea80d7019c293808a8077000c1f685390cee00ec17882e305d601ac2b585270b5e19e4625806701171e4411b860680d700ec02fc4e70cee000c14183ed0c4e022c24c805b011d00ee1f686770006154401d856b0a4e16bc2af805f05be026464c8cf880bf15441f68539023a312c19b8790807727a433b83ed1aba000c2a885390c4a350c53086ab147e05240f8400b811a268a001ccd3042a084c108852b0aa20a0c1f68539001627d401d802f00d627a433b89c5029a11dc0728141029232b402f82bd0afa2c7c096811d083a167c11f823d01aa02a41148d4d03e2000c0d18753044610ea054c4cf063501ae109803b00d602a44e280cf09ce14ac141800b13ea2b4405c8b1f04bd02e600585af00d602a4109803b138a033c295828313ea33cc2e984e7017213fc06084cf185230c435a865b09f610d461540c18426085401783171b26048c11440b98152139c109821101e601ac01d89c50ba605943708aa8815314ac0058d6680d714ac141800b02e601ac297855107da14e415882430bfd01ae665806b0426085401d802f0462326c1a080cf09b22bea035c52b0976002e14183ed0ae601ac33b846b13f60af4005406b8ae60a0c00583ed080a14e42b9852b00d605cc108855105060fb40a481f71b0202f4054845f1b0502a61f68d1c80d7084c01389c50ae6084414180c1029202a405c806a8183084c01389c5018615cc108828307da0b1c06080f1028602a60c380a900d5030e10a821305060abc53f802f0426009c06782150a56154433b82df00be0472060c88b0bfa1ee2057c5dd03f502565a2802e8053042410a80290aa2030c5cf4003980630345be8003178d01ae07981f6803f007c00840178a9a0c5400b80950dae08a2024c04900d6056c0a982811a0216ec06282a51a3e005c4e582b10b7e230419e869d06dd012631080c102c6070c0578048818303040b1c01705dd030600a803902a618840cb85bb03e2007414089cb0562163406041578a9a2292060c0c102ad056e0e381c9002e1d62024c4090092293a0abc6951725054e00a825a826f063c6dd4127852209ca05ac2870169043668b8126802b055c6658a4304a61524452858b0b72056c2af84c70d4e05cc0c0810d005200541fa83b505fe04da086c10d02a6006a0adc58b0b7206042a4855f098e2c7c00d415782ae332c0ad4161830203320adca4304a6162c2a4855f09a617e401a41579996290c12985f5084a00d20aac5bb0c8607ea0a9c54907da17fa0a8c59b13bd04de201801a826b2f04356412f87da318a093c50d081104966c880ca823729bc35641198a821c8a051c0a319b900163d3875102361e342c5827f024a13c4002824f0ac203a455d8a88800b13c408c877b0f1a0494036811b0d1a1a043418ccf0bde341c3d2800501d633d43c441198ef61e3409284e7023604641618788800b131c002412580da046c06a8b0b0c8e178466586cb0ef5046e3d48cdd0ce619ac2ce8c6702de1e840c0878c82330a1c64b4105834a19dc04785f88203218402a40fb84762bfa078c163080d03ae23d83f0808f011c122409589060682047c2eb012900162b4847b0a6e139c67e808f0f2a0a24108800481b7131c65840d79b36068c072805681ab2504478818104d103363568843019a0354665887281ab035c06a886c81af033442180d70ac221cc06d87ce81af1f3c27380cd108621bc27780d710e6093c0748abb0dbd03363e780cd10da2ff400c8858819b210c0208873090e20bc36880cd10a203ac42c896d07ba0b4407882f9084e30fa078c8430b162c7a075c8430b1614d43e784e9003618c433b80cb059e0a1c2a183ea819b210c02088730b1620bc2dc886f0d26033442c80e38ca2006a06fc2dd0e3d036e66e86730b3a153c23d84e70a6e1b1400c885900aa1ab40688851099208ec281835d0d65035e43781310d59035666e866d0c82)))) (q (q (ReplayFast.packedGroup 6 0x20fc2c088e70346039402b805480bb121c2558093011a0172049c54109e634c4516408d89e6023428380a10cb902361cf815d0096150427982270dd2020c09f828d012617cc04687570c9602863208717107d02360e5808c8127150427984730bae176c582404b812623ac050890b0096243c29a80ab121211cc00d8589015213cc26f88f713721f9a055c0a1121622040dd80ab11ee0284485809311d602b432f85ef0bd622042a283c707ce114427984b10966143c1828b1b045d02ae00c87e6815302844858881016a22e2025c881107e082c04980a11216154c02540a18142003c48740a1803614d405089090b1224344408543012623ac23a84f109be23dc3f384e9137218cc12c40a18bee006a049c00f121e0024484809306ae243a049c0931216025610c801a812724244408cff107d02366c8883e809734ec48484ab121e135c5b0866d199e08740d185c308e22434277804a811706ac0884087835a294402a40478a56011c52c4027804e03fa041c0271b450206404879480cf149c6af8b5d00cd01fe5ef82d107dd01f60f188ba80f709f4594406b85ea0fa4053405d92122ae4485402f92f200bc46b820d03522b244be402f92f200bc5e0897e805f25e40d4802f00ba2274105801b04322b344bd402f805e227402ecccb120900be00d89350a6a25e42c480c90c3e2552006c05d0f7e003401787c10f8601c43af405d83021e6a017c7bb088e311c3db4027804e00bc2ab853b004d0116001801a805f19b4329802f008a21fc3588731088e00143924045808a017402286ac80bb19b402e853700d615a433d807b119e1cfa03dc4450e6101ae30086870dc501763a38045804e020c04088a719b900be0418081005e19b4329805c805f3374013c0270d6e009c3998027088e00143934027804e00bc022869e80bb138437c40458046006a017c07f01060204043828300ba2ca401781ef0116050c5e2402f8a6a162402e8acb005e040c2c4806a805f022c041807d0506017459481ed16e6162403d804508de05d40e58b7703fa0f4c011802e808b01f4041808b008a05ac0bf84690d0a2e0c2828b848117017429a8589159601ae6788a7108dd0176041807d010215a4181805d13e201ac4fc405d86062e642b48099011601740f48067017a0daa045c30319ee020c0408a23153218341dc8a9e810f009c34f406b964209aa017c53500ca2b2c01787010e4a1c84385887f05a2179a017c0830102113c37f871514161c62013c181004e00542228732804f00543a04013800a006a006c44d0f6100161f68405001a002c6618cad0046000c009825d001e0a744248b47181e009c00287c30f0e0cc40464027853a21241878744802700341f68403001632b40458023000614e4009824d0b8e0b8c15e854d01a6133c14f818107b9004e001800d0d1e0fb4201808b01de008c00585390026148c22c8087153a015461c40138116002c0098a9d05661752009c003061e15341f68283103a0eb40778003001a1a3c01784030016008c0138c890456004a013c3ed050620741d680ef00060034347802f02fa100c005802319463254009c68902261912006c3ed080603bc0118283103a0eb4661800b0006004c0be802704ea003431d829303023424636402787da100c1678cc3195a03bc013824d05c60af43de85250a9a059c09384cf083e116c1d9806a80270a0c009800d057a1ef42928d3702da0df2046c5430bb1022e661800307da147c2b4863900ce18ec14e83c10836060427e40239986000c1f6854913d2005463180230ad20a7469340238cee330c4f4800307da152463182bd01de0054141881d075a002c29c80230b122d1404a800d0a4628fc2f2808701d60412042ccc30006096a035c29f01aa099c2e686b5091214fa011c28313ea002c5448b1e80432ebc5a58115184d007612d8c288017000c6618a5d003a000c010800b008219dc1758cc3135203a412d860a8017008c005405b90f607ea011c1810043008400e8cc30006097433b865107ee118418e800f085a26a407484370c6a184c6258c251a7a307c19b8c308043000c007801d0ca230e2005c01d0cee0bac328800307da002c0ce8021089a1474454820b0fee367a010c89b0fee120200ec6771986000c1f680150a9227a4631833704aa159200bc02500460252006c02f0dee2f52001c3ed000600ec0068cc3002e194433b82db003a0db4033805b0aa21984010841b049210741de817108be060412f402180a61544010405b80a615441b7802182120bbc0464017998614e41f685510006017c00680170076016c01040478ad2011c0f5405b89aa00b65b6835c80430d0433f4017802e007629c8551001a0fb40ca805f174e06d200bc00d1986005c001803b00be007401687db13d100761f68ba70a4e14e433b801d15d21e44045401d8a4e15440558a2703d6007411a82391429007626c84c2802f0fb418b8319080615b414181f907da00345d3805f05fa2ccc65b801709fa0fb46618551080a106c08486210119005e1f6856d08ba00840ff8742801b330c02f80030aa20fb429c8017001a02143bf862f0a65003600b800d0cee0b6c1f6842113d203bc00e803b0aa214e4017805b1482335c12f856d0c9207aa02dc3ed001a19dc00e803b00b627ec19b833904be2d4a02dc01d0076) (q (ReplayFast.packedGroup 6 0x19ac63386730b3a006402a81ad0356139c29d844d0e56264c06581310d8e03444c882850026010e06f87488073060401c88dd0022263c019853b0aae19cc335859d18ce00cc29d899708321b1c3168963050a0f0c01f403990ce204c0198cdd11ce160433680e50346180402b8af4806f032c0b788de8067205c0198005042d00ce01989990032205a019c81700e22672018c487006500060388000804f00dc01385790ae215dc31080a1004e00c402285150a3627aa018c027023e009c28c8031008a013c19f85150a6a14dc2bb834709a2131401c80430af216ec1cb81fb007a0124199823900f5013e01b80270af215c42bb86210141010e0228031004e0d141a18092806f14dc29a839b00622c440138b0f068e14145804031804e00c42e8804302ee00dc01880270a6e15e429a857714ce17c42de81fa8087011401b8031004e145428d804f067e338c01385370af214d42bb85bb0c4207ec021404f804e18842bb8579009e07ec01b85370a6a010a027c04f0b76009a027c031004e15e42b885770252037201bc031004e04ac06285370af214d42bb8037008a05542dd8d6b04be0ccc1cb8347161d011601885ad004d00de01b8031004e04ac0228145009e142a022c0370062009c2e8812b0a2a15e42bb851b008a0e6420b81fb03e60efc10086e0809f009c28a851b1a06051201bc4ed08a22912018c29b004e2adc19f8027018a145428d8a0d0839009e01880950956009c03f85370af214d42bb8089036207dc01b89d9137e271c4e189e309b20c740278053013e0c544e8409f859e0c141a54053863a27346b98c7713a227744ea82bb013e04844d9404f895614d412d8227037a178c30d850513ce12d405440378aee15e429b81b103ee0d0429a8539039e2a0c54684d9006e043c0a88a07022e2a1a01bc4ab009e29e401b85a30c2618f418a8a7c809f14dc29c80991a8100c605581910f16013c029803110620254013807f0a6a02bc0e78a8313da29e45038a8d0c9a0dec19682b50db229f408b8505096a2c42057c07f015620c40c8878b00a600c404a853513b226ac4e685050c9a0dec4f189e7056a12d44e840ab804e0222054c9d11a6a18f45594089815202244dd40a983a212f204ac07f0a6a14dc2688b070a0a03a458b40278a6e14d401384d11482278c04a85370af215dc0c780a8804f009c03f84b9097e024e5838505162d009e03f802713c612dc4f3850513b1009e03f802715c62bbc25b850515e5009e03f8027096e1b04009834d01260252013c4ab00fe14dc28c85150a6a130426c831d0156009c2828add0c7a18546b2864d03a227f409b8a6c804f14d45848ad307561b94013810f155e096c11a82391586056451540ab812602ac0e88a62815714140e88a6c8127014c6b64089839e294a03fc07f0a2a146c52f407f811201fc29b8535126d01fe4f18b0f062a15e42b88577002601fc0498051014305dc06e40898112262c4f1809583a229aa044c089012a14dc2bc85710aee028419d89e3015603746b181cf151902ae04a80a106762f42050c09501420d3a054c5ed0361028629a853709a2025428d8c8316c5027e29b81b10af214e42bb8177061626bc30c81510fb632a4087805b03ea051c4db40958f6a004c4f1807f161d024e29b8539066a18a2044c0530a6e15e429c857703620d043c58301071a016a03fc32f15b501ee29b853503620222022c5390bd1010e2f88a028027011400a807b0126011400980431169004e022807b0d5e004c03f8045098e03546d988f48027004c479407b808a0054477844511d9010e2b4807a8027011400980150fc5004e27984ab0126011429a8013050615f407485171576010c06382511a01004e0228589002501fe03f883a8127024c06a84e500fe23a422488ec8127024c03f87e2812713a403f88e90126113c22489348127011424384e90ae62c7a03fc0150089018e64880cc808b024c02280d519ba19b43208653012a046c356853b151e1a84426807f07b2018a04ac093012a01160498045013e33743368ccf014201540d1821d0a1e060466e86730b3a19b4329873b09e218b426e837511d10286022801903021f8a04fc18110750116009804501aa024c66e866d199e028400d801101560e5417880a9013e11144f28cf5019502ae02a8cf5031502a61ca82f1013e27940d18d91118d028664580cc808b024c0228cdd0cd6319c339859d0ff605bc3fc4045808a0d5a04acbc101a9024e0498945088e001449e409384361fca046c6550d061cf451b4079836201e2045c309010f049406640818aa610f202cc08b08f6084413b85690a6e021c070404b8dd6012c02c890b0fce01744878cdd0cda333c049808d0a6e11ec02a8087107e068c0d58d91117215a41088080811b023448440938fce023400c8908811b20fc02e8bc1121d017602c890b012a017400d40658aba2da202ec05d1212162403288eb0a6a1f9c4dc890d0a6223da032c83f1172083400d805d121206a4564890c80bb016448584c701250166279805d1212016448787e7095603a404680650036024e025854b154101960258251099a006c680851700c9023625580e900ba242402c890f0fce2aec032801a81070e7c0414059809631a4142808d04221f9c02c842f121902363f388b919ba19b4300805d1212) (ReplayFast.packedGroup 6 0x8c02a81a30b0200ca011c0070036311c00f4007803e008c003802700260604007802900aa068c66e86730b3a04c406888ff107a01642c088b68053003c02a81a319ba19cc2ce86ad0b022404056892500b222fa013c007003e0604007802300aa154c01383db09ce0a0c0c081f90aa200ac538849d014a125416688cb063d009e003801f0302003c01180550aa6009c2738283030207e40d681ab0056127424a8029063e0b341f98584805305ec014402b808200aa013c4e70992153c07d8350800f001c0c087f0800f009c00f8cdd0ce61674098862d078606043f784c9000e0d42013c02319ba19cc2ce8013004e03440c087e4804f007c02a81a30d5a16043f886a90fc1008e00f8019188e132a00fc031004e14ec66e86730cd61674633801f044e0604011805b04c2002401f84450e6e115431686c708ae012201fc031088e00fa02dc023004e00c402e86ad00b6239202ec023004e060402e805b0146032a02ec0a30199016e66e866d0c02333c2c080630b95008e013818119ba19ac63386730b3a19b46678011011605bc0188820803f009c0c08023004e007c0718332803f00c400f802f134100fe0028988803f002466e866b18ce19cc2ce866d0ca614ec01382810062154c02d862d09e21b1c1e18285095e026c01f801f0ae625ac0f385ec80b733743358c671949009e2a9803d004e00c4422402780ba33743368601199e018c03680730aa60174274856901320a0c22c80270682016c3888005173501ce0728637044901b601888bc80bb00c4004844911f90116001803c808305ec12f403795d600da018c041000a00c2020c041088e0022020c041006201744ae8045009501765e08cdd0cda19cc2ce805d0d5901065e0804080b70a0c3288a690132053c09d813d01320a0c274874300b601ca020ccdd0cda190408d81a30ca61ab4018847515462a3a018c031008233743358c670cda194c113813508ea14ec2788cc5146e1b1c397815d031a144c220800880d7248c0c08c0480cb139c13d82110356077c4a1889680c7035c6c8405d8ca6190423a81a7151d009e013878e80af009c3c84053804e350a027c0271831013601382ac8087009c2be403b804e15444ba85328073009c52d81af09ae064c4bb4037800a330c01c8013001e00dc356806d086a156c339859d0c5a06040314037807200dc00781a300760394026403b919a089201ccc47004500de011805500d61eb400d40238046003a017c4450011008e0bc81810082154c59f84d90101002601c803b004609540048a49005d00260048013007200bc01b891500761e4c021891108620f2c279804f1a02275a027c55d0266317201bc009002600e401d879300862444218802f006e19e42a3857313822db40348064808700bc01d80390046284a01dc039007605ec488403b807200bc661844b00b900de0138009002600e4489802f006e0174169803b0046220c2a183c7079623e448885890c3e22ec14383eb122d00ee01c8913005e0024009803700ba0b4c0274037806e00e600a802e804700bc00a8023006f00143f44023805e002400980370f2601a4011891500ba10ac2798d0101d22daa01bc027005e34444888251004624542a5800900260f2c01b8a491986041c2b5805d084604642798c2708a2024461640378bf600ba011c02f0046244c2638cd5004e00bc01b805d0046244c004801308f6131c420854b0f2601a40738d0106ba2c9c06c89df01ee036a01bc02f0046244c263854b12b62a8447d4023801221043778013005e008c4888d110f2606a41ff805d0cee03b4167807c80470024420801303520e8448b4009805e005400487e90076010a004c039004600bc00a8009122601c448b4023805e00540048913006e244447c83c90072008c02e82d5009f19d448b4037805e005401c802300ba220c0048913043200dc48a88f909e60b54059404398e600dc00d4039805e00543f44037813213a455683d506c90026004802e8067004446d402f805e245c01c80430066006402a81a3005e003c66e866b18ce19cc2ce866d199e089c29d84550d8e18b401b8d9102ba1bb4024c28d027e020a021c02f122600cc29d804319ba19cc2ce866d0ca6012402781e110ad013e02186ac809300cc29d80430072337433686530c820f643564043805e00cc0078cdd0cde00e4141853b0086244c48b88bb09e208440464043806614ec017803919ba19cc2ce866d0ca618046678d911b36068c0728913122e015c0f088f8807300bc3f44037908200be0198037008214ec01780130086011435680390352088c27b8a2501ca077416782d102be259a022ccdd0cda190405f8a6e807300e4356402f806600dc017804399ba19b4320847914de2052017c02f006e010c35680710089010e019803719ba19b43208b0b0073286c46f402f806600dc0208cdd0cda194c243827709ee09e40e981df03ba04f409d8a37012e1ab44b3844f000a00ba01bc039006e060401980430b02068c080801a8087010c3e64037807200cc66e866b18ce19cc2ce80430302004401b40438066006402a81a3008a1604021404580663374339859d0d5a215c20c8160808706040198cdd0cd6319c339859d003201540d681ab09ce14ec022896111a21c3c4b381310d8e18b44b2828500860e02022c03319ba))) (q (ReplayFast.packedGroup 5 0x43412d8020802f0604007800b0022330c000800d00060a7412e80370a1a1d12000c00f0001004e12d80588023000c187400b800629ec007800b15d61344007800319860042007c9e900061524661812f0026003c00a83ed1aba095403b81eb0bf6014c26984b91009004e6618549002a000c0978677066e09542fd400f801e330c0d2854900060fb405d400f9986152400a80030cf2131c23d81570ae615ac2c489e9152e1284251801700c1000e0078013003e131c33886770026007c00781a5098e0aa40018015188e15441f682f705c6124c5638c6b07f20094132803b0aaa005a00fc00f002600542a8800307da1abc66a855f0ae615ac1918d050cee357400b8a4d011d004e661800f00060fb400680290cee0bac68b80130302009a009c2f105c60bac02d80410a02004c23d804f003e1c22009c04109ae004c5b34029801e0fb417b89c8804f009c07a800f004e0bdc204402793d203bc6618027001e000c1f68029072a1c7403781a304be011c01c4029801e19dc171802f00520fe2017c14906da230a014c0330061009e575800f800600a400780150fd9003e00784750d5a003c28789e901ca087c2f985d708ea19dc16780b6801f009c4f48677059e0394004848d001d009e4f480290cee014416780e50aa2000c1f68589154226d446280ef004e04740a482db03720cdc0a5845b083a0da407e813900ae010c017805e804f000c014858913d203bc33b855100a20b3c07283ed0ca2123c013802f891a1a62013c2df00ea1bec02681c118d6027465b8026805301140c0800900521114024401184b60152000c011000200fa008c1810022000600280090892111c00d8063000e00040174063801200642248447000a00ba02fc82509d5017653b825c80b70bac29440598ace003402c81d5169e30ac08b8469172a30bc63f8141184600242218bca80b330a468b8b4f00b230aa014c445089200a2009c069002501661988012808f147c02340278a3e019a00dc01b004d001e003806a80ab001c03c400d800e0032024c0070821010600386b4807f001c3f94037800e2122019c0070e6900c6003871a805f001c4af402b800e240a014c00712e1009e00389288047001c40f401f800e1ae200dc181000e00bc4d3400f888a0332003c0070036007c007847b014e068c014802319ba19b4667802f010d003e004801f003604040d18007001e33743368ccf004d003e00d8029000e154c0088085001d00a600f80370035008e02c80108037001c00d400f801e0a04003801f002208440328271051d003e003800f003e008c02f801a804f11140434023800e008c4ac801f000e) (q (ReplayFast.packedGroup 2 0x3c0008005007900064f48c470cee003c66180010016000c24e849f001a007402d80591b1a00b402e400d801e002c001801300810006430800f1986003400580110006005c000825d07ba218402080208003003c00580170002000c347871d00820f746618011003d00865d78c27022a32b45a5401f801a) (ReplayFast.packedGroup 1 0x10012111c0258015000200d40258003003600fc00c8071000d000e227802a8003003c00280010302002422280228003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22893 : (runProg 6 (evenMask 217) (s22893,get4 s22893 0) p22893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h90 h107 h108 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s22893 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5260 u22 22) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1171 71),Z6108,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z7632 u52 52),Z2171,Z2171⟩,Z3591⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5433 u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6428,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u121 Z2547 121),Z3882⟩,⟨⟨(R Z519 u43 43),(R (R Z5604 u32 32) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1763,(R Z6674 u108 108),Z1763,Z1763⟩,(R (R Z2876 u120 120) u127 127),Z4475⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z5768,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1953,(R (R Z6999 u28 28) u52 52),Z1953,Z1953⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4805 u109 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5299 u22 22) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6184,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2241 107),(R Z7754 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3663⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z5467,(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R Z1603 u127 127),(R Z6488 u52 52),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2607,(R Z4206 u22 22)⟩,⟨⟨(R u80 Z578 80),(R (R Z5639 u32 32) u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1820,Z6743,Z1820,Z1820⟩,(R u121 Z2955 121),Z4567⟩,⟨⟨Z859,(R Z5839 u117 117),Z859,Z859⟩,⟨(R u7 Z1987 7),(R Z7156 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3341,Z4842⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5344 u32 32) u90 90) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1384,Z6260,Z1384,Z1384⟩,⟨Z2306,(R Z7812 u108 108),Z2306,Z2306⟩,Z3776⟩,⟨⟨(R u71 Z361 71),(R Z5519 u32 32),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1694 65),Z6580,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2660,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5681 u109 109),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1856,(R Z6814 u108 108),Z1856,Z1856⟩,(R u63 (R u57 Z3029 57) 63),Z4667⟩,⟨⟨Z958,Z5980,Z958,Z958⟩,⟨(R u71 Z2023 71),(R Z7290 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3388,Z4892⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5375 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1447,Z6380,Z1447,Z1447⟩,Z2454,Z3829⟩,⟨⟨(R u65 Z428 65),Z5566,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1744,Z6632,Z1744,Z1744⟩,(R (R Z2743 u54 54) u61 61),(R Z4406 u117 117)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5725 u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1894,(R Z6867 u52 52),Z1894,Z1894⟩,Z3119,(R Z4784 u90 90)⟩,⟨⟨Z1070,Z6020,Z1070,Z1070⟩,⟨(R Z2079 u120 120),(R Z7568 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3503,(R (R Z5231 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5269 u22 22) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1235,Z6120,Z1235,Z1235⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7671 u52 52),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3620⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5439 u32 32) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u63 Z1569 63),(R Z6436 u108 108),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z3984 u22 22)⟩,⟨⟨(R u107 Z535 107),(R Z5611 u32 32),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1788,Z6686,Z1788,Z1788⟩,(R u57 Z2939 57),Z4508⟩,⟨⟨(R u1 Z817 1),(R Z5775 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1960,(R Z7066 u52 52),Z1960,Z1960⟩,(R u126 Z3302 126),Z4814⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5315 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1358,Z6212,Z1358,Z1358⟩,⟨Z2256,(R (R Z7761 u28 28) u52 52),Z2256,Z2256⟩,Z3689⟩,⟨⟨(R u71 Z321 71),Z5488,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u80 Z1638 80),(R Z6542 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2612,(R Z4225 u22 22)⟩,⟨⟨Z586,(R (R Z5648 u32 32) u117 117),Z586,Z586⟩,⟨Z1827,Z6757,Z1827,Z1827⟩,(R u121 Z2959 121),(R Z4622 u109 109)⟩,⟨⟨(R u20 Z879 20),(R Z5864 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1995 7),(R (R Z7168 u52 52) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3355,Z4847⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5348 u32 32) u90 90) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1391,Z6276,Z1391,Z1391⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7825 u52 52),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3784⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5525,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u65 Z1701 65),Z6592,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2695,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5689 u117 117),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R Z1865 u108 108),(R Z6841 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4695 u117 117)⟩,⟨⟨(R Z968 u84 84),(R Z5992 u28 28),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u56 Z2044 56),(R (R Z7358 u28 28) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3415,(R (R Z5196 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6392,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u80 Z2489 80),Z3854⟩,⟨⟨(R Z462 u14 14),(R Z5587 u32 32),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1751,(R Z6640 u108 108),Z1751,Z1751⟩,(R u126 Z2818 126),(R Z4429 u32 32)⟩,⟨⟨(R u71 Z745 71),(R Z5730 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1920 u117 117),(R (R Z6879 u52 52) u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4788 u90 90)⟩,⟨⟨(R Z1075 u117 117),Z6028,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2083,(R Z7591 u28 28),Z2083,Z2083⟩,Z3522,(R (R (R Z5239 u22 22) u32 32) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5285 u22 22) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 Z1274 121),Z6148,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2232 107),(R (R Z7739 u28 28) u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3641⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z5448,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1581,Z6448,Z1581,Z1581⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4024⟩,⟨⟨Z548,(R (R Z5625 u32 32) u109 109),Z548,Z548⟩,⟨(R u107 Z1793 107),(R Z6698 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u57 Z2947 57),Z4526⟩,⟨⟨(R u65 Z843 65),(R Z5818 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1972 u110 110),(R Z7116 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3318,(R Z4828 u32 32)⟩⟩,⟨⟨⟨Z35,(R (R Z5323 u90 90) u117 117),Z35,Z35⟩,⟨Z1369,(R Z6226 u52 52),Z1369,Z1369⟩,⟨Z2260,(R (R Z7768 u28 28) u52 52),Z2260,Z2260⟩,Z3712⟩,⟨⟨(R u71 Z326 71),(R Z5499 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1654 u88 88),(R Z6552 u28 28),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2635 u52 52),(R (R Z4239 u22 22) u117 117)⟩,⟨⟨Z615,(R Z5659 u117 117),Z615,Z615⟩,⟨Z1836,(R Z6775 u108 108),Z1836,Z1836⟩,(R u121 Z2963 121),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5960,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),(R (R Z7255 u28 28) u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3375,Z4857⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5356 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1430,Z6292,Z1430,Z1430⟩,⟨Z2401,(R Z7832 u52 52),Z2401,Z2401⟩,Z3801⟩,⟨⟨(R u1 Z396 1),(R Z5534 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1724,Z6608,Z1724,Z1724⟩,(R (R Z2714 u84 84) u120 120),Z4342⟩,⟨⟨Z705,Z5700,Z705,Z705⟩,⟨(R Z1869 u108 108),(R Z6852 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4772 u22 22)⟩,⟨⟨(R u24 (R u20 Z982 20) 24),Z6002,(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨Z2058,Z7494,Z2058,Z2058⟩,Z3425,(R (R Z5206 u22 22) u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5399 u90 90) u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1495,Z6404,Z1495,Z1495⟩,Z2507,Z3861⟩,⟨⟨(R u78 Z479 78),(R Z5592 u32 32),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1755,(R Z6648 u52 52),Z1755,Z1755⟩,(R u63 (R u56 Z2827 56) 63),(R Z4444 u32 32)⟩,⟨⟨(R u71 Z751 71),Z5736,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1924,Z6926,Z1924,Z1924⟩,(R u126 Z3200 126),(R Z4793 u90 90)⟩,⟨⟨(R Z1123 u88 88),Z6056,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u121 Z2119 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3566,(R (R (R Z5243 u22 22) u32 32) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5292 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1280 121),(R Z6164 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7749 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3647⟩,⟨⟨(R u78 Z293 78),Z5457,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1590,Z6472,Z1590,Z1590⟩,Z2596,(R (R Z4192 u22 22) u90 90)⟩,⟨⟨(R u80 Z573 80),(R (R Z5630 u32 32) u109 109),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u107 Z1808 107),(R Z6712 u52 52),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z2951 121),(R Z4539 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5826 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,Z7147,Z1977,Z1977⟩,Z3323,(R (R Z4834 u32 32) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5336 u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1375,Z6244,Z1375,Z1375⟩,⟨(R Z2264 u43 43),Z7798,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3754⟩,⟨⟨(R u71 Z330 71),(R Z5511 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1668 1),(R (R Z6564 u28 28) u52 52),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2649,(R Z4248 u22 22)⟩,⟨⟨Z625,Z5666,Z625,Z625⟩,⟨Z1848,(R Z6804 u52 52),Z1848,Z1848⟩,(R u126 (R u121 Z2997 121) 126),Z4650⟩,⟨⟨Z917,Z5968,Z917,Z917⟩,⟨(R u71 Z2018 71),(R Z7283 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3382,(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5366 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1443 u90 90),(R Z6364 u28 28),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2423 u43 43),(R (R Z7844 u52 52) u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3823⟩,⟨⟨(R u65 Z421 65),(R Z5547 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1735,Z6620,Z1735,Z1735⟩,(R (R Z2718 u84 84) u120 120),Z4384⟩,⟨⟨(R u7 Z722 7),Z5711,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,Z6863,Z1879,Z1879⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4777 u22 22)⟩,⟨⟨(R Z1049 u23 23),Z6010,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2071,(R (R Z7529 u28 28) u52 52),Z2071,Z2071⟩,Z3445,(R Z5215 u22 22)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5424,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u126 Z1530 126),Z6418,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2525 57),Z3868⟩,⟨⟨Z493,(R (R Z5600 u32 32) u109 109),Z493,Z493⟩,⟨Z1759,(R Z6660 u108 108),Z1759,Z1759⟩,(R u63 Z2842 63),(R (R Z4455 u32 32) u117 117)⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z5762 u109 109),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1931,Z6976,Z1931,Z1931⟩,(R u126 Z3206 126),(R Z4800 u32 32)⟩,⟨⟨Z1127,Z6080,Z1127,Z1127⟩,⟨(R u46 Z2147 46),Z7615,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3574,(R Z5251 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5261 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1172 71),Z6114,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7646 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3610⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5435 u32 32) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6430,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u121 Z2548 121),Z3883⟩,⟨⟨Z522,(R Z5606 u32 32),Z522,Z522⟩,⟨Z1764,(R Z6676 u108 108),Z1764,Z1764⟩,(R (R Z2877 u117 117) u127 127),Z4488⟩,⟨⟨(R u80 Z801 80),Z5769,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1954,Z7022,Z1954,Z1954⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4807⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5301 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6188,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2253,(R (R Z7757 u28 28) u52 52),Z2253,Z2253⟩,Z3665⟩,⟨⟨(R u71 Z318 71),(R Z5469 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1604 u127 127),Z6492,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2608,(R Z4208 u22 22)⟩,⟨⟨Z580,(R Z5641 u32 32),Z580,Z580⟩,⟨Z1822,(R Z6744 u108 108),Z1822,Z1822⟩,(R u121 Z2956 121),Z4571⟩,⟨⟨Z864,Z5841,Z864,Z864⟩,⟨(R u7 Z1990 7),(R Z7163 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3351,Z4843⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5345 u32 32) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1386,Z6264,Z1386,Z1386⟩,⟨Z2310,(R Z7821 u52 52),Z2310,Z2310⟩,Z3778⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5521,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u65 Z1695 65),Z6582,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2663,(R Z4286 u90 90)⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z5683 u109 109) u117 117),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1857,(R Z6816 u52 52),Z1857,Z1857⟩,(R u63 (R u57 Z3031 57) 63),Z4668⟩,⟨⟨(R Z964 u84 84),Z5982,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2030,(R Z7322 u28 28),Z2030,Z2030⟩,Z3390,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5380 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1458,Z6382,Z1458,Z1458⟩,(R u46 Z2456 46),Z3830⟩,⟨⟨(R u65 Z431 65),(R Z5568 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1746,Z6634,Z1746,Z1746⟩,(R (R Z2744 u54 54) u61 61),(R Z4407 u117 117)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5726 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1897,(R Z6870 u108 108),Z1897,Z1897⟩,(R Z3120 u108 108),(R Z4785 u90 90)⟩,⟨⟨(R Z1072 u117 117),(R Z6022 u52 52),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2080 u120 120),(R Z7588 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3506,(R (R Z5235 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5270 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1239 57),Z6124,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2226 107),(R Z7676 u52 52),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3632⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5441 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u63 Z1572 63),Z6440,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z3988 u90 90)⟩,⟨⟨(R u107 Z538 107),(R Z5612 u32 32),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1789 u43 43),Z6688,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u57 Z2941 57),Z4515⟩,⟨⟨(R u1 Z823 1),Z5777,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1962,Z7090,Z1962,Z1962⟩,(R u126 Z3303 126),(R Z4822 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5317 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1363 u28 28),Z6214,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2257,(R (R (R Z7764 u28 28) u52 52) u108 108),Z2257,Z2257⟩,Z3690⟩,⟨⟨(R u71 Z322 71),(R Z5490 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u80 Z1642 80),(R Z6544 u28 28),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2613,(R Z4226 u22 22)⟩,⟨⟨(R u80 Z589 80),Z5653,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1829,Z6759,Z1829,Z1829⟩,(R u121 Z2960 121),(R Z4624 u109 109)⟩,⟨⟨Z897,Z5954,Z897,Z897⟩,⟨(R u7 Z1996 7),(R Z7217 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3359,(R Z4851 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5352 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1393,(R Z6280 u108 108),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7827 u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3786⟩,⟨⟨Z387,Z5526,Z387,Z387⟩,⟨(R u65 Z1703 65),(R Z6594 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2700,(R Z4317 u32 32)⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z5691,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R Z1866 u108 108),(R Z6843 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u121 Z3048 121),Z4703⟩,⟨⟨(R u24 (R u20 Z971 20) 24),Z5996,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u56 Z2047 56),(R (R Z7360 u28 28) u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3417,(R (R Z5197 u22 22) u90 90)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5395 u90 90) u109 109),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6394 u52 52),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u80 Z2490 80),Z3858⟩,⟨⟨(R u78 Z467 78),(R Z5588 u32 32),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1752,Z6642,Z1752,Z1752⟩,(R (R Z2821 u117 117) u120 120),(R Z4432 u32 32)⟩,⟨⟨(R u71 Z746 71),Z5732,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6880 u108 108),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u126 Z3195 126),(R Z4789 u90 90)⟩,⟨⟨Z1108,Z6046,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z7592 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3524,(R (R Z5240 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5286 u22 22) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1276 121),Z6152,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2233 107),(R Z7742 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3642⟩,⟨⟨(R u78 Z287 78),(R Z5450 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1582,(R Z6456 u28 28),Z1582,Z1582⟩,Z2589,(R Z4033 u117 117)⟩,⟨⟨Z550,(R (R Z5626 u32 32) u109 109),Z550,Z550⟩,⟨(R u107 Z1796 107),(R Z6700 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4528⟩,⟨⟨(R u65 Z845 65),(R (R Z5819 u109 109) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1974 u110 110),(R (R Z7133 u28 28) u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3320,(R (R Z4830 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5327 u32 32) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1370,(R Z6228 u52 52),Z1370,Z1370⟩,⟨Z2261,(R Z7780 u52 52),Z2261,Z2261⟩,Z3715⟩,⟨⟨(R u71 Z327 71),(R Z5504 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1659,(R (R Z6554 u28 28) u108 108),Z1659,Z1659⟩,(R Z2638 u52 52),(R (R Z4240 u22 22) u117 117)⟩,⟨⟨(R Z620 u14 14),Z5661,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1844 u52 52),(R Z6796 u28 28),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u121 Z2964 121),(R Z4643 u109 109)⟩,⟨⟨(R Z913 u84 84),Z5962,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2012 71),(R Z7256 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3376,Z4861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5357 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1439,Z6350,Z1439,Z1439⟩,⟨(R u63 Z2404 63),(R Z7833 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3803⟩,⟨⟨(R u1 Z398 1),Z5535,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1726,Z6610,Z1726,Z1726⟩,(R (R Z2715 u84 84) u120 120),Z4344⟩,⟨⟨(R u7 Z716 7),(R Z5703 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1870 u108 108),Z6856,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3071,(R Z4773 u22 22)⟩,⟨⟨Z1023,Z6004,Z1023,Z1023⟩,⟨Z2061,(R Z7497 u108 108),Z2061,Z2061⟩,Z3427,(R (R Z5209 u22 22) u32 32)⟩⟩,⟨⟨⟨Z189,(R Z5401 u90 90),Z189,Z189⟩,⟨Z1496,(R Z6410 u28 28),Z1496,Z1496⟩,(R u57 Z2509 57),Z3862⟩,⟨⟨Z481,(R Z5593 u32 32),Z481,Z481⟩,⟨Z1756,Z6650,Z1756,Z1756⟩,(R u63 (R u56 Z2830 56) 63),(R Z4446 u32 32)⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5739 u117 117),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1925,Z6953,Z1925,Z1925⟩,(R u126 Z3201 126),(R Z4794 u90 90)⟩,⟨⟨(R Z1124 u88 88),(R Z6062 u28 28),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3568,(R (R Z5245 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5293 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1282 u90 90),Z6168,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z7750 u28 28) u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3651⟩,⟨⟨Z296,Z5458,Z296,Z296⟩,⟨Z1600,Z6476,Z1600,Z1600⟩,Z2598,(R Z4196 u22 22)⟩,⟨⟨Z574,(R Z5632 u32 32),Z574,Z574⟩,⟨Z1814,Z6724,Z1814,Z1814⟩,(R u121 Z2952 121),Z4548⟩,⟨⟨(R u65 Z853 65),(R Z5830 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),Z7153,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3328,(R Z4836 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5340 u32 32) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1378,Z6248,Z1378,Z1378⟩,⟨(R u46 Z2297 46),(R Z7799 u108 108),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3756⟩,⟨⟨(R u71 Z331 71),(R (R Z5513 u32 32) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1672 1),(R Z6568 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2652,(R Z4268 u90 90)⟩,⟨⟨(R u78 Z628 78),(R Z5668 u117 117),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1850,(R Z6808 u28 28),Z1850,Z1850⟩,(R u63 (R u57 Z3019 57) 63),Z4652⟩,⟨⟨(R u20 Z926 20),Z5974,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2019 71),(R Z7285 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3384,(R Z4881 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5367 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6368,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2432 107),(R Z7848 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3826⟩,⟨⟨(R u65 Z422 65),(R Z5559 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1740,(R Z6622 u52 52),Z1740,Z1740⟩,Z2735,(R Z4392 u109 109)⟩,⟨⟨(R u7 Z723 7),Z5712,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1885,Z6864,Z1885,Z1885⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4778 u22 22)⟩,⟨⟨Z1050,Z6012,Z1050,Z1050⟩,⟨Z2074,Z7547,Z2074,Z2074⟩,Z3446,(R Z5223 u22 22)⟩⟩,⟨⟨⟨Z194,(R Z5427 u117 117),Z194,Z194⟩,⟨(R u126 Z1535 126),Z6420,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2535 121),Z3875⟩,⟨⟨Z514,(R Z5601 u32 32),Z514,Z514⟩,⟨Z1760,Z6664,Z1760,Z1760⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4462 u32 32)⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z5763 u109 109),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1937,(R Z6993 u28 28),Z1937,Z1937⟩,(R u126 Z3208 126),Z4801⟩,⟨⟨(R Z1128 u88 88),Z6092,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u46 Z2149 46),(R Z7616 u52 52),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3575,(R (R Z5254 u22 22) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5264 u22 22) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1174 71),Z6116,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z7648 u28 28) u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3611⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5436 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1553,Z6432,Z1553,Z1553⟩,(R Z2556 u117 117),Z3895⟩,⟨⟨(R u107 Z523 107),(R (R Z5609 u32 32) u109 109),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1765,Z6680,Z1765,Z1765⟩,(R u56 (R u24 Z2888 24) 56),Z4495⟩,⟨⟨(R u80 Z803 80),(R Z5770 u117 117),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1956,Z7026,Z1956,Z1956⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5308 u22 22) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6196 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2254,(R Z7758 u28 28),Z2254,Z2254⟩,Z3670⟩,⟨⟨(R u71 Z319 71),(R Z5481 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1605 u127 127),(R Z6536 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2610,(R Z4214 u22 22)⟩,⟨⟨(R u80 Z583 80),(R (R Z5643 u32 32) u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1823,Z6745,Z1823,Z1823⟩,(R u121 Z2957 121),(R Z4575 u117 117)⟩,⟨⟨(R u20 Z866 20),Z5845,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u7 Z1992 7),(R Z7165 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3352,Z4844⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5346 u32 32) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1389,Z6268,Z1389,Z1389⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7823 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3780⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5522,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u65 Z1698 65),Z6584,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2665,(R Z4288 u90 90)⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z5685 u109 109),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1860,(R Z6825 u108 108),Z1860,Z1860⟩,(R u57 Z3033 57),Z4675⟩,⟨⟨(R Z966 u84 84),Z5984,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2031,Z7337,Z2031,Z2031⟩,Z3412,(R (R Z5194 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5390 u90 90) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1461,Z6384,Z1461,Z1461⟩,Z2459,Z3833⟩,⟨⟨Z440,(R Z5573 u117 117),Z440,Z440⟩,⟨Z1749,Z6636,Z1749,Z1749⟩,(R u126 Z2815 126),(R Z4408 u117 117)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5727 u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1898,(R Z6874 u108 108),Z1898,Z1898⟩,(R Z3121 u108 108),(R (R Z4786 u32 32) u90 90)⟩,⟨⟨(R Z1073 u117 117),(R Z6024 u52 52),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2081 u120 120),(R Z7589 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3519,(R (R Z5236 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5273 u22 22) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1242 57),(R Z6130 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2228 107),(R Z7735 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3633⟩,⟨⟨Z247,Z5444,Z247,Z247⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z6442 u52 52),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,(R (R Z2584 u52 52) u58 58),Z4004⟩,⟨⟨Z540,(R (R Z5613 u32 32) u117 117),Z540,Z540⟩,⟨(R Z1790 u43 43),(R Z6692 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z2945 57),(R Z4522 u109 109)⟩,⟨⟨(R u1 Z828 1),(R Z5779 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1963,(R Z7097 u28 28),Z1963,Z1963⟩,(R u126 Z3306 126),(R Z4826 u32 32)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5319 u90 90) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1364 u28 28),Z6216,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2258,(R (R Z7765 u28 28) u108 108),Z2258,Z2258⟩,Z3691⟩,⟨⟨(R u71 Z324 71),Z5494,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u80 Z1644 80),(R Z6548 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2632,(R Z4228 u22 22)⟩,⟨⟨(R Z596 u108 108),(R Z5655 u109 109),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1831,(R Z6760 u108 108),Z1831,Z1831⟩,(R u121 Z2961 121),(R Z4631 u109 109)⟩,⟨⟨Z909,Z5956,Z909,Z909⟩,⟨(R u7 Z1997 7),(R Z7248 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3372,Z4852⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5353 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1426,Z6284,Z1426,Z1426⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z7828 u52 52) u108 108),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3787⟩,⟨⟨(R u1 Z389 1),(R Z5528 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1706,(R Z6596 u52 52),Z1706,Z1706⟩,Z2706,(R Z4319 u32 32)⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z5694 u117 117),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1867,(R (R Z6844 u28 28) u108 108),Z1867,Z1867⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4768 u22 22) u90 90)⟩,⟨⟨(R u20 Z973 20),Z5998,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2052 u8 8),(R Z7381 u52 52),(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3422,(R (R (R Z5200 u22 22) u90 90) u109 109)⟩⟩,⟨⟨⟨Z182,(R Z5397 u90 90),Z182,Z182⟩,⟨Z1485,Z6398,Z1485,Z1485⟩,(R u80 Z2500 80),Z3859⟩,⟨⟨Z470,(R (R Z5590 u32 32) u109 109),Z470,Z470⟩,⟨Z1753,Z6644,Z1753,Z1753⟩,Z2825,(R (R Z4437 u32 32) u109 109)⟩,⟨⟨(R u71 Z748 71),Z5733,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6883 u52 52),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u126 Z3197 126),(R (R Z4791 u90 90) u109 109)⟩,⟨⟨Z1109,Z6050,Z1109,Z1109⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7593 u28 28) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3563,(R (R Z5241 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1277 121),Z6160,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2234 107),(R Z7743 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3644⟩,⟨⟨(R u78 Z290 78),Z5452,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1584,Z6460,Z1584,Z1584⟩,Z2590,(R Z4035 u117 117)⟩,⟨⟨Z555,(R (R Z5627 u32 32) u109 109),Z555,Z555⟩,⟨(R u107 Z1799 107),Z6708,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u121 Z2949 121),Z4531⟩,⟨⟨(R u65 Z847 65),(R Z5821 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1975 u110 110),(R (R Z7135 u28 28) u52 52),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3321,(R Z4832 u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5328 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1372,Z6232,Z1372,Z1372⟩,⟨Z2262,(R Z7785 u52 52),Z2262,Z2262⟩,Z3725⟩,⟨⟨(R u71 Z328 71),(R Z5509 u32 32),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u1 Z1663 1),(R Z6560 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2645,(R Z4246 u22 22)⟩,⟨⟨(R Z621 u14 14),(R Z5664 u109 109),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1845,Z6801,Z1845,Z1845⟩,(R u126 (R u121 Z2992 121) 126),(R Z4644 u109 109)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5964,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R Z7276 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3378,Z4862⟩⟩,⟨⟨⟨Z88,(R Z5363 u90 90),Z88,Z88⟩,⟨(R (R Z1441 u84 84) u90 90),Z6352,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u63 Z2415 63),(R Z7835 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3805⟩,⟨⟨(R u65 Z415 65),(R Z5538 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1729,(R Z6614 u108 108),Z1729,Z1729⟩,(R Z2716 u84 84),(R Z4354 u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z5709 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,Z6858,Z1871,Z1871⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4774 u22 22)⟩,⟨⟨(R (R Z1044 u22 22) u23 23),Z6006,(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨Z2067,(R Z7499 u52 52),Z2067,Z2067⟩,Z3430,(R Z5212 u22 22)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5419,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1497,(R Z6412 u28 28),Z1497,Z1497⟩,(R u57 Z2512 57),Z3864⟩,⟨⟨(R u78 Z484 78),(R (R Z5594 u32 32) u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1757,Z6652,Z1757,Z1757⟩,(R u63 Z2836 63),(R Z4448 u32 32)⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5741,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u46 Z1926 46),(R Z6961 u28 28),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u126 Z3203 126),(R (R Z4795 u90 90) u117 117)⟩,⟨⟨(R Z1125 u88 88),Z6068,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7613,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3570,(R Z5247 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5294 u22 22) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6172,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z7752 u28 28) u52 52),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3656⟩,⟨⟨(R u7 Z308 7),(R Z5465 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1601 u127 127),(R Z6480 u108 108),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2602,(R Z4197 u22 22)⟩,⟨⟨Z575,(R (R Z5634 u32 32) u117 117),Z575,Z575⟩,⟨Z1818,(R Z6727 u108 108),Z1818,Z1818⟩,(R u121 Z2953 121),(R Z4560 u109 109)⟩,⟨⟨(R u65 Z854 65),(R (R Z5833 u109 109) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),(R Z7154 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3335,Z4838⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5341 u32 32) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1379,(R Z6254 u28 28),Z1379,Z1379⟩,⟨(R u46 Z2299 46),Z7800,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3757⟩,⟨⟨(R u71 Z332 71),(R Z5515 u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1689 65),Z6572,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2655,(R Z4272 u90 90)⟩,⟨⟨(R u78 Z631 78),Z5670,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1851,Z6811,Z1851,Z1851⟩,(R u57 Z3020 57),Z4655⟩,⟨⟨(R Z943 u23 23),Z5976,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u71 Z2021 71),(R Z7287 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3385,Z4883⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5368 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1445 u84 84),Z6370,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2434 107),(R (R Z7851 u52 52) u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3827⟩,⟨⟨(R u65 Z424 65),(R Z5560 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1741,Z6626,Z1741,Z1741⟩,(R (R Z2740 u54 54) u61 61),Z4396⟩,⟨⟨(R u7 Z725 7),(R Z5713 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1888,(R Z6865 u108 108),Z1888,Z1888⟩,Z3115,(R (R Z4780 u22 22) u117 117)⟩,⟨⟨Z1051,(R Z6014 u108 108),Z1051,Z1051⟩,⟨(R Z2077 u120 120),(R (R Z7562 u52 52) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3447,(R Z5224 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5431 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6422,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R u121 Z2541 121),Z3880⟩,⟨⟨(R Z515 u43 43),(R Z5602 u32 32),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1761,(R Z6668 u52 52),Z1761,Z1761⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4464 u32 32)⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R Z5764 u109 109) u117 117),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R Z1947 u54 54),(R Z6995 u28 28),(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u126 (R Z3210 u110 110) 126),Z4802⟩,⟨⟨(R u71 Z1167 71),Z6098,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R Z7623 u108 108),Z2151,Z2151⟩,Z3579,(R Z5256 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5266 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1175 71),Z6118,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u110 110),(R (R Z7650 u28 28) u52 52),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3613⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5437 u32 32),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u63 Z1566 63),(R Z6434 u108 108),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2560,Z3915⟩,⟨⟨(R u107 Z529 107),(R Z5610 u32 32),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1787 u43 43),(R Z6682 u52 52),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z4506⟩,⟨⟨(R u80 Z809 80),Z5772,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1957,(R Z7051 u52 52),Z1957,Z1957⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4811⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5314 u32 32) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1341,Z6200,Z1341,Z1341⟩,⟨Z2255,(R (R Z7759 u28 28) u108 108),Z2255,Z2255⟩,Z3671⟩,⟨⟨(R u71 Z320 71),(R (R Z5484 u109 109) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u80 Z1635 80),(R Z6538 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2611,(R (R Z4224 u22 22) u109 109)⟩,⟨⟨(R u80 Z584 80),(R Z5645 u32 32),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1825,(R Z6746 u52 52),Z1825,Z1825⟩,(R u121 Z2958 121),Z4583⟩,⟨⟨Z873,(R Z5848 u117 117),Z873,Z873⟩,⟨(R u7 Z1993 7),(R Z7167 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353,(R Z4845 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5347 u32 32) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1390,Z6272,Z1390,Z1390⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7824,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3783⟩,⟨⟨(R u71 Z367 71),(R Z5524 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1700 65),(R Z6588 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2694,(R Z4295 u90 90)⟩,⟨⟨(R u78 Z683 78),Z5687,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1863,(R Z6839 u28 28),Z1863,Z1863⟩,(R u121 Z3046 121),(R Z4679 u117 117)⟩,⟨⟨(R Z967 u84 84),(R Z5990 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u56 Z2042 56),(R Z7356 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3413,(R (R (R Z5195 u22 22) u32 32) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5391 u90 90) u109 109),Z141,Z141⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6386 u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2488,Z3835⟩,⟨⟨Z456,(R Z5582 u117 117),Z456,Z456⟩,⟨Z1750,(R Z6638 u108 108),Z1750,Z1750⟩,(R u126 Z2816 126),(R Z4422 u32 32)⟩,⟨⟨(R u71 Z742 71),(R (R Z5728 u109 109) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1919 u109 109),(R Z6876 u52 52),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R Z3123 u108 108),(R Z4787 u90 90)⟩,⟨⟨(R Z1074 u117 117),Z6026,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2082 u120 120),(R Z7590 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3521,(R (R Z5237 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5275 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1248 57),Z6136,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2230 107),(R (R Z7737 u28 28) u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3635⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z5446 u109 109),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1580,(R Z6444 u52 52),Z1580,Z1580⟩,(R (R Z2585 u54 54) u58 58),(R Z4020 u109 109)⟩,⟨⟨Z546,(R Z5615 u32 32),Z546,Z546⟩,⟨(R Z1791 u43 43),(R (R Z6694 u52 52) u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2946 57),(R Z4524 u109 109)⟩,⟨⟨(R u65 Z840 65),(R Z5817 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1971 u110 110),Z7102,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z3315 u120 120) u127 127),(R Z4827 u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5320 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1365 u28 28),Z6224,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,(R (R Z7766 u28 28) u52 52),Z2259,Z2259⟩,Z3696⟩,⟨⟨(R u71 Z325 71),(R Z5495 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u80 Z1651 80),(R Z6550 u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R Z2634 u52 52),(R Z4235 u22 22)⟩,⟨⟨Z599,Z5656,Z599,Z599⟩,⟨Z1833,Z6772,Z1833,Z1833⟩,(R u121 Z2962 121),(R (R Z4634 u109 109) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5958,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R Z7252 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3373,(R Z4855 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5355 u90 90) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1427,(R Z6288 u52 52),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7830 u52 52),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3789⟩,⟨⟨(R u1 Z392 1),Z5530,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1712,Z6600,Z1712,Z1712⟩,(R Z2713 u120 120),(R Z4340 u109 109)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5698 u117 117),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1868 u108 108),(R (R Z6846 u28 28) u52 52),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u121 Z3059 121),(R (R Z4771 u22 22) u32 32)⟩,⟨⟨(R u24 (R u20 Z976 20) 24),Z6000,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z2057,(R Z7491 u28 28),Z2057,Z2057⟩,Z3424,(R (R Z5201 u22 22) u90 90)⟩⟩,⟨⟨⟨Z185,(R Z5398 u90 90),Z185,Z185⟩,⟨Z1487,Z6400,Z1487,Z1487⟩,(R (R Z2501 u108 108) u110 110),Z3860⟩,⟨⟨(R u78 Z473 78),(R Z5591 u32 32),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1754,(R Z6646 u52 52),Z1754,Z1754⟩,(R u56 Z2826 56),(R (R Z4440 u32 32) u109 109)⟩,⟨⟨(R u71 Z749 71),(R Z5734 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6915 u52 52),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u126 Z3199 126),(R Z4792 u90 90)⟩,⟨⟨Z1112,Z6052,Z1112,Z1112⟩,⟨(R u121 Z2117 121),(R Z7594 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3564,(R (R Z5242 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5290 u22 22) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1279 121),(R Z6162 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z7746 u28 28) u52 52),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3645⟩,⟨⟨(R u78 Z291 78),(R Z5456 u109 109),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1585,Z6468,Z1585,Z1585⟩,Z2592,(R Z4036 u117 117)⟩,⟨⟨Z561,(R (R (R Z5628 u32 32) u109 109) u117 117),Z561,Z561⟩,⟨(R u107 Z1805 107),(R Z6710 u52 52),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 Z2950 121),Z4535⟩,⟨⟨(R u65 Z849 65),(R (R Z5824 u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1976 u110 110),(R Z7143 u52 52),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3322,(R Z4833 u32 32)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5333 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1373,Z6240,Z1373,Z1373⟩,⟨(R Z2263 u43 43),(R Z7789 u52 52),(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3729⟩,⟨⟨(R u71 Z329 71),(R Z5510 u32 32),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z1666 1),(R (R Z6562 u28 28) u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2646,(R Z4247 u22 22)⟩,⟨⟨(R Z623 u14 14),Z5665,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1847,(R Z6802 u108 108),Z1847,Z1847⟩,(R u126 (R u121 Z2996 121) 126),Z4649⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5966,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z7281 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3380,Z4866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5365 u90 90) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6362 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 Z2417 63),(R Z7843 u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3806⟩,⟨⟨(R u65 Z418 65),(R Z5543 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1734,(R Z6616 u108 108),Z1734,Z1734⟩,(R (R Z2717 u84 84) u120 120),(R Z4355 u117 117)⟩,⟨⟨(R u7 Z720 7),Z5710,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1873,(R Z6859 u108 108),Z1873,Z1873⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4776 u22 22) u109 109)⟩,⟨⟨(R (R Z1046 u22 22) u23 23),Z6008,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨Z2069,(R (R Z7527 u28 28) u108 108),Z2069,Z2069⟩,Z3443,(R (R Z5214 u22 22) u109 109)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5423 u109 109),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1498,Z6416,Z1498,Z1498⟩,(R u57 Z2518 57),Z3866⟩,⟨⟨(R Z490 u90 90),(R Z5598 u32 32),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1758,Z6656,Z1758,Z1758⟩,(R u63 Z2839 63),(R Z4450 u32 32)⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z5761 u109 109),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1928,Z6965,Z1928,Z1928⟩,(R u126 Z3204 126),(R Z4797 u90 90)⟩,⟨⟨(R Z1126 u88 88),Z6076,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2136,(R Z7614 u108 108),Z2136,Z2136⟩,Z3572,(R (R Z5250 u22 22) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5296 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6180,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7753 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3661⟩,⟨⟨(R u7 Z310 7),Z5466,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1602 u127 127),Z6484,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2605,(R (R Z4203 u22 22) u32 32)⟩,⟨⟨(R u80 Z577 80),(R Z5638 u32 32),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1819,Z6741,Z1819,Z1819⟩,(R u121 Z2954 121),Z4564⟩,⟨⟨(R u65 Z856 65),Z5838,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),Z7155,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3339,Z4839⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5342 u32 32) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1381,(R Z6256 u28 28),Z1381,Z1381⟩,⟨(R u46 Z2304 46),(R Z7808 u108 108),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3775⟩,⟨⟨(R u71 Z333 71),(R (R Z5517 u32 32) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1692 65),Z6576,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,(R (R Z4282 u90 90) u109 109)⟩,⟨⟨(R Z651 u109 109),(R Z5680 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1854,Z6813,Z1854,Z1854⟩,(R u57 Z3022 57),(R Z4659 u117 117)⟩,⟨⟨Z954,Z5978,Z954,Z954⟩,⟨(R u71 Z2022 71),(R (R Z7288 u52 52) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3386,Z4887⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5374 u90 90) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6374,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R (R Z2451 u109 109) u127 127),Z3828⟩,⟨⟨(R u65 Z427 65),(R (R Z5562 u109 109) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1743,Z6628,Z1743,Z1743⟩,(R (R Z2741 u54 54) u61 61),Z4403⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5715,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1893,Z6866,Z1893,Z1893⟩,(R Z3118 u108 108),(R Z4782 u22 22)⟩,⟨⟨Z1054,(R Z6016 u108 108),Z1054,Z1054⟩,⟨Z2078,(R Z7566 u52 52),Z2078,Z2078⟩,Z3501,(R (R Z5227 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5432 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1541 126),Z6424,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2542 121),Z3881⟩,⟨⟨(R Z517 u43 43),(R Z5603 u32 32),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1762,Z6672,Z1762,Z1762⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4471⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z5766 u109 109),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1951,(R Z6996 u28 28),Z1951,Z1951⟩,(R u63 Z3231 63),Z4803⟩,⟨⟨(R u71 Z1169 71),Z6104,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2160 u58 58),(R (R Z7628 u52 52) u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3589,(R Z5258 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22893 ok22893)
