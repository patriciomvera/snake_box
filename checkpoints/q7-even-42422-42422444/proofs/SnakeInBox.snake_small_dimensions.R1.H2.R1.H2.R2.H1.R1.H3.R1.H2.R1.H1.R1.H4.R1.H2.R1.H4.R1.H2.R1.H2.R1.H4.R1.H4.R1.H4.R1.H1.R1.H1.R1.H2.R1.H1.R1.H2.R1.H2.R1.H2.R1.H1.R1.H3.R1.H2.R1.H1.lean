import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s37965 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 837755296893321244) (lf 15235113123) (lf 15235113123)) (node (lf 5973286981) (lf 936857581996605510) (lf 5973286981) (lf 5973286981)) (node (lf 128108474179749) (lf 7305703374689027883040) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112710479126669) (lf 3473791) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 1116987273641459756) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 7453250294686092181516) (lf 14966972619) (lf 14966972619)) (node (lf 15906676909) (lf 1044953871812329508) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 102258876825611) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 8412724203990356328502) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 7305631310497920057364) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185273) (lf 8191237171017337569328) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86322065875085) (lf 112162668904506) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015575691422) (lf 123151745466440) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926708908190) (lf 936849887629803542) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326235) (lf 7969930297422576746566) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109418018) (lf 1035913683047809052) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535388921925) (lf 7969660049559096819724) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407277777095) (lf 7674728328156437577760) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385035) (lf 524299) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 8265096202707324796972) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 936849886958714892) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 202317522141232) (lf 127555698212902) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 954848892909928580) (lf 954875276826345483) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 8265060181606887161914) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955625000986) (lf 1044926382947483668) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014640652382) (lf 972881985465417790) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2080595991) (lf 13690830920) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 8486484170782192386124) (lf 15235326147) (lf 15235326147)) (node (lf 12986944727638820388896) (lf 7010483408616565243930) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162411) (lf 1071984269562069086) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 8412670146501176623132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 828747003226963980) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 6272640672762163413028) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695903) (lf 15436144742) (lf 1695903) (lf 1695903)) (node (lf 401455) (lf 837769592020877366) (lf 401455) (lf 401455)) (node (lf 48933972254741) (lf 1044943974596919308) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 1044953871946547238) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897477251082) (lf 1026943867054456843) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11584834533905444192282) (lf 126450682888256) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321755) (lf 8191264177221939052564) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 972888582535184458) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 9150593983432754987092) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345375905) (lf 1044928582373425178) (lf 141302345375905) (lf 141302345375905)) (lf 3522875))) (node (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 8043600165833586163756) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 7453205258689818394636) (lf 1695823) (lf 1695823)) (node (lf 130857723248842) (lf 855785095276511268) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 11879587985) (lf 94562295316491) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 954863182198407222) (lf 1466515) (lf 1466515)) (node (lf 990909030104334484) (lf 7231799298206673846292) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130791) (lf 8191327239711350259754) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236565) (lf 112161729380396) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 1008926169741606976) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 828753600967917590) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 8191291221909447508030) (lf 3178773) (lf 3178773))) (node (node (lf 123156108116112) (lf 6862963500321660567580) (lf 123156108116112) (lf 123156108116112)) (node (lf 12027736546106405347394) (lf 909809595953266710) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15504007331) (lf 7969903251635556663322) (lf 15504007331) (lf 15504007331)) (lf 3227975)))) (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 837755298369716252) (lf 11611185315) (lf 11611185315)) (node (lf 99739700883462732043010058) (lf 5682263784414951669772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1044961022799544484) (lf 882806692772347936) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 112711552835717) (lf 10470088732) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 981879282807144492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 1044928581433901068) (lf 16040845519) (lf 16040845519)) (node (lf 7449927727) (lf 828759099599880230) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 981886979388424203) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 954865381221597242) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 6125057704176870785044) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315186360) (lf 7969885249331675054128) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506840682637) (lf 123157785346106) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 1117012562409111624) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610177917086) (lf 7674728322658879438870) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522845) (lf 1044953874094030918) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3342687) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 1008892084880998428) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 5682272791614206427148) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608413863) (lf 7969885240535582031904) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187979) (lf 13691314252) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 1116987273641639980) (lf 12819243183) (lf 12819243183)) (node (lf 123159329734800) (lf 1071957875780075532) (lf 123159329734800) (lf 123159329734800)) (node (lf 958515) (lf 7305793449980110340134) (lf 958515) (lf 958515))) (node (node (lf 1252047977422446610) (lf 1026932871938015243) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 9076626847213796245654) (lf 8412670162993851039802) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350171) (lf 1044931880505704468) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249009888) (lf 936856486981271620) (lf 17249009888) (lf 17249009888))) (node (node (lf 6375596055) (lf 15033172040) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 9150593979034708475980) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179345) (lf 6272631660065350516762) (lf 123710025179345) (lf 123710025179345)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 8265123215508996046876) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323589) (lf 7674539165976971395084) (lf 130306155323589) (lf 130306155323589)) (node (lf 136355080093924) (lf 7674593222366639472676) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 139277) (lf 16644137080) (lf 139277) (lf 139277)) (node (lf 4362477613) (lf 8486340043499488362550) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237843) (lf 8191264172823892541452) (lf 121510599237843) (lf 121510599237843)) (node (lf 958565) (lf 1044931881982099498) (lf 958565) (lf 958565))) (node (node (lf 120407194837147) (lf 10469507100) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 981896874993221696) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 8191327227616722354196) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 127557308973136) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293649) (lf 15435874390) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747289221) (lf 1035951066443415638) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005126304) (lf 7674638252865355120666) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375425))) (node (node (node (lf 614411) (lf 3219847) (lf 614411) (lf 614411)) (node (lf 90673421184014633310388236) (lf 7527109346167288709164) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449747535) (lf 7969732107153134878732) (lf 7449747535) (lf 7449747535)) (node (lf 130857051963562) (lf 127555698196516) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1204243) (lf 94567060389932) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1026920777310076982) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 6125012668180596998164) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 936849889374634032) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477269) (lf 123156845821996) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592311) (lf 1035951066443415616) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 7969741119849947774998) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 1044957172092092478) (lf 3326229) (lf 3326229))) (node (node (lf 2886000675) (lf 7822194192156302082076) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 936833392740794394) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 55531981545509) (lf 8191327230915257237530) (lf 55531981545509) (lf 55531981545509)) (lf 3162443)))) (node (node (node (node (lf 548883) (lf 3539287) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 8486340029205837201436) (lf 15369347237) (lf 15369347237)) (node (lf 13893214411) (lf 6272559594774731063308) (lf 13893214411) (lf 13893214411)) (node (lf 61029808365639) (lf 999900283084193824) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7527046280383705464964) (lf 11543085067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 7822338316140471222316) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 7305703363693911605260) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 1044931881713664038) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243039678521843716) (lf 116553870213131) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 101717107859607) (lf 1026922976333267002) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007636) (lf 7969732111551181389844) (lf 136354476007636) (lf 136354476007636)) (node (lf 892989) (lf 7969930285327948841008) (lf 892989) (lf 892989))) (node (node (lf 990879889489084556) (lf 589888) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1441187618913386528) (lf 1117018059967332424) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690018385) (lf 8191246163922941165590) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 1071984268219891786) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 7822338307344378200092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939109294114947140) (lf 7305586270103599759372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135805726941383) (lf 8191291205416773091360) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 1106006) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 9150566939844758159404) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 8191210129628363997196) (lf 5839151123) (lf 5839151123)) (node (lf 811091) (lf 7674737338654227218470) (lf 811091) (lf 811091))) (node (node (lf 86871553228934) (lf 1026937269984591883) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644513974) (lf 8486484160886587736122) (lf 16644513974) (lf 16644513974)) (node (lf 122610245001371) (lf 7674728321559367811092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 1071964475802632260) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 116561923440716) (lf 12819112095) (lf 12819112095)) (node (lf 42336097181763) (lf 1008922871206690900) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025113761) (lf 7305658335394219212826) (lf 123710025113761) (lf 123710025113761)) (lf 3522861))) (node (node (node (lf 13221798021) (lf 3539313) (lf 13221798021) (lf 13221798021)) (node (lf 12550791339) (lf 8412724189696705167388) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 8781343810401557757964) (lf 121509793800333) (lf 121509793800333)) (node (lf 16644907236) (lf 7969759141945038684196) (lf 16644907236) (lf 16644907236))) (node (node (lf 270353) (lf 85766202163211) (lf 270353) (lf 270353)) (node (lf 97318457409680) (lf 954863182198341686) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112149942421) (lf 1044949472155140108) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 7453340383171314171946) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073901723) (lf 10469687324) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816283967642) (lf 1117004865827602496) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241820701) (lf 5903651740395191353366) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 130857454469230) (lf 3293453) (lf 3293453))) (node (node (lf 10625756967207516225552) (lf 126458467762266) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 954875284410613892) (lf 8486511200076538052698) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913040483) (lf 936849887898239002) (lf 6913040483) (lf 6913040483)) (lf 3506497))) (node (node (node (lf 1663115) (lf 3441021) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 8412553061706957799468) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 7453232280287582666764) (lf 6375989319) (lf 6375989319)) (node (lf 892973) (lf 7674728330355460833316) (lf 892973) (lf 892973))) (node (node (lf 5570207763) (lf 1026915279751708683) (lf 5570207763) (lf 5570207763)) (node (lf 12013838485) (lf 8265060179407863906358) (lf 12013838485) (lf 12013838485)) (node (lf 103367511432038939215151174) (lf 7453178241490100633620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307144792) (lf 7305766433879904206896) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 33537050976269) (lf 102266795671606) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341791) (lf 1008918473160097864) (lf 4228341791) (lf 4228341791)) (node (lf 53332690001951) (lf 7010555464011580047382) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277079) (lf 1044943978355015748) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 8486276978811053899804) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 101166881873968) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604253569890156580) (lf 828753601639006240) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342667)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 85767678853148) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 7231790286609372577804) (lf 14698537163) (lf 14698537163)) (node (lf 131407277777123) (lf 7969849211738563002400) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 253969) (lf 12214951990) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 8412634126500250615852) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 1044931879968833548) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 202317522370640) (lf 909828290939273254) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10537312389) (lf 123151745286155) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841239) (lf 1116994970222919738) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 7305658332095684329492) (lf 136354476007636) (lf 136354476007636)) (node (lf 2105565) (lf 1071984266475061296) (lf 2105565) (lf 2105565))) (node (node (lf 2214846491) (lf 14630469696) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 8486457149184428113996) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 1071984264730230806) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 1044957173300052048) (lf 3260711) (lf 3260711)))) (node (node (node (lf 172037) (lf 3457381) (lf 172037) (lf 172037)) (node (lf 401447) (lf 8486421093999130017820) (lf 401447) (lf 401447)) (node (lf 114912724082885) (lf 5903651734897633214476) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266394310) (lf 1044953871543894048) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302663) (lf 15033171979) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 837769590544482358) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 7453376395475658784780) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 7969930279830390702118) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 125351037157387) (lf 1269787) (lf 1269787)) (node (lf 11584834534455804051498) (lf 116553870278720) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 999920078253801626) (lf 7969885233938512265236) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3514795) (lf 999907981276201030) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 136353133035596) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 8486484175180238897236) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890896033) (lf 7231889373497756303386) (lf 123709890896033) (lf 123709890896033)) (lf 3359035))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 819749694476828716) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 6493974566855176880140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906463915) (lf 7231916400593078714404) (lf 15906463915) (lf 15906463915))) (node (node (lf 5436088337) (lf 1008892084880637963) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 1026920777310011446) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 8781623033578455236620) (lf 121510330671253) (lf 121510330671253)) (node (lf 974935) (lf 7969885246033140170794) (lf 974935) (lf 974935))) (node (node (lf 8043618172539944263818) (lf 136349911810076) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124061) (lf 1117009263874179136) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 7305631311597431685142) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 1044942878440718398) (lf 3244303) (lf 3244303))) (node (node (lf 1008894837821505680) (lf 126459138850916) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 792710508083281932) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 7305793443383040573466) (lf 15369789635) (lf 15369789635)) (lf 3227973))) (node (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 981879282807078956) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 828755799320117260) (lf 14027448519) (lf 14027448519)) (node (lf 1941733) (lf 1044943976207532068) (lf 1941733) (lf 1941733))) (node (node (lf 12013707411) (lf 954863182198259723) (lf 12013707411) (lf 12013707411)) (node (lf 101167016476820) (lf 8486457137089800208438) (lf 101167016476820) (lf 101167016476820)) (node (lf 48934106603593) (lf 6051252713483388846100) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775456473) (lf 1044939578966261808) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663780156267462668) (lf 119858981978166) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 860289795624386718) (lf 1008922871206674504) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105784551419033653416149022) (lf 8191147084731138834454) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 8191327254005001420868) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 7527091322972686172188) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 114361558278224) (lf 5436416071) (lf 5436416071)) (node (lf 128108474425509) (lf 1044926383752790048) (lf 128108474425509) (lf 128108474425509)) (lf 3457357))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 837755297430192156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 936859781019861066) (lf 5973352521) (lf 5973352521)) (node (lf 130307497435301) (lf 7674638256163890004000) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 918828887084433452) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 7674611223571009454092) (lf 16040714443) (lf 16040714443)) (node (lf 15906480301) (lf 1044957170347261988) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 918836583665713163) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 8486511180285328752694) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332425) (lf 7674566191972782178324) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956054201) (lf 1044942877501194288) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121506572230805) (lf 116560715481146) (lf 121506572230805) (lf 121506572230805)) (node (lf 860289795624386718) (lf 136347495612488) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123160269373598) (lf 972878684648833046) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375389) (lf 8191291226307494019142) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 918820090991411228) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921869) (lf 8191020978444014092300) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407277777063) (lf 7969876233336327274528) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647199) (lf 1105992) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 9150539918246993887276) (lf 7449600047) (lf 7449600047)) (node (lf 114912791199888) (lf 972878683977744396) (lf 114912791199888) (lf 114912791199888)) (node (lf 202317387923504) (lf 1071957877524906022) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1237015) (lf 112155958018059) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 954865381355978810) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955624935450) (lf 7305703368091958116372) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 210014640652350) (lf 999903583229689918) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 4228112411) (lf 14227767368) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 9150566957436944203852) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 7305631313796454940698) (lf 123710025212121) (lf 123710025212121)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 8486457122796149047324) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849485) (lf 7010456379322219577356) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870067985174806694) (lf 828753601907441700) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 15435874315) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 8043618185729653817398) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632900) (lf 8781541968785162420236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 1044957170481479718) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 94568469331996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 136347495497792) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869909) (lf 7969930269934786052116) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 127556906319946) (lf 3227913) (lf 3227913))) (node (node (lf 53328528793629) (lf 136353669906516) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907840311491) (lf 9150611997831264501844) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746397716005191888) (lf 8781415875692177211418) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162431))) (node (node (node (lf 106507) (lf 3506553) (lf 106507) (lf 106507)) (node (lf 33538393350157) (lf 8264961094718503436332) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465227) (lf 7969714092754625363980) (lf 5436465227) (lf 5436465227)) (node (lf 130857723248810) (lf 891813892295540772) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14027071633) (lf 94562832187403) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 100061330079798) (lf 12550856883) (lf 12550856883)) (node (lf 990910679573102740) (lf 7674521155976508391444) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712130743) (lf 855785096081817648) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 116559775957036) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 1026940568519524416) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 7231871356900223533078) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 1044949475510583358) (lf 3195157) (lf 3195157))) (node (node (lf 1335331) (lf 774704902110019612) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854519879) (lf 936831193717538838) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1859779) (lf 7969930273233320935450) (lf 1859779) (lf 1859779)) (lf 3260743)))) (node (node (node (node (lf 286731) (lf 3490133) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 8043618171436002656284) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175202411205714526218) (lf 5903624713299868942348) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1062975421309026468) (lf 891813892027105312) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 112711552966797) (lf 10469212171) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 1008900880974020652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 8781415867995595816972) (lf 1712209) (lf 1712209)) (node (lf 909391) (lf 7305703377987562766374) (lf 909391) (lf 909391))) (node (node (lf 1243008891726479364) (lf 1026922976333217803) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015777091751) (lf 102260353269818) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565960) (lf 6493992585651732906004) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153058410315055288) (lf 8191246178216592326704) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121506572181645) (lf 125356808634426) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047702576) (lf 1035951066443415624) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 7969876227838769135638) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 1044957172628963398) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 1026906483658915868) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140365) (lf 6272568601973985820684) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407143526599) (lf 8191246169420499304480) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 13690830859) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 8265123224305089069100) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 7305766414088694906892) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 7674728331454972461094) (lf 974947) (lf 974947))) (node (node (lf 1252047979033116695) (lf 116554004594699) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9076653869361651826838) (lf 1026922976333447226) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 891813891221798932) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 972885284000301124) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 15301640264) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 8486529206778466173004) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490649) (lf 6493992588950267789338) (lf 141302345490649) (lf 141302345490649)) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 11611234467) (lf 8412697168098940895260) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 7969687071156861091852) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638249700) (lf 7969741127546529169444) (lf 15638249700) (lf 15638249700))) (node (node (lf 2214731789) (lf 774704900767711243) (lf 2214731789) (lf 2214731789)) (node (lf 532529) (lf 9150422830154240180278) (lf 532529) (lf 532529)) (node (lf 119311307530437) (lf 1044946173620207628) (lf 119311307530437) (lf 119311307530437)) (node (lf 958549) (lf 891813892698193962) (lf 958549) (lf 958549))) (node (node (lf 102814874558611) (lf 10469572636) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454634) (lf 1008918473160097856) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321741) (lf 1044953870738587668) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 1071971072872398928) (lf 3195149) (lf 3195149))) (node (node (lf 10625612834976808796176) (lf 16643981398) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840311429) (lf 1117015860944044118) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397715736690848) (lf 7969786158045244817434) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3408193))) (node (node (node (lf 1155211) (lf 3375485) (lf 1155211) (lf 1155211)) (node (lf 90673421238059478307651596) (lf 7822257251347178405932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214727) (lf 1044925282898968588) (lf 5302214727) (lf 5302214727)) (node (lf 1941613) (lf 7969849213937586257956) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 94563771711499) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 1035927976699035702) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 6272586620770541846548) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693419988264583256) (lf 972878686393663536) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 51129505521685) (lf 125355869110316) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362592303) (lf 1117015860944044096) (lf 4362592303) (lf 4362592303)) (node (lf 53332690034775) (lf 8191102048734865047574) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 7674737355146901635140) (lf 3162391) (lf 3162391))) (node (node (lf 3422871587) (lf 8043555121041219354652) (lf 3422871587) (lf 3422871587)) (node (lf 126457193447558) (lf 909815093511405600) (lf 126457193447558) (lf 126457193447558)) (node (lf 59930162274341) (lf 8781650062872800903194) (lf 59930162274341) (lf 59930162274341)) (lf 3195211)))) (node (node (node (node (lf 548899) (lf 3178841) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 85766739329052) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 6493920523659648335884) (lf 120410282221763) (lf 120410282221763)) (node (lf 61029808136231) (lf 127555698163744) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980976582794) (lf 11543863340) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 918828887755554860) (lf 3288719399) (lf 3288719399)) (node (lf 5436448841) (lf 7453277316283856453644) (lf 5436448841) (lf 5436448841)) (node (lf 131407076245678) (lf 855785095410728998) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10537312403) (lf 9060401216) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 1035930175722225722) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034163412) (lf 8191093040436098662420) (lf 15034163412) (lf 15034163412)) (node (lf 761917) (lf 1044949474571059248) (lf 761917) (lf 761917))) (node (node (lf 990878240020267148) (lf 13690830912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 8043735291414593568844) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 7969930271034297679894) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326241) (lf 8191327260602071187536) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 8043699236229295472668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947084) (lf 7453160222693544607756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135805726941351) (lf 1044949473497317408) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302667) (lf 14630838362) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 8412724198492798189612) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 8781505939988143390732) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 7969885243834116915238) (lf 811059) (lf 811059))) (node (node (lf 100065692762246) (lf 119855827861590) (lf 100065692762246) (lf 100065692762246)) (node (lf 1531963) (lf 8412724206189379584058) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 7969876226739257507860) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 909835988728627270) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 119860458373196) (lf 14966595743) (lf 14966595743)) (node (lf 55530236715075) (lf 1117009263874195540) (lf 55530236715075) (lf 55530236715075)) (node (lf 141302345490593) (lf 6494019610548032061466) (lf 141302345490593) (lf 141302345490593)) (lf 3359031))) (node (node (node (lf 882795696851353733) (lf 3359091) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12550758563) (lf 8486511165991677591580) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 6051252709085342334988) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960227) (lf 1044928583044513828) (lf 16040960227) (lf 16040960227))) (node (node (lf 401425) (lf 954848888546885643) (lf 401425) (lf 401425)) (node (lf 97318457409680) (lf 100061330014262) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510599237829) (lf 8781587004781436207116) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147479) (lf 8191210146121038413866) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 119857237147676) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 116554004594752) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241755165) (lf 6272586621870053474326) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 7305793463174249873470) (lf 3326221) (lf 3326221))) (node (node (lf 123705863954589) (lf 136354072559706) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026932878448541828) (lf 9150593986731289870426) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778806339) (lf 972878684917268506) (lf 6778806339) (lf 6778806339)) (lf 3522881))) (node (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 94562832351276) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 8191102043237306908684) (lf 7449731143) (lf 7449731143)) (node (lf 7315693645) (lf 7674737337554715590692) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 837769590141796363) (lf 1812127763) (lf 1812127763)) (node (lf 12416491669) (lf 8043735279319965663286) (lf 12416491669) (lf 12416491669)) (node (lf 103367511432038939215151126) (lf 7674539170375017906196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956300009) (lf 7453340386469849055280) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 51129237020685) (lf 12214337590) (lf 51129237020685) (lf 51129237020685)) (node (lf 96111964126363120197550110) (lf 1035940071326974024) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6376087639) (lf 7305703369191469744150) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 7969930296323065118788) (lf 3293463) (lf 3293463))) (node (node (lf 11476967587) (lf 6863008536317934354460) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 936845487368699952) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076771388835266596) (lf 7231871362397781671968) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 3691307043) (lf 981870486714056732) (lf 3691307043) (lf 3691307043)) (node (lf 14698504387) (lf 7305577262904345001996) (lf 14698504387) (lf 14698504387)) (node (lf 128108608643271) (lf 8191210140623480274976) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385041) (lf 12482723851) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 8486421102795223040044) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 882806691430170636) (lf 123709085573325) (lf 123709085573325)) (node (lf 202317522370608) (lf 936849888703545382) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 117108525670533) (lf 125351036977163) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 7822338323837052616762) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 7674593213570546450452) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 882809992917844030) (lf 1941725) (lf 1941725))) (node (node (lf 2214846487) (lf 15301640256) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 9150539935839179931724) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517712) (lf 6051252716781923729434) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 1071984268622544976) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3506533) (lf 303109) (lf 303109)) (node (lf 401445) (lf 9150503880653881835548) (lf 401445) (lf 401445)) (node (lf 130306155323595) (lf 6051225687487578062860) (lf 130306155323595) (lf 130306155323595)) (node (lf 9076870068535266394278) (lf 8781623044573571514400) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433735) (lf 15301927012) (lf 1433735) (lf 1433735)) (node (lf 3288719405) (lf 837769591081353270) (lf 3288719405) (lf 3288719405)) (node (lf 14698569875) (lf 7674737324360576057356) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 8191291208715307974694) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 136348502523990) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455804051482) (lf 119852807815232) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 990912328639266970) (lf 8191246162823429537812) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3547567) (lf 127556637884486) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 14227783764) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 9150566961834990714964) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441489) (lf 7674611231267590848538) (lf 141302345441489) (lf 141302345441489)) (lf 3391803))) (node (node (node (lf 598021) (lf 3408249) (lf 598021) (lf 598021)) (node (lf 26941055131661) (lf 819749695013699628) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 828750301761896460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040878251) (lf 7305703376888051138596) (lf 16040878251) (lf 16040878251))) (node (node (lf 10805715085) (lf 819749693805658123) (lf 10805715085) (lf 10805715085)) (node (lf 1499315) (lf 1035927976698970166) (lf 1499315) (lf 1499315)) (node (lf 990910679573217476) (lf 8781650055176219508748) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974903) (lf 1044943976610185258) (lf 974903) (lf 974903))) (node (node (lf 8043618171440365453450) (lf 102266124582956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575917) (lf 119852807929920) (lf 4362575917) (lf 4362575917)) (node (lf 14832853149) (lf 7969714098252183502870) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 7969885257028256448574) (lf 3260687) (lf 3260687))) (node (node (lf 123156108132508) (lf 136354743648356) (lf 123156108132508) (lf 123156108132508)) (node (lf 47834058006599) (lf 1071933684980760588) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789603) (lf 7453367395972985421850) (lf 15369789603) (lf 15369789603)) (lf 3342661))) (node (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 1008900880973955116) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 7010528436916257636364) (lf 14966989007) (lf 14966989007)) (node (lf 1941709) (lf 7969930278730879074340) (lf 1941709) (lf 1941709))) (node (node (lf 14161191059) (lf 100061329932299) (lf 14161191059) (lf 14161191059)) (node (lf 11946721428) (lf 8265123229802647207990) (lf 11946721428) (lf 11946721428)) (node (lf 66526426882133) (lf 6125039689778361270292) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456441) (lf 7305793455477668479024) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88521223397525) (lf 125356540198966) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015844192430) (lf 1026937269984591944) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025195727) (lf 1044931880639922198) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 1044953873959813188) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 7822239228152575868956) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 936853183950094398) (lf 5973286983) (lf 5973286983)) (node (lf 125909316706469) (lf 7305676353091263610912) (lf 125909316706469) (lf 125909316706469)) (lf 3490125))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 7527109337371195686940) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039095364) (lf 999913474338046032) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1062977070778040516) (lf 7969786161343779700768) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 954857684640268332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 7969759128750899150860) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 1071984265669754916) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 954865381221548043) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 102259413745722) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 7969714097152671875092) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 7453376415266868084784) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506572230797) (lf 12482953274) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356260913) (lf 1008926169741606984) (lf 35738356260913) (lf 35738356260913)) (node (lf 1008928926708908190) (lf 127555698081814) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473693) (lf 1044949476047454278) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3244383) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 954848888547246108) (lf 127005338427555) (lf 127005338427555)) (node (lf 42336231399437) (lf 1044916486805815308) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805324288199) (lf 8191237162221244547104) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647215) (lf 589835) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 981879282807259180) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 999900281742016524) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974965) (lf 7969849215037097885734) (lf 974965) (lf 974965))) (node (node (lf 47830836371475) (lf 981896874993221643) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 8043735281518988918842) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 7674638249566820237332) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 210014640521278) (lf 127556101013566) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6375596059) (lf 704584) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 8412724216084984234060) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 7674566195271317061658) (lf 123710025212113) (lf 123710025212113)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 9150539909450900865052) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886871693) (lf 7305604284502109274124) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835916005) (lf 7010510435711887654948) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7600842271574581133446) (lf 16644104312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477613) (lf 8264979114614571089974) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632852) (lf 7674755338759085572108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135255098540210) (lf 7305703380186586021930) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 87421711769747) (lf 100066027552796) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 954875276826345536) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869901) (lf 8191291198819703324692) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 972891881070067792) (lf 3260681) (lf 3260681))) (node (node (lf 53328528777233) (lf 14630469718) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182403) (lf 1035947767908483158) (lf 125908377182403) (lf 125908377182403)) (node (lf 8302034753247350751392) (lf 828759098794573850) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3309887))) (node (node (node (lf 221195) (lf 3539321) (lf 221195) (lf 221195)) (node (lf 90671650296583557193433100) (lf 8486322023603420708908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436465223) (lf 1044923083875680268) (lf 5436465223) (lf 5436465223)) (node (lf 130857723052202) (lf 936849888569327652) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14027202705) (lf 918828887084204043) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 981884780365283382) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 8191029990041315360788) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 882806693846089776) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 11543429164) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 1035947767908483136) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832803997) (lf 7305658333195195957270) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 8191327250706466537534) (lf 3227925) (lf 3227925))) (node (node (lf 2617548835) (lf 774704902646890524) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511682) (lf 765696606900404250) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1859747) (lf 8191291202118238208026) (lf 1859747) (lf 1859747)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3359063) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 8264979100320919928860) (lf 15369281699) (lf 15369281699)) (node (lf 12175256455500754599946) (lf 6051198665889813790732) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1062977070777794724) (lf 936849888300892192) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 6346382602072256233604) (lf 10470121500) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 1026915279751938092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750412361) (lf 828759097855049740) (lf 53331750412361) (lf 53331750412361)) (node (lf 909359) (lf 7674638259462424887334) (lf 909359) (lf 909359))) (node (node (lf 10182981046450943836164) (lf 4832362507) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091735) (lf 981886979388473402) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987498056) (lf 7305649324896429572116) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1121531562716496056) (lf 1044943977012838448) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 720662262378037388) (lf 126456320278586) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047702560) (lf 1117015860944044104) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690051153) (lf 8191237156723686408214) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211553) (lf 1071984267951456326) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 1035913683047874588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162573) (lf 7010438364923710062604) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407143526567) (lf 1044943975939096608) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 14228185172) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8412697176895033917484) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 7453340366678639755276) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 7969876236634862157862) (lf 974931) (lf 974931))) (node (node (lf 10256777044239291965458) (lf 981901273039798283) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9076653868811560468630) (lf 8265123232001670463546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 936849887495585812) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 999906881764573252) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 15435874376) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 9150611993433217990732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 6272640667264605274138) (lf 123710025179297) (lf 123710025179297)) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 12550774955) (lf 8486484144393913319452) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 8191048000041778364428) (lf 121510062301325) (lf 121510062301325)) (node (lf 136355080093924) (lf 1044926384021225508) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473613) (lf 819740897712504843) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 100060390490166) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530389) (lf 8781559983183671934988) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 936849888971980842) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 112160655638556) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155454618) (lf 1026932871938015296) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510321693) (lf 1044957169273520148) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 999917876880851032) (lf 3244301) (lf 3244301))) (node (node (lf 10625756950164884652048) (lf 123159932829786) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182341) (lf 1117019159478976598) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746396616225063072) (lf 8191147086930162090010) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3440961))) (node (node (node (lf 1269899) (lf 3391869) (lf 1269899) (lf 1269899)) (node (lf 90673421238057828838834188) (lf 8043618180232095678508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6375989323) (lf 828753600296828940) (lf 6375989323) (lf 6375989323)) (node (lf 893029) (lf 8191210142822503530532) (lf 893029) (lf 893029))) (node (node (lf 1812111379) (lf 981879282806915083) (lf 1812111379) (lf 1812111379)) (node (lf 12416606373) (lf 7822338321638029361206) (lf 12416606373) (lf 12416606373)) (node (lf 52232641372183) (lf 7010456383720266088468) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161204) (lf 999900284157935664) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 33537319477261) (lf 126455380754476) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638576148527) (lf 954875276826345544) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338139) (lf 1044926383081701398) (lf 6510338139) (lf 6510338139)) (node (lf 3211543) (lf 7969885260326791331908) (lf 3211543) (lf 3211543))) (node (node (lf 6644097059) (lf 8264916049926136627228) (lf 6644097059) (lf 6644097059)) (node (lf 126457663250566) (lf 936836691275677728) (lf 126457663250566) (lf 126457663250566)) (node (lf 13134604257418382426180) (lf 7305649331493499338784) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244363)))) (node (node (node (node (lf 9518817198302440800260) (lf 3277145) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 15369281669) (lf 918820090991345692) (lf 15369281669) (lf 15369281669)) (node (lf 13758980291) (lf 828743704692031500) (lf 13758980291) (lf 13758980291)) (node (lf 13208400242012121219142) (lf 7305766425083811184672) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7527046286980775231620) (lf 12214919222) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 8043699245025388494892) (lf 4228259887) (lf 4228259887)) (node (lf 6510223437) (lf 7969786150348663422988) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 882806693175001126) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108525670547) (lf 5771886603) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 1116994970222854202) (lf 135802102669463) (lf 135802102669463)) (node (lf 16644776148) (lf 6494001592850987663380) (lf 16644776148) (lf 16644776148)) (node (lf 1711431637323710524) (lf 8191327243009885143088) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 990879889489035404) (lf 14227767360) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4765294659) (lf 8265096220299510841420) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 8191291199919214952470) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 1044953874765119568) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 3288653861) (lf 8265060165114212745244) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939107644646129676) (lf 7969669056758351577100) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407143297191) (lf 8781587015776552484896) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 14630469643) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 9150593961442522431532) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 7305793435686459179020) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 8191246172719034187814) (lf 679987) (lf 679987))) (node (node (lf 100066162565254) (lf 119852807929867) (lf 100066162565254) (lf 100066162565254)) (node (lf 34638710399027) (lf 8486529196882861523002) (lf 34638710399027) (lf 34638710399027)) (node (lf 999920078253867210) (lf 8191237155624174780436) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3449251) (lf 936857586492899398) (lf 3449251) (lf 3449251))) (node (node (lf 10671579287) (lf 123158993305676) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 8265123246295321624660) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961617) (lf 828755800259641370) (lf 123709890961617) (lf 123709890961617)) (lf 3424567))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 8486529180390187106332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 6125039685380314759180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960203) (lf 828759099465662500) (lf 16040960203) (lf 16040960203))) (node (node (lf 663569) (lf 85767678558219) (lf 663569) (lf 663569)) (node (lf 11879694480) (lf 981884780365217846) (lf 11879694480) (lf 11879694480)) (node (lf 121510599237781) (lf 8191327223218675843084) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147447) (lf 7969876238833885413418) (lf 8121147447) (lf 8121147447))) (node (node (lf 6862900449933387776138) (lf 125354795368476) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362575931) (lf 981901273039798336) (lf 4362575931) (lf 4362575931)) (node (lf 15101305051) (lf 7010456384819777716246) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 7969876249829001691198) (lf 3162383) (lf 3162383))) (node (node (lf 123705863938193) (lf 125359358771296) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276495052932) (lf 8486529214475047567450) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504023779) (lf 127555698114586) (lf 15504023779) (lf 15504023779)) (lf 3547567))) (node (node (node (lf 42333143932933) (lf 3506557) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577771) (lf 918828887084367916) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 1044926382410612748) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 7969885242734605287460) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 100059853537291) (lf 10134659219) (lf 10134659219)) (node (lf 12349489316) (lf 8265096208204882935862) (lf 12349489316) (lf 12349489316)) (node (lf 1777753) (lf 7969687075554907602964) (lf 1777753) (lf 1777753)) (node (lf 141303956299993) (lf 7969849220534656024624) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 85837127663781805736280084) (lf 12214403126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911309487) (lf 1117004865827602504) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376087631) (lf 7674638250666331865110) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 8191291225207982391364) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 819740898383806492) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 127555160940592) (lf 4899528773) (lf 4899528773)) (node (lf 13134604257418382180388) (lf 7305658338692754096160) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 3691372583) (lf 1008892084880932892) (lf 3691372583) (lf 3691372583)) (node (lf 8043708269824413548682) (lf 7453151215494289850380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608643239) (lf 1044939577892519968) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647185) (lf 12483387450) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 954857684774584364) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 891813890684928012) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657385143260282928) (lf 972878685722574886) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14295474325) (lf 112155286896651) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322663) (lf 918836584336949306) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 7969741118750436147220) (lf 52232909840411) (lf 52232909840411)) (node (lf 17181802716) (lf 891817192172601406) (lf 17181802716) (lf 17181802716))) (node (node (lf 4228128799) (lf 15435874368) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 981896874993303628) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517664) (lf 6125039693076896153626) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408169) (lf 1044957173836922968) (lf 3408169) (lf 3408169)))) (node (node (node (lf 565253) (lf 3539301) (lf 565253) (lf 565253)) (node (lf 162730942447652) (lf 8043735265026314502172) (lf 162730942447652) (lf 162730942447652)) (node (lf 114912724082829) (lf 6125012663782550487052) (lf 114912724082829) (lf 114912724082829)) (node (lf 8781695141208057757862) (lf 1044957170078826528) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695879) (lf 15301640203) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 7527109351664846848054) (lf 35737416622125) (lf 35737416622125)) (node (lf 981901281160872082) (lf 7969885229540465754124) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023603) (lf 1044949473899970598) (lf 2023603) (lf 2023603))) (node (node (lf 85231410240267290920763402) (lf 1008926169741606923) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584834534455803985946) (lf 123151745351744) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 999919527894007962) (lf 1044943975133790228) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3383707) (lf 1071965575314260038) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 119860995244116) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 8412724220483030745172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 7969759136447480545306) (lf 123709622460577) (lf 123709622460577)) (lf 3473723))) (node (node (node (lf 598033) (lf 3424633) (lf 598033) (lf 598033)) (node (lf 24741897609229) (lf 7527091331768779194412) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 7010483400919983849484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040681643) (lf 7969786163542802956324) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879456909) (lf 837764092583575563) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 1116992771199598646) (lf 1532083) (lf 1532083)) (node (lf 990910679573217428) (lf 1071984264059142156) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986798679) (lf 7674755355251759988778) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539877081226) (lf 11543248940) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362575901) (lf 123151745466432) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 6272631657866327261206) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 1044943977952362558) (lf 3293455) (lf 3293455))) (node (node (lf 1008894837821505680) (lf 136354877866086) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687899719) (lf 909808496441638932) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892579) (lf 7674728324857902694426) (lf 1892579) (lf 1892579)) (lf 3162439))) (node (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 1026915279751872556) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 7231889365801174908940) (lf 16040730831) (lf 16040730831)) (node (lf 1941677) (lf 8191291207615796346916) (lf 1941677) (lf 1941677))) (node (node (lf 10403111059) (lf 981884780365135883) (lf 10403111059) (lf 10403111059)) (node (lf 12349374612) (lf 8412697182392592056374) (lf 12349374612) (lf 12349374612)) (node (lf 53332287348809) (lf 6272613642368306118676) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775325369) (lf 7674728336952530599984) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88521223397517) (lf 12482773050) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015844192414) (lf 1117009263874179144) (lf 105015844192414) (lf 105015844192414)) (node (lf 123710025195679) (lf 855785094336987158) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 1044957172494745668) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 8043600157037493141532) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 127556100464702) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307766132933) (lf 7453250305681208459296) (lf 130307766132933) (lf 130307766132933)) (lf 3178833))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 548869) (lf 548869)) (node (lf 6778363941) (lf 7822257242551085383708) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 5534689831825006821388) (lf 1663051) (lf 1663051)) (node (lf 1062977070778040484) (lf 1044931881311010848) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 112710479093893) (lf 1105931) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907620) (lf 94563771940908) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 8191120057635816423436) (lf 16040714439) (lf 16040714439)) (node (lf 909415) (lf 828755801064947750) (lf 909415) (lf 909415))) (node (node (lf 7748434236364146507923) (lf 102260353220619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 918836583665762362) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865737) (lf 8191075026037589147668) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315186392) (lf 7674737344151785357360) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 88521223348365) (lf 119859250413626) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356260897) (lf 1035947767908483144) (lf 35738356260897) (lf 35738356260897)) (node (lf 123160269275294) (lf 7305793441184017317910) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490077) (lf 8191327255104513048646) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 981870486714122268) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140421) (lf 8781316788803793485836) (lf 51132727140421) (lf 51132727140421)) (node (lf 135805324288167) (lf 7674737335355692335136) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9961593105864873607178) (lf 1138760) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11879702695) (lf 1035922479141011500) (lf 11879702695) (lf 11879702695)) (node (lf 123159329751184) (lf 127555697999884) (lf 123159329751184) (lf 123159329751184)) (node (lf 958547) (lf 8191210143922015158310) (lf 958547) (lf 958547))) (node (node (lf 1252030385236402194) (lf 1008918473160097803) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 9076653869361651925142) (lf 8265096210403906191418) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 7969786154746709934100) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018081) (lf 891820490707484740) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112407) (lf 14630469704) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 8486511192379956658252) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212065) (lf 7969714100451206758426) (lf 123710025212065) (lf 123710025212065)) (lf 3260715))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 981870486714236956) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 7453178237092054122508) (lf 121510062301381) (lf 121510062301381)) (node (lf 136355080093924) (lf 7305658340891777351716) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187857) (lf 16643981323) (lf 1187857) (lf 1187857)) (node (lf 401453) (lf 8412553067204515938358) (lf 401453) (lf 401453)) (node (lf 102762974726246480931749908) (lf 7969903243938975268876) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 991349) (lf 7969786166841337839658) (lf 991349) (lf 991349))) (node (node (lf 102815008792731) (lf 102265050841116) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 112155958018112) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869853) (lf 1044949472692011028) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 999913478834339920) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293661) (lf 15033172054) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377247941) (lf 1117012562409111638) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005191840) (lf 7305703371390492999706) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3350935))) (node (node (node (lf 352267) (lf 3187075) (lf 352267) (lf 352267)) (node (lf 90673421238059478307651620) (lf 837764092986343468) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6376005711) (lf 8781370831999322030092) (lf 6376005711) (lf 6376005711)) (node (lf 129757540335786) (lf 972878685588357156) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 936845490254913676) (lf 954857684640038923) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12282388627) (lf 1008906378532159542) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 6051225691885624573972) (lf 52232775720983) (lf 52232775720983)) (node (lf 136356019617974) (lf 891813893100847152) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 18143888187405) (lf 119858310889516) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592315) (lf 1117012562409111616) (lf 4362592315) (lf 4362592315)) (node (lf 14832738461) (lf 7674593214670058078230) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 1044953873557159998) (lf 3277077) (lf 3277077))) (node (node (lf 2885984291) (lf 7527046286976412385308) (lf 2885984291) (lf 2885984291)) (node (lf 113263053914246) (lf 909811794976522266) (lf 113263053914246) (lf 113263053914246)) (node (lf 1876069) (lf 1044949473094664218) (lf 1876069) (lf 1876069)) (lf 3457353)))) (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 8412553052910864777244) (lf 11611185285) (lf 11611185285)) (node (lf 120410416455883) (lf 6124985642184786214924) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892455) (lf 972878685319921696) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 11543830572) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1116987273641525292) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 7231916387398939181068) (lf 5436465225) (lf 5436465225)) (node (lf 16040911055) (lf 7969786164642314584102) (lf 16040911055) (lf 16040911055))) (node (node (lf 1243039678052057092) (lf 112155286831115) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802505339063) (lf 1008908577555349562) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930389) (lf 7674584206371291693076) (lf 136904298930389) (lf 136904298930389)) (node (lf 893021) (lf 7969903263730184568880) (lf 893021) (lf 893021))) (node (node (lf 990879889489084564) (lf 136351925076026) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1441187619047604256) (lf 1035953265466703944) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690051105) (lf 1044942875756363798) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244321) (lf 8191291228506517274698) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 1116978477548503068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458639373) (lf 7231799293808627335180) (lf 51132458639373) (lf 51132458639373)) (node (lf 127008828350631) (lf 7969930276531855818784) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 14227767307) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 8486484153190006341676) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 7674701295563557027852) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 8191237165519779430438) (lf 974899) (lf 974899))) (node (node (lf 819742003734659206) (lf 1008922871206674443) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622839) (lf 8412697184591615311930) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 7305793440084505690132) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 127556503666756) (lf 3227907) (lf 3227907))) (node (node (lf 10805829783) (lf 16643981384) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 981901273039814740) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 828753601236353050) (lf 141302345490641) (lf 141302345490641)) (lf 3506477))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 11745452195) (lf 9150566931048665137180) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 1044919785340747788) (lf 130306155323533) (lf 130306155323533)) (node (lf 16644907238) (lf 7010528450110397169700) (lf 16644907238) (lf 16644907238))) (node (node (lf 5435957261) (lf 837755296490422283) (lf 5435957261) (lf 5435957261)) (node (lf 11879694508) (lf 918834384642506806) (lf 11879694508) (lf 11879694508)) (node (lf 121510330785941) (lf 8191291194421656813580) (lf 121510330785941) (lf 121510330785941)) (node (lf 991351) (lf 127555698245674) (lf 991351) (lf 991351))) (node (node (lf 120409073885339) (lf 116558702215196) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155389082) (lf 1035940071326974016) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241820749) (lf 1071984264596013076) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 127557845844056) (lf 3260685) (lf 3260685))) (node (node (lf 87046201075363972919820304) (lf 125358956118106) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276964839618) (lf 8412724223781565628506) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1859683) (lf 909828290133966874) (lf 1859683) (lf 1859683)) (lf 3473729))) (node (node (node (lf 1400971) (lf 3416479) (lf 1400971) (lf 1400971)) (node (lf 90673421238059478307602444) (lf 8264979109117012951084) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449731147) (lf 7305658327697637818380) (lf 7449731147) (lf 7449731147)) (node (lf 893005) (lf 7305793448880598712356) (lf 893005) (lf 893005))) (node (node (lf 3422724115) (lf 1008900880973791243) (lf 3422724115) (lf 3422724115)) (node (lf 12416606357) (lf 8043699250522946633782) (lf 12416606357) (lf 12416606357)) (node (lf 65426780905495) (lf 7305604288900155785236) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693419988264583256) (lf 127555698294832) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 51129505521677) (lf 136350985551916) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341815) (lf 981896874993221704) (lf 4228341815) (lf 4228341815)) (node (lf 6510338135) (lf 7453250300183650320406) (lf 6510338135) (lf 6510338135)) (node (lf 3227927) (lf 8191246189211708604484) (lf 3227927) (lf 3227927))) (node (node (lf 3422904355) (lf 8412490002516081475612) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177349128326) (lf 101166210785318) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13134604257418382426148) (lf 1044925284241145888) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 954848888547180572) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698520779) (lf 7010429357724455305228) (lf 14698520779) (lf 14698520779)) (node (lf 13208400242012121219110) (lf 7674701306558673305632) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 139275) (lf 12214255627) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 8265060173910305767468) (lf 7449485359) (lf 7449485359)) (node (lf 6510223433) (lf 8191147079233580695564) (lf 6510223433) (lf 6510223433)) (node (lf 7449747505) (lf 891813892429758502) (lf 7449747505) (lf 7449747505))) (node (node (lf 14295408787) (lf 119852807749643) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841255) (lf 954865381221662778) (lf 105015642841255) (lf 105015642841255)) (node (lf 16644833497) (lf 828753600833699860) (lf 16644833497) (lf 16644833497)) (node (lf 2105581) (lf 1044953872617635888) (lf 2105581) (lf 2105581))) (node (node (lf 1302559) (lf 704576) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 8412670172889455689804) (lf 5033730115) (lf 5033730115)) (node (lf 53332555735073) (lf 1044949472826228758) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227943) (lf 8781623070961850581072) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106501) (lf 3424613) (lf 106501) (lf 106501)) (node (lf 319525) (lf 8412634117704157593628) (lf 319525) (lf 319525)) (node (lf 100344827939109294114897932) (lf 8781325796003048243212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135805189808295) (lf 8191327234213792120864) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695883) (lf 15033491552) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 8486529189186280128556) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 7453367388276404027404) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103079349665842) (lf 1044943976341749798) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 819742003734659206) (lf 123151745466379) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 112155286896704) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 7674737328758622568468) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3482023) (lf 972886383511928902) (lf 3482023) (lf 3482023))) (node (node (lf 12819095707) (lf 125358016593996) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 8412697198885266473044) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890961569) (lf 7010528444612839030810) (lf 123709890961569) (lf 123709890961569)) (lf 3522871))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 6863008545114027376684) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 6272613637970259607564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960171) (lf 7010555471708161441828) (lf 16040960171) (lf 16040960171))) (node (node (lf 3288604689) (lf 981870486713761803) (lf 3288604689) (lf 3288604689)) (node (lf 11879678096) (lf 1008906378532094006) (lf 11879678096) (lf 11879678096)) (node (lf 119311307415701) (lf 1044953870201716748) (lf 119311307415701) (lf 119311307415701)) (node (lf 974951) (lf 7453376411968333201450) (lf 974951) (lf 974951))) (node (node (lf 8043492070650799079562) (lf 126454307012636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124077) (lf 1008922871206674496) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 7231844335302459260950) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 8191237178713918963774) (lf 3211535) (lf 3211535))) (node (node (lf 88521290514576) (lf 136354475212896) (lf 88521290514576) (lf 88521290514576)) (node (lf 1026937276964839556) (lf 9150612001129799385178) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876195) (lf 7674701303260138422298) (lf 1876195) (lf 1876195)) (lf 3195205))) (node (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 954857684640202796) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 6494019602851450667020) (lf 14027448523) (lf 14027448523)) (node (lf 7315497005) (lf 8191246171619522560036) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 100064886849590) (lf 10403094675) (lf 10403094675)) (node (lf 12349489300) (lf 8412670160794827784246) (lf 12349489300) (lf 12349489300)) (node (lf 53332287348821) (lf 8191048004439824875540) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956299961) (lf 8191210149419573297200) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85837127663781805736280076) (lf 112162400469046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105015911309471) (lf 116554004594760) (lf 105015911309471) (lf 105015911309471)) (node (lf 6376054815) (lf 7969786155846221561878) (lf 6376054815) (lf 6376054815)) (node (lf 3162395) (lf 1044949475913236548) (lf 3162395) (lf 3162395))) (node (node (lf 15235063971) (lf 819740898920677404) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 104465953628222) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108474425541) (lf 7674593220167616217120) (lf 128108474425541) (lf 128108474425541)) (lf 3440973)))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 6912663591) (lf 1026906483658850332) (lf 6912663591) (lf 6912663591)) (node (lf 1679437) (lf 7674512144379207122956) (lf 1679437) (lf 1679437)) (node (lf 135805726957799) (lf 7305793446681575456800) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 253963) (lf 1105984) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 8043735273822407524396) (lf 4228243495) (lf 4228243495)) (node (lf 123159329751244) (lf 909828289194442764) (lf 123159329751244) (lf 123159329751244)) (node (lf 1657385143260282928) (lf 999900283486847014) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14295408773) (lf 116553870278667) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322647) (lf 8043699252721969889338) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955625001034) (lf 8191102047635353419796) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 7449862207) (lf 936853188446388286) (lf 7449862207) (lf 7449862207))) (node (node (lf 6375612447) (lf 16643981376) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 8265123241897275113548) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600452128) (lf 6272613645666841002010) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457321) (lf 1071984269159415896) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8265096193911231774748) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 6272586616372495335436) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076843046387410583718) (lf 1071984265401319456) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433759) (lf 15301959780) (lf 1433759) (lf 1433759)) (node (lf 4362477615) (lf 7822257256844736544822) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 8191246158425383026700) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 8191327237512327004198) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 1026940568519524363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11584825526706189451290) (lf 125351037042752) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1810525) (lf 7674755343157132083220) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 936859785516154954) (lf 3178761) (lf 3178761))) (node (node (lf 14966841503) (lf 123159530176596) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 8486511196778003169364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441441) (lf 8191120065332397817882) (lf 141302345441441) (lf 141302345441441)) (lf 3506491))) (node (node (node (lf 145140366835716) (lf 3449251) (lf 145140366835716) (lf 145140366835716)) (node (lf 33538124898317) (lf 7822239236948668891180) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898083468) (lf 7305631306099873546252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15235375275) (lf 1044931881579446308) (lf 15235375275) (lf 15235375275))) (node (node (lf 14026940557) (lf 837764098019508268) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 918834384642572342) (lf 1466531) (lf 1466531)) (node (lf 972894631594852500) (lf 5682272796012252938260) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986798647) (lf 7969903260431649685546) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 11543314476) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 125351037157440) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 7231862349700968775702) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 7969930293024530235454) (lf 3326223) (lf 3326223))) (node (node (lf 123156108132496) (lf 6715389547731715719196) (lf 123156108132496) (lf 123156108132496)) (node (lf 12027664488512367419458) (lf 936830094205911060) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15504007363) (lf 7969885237237047148570) (lf 15504007363) (lf 15504007363)) (lf 3211591))) (node (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 1035922479140831276) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 7305676342096147333132) (lf 13893198023) (lf 13893198023)) (node (lf 15906676941) (lf 1044949473765752868) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 1008906378532012043) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 7010483405318030360596) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185305) (lf 7969876242132420296752) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506840682651) (lf 12482838586) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015844126878) (lf 119852807929928) (lf 105015844126878) (lf 105015844126878)) (node (lf 123160269373646) (lf 882806692101259286) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293467) (lf 1071984267817238596) (lf 3293467) (lf 3293467))) (node (node (lf 12013887651) (lf 8264961085922410414108) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 999906877268279364) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132901) (lf 7231916398394055458848) (lf 130307766132901) (lf 130307766132901)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p37965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b40dc912aa2730a9c1685137835e031289ac1f1042d44ce05680b10b1144c624286428eb715cc58540a78eb6029a897c4890b1144b60728479018944ae072847b01892e762768b9ca113422403e512993e60da450050f185560b523b7c10b0ecf21143b34759814e1d6442b876f21e2049a893c389039544960339094a24702c4890c0c305a9447e3ee873e8e6701a439990fca23b1de43ef511b80ae18a41f65119883e128a88bd0c303a144561cc840ca2271b1c1be51118fbe1fae43487eaa21f01bc15280c4a21b02c40ef5077814e41dc094510b80ae0a9c062510987fe1262881c1a300ca440a883c0b101860b42882c87d0e41440e07983012129440605882d4a1ff00dc03e50fd88c60e6487dc3f907c143e615b837ea1ef16f4253475f8ebe029a87ac4d70a3143ce05680bf059943c617f822aa1df1d0c40047558eaa029a560c369158143b62ca8936a0a702fc05c9052a0cf029c83381d0a1d702b405f82d4a1d30dbc48050e784ae0b32872c0f505ed1ea641387a8a1c7030c25350e180aa06f409847d990ae1f623f2c7c70fc9437e06e82d4a113422405347578eae029a86ec03901a2058402f90db8ec6042a839c1f120e54366064807900be435e3a1874ca1ab03cc0934241866e0902869c541095e15ac29050af80ae42ba868c1b720d5433e0338240a19b08f43cf8860a15b1b1c85650cb86b60b141c850c986aa0d9c1c550c790fa1eee43787baa18b03440cd81cb024e430e83c878ea18321143d350bf900a1f1c3a950bd8f52209c3a850bb854e0b52846c06b01ba09f484650b990ba1f3285bc20505f542d6153822aa1671bb4858c71510b621bc436479f909e1e7a39cc739101542be1539052a15b1b3c37650ab90fa206e437881aa0930b2c1c547b9a1461ee443d904890bb217c42e475d8eba029a854c10905ed201e4378806a0830e2c82087b8a14f1b642b78724a14b06dc1c150a385b20dbc19d505781b6415a3b1c76310d21d02554caa91561428623e80c4a13f12242c2506d836e0dfa82fc0550376417a3d1c243014e41b43d147a190ce1e8284ec0c101860dfa84dc1e90c2608823cbc8570f2d42660dd830d0269425e3c7874390ae1d0a09ac0550269425605390770259424e43d87b8a12303041c1474b90d21d2a7e8c72510f31c547e88878a11f3ee4419508d80920232845c8690f4542263aa88670e911cce3f280a70e661d7a843c759014d421605383e10eb21f8642b87e0a1070e6427683e4a10303cc83a507f80e241f623b80c4a0f741dc0535075a0ea029a83cc8570edd41de3b788570eb141d63ad9011024d415e035818720ad1dae433876aa0b3029c82c873ea0e70acc02b830b045541c6422877ca0df0684093477990d21de2827c0ad209d1f7643387dca0db21a43ab506b85520dfa834c78b0399419e82c878a82b301b40ac479983620dfa097c0f5025d1dc63b888450f3141963b588670e7d418e0e5810b20c31e343cdc8690ec51cc6398879aa0bf0c34097505d81ba0b4282dc79b014e1cc43ae415d80da03f40ae505990ce1d5282bc0470119415602b82b320a707c4115505180ae0acc0f8822c909b1a6c39bc7371099413e057837e9f771b3c3918fbb0dd52aa62b98aa8a09b01b40ae4fbd890a16221bec6cf1f790dee1be80bf06f51ede2b184da8e771cec3db504b83f607f436247398e72218a824c7c907191cf642c873d10f2411e3678724a05f40bc3dc473590ba1cd43e6838aa06f0b6c17b459f8e2a167c81b886ca08b1b8c197870aa087401401950418e7a1f2281fc1f30092085a81ec6db0e4940ee3e487b390f61eca81cc59b100e40de437882aa06b030c1c050338ab21c72404c85f101140c641088310f7d206643d8818a05f21ec42c480d90f62032816c567010207540c8502b855e0952814c50f0e4e1c1a813c67b0ab2105c22a50258e421a6443c887b108d408e37590218b3612a642e885f1059127e24f80b10951407e36d83690605407636584f90956130a80dc01b005e0f427f5c3a31fd540663938650a02f02b405885848f87219c3e15015816203040ec43e780b20f9a809c7e3202321143b843e987d2403e30d86250d89403616e82f4a01702dc05e8032a0131b242fa90078e2a20dc42f8870a00b07d40fb86c4a007016423f83e6a00312240624fff81f612f27fec55f08b53fee0d985809ff303d409041e18abe117a0edc1e1015a076a7fbc6830e393fd62d88ff388f6129a7f8c6510c961b843624fef81c20b527f6c2ab0d253fae038847f08393fa62e085b90e393f9e2d785a50e393f76038839d1fb93f9623c858380b20e6c1f4457f8b0603042bf4fe388f2129a7f0c1b30b623f7e23d85849fbb10e423b841c9fb711e41f34fd98e2a0e2c436886f0f953f5e10a820d00653f563418fd38ace1c727e8c87b10d53f3e0fc82549f9b1b1c37685ef1f97216c41ac86f10693f2638a87ad109e21ca7e3c6831f8b157c38e4fc38a8214827e0c0fb020a063a7dfc6c70d9e190c3428fbd8dda1c8c7ddc8591f7321ec43c4fb7820a055a7dac6bf0d7618fc31c82b504551bbe36386d50ddd3ece25a84b700653ec633882c90d453ebe16c83631f5b0d5419c4fab83f20ab41194fa9895e147a7d3c66f0a9610c27d2c2c90ce2099a375c6c70dd53e8e24984971751) (ReplayFast.packedGroup 6 0x9aa92ec3610719496e1268662a4b3208429250b1a1621baa92bc24d06954956126925385ba0d2a927c06900c6493a928c20704d9493e24a843282ef0194031835d038e05da926c85d0dd5492e16c836f068149262568524a14b0abc1a390a4a48f01ac06d80c4a48b156429d524387360f9a920c04b011d48fe276886f202604b291ec03f019648e491dc8670ed61d2291cc16700f10dce14a838906e548de2ee8660a46b0a541c4875d0f8a0dca919c0cd084a010c03e5231819a1094021887aa45f15840ca522d807a0fd41f0922ba23e017a914d2271e12100477d522787ea0fec77f5225836a03f40aa52238d061172910c52f1f6d172e05885dd22e517162e587190b89469603c91a50399487e08182dd02a948760d38301024d486e07b81ad02f6055290cc21705be0bda90bc39b232948560678043085201f28cdc6792335484e0aa8159020a14d2908c5bb0e39483e07a920d837604c2905c1bf0b0d482607282d0a2a317948a8520788f6161a318c02f01f203ec1f7862b8c5618c4362520581ea04c2901c0bf23cd48060358192a3ff159438e51fd81ea4382169c2a905a547ee1d383a50d89415e82b8187050247da8fcc5bd093d47de7f481daa3eb0aa48f351f3a1ba0f428f8cfe905aa0b5c061808b094947be23c83eea2cf0a048b351ed895a147a8f5c56b039947a616d82f4a3cf039416a51e5890a0fba8f1c163039547862338754a3bf180432851dd806e0ffc21491db80be476686b807aa3af06f409b51d58dfe19428e9c67b0ccd40ee81d838aa0d31dac83451d18bae18128e7c2ab05a144de02a9136a39b1e9483c90d4a39702fc0eb51c985523fba8e3c29d210d471607081d7017e3fba8e1c5630e39470619b829b0eee1e848df800f048946fe19b81a3027946f61bf91bb870246e61718350a36f0aa416a51b5855206fc8955001837e40028d9c12101f20bd28d8c693235f177433351ad872a0f7a8d5c67d051546a601783e6a34f073403d91a58e961e328d1d0dd07a946862a78714a33f12248b95001856e40028cec48507d9466e2eb8666a333177431f5197a1de12628cac48507cd464e3bb813ea2f745ec08550ff8e861d9483c90ff00bd4646214807aa31f158c26e518d8b3207328c5c2ed0d890cae06d832aa31318048c3c7050ca11136141871c8317037c0c5844d011d4616849886aa3070e6c1e8518180620f4a8bfc7050a2d45f68028216a187164c27381cd218604a28bdc76b0ec145e6276812ca2ef1d548345175898204328b9c2b70d2545c616e8350a2df0ccc09e516d890e160a8b5c39507c145a67f481dea2cf113c04851658cfa0a1a8b1c66d0fe9458633d871ca2bf18041ea46b7901e1ada8a6c1bb026944f61998378a25b1d343b2810aa22b037c2258090a2130e6c1ea51038f52090a87fc10d09f204a20ecc0e303b143ee38a87d3071943761d0839f0d894366024828308a60242844c1a50ea9420e15b83809f4f21c4417859a9f4b038c250432b894e4534251432386461af4195475980ae1d6243dc06321110fa602c83e88e6711ac399424180ce090243bc0d5221121d6034911490e70a7c881486f88da420a436c0ed21b921a603190d890cf066c89e485f80b244b242bc19b0251213e23290fa908b018c87f45f18d9217c22f9c6c90be504f6032813c80fb018c03e424380ce090a09fc065027d050e032814280f3018c03c440b80d2102a0a0c06502811026034840880f7018c03d4843892a3e9a263c6cb098d131636584c4848b019c122440d80d21032376c6c70dd91bc636386f089871b2c261484186b63e922fac6c90be917b636485ec8bdf1b242f7483790be21023dac85f0f6920c642f88368feb21bc43647e990de1fd23d5c86f0f55005642b80148ecb215c3b2475590ce1d52395c8670e551f5643387e88fa71f543e947c18faa1f023d8c7d50f611e263ea8788905f20c4417482190622082407c831101d202e418880a8ff720c43fd478790621e1a41fc84f10851fe642787f88fcf213c3f34839909e20e2397c87b0e5d20a643d883e8f8f1f1c41448178f8e205a402c7c710091f6e3e387da902b211440a4791908a1e42396c8690e591f5e43487d68e2b21dc38a487190ea1c52436c86d0e2921ae435871490ab21cc38a485390e21c5235bc8550d6d1cbe42986b6802b1cbc00a472d8e5a0052395c72b0029457619b81a305360dca837c0f320dd454e0cc9152a23711e488d50b580ae42d2815c06f20553f6e02c8fda9feb038c7fa441d80e2107204ac06b0129024603580908457015c115423380ae08ca117c057045d08b602b822c8463015c118425580de09527e7c06f1f9d04de02a8136811f01ac047408d80d60232049c06b012504c602a81309f6f01b47db415780da055a0aac06d02a9056e036815a87d701641f543ed80b20fb28adc3a320053eae02b8faaa2b31e3c0e551578cfe1c72097c055025d455607a813380aa04ca8a9c06501da058409e51518bc600ca8a7c44b09451eb642787aca29b113c7f4514b8d06115286ac1a3060243528a4c60107a5451e2d681da87df01641f7514583661622860c67d05111df6860877c904f038c25147c5904e1f128a1cac306ce2b528a0c56f15491fc63e387f08eef219c3bb513f80c60334130804100f144f60758126a277)) (q (ReplayFast.packedGroup 6 0x22129f7c55b029e063a9efd3df07a94fb605d80ab05a94fae13882cca7d3156c38e53e79d7a08dc73f48c19182228c1ee88b0a7cb015c744823b1c854f8e11c82371ca94f863408211255e0bd29efc05900ae4f762ea863e9cc7016411b8e62a7b7016411c8ee6a7b302f405584a6a7af1d143f183f907be001c02f53d58cba197c31c4373833a0dca9e9c6bf0d86080a9e8c2e306994f3e0da8130a79b156c0ca53cb872a0fcc1ef53c988c6108420483bd0fb31f643f653c7a0160fba9e2c48707dd4f0e3149340a783381c11c8df8a21b030488653bf8d1e4ef62ee8638a77711049dcc39d08394ede14b80cd210d42f6297904c8eff412c1154005866e096c002813d0006003c85e40058efe41c43d4874f0482001403c53b58a3a050a85ec29121794ece0d080f302594ec60d4875c87570eac36253af815602a41ce804f00654eb62988feaa7570a6411053a983024b329d3d263273d4e9602b822d005203129d1c85b106a17b29cec67327394e8625a83d2a73f15842e4539d876e17b29cdc1b125f54e6633685490a060ee495152d38a924b4a9cbc8490d454e5620b845ca7271fec41d52b18c0e181402892b0a72321543fc8436a71f0b8408b82faa71b1a0c0458288a71719d41ad8207058a09ba9c4c04b012946be038806f235d3cf615c869a9e633cc41fa8f3ca70f3a541fa8e96909720c442553859d9e329c12d8eeea707081c2fa538189261a629bfc07100da156c29c537d816e02a4253537b892a3e9a9bcc6c305ed4dde7dc8722a6eb202c26153738ace116a9b8c6930cd14dbe3428722a6db151c67e535b8d9e33f2676c06b00de33ae340935a985333ac676833718514dae035806d0aca04740c950b399f2058c606437d8d8e0dbc1be4c2980d601b46148cec9c9f02dc059807100da161c29c4e458daa33f636390b299d701bc6758e4502c6059467e4e4599d601ac0378c1102c2315a6aec2071ab939064298da990ba1bc26aec06f1b52357419b8e450472395a6aece4f1aba0c047205367895a13126a8c07100da155c6a84dab804e00640904da980d601bc0368c3b1b52096c6d54d51896614ea66fc71b032130a69b3830119be35440b38c28a6d31864362536780d601b46ce8ce902ce30f29b2c8550e6e1a62426c84d10a94d8e42a88390bd933ae035806f00da30fc6cf816719d54d86144935f816a02a416a535b84220a2a182c3050e761bb29a6c8790e451a7e42a87370d3d368636082fa99db01ac0368c5d98ba33b267fc6d526b531769a68cff02ca3172676cced1b414d7613f82d0a6b70c14375873b8e7621929acc1e90e554d5e253845aa6ab15b429050d7806e017c86b8844a6a71ce42625351804e02cc09b5273a4e6214a9a7c6c7216133b6676816718854d360b08163182d318e0b28c62a6970ab40fc822ca69341940935347854e4d029a2c04b01214d0e35586b109e108060ff82010d894d060f8822ca67f161c05684a4a67b16b42c3533b81ca129299cc0f320ed4cde034846d0ea94cd618c8136a66703741398090a66306dc997c34702a94cb636b8722a65703840d880c4a6530384993c1b301894c9679583ff1e894c8e24383eca64311e4251531f854a09c498ec1f304a94bfe0d892fea63700bc9758fb302414c6633692d8a62f17d47e586eca62b01448d1531386b60b247ec53118d364c3e39b8860a45748ac1ef530da1561482985c6690cf6107240bc50d102e1d1a984c239181d4c1e07180db183d4c1601b842300f54c0e28e8408a17b096c85e523184b648c285ec079217a433a980c1a101e604f297fc2a906f14bf61548380a2eb01148ba52fb80de0abc06252f99fd64bde33d8662a5eb0acc1154763880213043b1805ea5e703ac0798c088ec71d8c08652f1889e4ad2977c10320994bb60288032a5d7177c974c6e50d894b9e14881e704b2090a972c1b501fa04da95fc47f257d41ee0cd907b02554b8e1a3902aa5c30d8411f834a85030a0416bc0dd01210b3e16b80af059d4b7e2b3808b03294b762448feca5b73ee439052d98ba217ba96bc4ab09ee1312419c617105220ca969c4ab25a54b564178882a5a713dc85384c5101221fa968c7270aba1c72967c55d09b54b3607b8154a5971584955529f8ce64a7a964c24d187d4b1e1578380a58b12cc26d52c38a1e4aa294cc35525314b062448692a57f0e8c1f752bd8d021c721ebc67d0e390f3e1e7801f07ad4aee21e849ea573215495bc7370d454ad606f8090a567012c22092b1873a0f42957c6c10c154ab62e38477104d4aae393871ca553155c25984dca54f216c85652a5829e45c2951c807106a17b435884c2a543153c94fc3bb08694a762b98526a53712cc270529986ce0cf294bc21105f54a5616e82faa527156436785d7082e14d433086850ad21c82948c6bf0c0e1814028839f07a14a3e16d82f8a51b216c378528b878e182a944c85d21594a1e16e9285849a0d42941c85d0dd94a062eb8660a4ff0d841a6527d8ab2105c29a527b8ab6053c29b44a989521baa93cc5db0065148e2b68522a4ef202c93ac8630dd549ce40484c4a4e30abc1bf526f90b61baa936c2cb0d4510ce24a866f086549ae08d84e0a4d3176c2ec803282ef15340bb5267896614d2924c5432491499685c838ca4c707540e980c4a4c3047417d525f8592) (q (ReplayFast.packedGroup 6 0x1004320872f03d6347c2d28d89017a02ec05580590946388471292291c573fdc1684e2580b2015c11c8ea89c4302ac05e84a30c821cbc0f58d1f0b4a3624224871c9a6b0ae411c8e469a3f362405e80ab00b23e1c20084031ede3e0c69a8d1e9b1302ec02c8d891af238842d78f0a9c4301649f68f0708063c226bcc0bb07f20fec6bc85af27da3c426bccd791f25362602b8d8907f20fec11c8ebf0b5e3ae26c4c05900ae08e475a85af19ed35361798e749a9309844474d458e7a42b2683c025002e341a6a0c025002e136469dc55f07a134d60128017088e13641e84d1f8e3a343622484a29a0702f4055916109452ffe26b941509ae3432459c14f27a1221e38285148d3b150c9b341eb8c821cbc02c805703d60ebc1ff83f5110e143c2ae84cd0d3a13d42d485bb118a22c436986eb10b2203427884af116614d438e80bd015610ec251488787ea0ffc1d780bd0156221c2da85bb115a1c741dc84a30cfe22ea443c05900ae1a76a098eb109d70bcc1edc2371ce507b602c805707f23cec74b915f1cc507ae320872f17fe16ac2d48059004a005c0f58d3527f63ca20f5c72f0c822ffc2d485ad0b56340c2d184f51a3e143c26b88b10e3a231436386d3110e034402c805700aa19ac69d8f6b1b123aac1ee83db09d61bac43088590e6e07ac0f682a105261a7269dc66b0da60fe4375885b10b220d440693430bda19e445d4d1f80b2015c179871d1a1a347c1fc8ea9046e39ba68fc0571d5608dc7384d0d804a005c1ea867f07a1340e02c8025002e34d470f83f91c412ffe02c8025002e2ffc68683f91a06347c69ac4d71a0f0f5468383d09a3f3dd42de8e249a0716fc2dd8d029a1b016401280171ede38ac26b83d507a216fc683c67f28292ffe02c805717fe3ce475a82f3046e39da5ffc0d109ea015c02a83f91a0e16d42dd8d0d0a1e135c4588887118a36345ff8f2d1d5e0f741ed86d309d61bac42c81eb03da0a7c1498d139eae47d47804d0d817a02ac6868f7d1e5a1c1438e8d11894619fc3284d0d804a005c1ea915707a1341e02b8f751d763e6426b915f046e39f2681ce3107f238aa680c6eb25b621625efc2f3046e2f7a67bc05900ae3acc2018eb097bf39d42018e72916f3e142018f888c83190445b472f97be01643978d3708060ffc9fe8cf700b234e469e8d2b0e0a015c68c88c50a2a0f1c45888bb0da61bac42d8859106a20349a182370be133de02c8d3d27fa015c68c8025002e0f4c677c601046e3432397c05917be34ec05e80ab27b216a42d88d39080234bc458850109f2231445692c31a0e453c02c8cef1a0206343978c1a97bf02f405583f907f62f7c6a58d471a9a33962d484a697bf190445b83f507f60fe46728cf71a5a350c38285ad1a0603445ef80571a3634b402a8ce31162221c46283dd09d613bc1ed86eb10b207ac0f682a1053e3eea67bc0bd017216a46998cf725521622683c0bd017202ac0108157229e48ba67bc05722be3442672c05700aa35246a28d1f19ca34d42de85b50b76341c6d184490872350467b94030a6a132c6894da3817a02ac2514d4181e6066c068841f0872112c6a08c2308d6058c6d14d13a2be08dc689472f82c622220f6c19b0eba1cc411082ff066107ae0f681eb0e5d19062c58640a83f1f8c3f09011210e0024094541d8baa181aa0dc563282b008400b8fd3024143d6328864f0baa182a687c0bb0156194434082d08c83125c3208d0f282a506c1fa889521ea02f40558057094e08dc755541b817a02ac02c8057094e08dc75854158c82505424b941b07ea0bcc05e80ab00b2129c739541b8c82343c44a90f5092e506c32082f32829506e05e80ab094e39c2a0bc7eb0f29502e2e885ec9a1f343c1fd8641282a125c05e80ab00ae129c73dceb905e634c611b8e7a9a1f2254a058497017a02ac02c84a71f01190624b80bd0156343c2538d468c7b190435c863c9a1f125c05e80ab00b2343c2538d369a1f125c44a83f527b234c432880571a36180411b8d0ea82b125c05e80ab282a129c6965415892e505c24b80bd0156505402c8497017a02ac1fd84a71e6950667a783fb1e75505e44a80590a32135c9ec9412a82b129c7a254139e6a50461fa8f28a2bf009400b915ea7cb4f8c9f24da380c600dc03d874d0e9241e43aa821d024d31166228da302ca317a622c16702c23112a07c6cf0e41503620b8660a817142446254098a621612a03c6830116117a288c4cb0a2150161cc8408a673068499c5403817200847e98156a803201c41593f78a92167244ac89527ee228a9ffc03d00be0efc3eb8740a70719d49c153fd80b20fe41ff8d2ea7f70fe41ff8f269a23347411b8d10a7ef125c45b522d8956130a746c2cb07213a2e1ca922c9c8f016402b8e4704763a2a724c0571c9208ec7464895a7ee22526b5c8b7114613f44584895912a35ac6cacf9300ae3afc05d82391af3479c78a4d6b80aa4fec6ca805500ae35ac05d823923ce35e29fdc059116213a47c1805700b23ad405d82391e17479c78553f984421dc409653f7817a02e42c34fa19d863e2c3098fa0912b4fdc9fc8895017a02ec05c889f07020da42c38f22a7f302ec05c805700aa0c8c371832905c60dfa9fbc8b709ea4fdc1978894a7ef227c1b4903d110620bc2cd82cb0e26227c9fac369207a4fce1c593f18fa6) (ReplayFast.packedGroup 6 0x7ac02c805702be059c10d8eb1197622b484683da915b016402b880f9a3a3ac210dc05900ae015410d8d6527da38c210dc02102be02e40f583ff101e055c0b381ed00b202ac02b8017043633dc6378ea91d6e023c04693ed0882114c4568d2b117522b6456871d27da02f405c828722be180426590190b0e14d210dc1eb02be203c0b3805904364fb411c8c90915b009400b855909a60f42247c55908b5086e0f593ed043602ac00b808f07fe01642208cee843722b405c802102aa0ccc02c8cb5091e086a65ac06904723c12456c05900420a4c14f82991de24cc4762421b8156005c0468257033603ac06880590eae41d484582391176086c69590cf1d89203e0b0805900ae36c49f682391b8d101636984f1101e49d20f6c8ad0336015402c819f1b2207ac08493d91fce16940f68405032a2222456c0bd015622b42534c31a0f203ac433821b002922ee69a80591c8e08dc72d48ad83d622ec3c78c31115a034401c805900ae015465a8d6501d643fc26a8eb2996b22b408480bd015608e426a8889094602ec055805925be112c168922889ab16d426a4c3183d6042491781ed111122ee2c580d1039a07b605c815f004201640f588ad188a055c2aa8167193a22ec6868cb5080232f466085a90e0a07b245dc05500b230c47f3871d197e16ec6c48cbc915b05840af8059017202ac02a8021002e023c2af844b089e34bc0ab88ad1b0e3f9c26a8f6f1b123db2456c0ab002e023c227843d0896157c04681091fce135429a84e30d8622b417d83b9042222ea697c0591bb213542008dde9a33059c68c4d2b8156005c13b808c9a4b019c0f4872c9a33032c03d4d11807e05940864d07804a005c2ae8d3a99c7059c8d348e98c0a172635f84e089ab16ec38e8405817a02ac22784a283db1c5c38d8d070b9107ae474805900ae07ac20283ff03da3a5c68c8eb11d6e1c149ec84d50b76341c38e41ed91d2338c0f68d111a3716ec2da871c9a234f640f6cce3080a0ffc0f581ed11d2016479a8d371f0a0bcc68844d58042005c26a81210ac21462688c70521e9338e671840507fe07b405e80ab00b23524a094ce383d6338c05d80ab00b208e411b8f0d26ba39e2671c8e9080a0ffc0f587051a1e338c683c0bd01563442671c0591a393386130807c880b07ac0f688e900b23c9c2028f710e0a33846718e1f0b6e16fc38e805900ae3aa46878cef84723bea671c0591e4e3dc43828f6b09ea23149f6889f1df61a5c1c48fba99c301648bf8f708fcf1754302440583da07ac02c88e909163c9c27a8f71080a1c143f388c510c21bc20f5c1ed07ea07ac5ff805700aa35fc6708d6305e608dc6af41ed91d2009400b81ed07a2135c0f58cef017a02ac02a83f90946338c5ffc4ed116107b60f688e917fe341a684c7370fa61a6c388838a97ff135c5ff4d0791d234ac68d855f1a12341c6a34d0991d234240f64d15981e342e11c8c129a131c149f686510c02342c02b823904763422685c0571a2a08dc6854d1b9a564f6468d93ed1a49346e02b82391a3534ae1fc8cef83da23a469580591a7a1c1402b8d1919de1942695c1ed11d2009400b84d707a22ffe5ff87030a29347e39c86f092671a1c1b4932c83db07b449988e9017a02ac2538d079a1a48425efc5bd27b107b6474805903da135c69583f91a5907b602b81ed1d363d248af82371cc907b61fc805903da3cd2499c8e900b21c6426989331a0e34aa499c71b004a005c47484d307a21c642ac9403087e111c0f5805507f2360479f8dd109da1474499493b87f6100479348e991d2009401080171276157c2b0855d07a22f7c0908d1e9a471b4c3754bdf8042005c090805907f61004697493b927623a405e80ab0942111c5ef8d6b1a3f016469c83f51a652f7e474871b127602f405584a10e32506a49dc0591a82350c49d8bdf19ed24ee1fd805707f239ea474d3ed11d2016468f8cf71276100c68ec2391e0d24ee02c8e2119ed23a69f681eb00aa24ec69183f507f6347447482391aed23a60f593ed1276348c1fa83fb1a3a23a4693c2391e2d23a60f58d2327da24ec1fa83fb1a3a23a411c8d2691d313b405e80ab094623a46b4c239244d347605e80ab00ae015468e8d691d5a3b042768e2a9a4707ac9f6893b017a02ac02c805700aa348c7598d191aca10042738ea91c563ada691d3ed00b201546918e31847235ca691c1eb27da24ec05e80ab00b208e469192291e12139c7868e2b91d2128a49dd3ed00ae24ec712ce9d04723baa49dc05900ae0fec489d3db1d2d23a62458d0d05e6112c14688e90e3a1c0449d89131f624c3c8564d8989ce22c26a1c0591a8634e42018d369a870fec1fc8d429a830164681cd0307f60fe47a24d039e6e100c79a472f9ee210047c4464187ea0fec7bd44eb87f60fe47ca41eb81761cbc32081eb1b1213ac1fc83f507f635046818e251fde1732712c3f907ea0fec6a08d891a9b02f405d80ab1c56128a6a0cd411ef216947b94d0389d619040f58d891a06347a6a4c67b0945347e1fd83f900ae3ae411c8f1089d71cbc32081eb1b12016468f8cf71a92100c2758f349a93016445b80bb004a005c79b8f8107fe3db46a082f30b9a39d438e85fd1fde0f4c784868308a6352465e4d1f83d6016468f872f00ae3acc79b82371a99388611c8f089a1b02f40558d0c9a3f)))) (q (q (ReplayFast.packedGroup 6 0x34360288d0c986b118c61a48c5837223126f9c1b91921169606e85a49a3300fc68c4ded8ace501a6efc1af0261376607e93ce9b8f0da481e4db1837e420a6d3c54925ad368e06f9166908b03244224d958cf24a02687c1b91a1d364e0dc92208317011c0c54d91855a3f3a6c6c5410a9624926c5c14f0a7136260a78d878a6e1b0c1a84d79891235d615880c49ae7053c6804d6b83e208aa6b4c2e30649359e287870a9acb1eac1354d63840e19d496c4d5f854e08c26adc4c1021d3566184822e9aaf07c41174d4d8cda17b26a4c5d70cf2181a6a1d30b0cc53506351930f0de134ee832805e9a730b741a64d3781be024a69ac1e9275534ce1aa83591431318e2a185510a9e28ca62fcc5f18c6369a698c55d09b926f64de8547129d34be07280e10b8934ae37283ea915b0fe445648b78dca175431c44eb89d622da692c66d0bea3476425869a9a1f041485e4d0d84e21804683c1f3042d3406259853699ef06e49664ce38bc200ca637c6cf1a0131161cd8fda986b0e5c210840887070d441c14c318c424f12617c60100a2085c32882790dfe346c38e8447093d2ffe082853320992f7e0d0906920dd23162409408916303f482f48a98cf6178c20a86609113093414347b58d0e1c8c43f87b5106e0c0c35986169067174498c86871065203e153822c8b4b09cc0f6c04b011907ae33985ec817b1b442e893a30dd902ee3398fcc802f02f4055805503da005c05d83fb07f2364c25380bb002e07b40f5805507f60fd46c583f91b26203c61a81090b4a356c0b3922f111116961fd805507f2364c1fa8d8b1a1a3fa205dc0bb00aa005c0f6805707f24f646b393ed047235d226ac567032902ee00b81ed03d602ec1fa80390b6a16a42dd85bd0b16015405e80ab0e3a13546868d571b1a30bc068819f2232338a277c601043b0b6c17d40bb802e07b402a83f901764fb46ba40bb802e01540f683f900ae08e46b3401789de169410e81ed07ea0fe400b80bb1eee1c1402b8eab047222a477e8f751a1e168c61844ef8b4a13bc0f640bb8b4a2f7c05e80ab0176129a2dbc56309c102ee0f581ed07ea005c2d280eb0176015c2c585bb0b5216d42db80d111523abc11c8c6f188922a65ff81ec8b6f015c6f985b7047237fa44ac17d011d13be44a8516802f169410e80170e0a231467b84f503da341c45884ef0dd6218439b87050ca20f1c30088a91b4619bc35182b904723922683c5a5043a221c00b48c18a8612b426140259a36129a00bc5a503da341c00b850f1129005e10e85a51a0e1bf40f68025002e230244acbff112923069ef88c09a0f23142d284f503da016402b88b11a0e2302689c66d0d31341e27684ef0c7a1a146804cf787f207b2677c67907a532f616581d0997716a465ac51b0b0132462988156991f16a42c34c45833603ac62290790f1e07340b391e7191d31be2c5819b01a202ec0558017101e311483c878f039a08dc0af808d05aa113472c4c45843648746894c318b561c72489c4bd0d89169648981ed07f20fec1fa85a51ee6341c02b8eb901762ffc61885cd188a3fbc7884c4580ae08e475c4c3183da08e46bc45a5922607b45ff8c310b4a16bc1fa83fb00ae31140f6891317fe30c46868fe698bf059c0b08c4a988b3ab46a68d68986307b41fc83fb1b29244e05e80ab094e07b41fc83fb07ea3dcc02b8eb909d607ac08480bd017222c42768f930b024aa48af8d30917709cc168489f8cfe3f4a433c2ff0701203e05e80ab229d087602e81ed07f2016402b8017004608746a094131d363d2411b82391cca3ba48af860109a6085c13f91d50e3908760f683f50176015c10e8e950472479c772421d817a02ac01280171a1a08742db93e50c020f4c223871d2032129a2dbc0bb23cd087605e80ab043a3d0c1edc439094508760f681eb00ae3a8411c8eef046e39a402a8d8501d60164a0c803900d211ac1cc83db0eda2f7c7098867033630c410e908687b7015c75080bb015634949f58ece843706a4276812883db07b49f683da83db07b402c880f0b6e227c45d8f090806086c78348bb913e16dc0f6821b047233da10dcd0d0435227e2db81ed101e227c8c488ba913f203c02c8057111f3adc11c8f0c8b6f07b402c85b70e5e2f7c45645b783da016448987510e0a145c02c81ed12261d442db85bf0e3a07b402c89130ea21c1446284f50382227c37888650fa619f4865888e922702f40558d49043522b67b883ff1f09203e05d8fee8ea31d4420184011ed51d467b683ff1f01086e05e80ab1fd2129a0f6c1eb00b2015c0f68df5043638043a888ad04fa08dc6f6475180b200e462f80c90ea2203c3a6807904ae22b605d80ab0599203e3a8805900aa356407580571bea00e43b29079046e043490e8ded097e3854716915f23ea387c1ff8e268ea3016462f80551ab203ac02b8df5007202ec05c80ab0042057c6228155066608dc6f682cd04ae09c46fd805700b237d40f482990192018c0128017219e1e943d480150ea208dc4228ded083e0ec471691491c3d086e0f6805900ae08e46fa41ed80b2015c02a81ed04364fb4407819b1c623592407c05900ae203c0f580d10072016402b805507fe125c0e6878f0eca22ec48982391aca3aa44568eb69227016402a8efb1e1a35cc456d15f01d612fc08643db80b2015c489421b83da) (q (ReplayFast.packedGroup 6 0x150c57d54958d7e12d49ec4ce38bbe338aa49d3c9006552461028fcca91f053c1a6548d8ae61482a45c3c109c149fe01882168a43216c42c881b1f7249fc290473d8d9e1cf28d2d1a50bdd36a68538da910fd50ee1ad943aa8cb51941c554898f561f2a6d3c7391b4d521e85f84988e6b0b2439a54858faa1d22a41c20528fd4d4e9a986f0a9030cc417b547f86624032a3ec3bb07722dc29bbd377108d51d61979474a8f70da41c554798db212bc2b9930d0e4951de1039476870f429c1c3859ca8ef0b141335475823a0bdaa39c04d226951c62a4930aa28315b48a0546f8ada15bc4e2546d8f6220f2a35c5490a822edaa2ec2c91f6251741c5484b90961a8aa34c21f0c2d519e08e8194a8cb1f2c3d58266a8c712042c04aad96c60d6c5565425829e5092a30d1fb07dd202e1dd88c1101617d2218c4930861517e15a877ea89351244d1544ba89626a2a2ec7370f9d3e062a184ad05f6182c0848f80a8ab1c547ec87b106c25154133545b820204caa2cc0e303be515e06084a4a8ab08fc92954538f96432a34fc2c906b61a7a386c32f0e195146163869a978f15bc5e35355875e43d2926c2c71a8120762b685490d9e1414926881d10fe4d54823813906c234e2426c2c91099513e1979036a89b2064290544b89f2271aa24c4fd1375511e08c821505f52a965ad835b154940e61da84910a0640e446054458096064aa21c3af11815106185834aa58f0d44963834ca87f0b2c34d543d858a1a6aa1dc2c527e949de0f8863ea20b1fd4882501d8da649dc80e5439876a4072a19c2b504554a269449432a86f063c0c980db012150d600e803107a150cea19854b0a822e4aa19cb950a8a2ed2974c5d525d150c65b6854b16f14d562569354a8571414a15542f858e099a3dac6db0f694d5e5ab850916713ace2a4854316c12f2e2408586976701ac03880a9016e4d5a451c01711452dde5e58eb316ee2eca71ccf951c7216547ce542da80e0d2a5e5d42d28562f2aa16cbb1178214045bc542b89f6141c5c0542987ce18f25e5cb8d09f22f2a5d9cbb309fa2df2a13c13106455096a00834d284706c40c75421854a4172a0dc34d069e01bca03541580da01bc1a7541389fe14244d24e1b935214044e34e179c2e3d842cc8e1a9c2f164c2c88e16a8131654788540785d20bac019520180da4802a01c1df032150060c7819301b6077a9fec2c90715043608693f7a0c207329bdc54b26f54fce322870ca7cb4fcc39153df8ae6503a9edd31121594f6631f863b27af121c1f34c6f8ade13fc637516789ee459a9e8c04701194f3e1b490a695ff2bfc1b48b66a7931b942f086c4a76f15cc2b68bcaa7471afc35d93a2a76b12442cd53ab9436150450e53a3844e190a9cac6c106954e4e1d784e09f973f2c3755375809e0f4a720c6c71c814d9e124828aa6bb0b8c1ba834a946f4d742a5854d146d4d765d2855314a14d0e2ab84b300a20134270527fa08e04e493f533f86d23f6299ecbb90a8a2e62995caf30a822bd2985ca9f0a822a8251fd30b0a82151c51f530b976a153451e47358e6a1bb2810d0210de14b6e33a87f490774dd441d529d8aa24a7296bc5030772130a94ec5430a922922949c05107a94a361dd92a2a513150c2a78549173d457e0ab915f069d4a0660d84ed184549e62b78720a4eb153c42a461587ba140430a526b8a9227fa30ac6150dd520a641488588c2b218441f8614a4bb070492e524f8ba21b447e6523f8c1a181c1e59278a4731b941944f6b8ade3daa913c5070ddd17ce21a93930be548860248094a4231a148324d898ab636221d5c3a9075528c690892211462152c51f52218a9a154c5ca52118a9e15242a88a34a3bb012404751d5968a154c50b50fb838e43ea8ddc3690719469e06f808ea34b3f2c3785191a5464a328bfc4bb02a614da8b3c56f2802369a8afc1572375401e80385eea2af11dc253514f8dc2190a4eac1c713a9452696a859aa23303041c044a989521672861c563079249aa85ed0f50c1939e63698e78a1630abc836509b805a4132834c1390321419636d83690e45417e35586ea9017202c41d4fcfa51221fa7c4c6871f753e1e0da80fd02ad3e0e07184a69f030ebc2634f798c8a17547b64f758ba219b49b147e78c8a1f9a7b8c6d70d0e1c827b7d3190d3608d430b4f6d8dc218e25d7c56d0ade2eba5bbc4ff0a122dda5e4c57317911cf639e86ea9ed7429c96a93f69e870f9c3214f2d80a2117a786d2650ddd3c2e1e582130c153aa636d83691d513c16343932c9e031fd49534ec5932e0f744ce4ebb8cda1c5275ac2a505a93ace281850509ee2e0a758c50309ee2692757c6d71d53087c3da41dd835a077273dd0c70e4539e627f90b0800b0a540024e7780a2452273ac0cb234939ce33d92929ce3067c8614d5b808a356a5efc0d117bd39be06a93d69ccb0e5c9e44e6380c64eda72dc0d10399396623d933e9a2306a491f4631890e18c2399c0d50e6522b624588ac911319f44444ce181da3442397c04119c11906320872e9c9306949da4e478ab24e52718c0cf232138ae07293209c4f0aa49954e2183664cf270fc03f24713856257929c8a4715042914e138cde493a700c0cf23b9090614d82409bff11bc2064dfb88d621d26fac29d213521a601b88689b17156c6c54d738aae35ca6acc1fb1ab1) (ReplayFast.packedGroup 6 0x8c239cc7391a4536a627f8da8a6a712ac27d9352ab37047481b5599890210728ddc35d2375565e08e92a8ab2b1a1c1be547585b651d2ac9c6871a3a4c62ac8c36104320c92ac7c41b0a69423e782908f263156361088938ab170d643fa4f018d8e0d642a98f00ab130144a87555b89f6556c378558780aa506c07e8032a0fb06b403680e320f956160d68154ab071a0c16755818302055aabfd04b045d55f63148582aa7700e4076816101a204fca9d805ea8c335641f7946100620c4c117557b8352139ca8653cb88e24f2aabcc46509d24f2aabbc46b07320f7aabac0ed033204fa8edc401084a476aab9c593033e396aab8c0fd1be51d8e01c8762a2f306a48bc523ba4763462ab7c0df08ee10f4047801f083955b62eb86629a03155c680556b8bba496aab4d3f12a0112c607584b109e550962ad9424aacf101c33050d38276434a181c2d90605559606881cb212e017aab1c3f51eed12a62a4850509514c3e98786ecaac30b641b18302aabf0b8c92b555d8d8a133417d555b90b6201c9164f6f8bba54d243fc36124a920de2e8866d10fa21fc4408835106e1cdc7b75395a4b609349ca525b8cfa496aa8cc63529c520ce36b8832a993156ca8c54b78116532294ec55b296d28fe94e8a3e9e171a0c785528b8cfe4a2a397c0cd0e5d391e33d8e469c3f032c70f4e138a96384aa5ec55b29794b162ab92c4aab303d46ef531b80624c6a91ac2e9069547c60ce923488b3037c8f8445788b21c6c22b522b83365432737c3ff007a017a42bce6f07f2404442b8011000648aa96dc6c925b5555e2cd92d50e49555636487f4aaa715144295551809e406c090554f85963f62a1cc54f2871553602783d0aa9708142fa5265a4ca1bb2aa4c2ab2651551e2b6903caa8b198c6c88642a80701b40359402aa8701ac038845caa831aec35e8106aa7f17641e28604800b0334002553d8d821ae4193553b8ef21d025e6c6cf179918ce31986c4aa730d9c4b85537837e0dfaa18d4310a92153c5b855358dca18fa5d8c3cd176154ce93881b1036e06429dbc0fb03252f4e0d6904c978f4edc5e38bd2aa6306c40c6552f846e3a4aa96c0330296506a760ce81046e3b02290c56d0a4153d610a94f4aa5734e40d892c6aa530b6c975552582725492a93c3150d892f061e284b509c12ea65d48bc10a962e6a5d4c5490a9e2ea284dd09b04a9500e05480b32805543e038950e9d8f06fc1a64e518296044c0c94c6998d23b1c64a825d1cb931a6634825904c23212634cc6904b63942a92c23f2531295e1b4836714ad548e1b3833aaa4329dc2a48a7aaa3f481c29c551d8a92152c5a242cd815202d4166551b81c2077aa8cc113029a064aa8bc6bb27b154568ad863ca97b0534a5e5409854a0aac3314e05a8123812169d04f05a538c60218e30aa270b7417b5511836e4132a87c39d006554360758128aa170ea420e5509865248341924fcf8bae3f3a132c35b04c9541e3429112a7fb0d6c9fe4bcd8db22f32a82c2b30459540e5e5853aa67313b499c550186aa0d9c1c654ff86aa428aa7ec357214553ee2098454a9f3106c6ca54f79c6e3d941c48f149e0f3bf41fa8f06a9eb3f5ca7494f495bb1b94a7286c495972b2c56e54f582260bda55dc3671575534601c805ea8270e6ca7453e3a9a24f8c7214e1ba826386a132c2c504c953ce19494f182021b12a77cf8b07f23e62a76c6070d8217642ed82fb29d7044c01954e985be0b840194bb1878a2ec2a72c2e529c944560259114a9a308eca684fcf9f9e198aa73cf9f1ece1c7c7ce54e585ce00caa71c2b504593bb64d1850513512ec608e94de8b43152c2d04b159d3e08e47764add962a0dbc56e45a1892216825d7cbaf1761399e74e82371ccd53861b383550e4a431c19e54dfa71e0bec16f80329e1b0d8c1aa8f0ca9bb047417e54db9dde536611c8ea0a9af15947d98033022a13724cbc569132d535617e82fb05b60cc2a69c21105194d5e04593729cf71b0c1924b6b86ce0d5473d833c95830d9c5604b599f5a2d0c5ac850316d53eb69ab85070a0a2cf25dac3671f592ec65d88573176951bea3789cd0ae6271aa24ceb1289153469f18e88a99f062438e54cd96120dbc5684acb86d20d9c565475b8eb62c32a65c0f901f61b12a64c5672445531e2ad8534a98b0b6410f901ea9870b2c9fa4fcf8cfa08447e754c186ce3c128dec49323792fce5f992b8a97b12ec29b51bd8cde4ae27e7c28b050e01fc8784d878bae19f412686631f9e053c2ad8d87069e0adc0df91bc9f9f52f47e754bf8a063dcaa5ec5d70cfa093433380710cc6022c2b38f0b271a105414582ab04160b5405580e10066052c0c84fcf8bae19f412686630cce120c20e839d0422182a4cbcfcf281d13e64ca899109f2265a1c2c385222552e6a5c89c29377141c4dd54bb92c613ec4b254b9935e13e44e554b7829e14eaa5ac9d30a8a26e25e6c6d7179952ce05780ad070152c63288638a95f0e6c1f54d279a4e3b02a56c11d290152ae372863aa95312b42558b5aa94f0e2c1b0834b294b08fc1038840a9430eeca504ebf9e2a08e475f544da89a21aaa36d46d04dd528e19882f4a61b4fc439147218db215cc257930d0e4121e61b488791e0952861dc8b74a93f0ee49c1549d876e4e0aa4dc49d09360312a4cc56509b939e63638e78a92f))) (q (ReplayFast.packedGroup 6 0x305c8cf8c26ad9300c405883eead8f118c23296c5983a4afc60d5661837e1974b308588ad87183c34956c187f20fec60f85a918415afe19996bd82be0552b5dc19d052a1d52b5cc0670536421a647c47d191d5ade1d18fdaad6b08dcb59cc150622303a976d0dd25d95ac66ec8c08ad5f02bc0588692ad5b04dc60356ab8d2e309ab54c697183d5a9e1888c14ad4b569cb51c30b1829429617f8c11214a3022b50d34b18215a7e9a0969d84763032b4dc19702695a6638f8c22a6d309f488a461f8c3e4da2b4bc07f032950ae1fa83f91ee53bb6776942b0a1226fab4ac2f5206e5a4e02681209d0308ec7404ac7958e2b641b78b10958f0da41b38ac6abd357a41b483671591295e52b8a5906de299ab48cfbb12b15a3e56b836f161d5a3606881caad17159c22a4d3fad1634fc2128c1ead1710a42108c1caa33121ca8c863500620fbab44c0eb20e959a60339668a1af032486b56878fd6102ab42c2ff1be947ae0d0901120e21e4409491eb027d5a0e9a5934705155a0683b941f2bc300441ef4e699cd208dc750553986a206dc1a54d7babc232624b9d53912e535b669093c11ada08e46bd4d6d9ada31d2b3fc6770fe959f662e89ecacf70d9c1b48ac49a4334a411c8d209af7326491e8d7a9adb48f46b656798206055255dc369157509b633b826c94070d741aa8a02acef05bc9c5567586b60d744f252b1a5620f3ab39c01d00620f52b38c3672c2d09ae3d6826aacdf12ac27d84c4a05f19fcb37417590e21e1c0ba4cf58dde40bc7d74c5f98be33d2b37c563078e550ab36c06b00de4302b35c06b00de1c5c1455669853641d2b33c5550e39599633e91aea16740c42924d9b8d7a1b0431c4cf98ce24c4a673d0b319cd314e6298d9b02ca33e2b31c06b00da063405980a903be1584900565f816a02ccb2f4bb38cfe2eca8dcc06f00da46e262ac16518a959862c385550a75597e8b8837ea6e302dc05a807100de4dc2b2ec1630399596e26b83d4a2e301bc0369170a23b21bc88e8e48a47f19fc91f56598d7a0bd2b2bc67f0c0917262b183c70b924a2ab2ad655141a152450356558a9a154459355b3805e12e492295b30a69594e7828a20a06b1ca42c386e3206959465ab854d142d593e13982a906a206dc062564d8a9a1524520564bac962cb42a68a0aac97151c2a08a0ca7574eac2a6854716c15926a0d8249285953ee25983c1259e16eca7d541b8066054ca0d56478782104c9115645881e15ec29a56438a96154c50656418bae00bc12682eb24b6466c1a8848302a61072b1fc06f00e2466ab1ec24d111258ee145963981ba023a986c367261a5402b1bd00d2a260134b0e563586be15343fa56338cda1a6ab18c48322e558be2988ffaa62f19b498b562d8fba204a88fd11f2aed58ae21e80df08ee128ab14c44b2481589e070828cac4b035473752658daa4992b11c6e50659588633e961f8bba198ab0ec24d04a6085aa34c6df28d1586e7508d8506023c92b0cc0f71be5585e1aa8fd8ac2b124c95c561385664154b08c22b03f60bd2b07c2b30efd58361928329037653cc09852a3a48a33dc29a504ba54649ba18bc6c50c86412c18b560b84920d428c0c01d23010c5e1598317045558260238094ac0f0d6c1c5560585be0bd2b01c68104225072b00c6810c0d57fe24986a2abfb0ffc77f55498ac60f1c26d4d8b89125522425c84b0be91cee20b8d8a86070c0c39d90acabf70ed42a795f98ce64642763c489090248da748c1b91d8d0c0e10f83029c9b393411c82371cbd3936726823b1d2157367828a7e839f16540e755c981a60a4405353f78da615ac8114d5582ce00fc06580790cee3462670c4bf02ce162c01f93f70b16059c01f80cb02221d943c781cd033e35140e081090b163384065803f02ce04344ac855d0e4e143cad492c30b8e572423d8589037a06fc6aa410d81d6066c08653f781960674ae681cc99c3059c0658ce103324fda3ecc5550ac2055a1dfc39708161f641df55f780924ad213ac275059d57d61b782d9067157ce36a86ecabe319f4126834f06961b040818df30ccd183633f860cabdf03dc07d8536abdb159427055eb8d0e1b5c8124c3d82ce058461e4e7b8d7639ea6e0c06700ca3702af4cb1306de2b6aaf3c47907d941067d78363208157967348eef046a3a82af1c56309c546662e180e30b8d341636585510fe933a66748c0e99f746643494cf5984233d40b18d0499d333a40b18cfaa61f4c3c35155e1847231d2aefc03b00bd5776118822d0626412aaedc02b07a5576601b8078abaf03cc09455d581e604faae9c691049e198a100c20104a9574624085312771573e0db8347242557363c78765022134f66a383f91a79352e1fd8d4aab931574ae455cb840240aaae4c5c71b261372833c29520cd571e30e86c4ab8b039425155c389d2142aae0c39908d60f82adfc03700bd56f6338866f150556ee05680c1094556e627489a4ab6f01dc4b755ad803656b2677c02f003619ec67755b585b20ceaad9c1b902a956c60de8134ab5f019c0328c3eab5b00bc1e951178336445c093404182c6010403d55ab8cfa4b2aad4c7270b99463606c918cab4f07e4156822aab4b02fc09b55a3a80206bc0c74d098d0e3c1416588811a122212880c2ab22023fb2ab6c6792ad9568638b8286ab3f105c922559d856a) (q (ReplayFast.packedGroup 6 0x479460d8c152b623924607861301fa3024032878103461d74398810101fe006c17f83151a6a08843628c1103ca08e46068c130bae587498f56c588e611bcb6256c380ba5b0c3728134ad87040407f96a78bba1b12724d6a71c9118de31786370d8946ae016822c9c9300b411547818f020a3c016822b0f02392461382a3235539263c0828f005a5b3411646338c5a18ca3c0cc0f0532304414f8c172d920d1cb6182a1184e01743c08c232cc212ec2c44781981e0a6460882a1184e197460e829f182e5b241a38c0906660294074802f0a3a39243c087f1081a0e649eb8c1aad93303c02e829f182e0a649388c10ad87303c14f8c17051e01741bf82a1184e120c60e848718360e642448c230532304414f8c17014a03a419983471812147472487812d671fc4206569b83565a6c1868c16ad4300c41f553a385ca4e8c9e453b3854213b430993b2aa3311a4239846f183e306c60e807110bd4d1e0d380d5268e5ad439f87430fba1dac093800900225acc61395191836119442796b90c1e5a82b5ac0d51cde306486e805f07f2306c612862907d54d1e0d380d50002001c001803b024e30343ba9079268e1f94307884f183618d461396b388d20a8c84356b1982e069c60381a32d615a1602e8130aa4f0b9c0809526a8c30adca0fc05d0701428615590a0a5bb034402f51c981ca01746079169846e3034167827f22d1465e8cb81ab033e305c8e48c0aa32f0fe406a8473053a019c053875f20221f948cb92dd0c26303c6af82ff2dc6301c27695e122f14b76033829d08e6465c06a875d0e621d7c3f283f900ba518460396e3181e5a1409a519781aa1d74398875f0fca0fe402e860f109e51840098c07026a0bfc11096b2a1770a74121487390e634ee85d8c0e90e7183c30992dd184d06c6a0f83de832f1cc469a405d80ba5ad460f8873183603041ff96c280bb5ad460f805d08c63074439915b18350176b5a8c1f01aa0174607819700ca00040048c09036a06dc6038c171a7648720cbcc250362302cb5a8c1f01aa21cc60d805d181e0304b648c270c42160c60c8197053e0a6460b8c11037e19746118e6f1a7e16548cb56f1900a12620cbc0c110e6306cb648c270c42160c60c96b5183e03540cb90870e8639bab64d6b5183e03544398c1b00ba303c0cb80c10542421c3a18e6f2d87490c60c41b1ad6a307c06a805d181e065c0d781ad03625b24603518980be001c1f0487380ba303c4398c070376305c14f8197036a302403296b5183e06bc60580d907f2119484387e12de2462430996c3184d46261f08237072a303460a8c2523123062b61c0c1017e5b0ab79c3f123595bc6b5a8c1f10e6301c0d78c0b037a308c2ca8c210b8a0fdc4d44873ad6a307c232805d181e065c4398c0b01b25bc42768c23037e06e4b64cc1718124bcc14f83012d915bc6b5a8c1f10e6302cb76c46501b2215a439d6b5183e119402e8c0f035a06cc0d88c091846305c06a84ed10e55b1e2388c1b08ea11b461396c718395ad605f96b523ce304ab63c3a318615ad602e9308a0830d5482056a58bba197431d51abad46305a1c1c629045904ae2398c2680bb065c05f805d26824d2c1188c0d2356304417f823b2d6a309c033829d1826301c60a830b23ce0e0c60f8c0b2d8e03540d692f320e901766128623184e5bb46128623184e18a460d84732d4a017461181bf036604aab52c0ad017e08ac0f88c0d04765bba095c3831815017660d84ed184e183c0cb82ff02561dd43f2946107ca0174006801120ea0a8c14e96a5182d5bbe16a8c12a357303411d8c252356304ab76cc070376305c0de9698add71574270546189da0f8a1c1cc2501a2305c0cb80bf07060bfc6b595a70462303460886290c4608ec60d8c27182611ccb5c87432bbe0fe43acd1e7183d0e0e61280d1182e03041c18c0d0476304c60a91ab184e1d6460d862928c146ae0568623239e4d2c8d54759832e0a8c239875909da308c0dc8c0925e65b2603290748eb3507c83d8067001a30441f2860f26950e0e61280d1182e02fc0f893c32682306c3118c27054611cc1c18c0903725a621c1c0f300ca065c05f8758824b0bfc115402383f2304403381f1181a301cb6482b309da308c0df81e30c1e008c1c18c1d024a5ba660f80e50e5b08ec6094383844e07e40fd82b3037e44cc29883828047303460384ed1846078c0148023018a11ec2408c1f183a04961cc803b21fa1ccc3ef81250e595b260fc8c1103e23034018802900460a7461396c92002308c2768c1b0c6a4f12b64c29d184e0a4460996cd2d915b9e0dd8136ad4b5a9460856e5852a0a8c6098c2701ca11f488556e3854e4d1c11896b5181944de0709136adc3118cb6fc39708155b7638f8c26adb75b5460f82ad1822019c1538c13056a309c14787550f165b6606180bf0e3e308c2c3858b0b62302cb6bc38903a15b561538c13056a5aaa9fcc1a70602002c84390950f2e003c110400b8012002c9fc56d3851e0a9c1548c0f182e07a418093b384421dc49d956d187121d543c5875d0f8a0bfc188837322ba301c1998c0920ea5a3407496bcad9f066c0ce8c070636305ab66c62318495b2e07f94f0ad93039460f96c7046e303c05796cb18365b2411656cb81c2302c0cd806701ca307c06383f910ae13b4aef8c230e7e1d0c3aa96b9053a) (ReplayFast.packedGroup 6 0x50c3988c0f024a308c8d48c1b0202301c074809901aa034c60f8c1323ca0aac152812d184e30443b98613032d1dc60a18731181e0404603878101d20adc1588c171822069c180912482871cc46078125184646a460d8101180e01742748c210286035406981e5183e304c06185a923ca0aac1528581184e30443098d35282e1dc20a1d1a91836040460384e918421cc460781251846008401381430336302c2d687950472304c88693288f2b030c71041438e62303c4438c172d32050c17f8887283e305a0a1c795184e050c43a48878202301c3988c0f0f0203a41808795184e050c83a48758202301c3c088868f2b1e543988c0f024a308c09e8c092352306c3c080210c2621d484387e10f2e08e41108c13002644ec1f083f9183d21d60928c23027a3024010802700ba01a460e84810a6244cc06248678a6216223cac7951826203e39893088f2b1cc460791a918361e0415582a5184e3044309806720b634d2398c12518461cc41568c1100ce1e041538c1301a6040460382b3182e069c3af87f10ee2030c02e85888ee304f460491a91836146c2988dfb18391cc609e8c09020a00bc00d8021004e00b4115822d15ba18746124233890258ba0f2c021004e017406380d5018a11ec60f4125805a1cc46078771056604943988c0f0ee20acc0808c07035246a460d84ed027a302408281030f0203a401691790eea1f940f2909500ce01a40068c11183a0f9430782330cbe0c7436241e5805a07923b8c731181e00b460b87710f2a034c60982a703cb0794307822c8f2b305c8d48c1b01d204046038771035213b43c0909502865b723b8c731181e21d460980d305fe040460381a9005a5b6c11547318202301c39883010f2a305a398c239182646a460d8731184e184c3b88101180e06a4276878101d2079400590948f2b08e460991a918361cc461386130ee201744334771a352306c0808c0701d20a941548c11182e0c043b891788e63050c11c8c1305561cc40808c07035246a460d84ed0f0203a484a82ff0602518460b414380ce01a4608865d183904f609e8c0f1a16050c613813d181e040460381a100ca46a460d878101d20084013805d05561cc43ca80c501ca307c232933920ea308c17f83011b62305a3cac143184e040460381a100ca46a460d878108c2120c244847d0ebe30746118c1f0fca0e6427683f907bd050e09e8c0f1a16203c06191a9183604f460786130202301c0d080e900ba0a941548c11182e07a4b69833706024ecc2748df51a22308c610879501aa1de460f8cbb0285203e8d48c1b027a303c3098101180e03a4010802700ba203c76380c701aa07940628c1f060211ec23b8c171846307489e911c9d8f0404603813d181e34441808c17101e507a688d1a9183611cc0808c0703421e04032888781d241d2407d1a9183611cc09e8c0f0c26040460381a100ca1e0407482ff20ea07968d48c1b0202301c0748021004e017406380d5018a307c23d84771846344460e413d805a04f40f280d3101e304a0f2c139027a221c0168ec7055a0acc1538c11182e304c0f296c29d8f04f48d54887a352306c0808021004e00b402e846108e611c46138c23056a08cc06282e7020e12ec899413d805a04f415996a3045504f609e80d501a6307c60982a723cd04f660b8c250c3a188c8e491a91836309c23981010272550460381a100ca1e04074802f00360084013802d212a13a4610813d182642d41738add064e3ecc443413d8202301c60b8c250c46309c30e91c92352306c23981a10f0201943aa878b01d24254b5984e9184213b4611802d2d86304409e833304aa19f4763805d0d2e161c2d48c1e827b46a460d8101180e01940d080e90f0242542748c2109da308c3ab877923e204f4605815f228d5b0e8d48c1b0202301c03281a101d21e0484a84e9184213b461187570ef246fc19b815f23e2451c60556b383420a9cb6a8c132db2307a8e4d1a91836309c2398101180e0684032878101d200bc01682ff10ea304c069822b2b4e1d5c0618c110ef20cdc0a1851b1a8546a60808c07235247246078301182e0bfc02e83812d330aa468551c9a39218a461251e58202301c010802700ba46d40728c1722160c0460751c9805e0faa8d4d1a9090a308c0808c0708c206a423c8c1f01aa03a43c0847f183a01a483a47718ee234d243ac2a7005a04920f2c2ff045d04060f28101184e0d4e15a8c0f0556342a080c87503ca03f46048065020203fc3c091e518260a9cb4c8353184a47248078c1aa39311cc3ab80d501a2307c8e48c0a86a707948f28c13054e303c07e8c090552305c1528c11066e03fc1a996b31836184c4c656b383ca030c01783eead3303f460481e523ca304c1548c17054a304419b82a7181e07a43c0908b0489479611c8c0f005a03fc0808c25182a0c4411786272b8d21d60f280c301fa302401080270332068c6058c171c4e0acc68a41e5804e008402e8875018a079460b8c15061a52ca724c3992d661d7a43ac0b11c92303c11c96ee83cb03f460480650f02068c0f2873123ca1184243848909061d7c60d8c23183a1fc428e8874a3cb079408080ff23ca187c61251e58d260792398c021004e017406380d5018a11f460f41e58042009c02e8c2703ca031c06a80c5183e11ecb4c41e5984e5b0cb4c96c5005e))))) (q (q (q (ReplayFast.packedGroup 6 0x562460696e90042019c60881f900d2307401a80ab2b123034407872c846716b411943738a52002400082ff10be301c0d38035018e0dcc60980e5183e0ffc9a4805e86e714a40328c0900ce304400482ff10be301c0d38035004201741df930718160e2409390c50ee6057c3e28372877f30941df934a8a530bfc42f8c07034e00d406380af0eaa421c3c587e120f21d7440785291826306411d8c25181a4f0c9a08c1b0c1e1f0a3aec85f180e069c01a80c70042017460f930701ca302c609906f071247c460496bf2d1914a601a80ab015200844078c13182a0c24189969d0a2307c497643db85fe217c6038c17034e00d406380b1046e08e46068c251826039460f8221855a1d5484390750e7e1e5c001800f1cde017c1108c1907f2183c2c18c1a855b00d40728c1f10be301c0638067001230440938d0d202230643a28e6e854309c4167422588ee0f6a01ac2a1006a4c220cbc52902ad00d61508197056a309cb548c25006a446c60d4035844a0a8401a8d572d3900d61128197056a309c1568c110566305c1508035181608ec6068c150f021c142de8516844b065c15a8c27055a304403382b3182e0a3c06180b500ae0a8431382250eba30741ed8c19072a14423aecc271822019c1cc85118c1e11cc069802100ba08ec6068c1506a630641fa83e10fc204c484381a7180d0d4e17692ec832f015c15080d300ba0d4c60f907f183a01a43ae8c1b08d60e6411d8c25032e303460a8c27268241cc6b5831106120c4c14b860f0c3a305c60386c5034e421c3f083e110de0fec1fa8c2318423064b6087050a211d761a98c1f00ae017423c80c50056309431491ee86a730941508353077f188cb554353ad3e0a866098c2505420d4c60782a70c521e521a9c353183e304c150805900ba34ec1df846908c6309c60e82ab00e203121dfcc13077e43c461343bf98260efc6888c1105320d4c60f80d51a7e019c84387971a6a1d743d481e9110e0aa4122836f182d34fe60991b72d6134ee6888c1103d20a6460a8353183e035460982a10186118424284871846309c443969b0352301a443c0670eba1ea44434d11846e34421a9cc1300ba3094150847906a6303c25381431c56560c1678237181a4aac108865086a70a9c31493a4854334ec69f912118360a8460e83db18320fd460d91211a7e0a8460e83db18320e540cb8c2708e60efc1f087e123ea352c16a8c1718160a9406883529a9734fc02e91688543306c69f8197184e11cc89083bf07320a840688c0b1a960f843ef908b05aa0b3c1528257182207a485d4d4b87f6129c2de8c20854301a469f8197184e0a8460d847323ea0b5416782a504ae5ac4608875d03d2440a69fd1211a9634fc6084d4b9a96307460d8c1f1a760efc87e87df211607a414c873321e2309cb5890bb0552439a6a5cc1b183e119406a912100420174038910b181e34fc60882d521e20aa46138c172d625ae43cb8df505fe0c04b564d3f80ba21ce9f6910e8eb3569c857828a877f1d64607860f21e2309c3098c1b257e0efc60f8e2b1fca11e4167814324450efe61290f1184e1d6460786131836183c95f8c1d077e30648908582877f122c237803d07fe34fc1df85e70c951d6615387590c1e4d2c6088db1184e352c60d919710e6308a6d8d1cf0cfa5a0a6a5c2a70f2934466098c0d1a170a949f54cbb852e421a443c2d104ae42ea1b9c37302a906c6232819b07ee13a40d8800d2d0106c61fb81b090bf0084b4241b1833613a40d847c388ca0fc48b54795984a5a841c1412580ba121409282a710ea4e92092c48518260fbc01894e32d5500d660a803518260a9c14d80672d9e034417f805700ba0c443ca8c07183e049483d966925e601b489d885f2501049607282a700ba1184a8c910b024a309a01ac29b00ce5b3c06882ff00ae008402e823b182a309460696d103e211843e1803500be32ec60c8051110d00d62308057004200d401e8c19110f543cabe8c1d08d6306a3e1c3890e7e221c3e1837386660dca65dc3f52d8e306c61186292339221e010805d0e7e1d143e1879122ba5a34b5e8c0890eb357c0728c1f101f30543cac2ff06220c2c1898309180e4d1c60b478188e60a5c06987811822019c9848c2107f641cc6ab8c170622301c27481a72d011e069a593088ee3175c305435398220674b5c419786a6065c6098c2508fa4c2405786230d250d4e0cb8c1306a63092398c19d2dad0d4e23e805d26120ad431193a483cb0e6c61841978556479a0a1c4a30abe129a09ec67d051904b60cf933682030394850409d813a04049f68c12813b049402e809d055644aa092c021005200640158071183a30942358c1b0c424f1a080c057261102766058c130202027405184610472303c0928c17071204b417f813d0b1616a488b81d10d26000c3c786350c461d0c60d8d4b25b904f6230805d0b0d04b60808d6b2d39049611c8c0f08c201742c385a91842467c31a86231836352cadc4101856a4c22010c05d004e008401791a9183604f4604810108c211cc238846b08ca309c6118c1d183e14c420e88c506a6526a080c125184604b40f28143027a30248d48c1b0202301c010880f182644ec60f819710ae302a0cbc12d101e3fbc609412d82861cc460791a9183604046038781025a1dc4613861327f25a6460b412d8186) (ReplayFast.packedGroup 6 0x311422d4d758cc2199c2438d74a83f036c920489581b62252821c04d2085505e065965ca8270684aeb540d84b657629fcc04b073a11041e94197836e4bea0c1c1b901ee060c0cb47518ea20feca1553f1a7f63cd29a7c2b30461412e2a583bb0a0a412a82fc6c710a64d3c41886ab273920b6284913d105620b441a885d20be4e728acc56f2aad20362b7836f1fa113ce3708f7927ba507415a8d6a895312ac36985050a921bac254885b10b2218c403880d105e59bc91684f30962166c022819b021603643b29158a7db02b42c34c1b8366306a3b7c76f014d46ee0e391baa7d74d2c1a54d158cde34529e3c22704054ade6e382cb256e22029e1c687106e3dc2939c6cb24e54ed636c836721924fc439253b38a1e13729bbc54702765132988d3110dd9452e8ad914aa6df175494553678d0e444a946c54f25194d5e2e89468a6930d74aa7534786ba214a75bc21f1d6d46ee6e393f123754ce628395faa64f12cc9a1917ca61319c4a175307a332128c2e14fc986be01dc2a98fc904dd34761638d1c96f71b243658b7aa6070844a6a52f3882e4a8c25d812125c7013c0238e46a5b7199c33092af85621a4a941d3770d3126ee941850113754a0e4d184fb13494a06a24944b137d1e8e03387a2a3eb013cb2d51f184a6080a19bce87066e3a4a8f2d5a724a60d4415981b70701478619791e8a39b133c38e51cb85963bba3b8c3c50ee1472633c86c3096a12dc7eb877109a20bea8d3c6ff0e39131685484c4a32f469c8cb51b78cf63f4a8cbd197150946ae2a689e8a35319e43b851a789ee25928cbc50312c53dae27b8f6aa317173c355936f0cc545e639686bf2b3d45ae150863aa2d313fc691515d86ce429a8a3c54f1fa144f62a593b4a277066c0e6512b8966105c95184e08823175c396867f0ee2391c024827708214496311959ca23b446c4f1835513c1446e1ad83571401016602c9412a22f05540ad81b90a69443e8fd83e6a21700740168120a20702bc8e550e7805a00c4a1a923f07a9431608c811319c5429602791a2a143036c04950978096468a84ac4710b2613941ef962d0a1541ee2009573212e4b72830d18d20c245d282dc0ed0ec53f9623693029f970644023818e9e7b01340248192848307a48e682409d9f0b6ca9494929d9349a41088c0e9d8f03dc0ab4ec3808e469a75ec0f7035a055a741c0db1cff011c0474e6f85ee360417081329ca747ec1f54e2b8422304e38d8c13255e0bea6fdd18b0e1137e625d84b91fad37d6a7486c495a72b045694def8cce0a2c24193ba9b6319eca064da19f9617d26a5c03104aa0ac44544d3f805a006c10b4d1d8ce21a1c68e8d629a7751b42f74d358cfa09341454d15892a1a62688c215252934366868def1d06165473f4d0d9a1a08dc6fc85951d85343611b8ebc983f046460f4cbba9d20bea304cda10c1131ae1dd81ea984f0f242db4c258e32117a611c5530cde214a610cf251d9e0cdc6ea4c1f841e4a5260ec35d06aa282a12cc07109024c9a095c12b193231ac12c8c88978b2f142b78bd0983740542c34c19a9c6198a60bc0bf045930566ec83268a231a0c251405780ae1442609c3c5079a1364a6f4c1185c2044c94b4c0f8d02182a606c6852ad9302e257948c981319ec3304c078ca254523e6d2830f992f2e0f4829904852e761b493fc92e713ec42b48878d7a1aec08e95ed05f621d61d7954a90df19f4b1082870d0a3cf242fc7291fa5215e25583bb0a9e130a407d27b253a1f167488bca8f2f0d6c96d47958036044ca1b47818cfa09343334773861e0e023aec11f26864a52396c41723a5189e16e91712c8e1a0c294803304124d9a294c20f023e0bea208c08d01be409a1edc0331f660f04af643bf8e321c5c22a845d06e7037c04642ad8d064d5a150c6c10d720c92149c46703561d5212ec0f72b01088606b8cba83f725cc1b4836f12f907e628e8b9c825704ac764825d1cbd04ae130825b1ca5049638c8194815706dca9840a581b2478204ec04b2a1d017634984830ccd00ee20880358cf648da011c441268900861a3933125c641342ad96968007000c0108c0f05260a6411b8c1318220a8460640218006029401a80a900ba008460b82952dca304c60f880f0075008600180a50045000e0108003013a306c01a80b1015e0174a8c8c27184a18847f640218006345401a8021181a5ba404e8c1b08ce11a46118c270c6a049204ec85f180e00d4232847308e2307c9838c27013a308a010c1f1006a02bc1168c252786188c0958c1a800700840018c0f00475a8c42f8c07006a031c057822b04624154606823b1826309407280e10c52307c6058c1b0046215a001c02110be301c01a80c7016208e411b8c13184a303407280e1183e302c0cd81fb0eaa421c39f87e11cde07e460c8007000641d410f884f015507ee42f8c07006a0384605819b00ce019485282ac83f300d406380b11cde017c60c83f90157490c60d402190be301c01a80c70162305c0d380ab1826039460f8021181e0c0411b8c2504423032010c0ab1826008460b803ba15e303401d803510ea217c60380e5183e069c06390b52b4e30940fd8c110c4e5ae43a196b48157008411d8239015630340f88c0e815700d405782390456303a010cc17006a02ac01083db181e14a40338069182230740fc83731832)) (q (ReplayFast.packedGroup 6 0x3836b1692da9b0313447ff445188a249026bcc7810906496a696c66f076e10c25fcc0b127d91fbe33e85e50496198a3acc24d2181191e0a984bb020d0ec60378d7886030194844424189ce504a0c6c0ad0182129a091c1231c66164471c41238b2638e2087c5530a9e289202dc6471e9d01562a989b0802f0deca0392c6802b15542bd8538800b34b4091951300b648946e880ed00ca40dc17e82f726a20b840028ee9211a4c7c8578ca11d9a3a6c0f4801521e604da00ac03f05c2015412b820f29d20e4c00a874d1c3e043a002c2f705c2016c81b80052dce3c7a002c2f705c20bf481b8d2d0246544c02d92251ba2005c1d88ca102ca001476695a52639005e17b82e1206e048ca89805b244a37446968017026e06bc4368e0c80b7048ca898d8100b60c0403580db0eb23ba481b82fd05ee01241d891dd0d8207d412b8277050602e47668dd1031a090474d822b056a198a3acc3010246423417e430185fa34b4650803f00b6360407581232a260c0412b82f705c256146e881650eb23ba406687ee8eb3016c091951306020bdc17095851ba240dc12b8d8104fe09c43ac8ecd1d3651c41208f1e860334b4650803f00b6360407581232a260c0477480e122723a6ca388f1f243a1db43cd810b02ca37440d68e6e860334b4650803f1b02544c5fc81f31b224c748158e9b017e3c7c1808f351ba20594075917b20dd3cd60918e6fa43e0bda5fccca11a5a016c09195131d9a2fe40b28dd12b0a040c17b4bf984b60334696803f1b0203ac3f7d12d00f10ec609180490fde023202dcd2d1b0238340919513206e0bf417b86c30d7a016c650806b00921fbc846808f1dd202e406b8dd102c200e479a818d847239bc78f405b833603ac5fc803f02ce032c08590631e6a1d943a6878f00f201ec6aa81cd04ae446c2a5805b1fb10446088818c82470bf41d88e0d206e057c696803901a23ca478f8f350246360279ac19d01d6042c831876107121dac774921d215e3a6a794d513206e0dea3f7c0af01ba3ba481b82f70d861af43bf82391d3502e6b3c958101721564aa594e88ecf404ca0943b1824634b401c82fd206e057ca898d8101d60ec40858dd10ec21dac3bb87671d36435411c8f1f25fe3ba23b3d0552b4e3c7c8df8ecc876334b401c815f01d6042c3b387450eca1d343b082f70d7a1b0c17e90372a2605f465080630192523403c807b04ae016c3f78ee91e524c7c85783b11d9a4d6474d4e6fa0aa3a6a091d037024639ba3f7c1f500a2085c3008f4882234f340ae405b81d6033401f810b0ec21d943b5874d00f2096c7668d912b963a6c90e8f1e802f005c17b82fd041e40dca89935129d20e4c170820900b612fc1088d2d0072044479a83f51e52543c1e78f3f083e0ab49128dd1021e34b4076816123ae042c7a387610faa3f92088c039002e53a41c982e100b24b941d181371bbe3ca46e88f3f037a38341da80ed1e8e05847f2810b0ece1fba02dc05b1a59043e09b81af1c19016e01c805b0222043c0af80eb01da36049128dd080b7095c01c87650e9a3d2c706805b1942032403c815f02ca56146e8405b84ae016a7a5c7650e9a095c70f8ca100b709dc13e8ecd1dd2016c11c8f491d364154892822f1e3e3d2c3148f3508e65a6c0d181a71ba24b946c0569b81a60a44a9887a30ece003c087569980ce0a44843568d81ca129ab42ce1b135d5a06033806318fd4446a0291112aed05d61ae817483db116c0f6845490d719bc4355669882e00d2b2ed10f0c85596eaa486bf2515531612585e5040540e62b69038a077193c6a44fc386c640eca62433b8f76206c19d86b51f8559560dc8158a06340c429147b986c61ee2b28d40923cd2b6656c8673159d591e24a86a2a0bf19cc82f55db8032576a85cc36721714b5e68f92d6ac8b120c20e50b9871a42e48564285845a4d2c1538284ac5f28042a38b0cac5b1a4491b5629ac521e3aafdc0510c024422894d5fb225158a683c9412abf70d9c1b789f4a33346640eb85c6a1f7153487d46af86ce21ac7e890930d5e5122af5cb210a9a2812aecc0cb00f9575e16a8284aba7071ca8055c9ab7e0d9cb2a55bfaca215442a48a1cab670a149a58e4ca61b071c98655af8cda26da14fc65f0d890a6e14f829b1d0d357e730823b046e3b8c6af8e92860f0c1c1bd559d81fe5b9a88bd1170a755606081815a89e312bc2b984f0aafb0dbc853557586de40f2aabc49709262e7aa0bc199282d50f6338943ca51b19cc946553b833254ea83dc03d20f5323e0df8c8e836303640d852d78a924b5a93cc6d924f1552e20995b2aa8319b4af5553180ce5722020c0cb0081512e35f944a800b068c002540588d65012a91c4212dc14ece2ae93b2aa331194b7955178d0640caa79c273284140fe13b903ea39f03948e7548b8ac6522aa5cc5552c89524e2f095d2a91b0324adf547185521e629e5c4e5279551b60b09574a4cf155c9334e83830e3a0a75ec17b1d79474633c91d0a8d3018cad7415d836a0572a30c0df2c514c6e015931a985f07cc61750ff81d643fa173c2e729e551761ad945c8d3f19c434f46158da618522f9c6730be551363708f42a89712e4a8b480b8ce6202a926c671249940e62a49038a8930d54a91542f937652e2219c54b08654f262c59470970b0b949e44b7f96fe15bc5c2542ba2b6) (q (ReplayFast.packedGroup 6 0xd84b24480f93ee0d74336970715c10e1657496fb2dee0e142598d7305ba4de4407438595ca19b41c286cf05ba0474930935b040a151498b8adf075e5b3c2db56f795d25becb7b8ae10cda0e149ac970506c250bcb845711829e0b749ac93b7037e4b1ab7bd6fb15d219b4b7b83858d9e2b341ad8a5b15d60e149884aeb8d0a1a1cab58aeaae1f20ec2a68b78ae1b157c2e64b81883619825bfcb7f0ada15cc5c04d31823a5b3c698570b8116159c0c855b586de3ee4849903d0ad256d409c8d00adb35b3c26e56d5adaa022cb6c57099f123eec3429700adef5bdc9ad57078aa24d6ab7fc6852dfd5c162a7935aae070b2ca3d570195d659a456f56ff966e59a45a041438182050ab7ec66d26b55bee55d837b0ca25be61988f24adef2b842a18ae4960b1a3c34880c495772aec5668abb06de2c12b7ac68f277e11fc91b56c5ad8a48da9b1c6c926c55bce242910eaddf153467e56e980a23ecab73cfb309b92dbe2a3855316dd5b962a28a2295cf27dc2a68ae6820f041c6138032adc727dc2a38ae4945328a42a9854d16e128a6514854b14455b0e270945f096e12d410782090065280e50196c316095b86ad692ec8c33188c30c960cadbb06bc09a56db816203040eb56d98aca4aa426e84b717a72f4c0c956d58aca4aa426e84e3096e12d41e996d500962f4a900c5171f310f6e2b2808b0326052c9008c1f252a08241ed53a18aca04748b48f991a6201449d056d7823a544ab6ad08307a55b4e245848ea7ef15049fb55a39bb2568ab67c11d2d9d5b46b4d832cacbb1afc361965ca84706dca1156cf8d865202b66d10b05f55b2e0ab8ec71a7e4a5288dca2d1ac62792451c8a32235418e45190628763228c1d84f4b91463d2a79fc8a31e7d410e4519042802f228c00b4d75914635d28e4c8a32391065e45181969c57228c7154cbb914632ea6fcc8a31bf13b264518ec884b3228c12c50e79146439a9d3c8a3274d338e4518ce2a18b228c8624c139146304a6fac8a31be93b3e4518ece8c4f228c313507f914641fa04ec8a301394bb645192ec86a7228c1a95589914656221edc8a307b5593e451964eac93228cb244add91462b72a0dc8a3283549a64519268a85b228ca16507d914641f26c5c8a31b1554b6451952ca9db228ca76550f9146543aa7ac8a329e9535e45194d6a9d3228ca744bb191462ec2a4dc8a32935537e45194dea9cb228ca7254079146501a91fc8a3247d4e6e451939aa637228c98d532991464ca297dc8a325f5389e4518e26a48f228c92352639146498a800c8a3200146d645191b49faf228c7eb40c591460312019c8a300653ece4518fb29f6b228c7da56c987762682b63d15124b559d6b3a8a1306be29cab62d15b0c855b0e1aa835914254a362a8854f1445412e1039308907715442a48a288d5b484c29c41eb8a9e0eec82586ab0d5a20ec0f5526fa51a49baaa2c5dd2a895b0611f8662ad7f1eb441c866d108217bc11f85cf0cc55af6341808b05153dd61aa8f74ad6b037c2514095812a5ace023804925294176a04905cad635aac1a3959ead5b12242c356ab8cf6105c39686650bba467aacbd27d0e761afcb56527b8ab649ea9bcd597023a4de293dc8a3029e5aac93d811922355ab62ac84170e5a573c29c54a1840a042494a4b9196fa52845c8558f91463cfcac78032ad574a5416e814f0e763cf49429436ad53454436256a3838e26a28a8c8a322a14ede60f96a2981b08fc60650338cf640ca911c2490ace022c9db839f0752488a9dbc8a32a5a00cc1a393b6ad47228c6c4927b04923cfa5e9cbd303295a861e087b6ad3f0d1c0ac54eb91460464a754101914619f43ac824d0f021994360953902013ad60708eb4ad3b089ca55569bad9604c2b46c5dd0cfa19a46c8914ea4e70e541de44ab895649ca28fc4210a3d32962ca8ca4a8bf517c17d567d823a498436195eca2d3047493086c309b9369e6d39168acf319f433155cb85f61b0c69855a5859658ca94dc5572535561617991a8aac740a428786bb1a614f069e081671af5523e11f8840a8e3146c09f545f8d861382a22c11d1f314fb6045868305194f3604c805ea09719cc825473989f61ce48bdc55122f54e060cf81cca6f316b49f7535985ba523a9a8c11d26f257b297fc5151e5548f626b85149ed7071c7b550a9ac3a494a34ed0a90d3948b62ae85c2a43b151cac551bf9b621afc93e517b89f648b288dc6c31e7e094c1a85083809e51121a7c24d250a0d3c36082e3037e420c92d4f758d923dd27c2c4b31f6d0d2636283490401366e45695631f0918fe36086bd0d8618fca2f8d9aa1ab014490c50bf8cc2199c158820091d319fc1e3856311d142068ad8d949f3315942714d478cde4e02673c5db03e2181a181c3630605314e21188449877339c629816702c230ea668ce3319a248f46a34f8f8d860bea787ce3d0b323e6270bc46908ea11bc7c74a5794ae385cb3e4f0987aa0f4433f941c9aef4744b0e41f983f235da623c06300d2311a77fc065210114b629684812a15372e89985c483f33c2477f8f151e1e3c446e5842103f142be23983e2a113118c2118499217e01f2842c55d09c5418e7d984e09de33bd42748ef0a05711cc8425013895e2d527a5c6c51e7f12ec25c80329e6b0ea4a944ee9a3ce030cb464ecd8b9a06cc2e14e6f8bae) (ReplayFast.packedGroup 6 0xf6e08e83daad771ba4b7d527ba6fe49ea9dbd37f276d07ae28281ea86071b4418144f18db213c29e1c6d727855036064940ca1cf00a4873400b8142002aa7dc55529f54fde27f93f6839f03640e7523facae48fa5d8cbb12d3f4dacb9b569da6d65cd2b4ac5e12d3959860db969ea81719b4a0551698aca45a26c0c39f1b01552e2ac954aacaf1764b2b4c4780ca311aacec3192b39522e25a948a9bdf37bc33152f38ab24bca69dc6751a7500860db80208c4f1564313564f85b65a528f5c0f323d559262449660ac7b01acb2751db8086476a87fc03921fd13ce32284f2a1cf0074873512b8ab244aa005c09f0015564e06b96ba814b067c05254fb8e2e53ea81ac1bf2069561e33e963ca547156495141cf833e073aa0ad4152b0d53d633695929f9f19f47e751c9ac7e4722715cced1c553b266768ec8a85b5054b2451b3a82a50b22e9d4f52e7d0ece1d985d30bd934ce02791b2941334cc504975caed30d6c1aa895aaecf5d9c53b835716115d9e1ad835514d55d7ebaf835d06aa251abb2c94906be2572bb1c9f506be2962bb0cab906b227d2bafc94906b225f2baecd3316152ec69b58bb0aeb729dc1af8a16aeb35d6450a835f14e95d661ad835d13cd3e2e7c58b0706b22852b2ec6bb2cb93e2e1ae8355140911568ad84549efb3df41fa8f8aaeaf3d741fa8f5896031b0c1778b00a4c7498c0c749b187720edc4d857558d8a4374268954caea70da47925751810e014a43ac87526a14e4e10282f3272617d2ba7cfb7258d115e2538456ae9b1b0c580d48b184d27864f0854714d92bde57b85491601309e16f8ae7184e53a2a4bcb250a822c9a995d32b0a92525a5ded46b1779404e8098b52ae9712d4573574998160d849ac8b54ae8f21cc1a54a0fae8e283c1ae8b10ae8f0d541ac8a1eae8b045c25a8fd6ae6f0474b3e95ed042a5cda16bc27d05ad5d0e0828fd72e8300c41d28fb4a6ef12bc2b9937694a7153c4a64a43948615242a88a5294872efc2a68a42a6f3150451a4d9d92f60da44cd4381a4a654e41c04ce98dd20cc262ac1fb1e4105460a88c550a721b0c7484c5582a214ea61ece91258d2f266748c3d18aa36725e2cbc50ada2f22543ca8726f22e92b95d6e32e56287a510d74113e20d6c510574186ba0d7c53f46479606141457c42eb85d6191a57ad74115e2153c57a57418a961524576573f85ea0bf408c94e8ae7b53ac17d573ba9d653a417b526b89522c2a85bd4eb216d47568ea85510a9e28524fdd26b15ea15344fd4a1989522862b49c2f505ee34fcb4956cd85be5b3293bd2771f695936b268aed0aa627eab26c5510a9e27e2516d64d145a2ef2b9cca550aa62eaab7fd6ff050d5cde1068fb2ae6b159408e8bc122d2137425b8fd6ae671a0c8e157318baa5c6ab97c0f7258d5cb62a9854715dd5cae1af8a7cae531b3c39157278aaa445a935c55124d55c9628389c0ae47338c31d57058bf65c129e4c54f0a8a2a7a985d3c92616150c55556578786595ab84d34b2e115c86a658120ae3f01240268194ae3b17549ee839b27b138de1e28e36ae370f1cb2b57199f66136ab8bc6710cde2a6ab8acf3f0a69447688e8ba70a9e2efab89c36127f9534e34094d2adef1764b7b570f859e3932b84c22d054e0a1ab83c0af0186129271bc5d5079a4a3245bc47908fa22da6f4c5470aa62e8266accd51bd2058c71b4c19a6963062b82c4cb0d895c060db90f8adff477414456f78bb62b9ab72c2a72bb95b8e1ad835d13dd5b3e2a08549177144762a4854b17312cf659e88b296df44745b7835906be299aa0dc031003e085a9f7c56f20454de62a78bbca68f12cc2ab911701ee14ea504c35d14114c6e25986c4a51b3ecc56e525d86ea0ddc062516b803e4c6a872cdd91a71425e16d830d21ca04c27e4c6bf0bbe1374573c11f15cd34161cd93d6982b161c0dc853a972f28242b98a0a971f0b8c60a834c970f115484b845a96df0d7488e4b2d8a8615245964b41a9d6065259fc479221d2cf692e93ee895315bc2544aeb8cee3f22574c54718152b9e08b803295cb0b148644ae18aa2150c5254adf8dca0aa4155916a959b0b8c1a68dd906592a3611395349513177456e4a878a9615245cb4a739e7e3b3a528c0f5065128b6b26855114a128ae1ae8d04944b15b46b98a88942703dc09049f79f665a824f2c415077d21fe1b0918a907720ecb878a24901f2dbcb728a26821f4a340878b6c8ebb106c3c04385901e5bec1c28b3f0cda284c8b886c7215a216c43f967514e64d6c68296350a7e154c2a38b39167a2cdc59d875d13ca0d8492990330cf6094ca7d941a93cb42b442c8fb922263c14b7f487f90fe27da1c2d6fb070a203c51590ad10ca1f4c1b491130d0a2174363866d0d0e2794389970293cb33e49a389e52ad628b2515ca2b06ba0da4856911310ca1a1434387d3171e51ecab582c9151927de85688591f72444c78286852ad62d02407d6fb22e20b7440796fb070a264485688591f72419434288650fa624cc4fb8b872ad62e7454449f790b23ee483286851b8e21943e991710ae65c0c1ad8a8711ef0b7460f928502965b1a407c14f26b24b1c0df927a870b5bec5748acd0cda0e144078acd13ee0d74856935b10c214fc57396e30aa61cdc3ae8adf11ee296ca1e86850d0e5c0247bc8f715d61a0c7fb911329f6)))) (q (q (ReplayFast.packedGroup 6 0x56d4583577daefa0dbc1b48b06aefb2af41b38acea6e34dc42705157a2ae1172badc37b3011194e8a8865300de39729bfd37f1e7e14dab1dd63b17a53826bbe8e08ae6b066c8bb56fb8d0e2772b1dc091015a413288cc99f06aa263a7aec14f0ab612e420d853a9617030c88c465b8bc6352cbfd4653a2a2196c32980b52ff92b4eb9a96fa95832b4c1b78ac116150eb620d83ac97873d8c1fc8f5c975b58ec1434b9b97362eb45e1546baf2e2eec2a38a4495c351ac57054cda99a0d9c1b48abe975b0ed41dc8bac97370edc1dc8b9a9f473e8cbf3517f8aaa45fab7bd6f72eb5602e4ee908f13b560164b6908f12d5270636486cb1381258e4b1896925a625929b8c6bf26e23eca77bcef704b632c24ebc9d7038e267aad7c66f2b5d59361b4964caefb0fd47054b9f8a9a2e7ab51d6a313215d9616e94e91a966012803c6c9200d2796bbe976487830f044f291c2b01307ec7b24f5b87ea3d6a7b2c57f28de3d92c03c6230cc54d1e20d9346b00b1b04bfd94e8b007095402e580188365c9abffc48708fe19a24dec9bd0aa2150c4a957fd8bc639748058692aff710548e957f98bc619a2bfbc18708b9540ea818536953319c4337866d15315cfeb9f8209041e5ceabfac2b50cd12de6a3e8b78afe70edc1dc8a90972b0edc1dc8b94af2710548cd445780d601c405480b708ad5046300864c9f1b50447c64f1185b65c84bca97929d5b193ca6d4eab9d563ab277ecf110802100c77e45c78b9a171c07297f188f6128abf7d29704221b04b0057ed89ae5542bf5c2a70efd3d7e7af83ff1ea938b671983f91c594f0627591831eed34869e08d209ef74ee496d4efb87fe0fe477d4f779ef610042018f76982700bc1ea4bc198262f02bf4c2311c995dfe8c097e0add34dacbbf93509f2b5f941e795db230204748b496e909b93dee7bd83ff1f295f9e5ba849517195f962b28567079d5f8e05881ec9877268424a89a8979330ec11b8bc8afc308bc72657df8b7a366abeec20715d5363e6cb83ff1b1d5f6e36184b515ce0beabecc4a31b355f5e6ec8322afab15fcbe9946f1f255f4e24b849313695f46ad391252ad95f3e4d589ad1a3a257abe6d1c925d15f2e4e5857313a55f261549208ad0b01441e94e1b9c365a12bccd4e92f315f1e32894daaf8b1b8428b57a3ab4e536a70dce1b2f455ef65098350af1b15fcbde493b92765e32755c40308023aaabe1cd071cb95516aa286231c955f0674b83f91d35017602e8662af7f02c496d50e5a2b618846ca5099a1324392bdecb7f1e993a3e72e8fed00ba178c8054e5d8cc6199403891509c97392c11b82391cb9392e747823b1c955eee0279720abfb013c1ea41d99fd20762405c9ab1346268440589a69e2357f478857a984ee0d4266accd512953ae6af397a91fb53ab675683ff1d715ee6300927eaf6f3b9c1fa8ee4a4ff49fc1ea537786b24ddabdacf7b0c820ffcaf38f94af6700bc00f8120af63189488757af8a2a50bc712537d893e4df491f57ada2e20b747a557aba3f6402c88757a98c4a47eabd3c039006e000abd2c0d103a149de23d85c69e2f1afc35d92769d033a0478b541187f23e6a9fdcf4907fe3cba9f8d3f127f65042bbfc4d707825dfabd1c9d709fa272abd0c2fb0d86137a7cfcf9f1e2e1a5c7ca579f8892470abcecf4907f23ceabcdc3ad29d1177e36085df0bc25e6657382f6af1b5e3479557978aa2150c527509181864242bcac2f505ee01347fc57938c5e0ca2bc8c6871ea15e3e2b793c2af1b0fd479b53e18e3a17fc3254d33a7c2084469982fc905320a43764de99bd228e2524c54b0a8a154c52449e993d2154c548545fa8be154c2a289eaa8bf279c2a38a949417517c2a985451415517e58f854714092edea2f8b490a8e2852570ca170a8e2d52520cae1176e151c5204a358a8e151451a52eba5d6338c56e572d96960eec5ab49f9ae5a27e42a289fcaec72b3c2a989f4aec3297c2a48a6293ff27fc2a38afaa5174a2cbb049df93be5d8abc5c36f1e094d86037806b26c15e160a98350a4df20d440385ed0d62131a27dc4fb24dd537e037806b051551ae2a89784a8bf154c2a28a1a979f1b0417082df0c160f0c1e58032977b2ef4a358543179d005ea96801700652f065e0945f079a537abc4c54f152d5e1e2a58b1aadff0aa4b7f57858a86286aa54c54716c9404ea549012af07082465d4ec997823f5a715ce2b19da0844764929717820f34a7442e985d20924bc0c3512a723b1a91fd6571fae48fa306c67f21ea1832bbfcc2705ed5d161e3969eacb740bcb2d9549078e5d14af1577d86ba0d6c4a1577b8dd251fab6cc565023a5b62bbcc2cb21915c0e43287d32e0553761b19048a1ab5dbc86a487590ea5372bbbc3c725895dd61638eeeaee74b7cbb8d3ed1d6a5af2bb7d35126d60f142e9576d878a53a208ac11b022a49a200bc14b2846005a82ad0552b4e494abb5c2391dc55d766f6950f05594356a6e811d21aa4d42b9bc497152d5cd61aa835b14d15bee53a8357160d4de667686810c0e1b049bc4a538aa2294ab7bc35d06b627a2a76c0d902194de6a2394eca5170d741aa89f293bf0d741ad89de8b934a2c81796f70b9128ce9bc8a329d934e3c7648c0f0d8214a24eac95513aa266a8edc0c923b5309e3618c2695bf0a9c56f43858dd20e1247bd17111ed) (q (ReplayFast.packedGroup 6 0x4d6a80ec50920bd294e1dc901c93d30b1cbee405594a601544a749619286154c4b049b193625b224f3c9e90a9e15444f350a9842242a29bfc55b26fd28ce5248a32a12f0074bc141bb8376425a737c6791cdd02e616e80b885cb17841724a358a8228d29bcc21126f1559e2f197faaaa312d4b504a5786f6295a9bdc66f26f5041ea4581068c331b9430c46af86aa1aba406c6d91019498e2b09262a29b45c4b884def8cfa37ba84bd09722993f262f08fc8a7435a749d05277a4ee563aaa2d68d246d543eb5895969dff068477f4e6f818639ba05cc06d01714b5e28292d6a2b31b648ac41238ad2048aa23c0dd2c794f1eb72832c9af31e046bc841c997700bc0898cba8d571aac67e53558d0e351a93bc06d00e214e280ec507203934be16a91331a5d488e6a884b315b947c6a879714a1133ad4092503b819e4222767c6710cde29d2740c57b0832499a2e6d2770b9910c66a384310d0a559a08ac6bf022a57b25e9c5650036046c5e942e585ca4f1a614d4351851210e430873710b61fa44214a478ce219bc52e428789261ba498782b9051a0a1c03995a7086e4d547264a27944e140452346ad882e36c42ac878125b6122406086ac9a6709346f74d15ab0e012c69a4c558aa610d2608d82913f126ee20b8db125b65abc23e81ec9087210c68a84071d01176637489bb1a66315481d82db288e33b42ec8c0f18224de45d8864f0dca3b3c8f992232d7940ee4dd8c5505b634cca238ced0bb2303c3748bb123e240ec37291f2a3e30b6ca238ced0bb230442b3808b27da613cb5e977103220a948f382d51d9e0ab40568bfe9d031a146ca4d33a352175c37489bb29aa013c3408ced1d0234cc2e49835305534cea6a8d332aa21b94c294e818dd226ec3279600937746a43748e81137640ec8b885d9252a0b74a5186e521ba53ac11391f08bb31b042ec85db2e793a0662a8e810dca5dec4dd9851252926eebbd89bb18aa3a0416786e90dca5dec33c8d490a2a4394aa25441a6965102740d77b0dd20b3c3278515285e3a02c11c2cf0c9e3932bbdcc5520760b6cbe6503b8dd240eab21cbb714164ff4a2f4a0bb046282a62ad77b0dd23152460c50711813156a51837b0662610428a942f18a957aeb2195eab0ab030c9dc552faa5e3982a2bc0ad28ad58ee9309845264d50dea1b8bd3009258ea9d2c0b3015202d405b93a51c9949a69348f4aacdb02a405a82d52cd9614e33f85d52f76182ac28c5d72f7646a2aebc06f00d602a405a95d6b09f19fc327860692cb25944b74cd7a1ae335ac26c63329c542868508d370b994f1695f93c50cc943ee1ae90faafa75f4c94a56c58bba5b12540c2cb150151961ad9464b0970b1c134583f8ce260fab65c2dd06a254e4b6554379e7a50da3cac55b029a1e52c24c54b0a922a42c23c091268a611a16bc04905ad2e963378ba4b08f0124b3e584597625dbcb4e969f05da5c12b74c6cb19f1191e3238e40adb30cc4b7496d88c8f191c67e43058daa0b641824a81858e2a0251dd845149e151451d58458aa6151c5d158438d7e37e43054d33866234cab02c22f1aae58129a4c36326915e6629482f504125e623dcc1c70f716106b1f83cd23515f4633c822f2fa2339a4b2c96909fe259275bc3dd1d6d5f0e69f97c2b07f0b1c988583d952a15ac549583b99c65572783c0af094d2136338884c9df73bec7835839849a5e02b67c2fb0cf6159c36186bd0d820b84bb290bf010e105c5e9522d9e760fd47974799a0da1e640c84b9b8aba5b3c9164b9197362e42614d80301863dea1d6c3ad0065223644c888d18522272c1bd5e70c8160d61258bacafbf1574bef84e2b0673a0c76185cca67b4e3c08f933cb063198c33285e3083960bea658032b05b0b7494a9285030234d2be9d587008e34d261dd7d318755fc6c1391332fe23b32c15c3c515cd60a65058faf176d244e86e8912b04f4c1c0609198b04b011c09049f7823e27dc57357d7afae0d321d6cf3f0759608e1b38bb6970339740379151170200ca7adc117023e00cc86e8f5ab03f35449549347a68e2b9a419d08f2b2220cab67d1331d994cf66a8981ea00f4cf42a1854f17411aae3559006ad1f122496d4a718cda29c267fd4ff22f23eba538c67114e1191e36886d50c8d2c3e16c836319fd1df60cc80f3027e1df45e54b09961e15245844b278a9e2c9a5e8d6cf177f2f442a18bbe878345c408f8ae70cf60f02588c6710cda29f256ccad92bea2c443398b06acf759ecb475179847e04e48bc58218ce619d453a581fa2a24c6ac0ed80d135d2b261ad82c9287a4324a3d86871591606e2b498198d0a46fa61ec14f187a49eac0bd2e5258e06ec1a6484d86b621320c1ce9103064b1a7c7c71b1f1e1372816c3af0e712b2e33d8567015a0204816845b082e426a39cd129299a2b0439c8aca8c5718ac91b564dac9a4752c0ac4d72fcd45b695f916d0cc13d8e7ac83ff1ec5604e249945cb02312142e2562f9fb619028a1d1290a8e450c1b4836f2c5d603e68d85a9087614d2c06c9db0772270a4ebc9d712b1525626e86bb292960262b19160affb388c1ff8e2ead93268cb6489aaafcf5eccafe4ecd9d9a075c2e646538bca194ab8ccbf90d593d6e08f97189ea73d4c2008f5a9ea73d4c1fd8f54aedb19c4336896a879b0f34bb6562d8bba58b498e8666af2f) (ReplayFast.packedGroup 6 0x177463a872c86731b9c85688591f720ce4945864906ba0d545cb8dc68c930ce494587350dce191c14386491a8a1d6c50483590ae6286a324d0ad10b23ee437485e706de2c3439c868515550ce639a86e7215a21647dc86cf0c8e177414386e90bce277c19c8649132e4192324cb0d0c9228024efc7350dce42b442d86e90c8e0a1c2f389df13ea444c4cbc6850e7300d4b1095a7180d1cd637386cf0c8e177414385e716de1ce419c8a7126b6450c4f08d450e6a1d6a39ccb6f0dce42b443287d310b6277c4fa90488dcf191c2ee86e9050e179c6d889970d0a12cc88994cd0e720ee4b5d46498cda4db2323c6e9050e19ec32386490e523fdc37382dd24aa09345138b0b22e6199415484430eb11b9e32382870dd219243948ff70a7e545c36786ed10b23ee450886e7141a19b472246e78c920a1c32386e90e52545c7fb853f14221b3c37688591f72218441f86e71591284694596fc8c93191c37482870c920b745058f888c931b3c37688591f72218441f8a650c921b9c1ae835512662842373cab92ca63c141ac8b128c93299414386470dce1ba41bd85e70c922c1c564c6cf0dda218441f828715722b64889866d0d0e52a467e4ab9959e57a2532c2870c8e1b9c374837b0d9e1bb442d85e70c92277cb7c89f5a51644a41b38b8493bf1b2456a8ab913ea19b490e46e79f8e1ba433d86ad0d7e179493e85691fce16ac6a29027303e40b2323c6e90d9e1bb4430883f050e1b9c39491610a7e277c7c582870dd21b9c39491610a7e6024336864693bf277cb7e46e78dd2179c3738cc115b61ba42f3864906f62c1c5b78adb0dce1b3c37688650fa621647dc88610e6e5bf48a18ac91e0a2992583c3312ea52b6e37386e90d9e1bb442d88350bce19241438b1115b633045834f8b959e2882583c2cf0dda21647dc8b6f06f633f48a18b07058e3be2373c2870cf61ba42af89bb0d7e49f42b48d452972178c1f785cf0d9e1bb442c8fb910b620d42f38649070a1b9c6e389df2dfa1c3c2f683af204e16a432046e786c20a1c33d86e90abe26ec35f959f25ca1b9cabf86cf0dda216c41a85e70c922b6c198961a941b4a2c1ae8355183a0da4aa38a0c9f1360e4a404cc1ad9631d61989636982331d43098cc095b72b6c6b18a58811309344448d352ace01ac044940723662c2ca234ad98daa1bb442c8fb914022b64b294b85958619b4367936c960f299cae68ad98bba0ce2560d0653036371a555d3df1582444a513c24d070127fe342956a93cf27fc2a689e69417093492a96ab2b2d27e64fc85410a8e27b24fccaab0a9a27aa4f3c54113f9279625989979b6249f43428996867342b442d87bb06fa57d4342823f25ed0a1e143867d0bce279c02a820513ca1b3c4fc90ad10b621643dd8fb90cda3f34359918b10fe08fc7c583392bd61aaa143c5e713ca5d6402a82050bce2a644f389e5050e1aaa503c24d2ad61a441c0487f8cfa0b7492b824d10fd279e4f28055040a279c33e86cf215a27e4505885b10b2444c3dd8fb90d0a19b4503924f1f9a37a48c5956b047e3042505c05513ce0824107855513ca19f437489f922263514342856917020b84af79480940f015410286cf26b63f347c585cf136923061dc88c093f3083c1b090a92ef9279e02a820515322794bac86ab0a7e1b3c856885b106a279c5038bb728be27e41b48734940f08142fa83af28361ba474084b327260f9c1c28a058ca248b24f3d1d513ce593439a49e580aa19cc10290ad10b620d42fa83b7070926d616e824d250a35e4a9c802f02ad2586a89963705ba5e0202ac5d900aa26dc4aac9550bb2015450797d32e55255602a85d9098e154c4aa44c78cde4d6a02ac0552ebe5f4c4f244278da613ea05ec3bb098d015605e80550cda4d6c143c94d0a9a26d202ac055084e5f4c336828705b602f42ec86e9215a4d6c42d88350f5628144b096cb294a517a4b0d295023e4e3c8b8900d05b6281a213c0550aba02f4213866d00aa0a1c16d80bd26b6151c4b085290cfa1c7417d8bad2cd6092c9a389b292c342b442d87ab106a4d6c5028981217205bc9c58960940b2edc53a82071ac617bc56c8b4e884f28545838a0480ab19b402a935a817b109c82f80bd084e5f4c2a28553050e1764856885b0f56282cb6589eb047e412a505d295023e4e3cbe99171201a0b6c3748a0789664cf49758313304502f62a28553050e0b6c05e867d0a520bec9c78bad2bae092cbed934725d6289c5058f89149902f685688650fa6216c41a855305b619ccb218a07017a17d42f685cf26361b9410389f0940f0ebc1db8d5109664a6c9a38b852235109e50397d320be47544f386cf040e0b14339930f084e4c5a503d05f0aa6153c8ea8a07160f42b4ac7886495b3173c372931a93e71a14b1049778aa61aaa143c977050e5d64be98f8a850f1ba4a3f897713e62dbc33e86d50dda216c3f487130e22176414396ba959f1a1c9ab49f393be5f4c945497793e62b3cada8976959f27cc3748acf215a2b6442c91d5176e51fcbcb4ad993e62b3c2ec90ad26b6216cc1087bb2fa62c1c56c837d2b2a08fc3429621169d27ce82f85532b0e27ccadac6d52e061bb24f9c6e9215a51fc43289f32b1f1f4cbbc55878dd2561c36a905f0aa647545db86ed28fe2164ada8a00ab0f19ccbb1935a976b08fc5da505f8ce6))) (q (ReplayFast.packedGroup 6 0xf3419886792596175c2fb969d02862f046a48215041a0bb461487190dee0d4c86e86c5002e0414c0180bf280130a66a482152d3a19e49659281113e4fa424f857f27822dfc61d8f92978319e42eb87010c02227c9f49295185128368868f828bef0f34b4e814306620bcc2fb9379178117de02782ef0df61c0444f91f2879b050c19885f70e0a1c0c50697ef028617dc19887030dfa1c1416783cd0a262f0410a82ed1f8a47ca5e0c2cf19a90f361e684cb2e0a55fa506c4d72fda3f1428945f782860cc42eb86792fa217dc10896010df61c0495e8a0d17824a5c75f813d05163ad4a0482d51d6e487e056921e9d7f114495997be941b1364bdd45f7afa219e42eb8143295e0cc416785f7042a083430082ed05e6542c50681db1d7e600c0578d97011a4b6a75fd28103b60b3cc0b92b1247e0bac2bf946f1d7d4ac69c4849f27824b6a506c6790bae1c9c7e2966725623dec5068d951cde5b6ca5485c4aa170b3cbe883c72ac64e2424f81db09d64b6e690894a8bef0b3cbe885d702860cc46a486fb0e024b6c2fb950b2b0b4a04725550ba52a19e42eb82fb0d860b7c85f98031f8a599cc2a52db879a0f1cbaa82fa99ab439cbf045f7809e1bec2fb972082870cc466a81432d3e56146078331059e175c33c91d123524b2c37d8701042a083417692811e961b1444f857f25b6127c585910d2b1e2dfca7b899082870cc40a18cd58e0a47420a1d1a9042a0834176833119aa563caf386410df61c042fc85ff0d8a3d2c38e95672e9e02b40a14cd5ab0a46a410a820d2b0e0bb460783310bae19e48e886fb0e021b147a5871d19aa0dec55d9803015e02fc881808d1f6e3a4662e894a99ab5d3c05f80ad01823a44349808d25b6157c39a81db25022dfc0828cd4a5b7542c96d558f9eee1d4437d8e52ab0f3ecc26f557faafe3932ab3c37b2a8707ec7a94fc58cfe3f123dcc9a712961ee409d897eaa0b51744af54e5928651744a44c0fa52e08443608c0e9d6f4a54a69828b17920ae411f8945129241044a3495792ae3adc4a847b992ea26a44c8897f0f72252a64dcc9d07ea326aa5fc47508e63ce2796c9ab1e5a26b2a5dc4932e6d350e3498d42a95311f43494f438d763d0a898c4892261520674b84711d3d41ae938906b0511517e2ea86e505b619149f99447268e47a438b8f8925da1f9aa23c6450e1138ce7198e3f0d2e381aa21cb75285728bc54782c515d54fb610891e8a6db1b8c16d9037182e08348f4502185b61b8c17c9037022e417c8f44e7985163ad41464d97815e030c25384ea99a34d2ca82834a8c1733446cb45db8d02176c105860a89ff39e463784ff0d2a40829abc1ad2a352fce2498bf31a6e2f6488d445588aa3bea9a3c6e30e4e1c226b3c6e31acd4cf633f85d713754b562ac8417222d4ae65fa92b8a53b175c6d8528b8ade475290ec9e105924c2a8eac59b25aa3dc28d5d44323a1455e3439024983307c460c51438bba3644c0343c387860f2ca724e8fa8123a3a3aec5e30eba60e288dc5532c2942e63288e5ea05b15342a0813e9acf1c9c6b34f73a18a08247a54aa1844e3dca17cc2db05f240dc60b820923d10a96b5e93ed075e0a948f38dec9097122c4254a35946a2a842a889ec85f30b6c825902d05f234fc82fd50920a24d0419380bf0261412e16d91e9206e046408991352a1140b68858c17982e5414528ca512a11305e1938325182e48127c5d157093d39f62bf946f187639f27c4c02d003600bc9468512979b4814ad14725979a1c925e3c57f178e127c7d18e1b0a2e3e4a7b9c6e31e871afc361960c9e5b26944d48c758d9219b463a43c9aaa2535c1e4811b09c53ace8c783d309bd3916249884a98eb1b743438c7486e701241b94d63a2b650ac22e4cc1892e52fa63ac56f2209301ec2497891541155e2ab8c06949349f46d8872d2b3e2fe40dc83b0946729245194c078966540a5cfc67b24fa105c5064a358a9246aa519ca33146a2e7a5cbcd631339278675989e0970b092c4cb4249849248d25aac08517a50c5e37282db2c9e5e5407d9239064e188c314861d062d2c4e33e8f35246d2c46b2f861d05412c1eb1086670d1e542a56dc49f0bce0f3c4d88c3b1ee52b661dc83b716892b2633e9665160a5b12555c0c3056e3d0a504c54f16ad1ce6419911c882b19ec14385670dd2179c5048aab011659b44fa84150ca23fa496f81912e3e03dc8a89651271a1ce4bd14415acda0ab420a83312e7d2aae55582870dd25b62555c2cf15561ba42f383310ca25dd4a5d4ab98ace021c7964aab850e1ba4b6c86e906622aac37485e70ca23d3a555ca090cf60a1c55c8aab0b7e3f4a55cca090cf62ae41434aab8dd20cc450482870bce0e143288aab2f3a4fec0439108957316ec7e94aab8cf6159c7fe845f245e1054afe4a718cf63ff433091d301020ec2532cf5d0cb5284635f9151029a567a506d68f0cc1282633d82870dd2217a500c415006527d6045867b0ace5dc4b5e93ed25be0644123824b23ce03dc16a9373275e117a4f0cb550a822d5a324c6e70d7e19224efc67b0ace550ca5b84152e7d265e2ad94bd24ed1d6e7d996a88e730bcc9f6473591524bdc12980328dcf105c94e46498ace105c6d8873b02a25ab2323d18b0bdd0b6616c834086731afcb7542878dd20a1c2f3864706720b745038cc10dd2) (q (ReplayFast.packedGroup 6 0x550a446d7b311192b8e6908a0313222dec55d97b3021e2b8c38e866b2a9d2b8e370888d8aaa3ffcb534017802e2234b3182f326be4e945718016911b005c0599171016a0de40138133005208bc05481d716022232697d35f27492c061798017016a02a416a93a515c758fc3254019815202cc0eb80b506f2009c099801902422232514cb7f1352252c4ba91bb13211ee64d4894b134625d44c889a506d23daa37ece2307ea38a22f5ca030f71136688b975a879b2dfc73682371d4d0ba627c82c5287635c47788ae2811317ac7ec4017802e0cc4325808905d252bc1e6805105e60f24a0d927f042e5f3c0fb8b012fca136435d8eb287930bb4028820907921c0c37e8fd52dc10f26bf28f9507923f5437b91a2879b022400b83cd05d121e60ca9357032513662758707222a1c9c5068194879b5f9419883cd05f6356475b97731f2a1c0c1eb43cdafca192c19882ef023a42941e790e70dee1c74117887885d3022400b864b06620f3417682f309b20ba438186fd1ca6366c4ab8945a59616f44a28283245d255e8db849e928b4b2c2de922f089e57da26cc089002e251419895ab135626a44d6978f13490f3632583312cfa0f344ab872709b24a5417d8d591ece46741f695e7018638f49cf44d98662192cb3e83cd12ae4b2c17784d905d21bf47298d9b145208c40578cd581861442514c64b1b363afc7b34957a502144cbda44d9879a192c19882ef05d21bf47298eb72b4e4d3c11792351e590f36b3e864b06625f3c26c929507991366be7967d0c960cc417795ab2502144cc168956879b56ac94085131851022600b864b06620224a578a2909b2014417683cd079e49fc8d186830dee1bf438e844709d50f3626c808900a2355c00b82f3145252bc32583312ac60f341048fb31a5e13ac8c7849e879b0cc4179956300a20b3c10b81f7079a2c0638186fd099637ea1e6c4eb255251841e644d9802e28a4044864b0662136458083cf21ce08bc72682cf18264a042898ec098271c9c7e34bc18036304a580c64b0662558c17d8b011ab2127c61d93e689b352bc32583312fce605426c84eb28c233546e58bc11b2e127c8f3844905192f0632587272e662f026e5d4af0c966054bf384d9059e372c6cb97e89b970b3ca57864b09d64aac224977e99ab076cb6d8fe90892209a514c089002e0cc451483cf19aa014494982ed24fe437434186f70e3a3f1c29f8dca99ab5f9c1e7864b21ce4a54117837b1c9a0b3cac182fb0d861b04a048b9f1bde3fbcac094f31d2128a604480170c960cc451482f300a2558cbe782091f663354697c70309a60f5a66ad2a9231e203c6e54a29802e192c1988cd52ac60bec5808a291b953356044833105de013c08b84d909a22514b5486f707ad251600b97ce8113005c19880890e061bf466a8e8305e60bb47298d2f0a26192c6cd8d1b0b6a16f46ab8f671ef6113413f89449ef7355c32582cf1ef6494c81f89449ef70b3c58594b30946113c4a24d2f86621c0c5bd85131a5e5f3a7b4c3ab08393b0e1a582a907013a4655d8e909d07005c0448cd51d864a5428983310dfa1c0c3258e831ed23adc6ac8e531ecd3da694a864b1f8e3d9c1f683eb018602c400f82d5011e04f27b3c37b1e5b07ecbab4e839d0608bc01890972f9d3b0e28983310dfa1c0c32582ef2216394c1178e831b3616d41eb8eb69d7f393413a91e705520d2a75bc64b2e1d3a0e289864b16f65c3c697cfc71a5d38f67f78e4c99ab0cc404486fd0e06005c325850f19aa0bcc6ab82ed2536394c71e8d9b093e470cb99844f2b060f3271ed29b0afe192c5bf8e8306f638f2741d7cf2e665b0c38d824d144e495c05796fe99ab0cc4044850f002e335494d92950c962eb417d86c30d822c04270849f0e36366c95f93230cc12eb61bd857f175938f655d8f6899ab0cc404486fd05de047c26681172d5121e6ac18e4c8113005c32583310112335417684e305d221e4393883b1b973cb44a5835d132121e6198864b19aa0bb417484e32f9e372c94088792a2e15fc5bf8f9c90f30cc432584e310762dec43c4dcb9f8e2dec697c10f10f3252c4ba89ad132256bc43c4d218abe4582271c4df09c61aec38c870699ab192c19892952f420bec35e87070e4e4a041bd8b8b83f63d9a4abcc2905d360dcac74089802e192c19882f312ae0ba4bd983eb0c822e2c39380889717192cbd983eb0c822e2c044d28118520224be94c2986f62aec7b34b8b8c961c1c35c8fc7171630a438d855519aa0a340238ec31b96023a66ad4091a5d21e61ae887898533f1c32598331783171cad94b8b9d06440c33e96671a5e0a32174c01712ae0bbc3258331258a2e2c38c87270dee3d6c2bf8e5305d219041bd8bad95762dfc7b44b8ba58a047c4ab82f305de192c19887072e661aec96784db03b615fc24f871b2b1e2eb45bf95a71c7a275468693c31715255e17982ef0c960cc45e092c512ae1aec72990290c822dfc2fb4bc1859e192c88597e092af0bbc96792c509b6158c519849f2b1e59d479649459a42255c4a245f792be25d4a1d8990879b076c6908943128a25240a1d46f2875005e0a18331079a005c38287030dfa4de444f9845059e50d480d822f06a6393200bc3cd02860cc4b4e85d70cf25f449659281002e08449bc89f51f9e1c0412393e91ef602c416a8e4a802f) (ReplayFast.packedGroup 6 0x15fca37837b03f65d6c52b8ef71da5080e95486e12bc6137c24f8c3b0ea2443c0608485161651bcba781fb1ec105d602983310e02005c00c82ed0f724a0432286e1040634fca0d929302ea0ba459f818d2ace4b1c819815685d31d448ad86210069080e94086450dc2083c8d181752a2e281cbad417583b6127c56d89d52ff9014e1988701002e191400c801500a64aa49d99085096a1574028871d07a611245cd410f9db20fd476a405386621c0400b864500320bb410286e102ea281ca0d929300a62c2ca59910f1a42043a0eac2c528c9043e25187511d9a043c2aa823f2d95014ea0d92931a7e081469c9253047e3484087805303aa56ec3ec84f92331043e54c8b7b2cea043c4c887150f6221044af41d58ea217146c9900e82eb0cc438080170c8a006417686e10406506c9498d2102e902260ea848b0111080e1988701002e191400c82ed0dc2083c60991a302eb0ba40ba8053adb6014c41385ea82eb0dec0fd8f53221e2cfcc084053adb616e488787508033005419880170dc24a5400c87070e321c9c17d86c305c218fc26e915b2502136200cc01905020cc438080170c8a005494a830702ea4a0402981fb059e195a0bad29525523e3c8e1857f093e05560fd946f18763d82029c1db250207ec7b28e192a2e2b6c4ea401985020054ae582e10d860cc438080170c8a4a5437080190c52583c3bf80af017e030c881815503f6014c2af8c132e1a1c74245844f0405014e1e782e909461d4200cc33105020054ae5929500320b8416f86c10d861c0400b86450dc20bbc0ba83cd0e3619ec85097f1079e014cc008032879b1c7485f855f22b60f3cab3417595760ba42af817485df572c17086c10c8a4a543708c13079e0ba417795bb0cfa594409e80df15910bbe361875122b61884b9397f10e365b12174cb7b1322043cad7897512964d244bf4281802a0bea0eacabb03a9080e62e94e483ab54144c8417593220224245950481130ba42e140158662005c17782f3011205d4382870302320474370820305021b14ba08f090a2607547ff91e506f6005459f8f2c802b00546cd41d58dc2080cad392cb023247940ea83cd2b5619ec4af92b502550f36370820323ca047414086c52e823ffc1e68015a2b6443c242801524364e7a1e6c6e105023db47da82b5005256ac9df93a705d315a42fb42818d7e431405a877e83ab4d7cac197eb054e0a0416a80b103aa039417493a68407060c2e390c483071b14ba093d882eb022408e82f305de0cc400b86e103061c1c38b87190e4e5074a019281214a4314362974127b247940ba8c2883070cc400b808922aa0bcc17786450e02060c10183cd0c521b8408e90a523ca559a1e6c203023a1914ac2856122c21b8408e90a50ac20f342f5c7512de6170a101c11d0406569c89286290c3a17ac94091e510772aec1bd86579dea08ec73545eb8dc21b142b091610ac217ac334852d255917ae2b095a90b8605ec296952b2a89080e08e95850ac245843708203079b2cfc2b092cb02321b84ad592b50bba1b14321868f0cae1a44983882707020ba66878cde8407158496586e12b52170c0bd81870ad254ac17480310bc2080c898865728990ba61bd8abb1c960464089811d0dc25eac174813d12bd060e044811d0662005c37082ef0c8a429438082cf22463f5488781832b8a1d420c1c089002e0bcc9af90c506620b3c08e86e105de191485281190226060cad391252c41060e3709123221e4d7c167914f21e202b4a59982d298a56ac1d68abb0b0a0f32044d15505e6005c198808922e2060a2e3d35f1c99060e01480b5045602cc1bc80a92bae0b5472686451132227445f8d5d1125022617982ef0662005c37080890e0a060c9c7811f307515ee68d8275859e479c0728cd48307060cbd996cd0dc2393411582b501860f9c9de4183af665b3437090b50bba4f62044c2ef0662005c37080890e0e1c6439381831f923d6c362931b006213449ec95a72f0205d45d6418385e6005c19886e10e0e1c5ca0e872705de5ecc85287b902eb58bc7bb40898662005c17982ef0dc21c04044938f023e338c362931b2e9605d40c182753012127a13ac6e1271e047c671931b0d8a5d2c26891cd04ea1d4477e86291d56602411a8e7c84eb3ba413a87510c524f4a0c1c331002e0bbc179870101121b849c7811f19c6602436284cf26365fc20bac1750bd6094cbc04175899e6024bf8408986621c0400b864505e60bbc37096cd2f664294044817525021ee441d8ee91c96569c97a925282eb0cc400b82ef05e61c040448175011219143708d21214a5ecc0c195bb258e03dc3ec982709f3364cb5341838ea2060c314861b07ce44c4c13417585e60cc4380801705de1b840ba8d21091656ec96380f71d8e1f64b3398270cd615a47fa8d930b8e1b1430e8e4b09f24adc4ba417586621c04177818322c20bbc00b83310c8a060cad4952b02720bccb66910304560704380871d0cd62dec084810f0af6392c27c81751295060e2aa81830b8a3af4a95457b86621c04177857b238a171a2bdc55503065e0475a85c48113191437090a52f6615ec940808910763f6cab3483b8ea218a41f391231c95022694081db1576280c5bd883b06f6386473589911eaa275411d80888af719143708ae31a424294bd9837b111a5fc4c13857b07ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116a521c32f137628b451a8317289d28d65218c29146a56fc5d995c91a1130a668e8a42976728c45058a3e937714fc51f8a31176626ec1e1832f18510f0e33f86e30fce17541e583c30d8a3d2c673944a985356fc1658a430d0e3d448808eee937714fc518867f0e3a56fc37186450dfe1c045218d0906c2572417189bb1ad10be6371832f05f1309637085148e0f1b8438349d59b0e275260fc2111289305e338945497a70d848d9434f869e36225e4c565023a5b0a5dacc1f05ba052c72897a91975191e41a8fb90c8d2eb638c871700fe589cb4b4b9b89664b5219dc56d02760cea4f4c6c913d12e2e0a9923e944f289c92b82b711ed2e0e21c8fdd044a127c8c083cf2b5a4ebc9614b7b81a245da58cd1af16092c0630083ce87030b741c04ae385ba3b0a311c623056a4d0227fc56f09fd2b6e2b7914924f12b26298959895770e5c2128fe5290a01ea559c4cb07a92a2603391c694e3146c2bf41ed8cf607b252bc6e127e528a633894508a4f12bc9ef86850e3e365420385269407569cab649d58bae3c2c505824d24b61e04bc991b3280e58c49429539140e3edc54449c1a8ea0054b6b49bba7e64faa4a4c6e1288d251634085d71b0e09348d48d330e5a345245fc2db0dc64034a89820d28be305a44cd56922b9223610885d890770dec749482785c65104566480d86c2557a405c7d320911f6633a94508f730b6c37285d50c8a0cbc8f49447041a085497487171e9618146c0944e8e771b9471b82e323e51b9e33e96212b4e5b12334d0811ef1195e19785dd0dca40dc3f78b1323c20134c17463f87f217aa31ac2cb058e29f2319cc7f07f2320a304c367163117de109820b006517aebd3805e8b8f2e0c5c68b43163215bc9da45c38d721b049e3953c8b731b1480281032b1113e615a95dd0c66188c184863e89e701a4235908689c71c5c61244df865e005226cc717059e43ac439828a897b2acc0e38a7c82a3054432444718ab219ec35689ba88771acc5da918a885f1b2c8a341518ab619ec20b86e70e76054435f8fe714e10f368cd8e6f26390f263659274868b1b2433b88350f561fd49c1842f04dd0bbe11f930885db08444fa4283abee0a0c7f342e9ac6e4c7a140c049089a085a13fc621264508de066969883e3118c210887683070d1497741558faa30d209ec76b0fba13b423895e10435022601e805f2c4a03446fb4053858e0b2c4ae401985960b1c53b4017848e0a2a00ac331002e1b8400a80192cc60224c2285d50c8a014c176815503061b1438c872720a65d0ca0040538c8a014a044c01506620064b318017011204f411b929503e108de09e96630dc20bb411b80510792085c89a81f7030508deaf684e30d7e1c0c0aa41f1a4c259f49c782df0c7e0e6c90b803322b6499c0258bd2827b1c0438291692932511425a8051236e0f4a044c331002e1b8409e82ed262a02240f890550bba060a0f8c331002e1b8409e82ed262a022411b8513040607c211bc37b0662005c370813d05da4c54044801500321c9c3838945046e07ec7b1423795764b2c0ba837b1df20b2c4c8408986621c143808017027a0bb400a80192cc602241028237284a4a048db849f2faa4a044054237a596158482a86e1046e2c2ca599423221e031415b85dd229d08de9ac92531a7209e40a5941b097a5a9a044c6e101124a040f8837b03f63d7c59f8f5283e32dec4d4897f12ea26944d189ab132215241aa866d101902262b0837b011217ac59f954281131584044417584fe0b3a09ec0190662005c00a929505f604f40ba851305f618fc8ad82fb0d821b0c37095ab059e3934ad397f50efd05d619886e10e0e0c1c3939281171504f600c83310e021c1409e97e522c23e5209ec3310e0a1c0400a801905f60b7c94a8175027a4a040f88281060e08da140c479093e3e0c7e9844f09a908de7af967b158e53341dc8cc0827b005400c929505f6005c19887010e0a4b2c09e81750c4218a416f86c12cc608dc7ea96ce846f456c33e8669059e095405780c309463bf411c8eaa82eb0cc43828701002a006417d82df0d821b0c94a966302ea4a040f88751093e5d447e9843b2f3507c655d883b060e39ac85a82371d4905d619887050e02005400c82fb252a04f41839542827b15841988089ab56022200cc33100321c1400b8703027a17740aac2ed0dc237ec0c18f171ad6030c887413d827a0cc400c8705002a005c37082fb0d861b0431f81550736490c9ec80c30efd05563619563252a4a6c2db849f06f615fc0aa413d8502006400b83310e0a18fc16f86c1027a456c1678e4d2b4e5fd4115413d866200642898c13002e1b8400a87050e06014c14083d702ea4a5417085130d8618fc8ad97272b021c6c29f915b2dea48dc1f38635003e04f4b1c8e4c827b4a5409e82b9179244a44e0975f2b5e3f644a4417585be440c1158e3c80a71b84304971d21ce08ac15a80c324863de200cc0150662005c370801905da014c383871902ea525427184dd03e2014478b84b72f5505d619880170dc2014c38387270e321c5c00c82ed002a05d43dc931504073ddc59f864082eb0bb437097ef0fce13cc10a91f322b6443c59f97e280a700641768331002e0054380805302ea4aa451492a90c8a1b84101805121ba0f4c75997332386560c25b8d0708a61124b65815b03b6) (ReplayFast.packedGroup 6 0x1c4c4f08a31177a0d8c36d82c52082104e60693e4879b046417f837b079a27845188363082653fc09c8119085e278436d85e70cf608bc12b845b0a7e1c4c1628207059e4f9472b86851e7a5f0a209c9e1023208bc3dd87cb17390f3608c842f060b0c1420b867b0e260dbc4fd8685237e19942b4823f207a431cafa4305823210bc1178b0913762e7208cc42f045e095c22d811926561924323841305920b3c1e68af7040e10ec182867b082e58b41bd83671cad0f3622d853f0232500c217822f04ae4cac324867f113e217c53283cd0e02174a21dc22f08260464164842f26561c3c38993190ba220d469d884900e619ec20b96d30d45104e08c8738860b046457c854916050466217845b08260c1442f843b1462116c8dc842f065e513c08c811322a21cd434288bf13c208bc3898bbd2c6e1f64929885106c2202a21dc30513c210bc117825708b614fc387833315ca0d9c32d87cb0f9220d43dd8fb90876500c42f832f23c2174c10285ef1779104e29f845b085e393c209867b0bb50f361e68d488bb7181c42f43c38c8a0f0a217c42f0bb62ea411782c52512116c3e68af5215a21943e9960721920d843be47cd8bb62ea4367842f045e0b1438987cd28f5176e117842f058a4a24389886f040a081c54391e115ea176c1c587cf0e6e35243228a290d0e4472437c22f085e0b14944825708b614fc38787130f2a500c3038af50bb60e2c0ea87cb047e1eac3dd826f00e64a9451f94ff0272064c167837b1cae0bcc77146078dc60cbc16d91e9206e0134303484b85c6053c459835106c208fc0ea47b58dbe0da434393e48efb22cc51f43cd882e0f32323cabf0a922b12182c67b251108be22d822f0c8e1ed45d49289060a1df441bc8b306c235142b493b68efb08bc32387b5147e10bc1b3867d25122ea422d8713215a351488988650ad21a143e987ef0716265c15c8085041e0a32182c7b52512146c217822f1752191c22d815f0e262bd436a86ed10b621643dd87b3069e28fc1b183051f5e53fcab0877d24c90d3e0a7824d069d1ed611786470d06217c22d4647845e191c22d930b180e1924516952106ce1ed42b4981922251ed6117864708b64c2c6038649145a54841b38d448c8f2a8c2a48ab4845f08bca9087b52ec21c4c22d8647180e1924516836320921f2c3dd8cfe8f6b191c22d853f0dc6500c8f0944f05b60cbc08c81130c0f417c2f6c32f05b64bac5508a728827053425d959e845f191c29f845b045e393c1768413229a181c2f688370a921ed4594483785da1ed459945ed8c0e116c117853f1c9e104c8a6870f0bda116c58487b58116532434189f513f6083c10486851701181e22d822f0a7e393c20982ed15ee181c39ccad10a922b5a303c45b045e1c3c2f6c2cb011627d420b8e47040a0ab41d7884a8827022ca6486e323c20b6c197820925da5cfc20994b6854b17bc2f682050549176e22d836106c64d6451f442faa3a28245a5422f88b61ce45438681106e2bd411787e7223a087c3da8d87146908be41b8af50e722a1c2ed853f08b64af47278607085e21bc00f839f21ba0e748f886f30dc21bdc81a853b25ca08bcb0d442f8db6116c389814d297a15a49428a35085d181e39c8a870a7e116c95e9431093e181c437c86f07a1181e360839b0422181a41bc739150e14fc22d8e4f05b620da303c6810c0e1c0437f8d0290df1a04042821314d520de37185db257a1a0441b814d10de49a40428a6ba3520a2c146804f2111176ea1a85da90df082c1099268906f1b8c41b820b1e7a175c7a548378dc620dc8f991a8906f420c8d44739906e1b8c29f8e4f08b6478416d832f10de081439c4a3f947e2c9c5904a3f8a925e1a437c6e323c2513c16d804d1ee520de22d871315ea1b6c8a68a35106e15a4217d4c32a3a1c3c3898b4b085e2d5a41bcaf508b6453451a837b0bce20dca18849f079e3d847ab8497172920de57a845b229a28d441b911d0db614fc727870f147e081453588810e6e52f44f9886f1d6a09cc1258b41003e49da535c53f1c9e116c39186850cfa17744f987ef2c42198475a827308362d0251fcaf508b6453451a8837223a1b8436d853f1c9e19f41eb85dd147e220439186852c421984521d5a708365a94380973e947f1c3c41c87370bea28fc5ca8b78947f1c3c2a4854b0b1a49b45a248378db6116c34388371e0a0d849ac8a3586de0da458449f38cfa0a348b2808517091e660de92068c8f4c2c4f087990c8e0d841b4955f2655191e22d928905da2ef404586830e1e1c4c69a824d0eb2081415c838b0f96191c3e447998a7e116c98592890d061c7404589e10e1e1c4c518836713e615242a082cb209234243e78bb90e6e1a6c34289f50f3258824f9c9e1261628c422d928906ce14fc341871d011627d41658d090f322efc4f98a348f33091c3cc931f1dc61c0477c4a35a616278422d928914620d9c1768bbd01161a0c145938d040a423c5df85dd28120ae422d928905da2ef48f38ded075e3492518cb2d292d28b6535854914dd27ee36d871306de1c8c43e87bb2bea45e4851445bab7e116c4fd8369147e28c4389904913771f247dc8ac0879710442eb872d049639cc1e58f3e88b7116c5188a3f0e5240ca22dca432b7e0b2c4dd8a2d0dc628c451f853f065e28d43848eef0e2e2b7c8f390df082e)) (q (ReplayFast.packedGroup 6 0x523222dcea308b63a24070868d1be2018c0718e9b046e029439f948c88b7038c34b8e9a801b116c74b8e9f01c63a6c06e8e89001a1ccc504c6971d451cce74c80e31d363a7c42787331d29213e0f887ff0fd6548a399ce9901b637c40cf80dd1d12038c74d884f1d0e0a445168732909f012c06e93e304ee341c30094da857b1a5c15e412d8cba3a8a006c0db1be2067c06e8e8901c63a6c2338237018e282424c8697083e3a84751865d1d0e0a44b4c800d0fc2213a006c0dd1d12031c00683950eae3a54845804b0259213e0718e9b01ba3a2434b8ea3109e28b630796ae9413036c6f880e31d3608dc0638a31147d116e74f8a09145a3a6422d8c6d14630374518445b88b63a7a518ce89052e0a4415ec2bd1d45116e0718e9b08ce08dc06380b114621d1c402845a946308dca464a2d81c63a6c2338237145a20043ff87430fd628c474480dd291a31b2518c2970572536c75180e31d360794a918e94945b08dc0718e9b018e1264211842118da3a5406e8e89052e28c2504ca0918da03745168e88947f20043fe8743014a000402f4a2d81c63a6c34b8ea31d421884b574a0981c63a6c74f8467046e031c0588063141235840d487550ffa116e24c842908b528260718e9b1d3e119c06380b1015e02a45048df1226e3a245168a35860237646d74a319d4607947504a2d846e038c74d80c70ffa126434b94d908523a8c0f28e94852700dc744806301c63a6c2338237018e02bc211903b0932095c12d87fd27c63a1c1808293263a36bc1a38e929413018c0718e9b1d3e119c052823701c63a6c06387fd0932108c4fdd15b1d311f369218e968bb7345c131c8371d3108de11b80b104c6116e9218e9484c7038c1ff8e9a846f038cbe0412d873a19741e98e870c024b9c72140e3818e039406f80e31d1231b46f88063006e176c751812d0476017c72187cd1376536471282371d2e4e1c22d8601185e1d2c3288e8717060a4474c846b0ead08de2ed8ea301ca3a2413f94d8825b176c75180e31be2037c63680e51d12122c063873f0e821d0c3ea874b025a1f344dd8e9d04c6345c4fd8e9f046e311474a8ea10c4230c495f83931d321094236840a846f00dc03193872902135c0279593046e3a847498e871412390c397913f083e057c0b1901b266236ba504cb010c02107c683825700f927ee4dd8e9d006e16a44f09387009e3a8424f841f0e5e01f4721825704b618046838e8693c309fc75049bb88020fec74a88bf9d42079474b47cd833e1f3474f8e9d08020fec4378e94825b038c6f88739025921be90b8e96906f057c0b18daf01ee3242096c0e51d12037c63685db1d4604b430287450f22038c6f88bef083e122c24f866f0b16396c0b6816f26c91df66f98dae8c0b435c2a4c25b057b1974743412d9d3204b415e8e96825b04b474e873f0fba176c75180df18da018c0718df101ca3a2423595772b82564c272860f1d26467c74f42bd9d321d043a585db1d46037c63680e51d1253640f2877d1d2904b615e8e99025a152215ec0c70916039474480df18da038c6f885db1d4613d43e682631a2e18141d18c3129b504b60718df10bb63a8c3e680c70916039474480df18da13d41318d170e8a1e4439f80ad025a0a541488e931d0e0af40e5815f02c636bc07b932e857b03941618e8884c71d143c887410e961cfc5f781671c3e34646aa81cd03965034131854b057a3a1c32e8fa7025a3a623e6c19f033a3a7c6478e928c0b3a5c3a287910bb63a8c0718df101be31b40728e89018e02b4302846b29023a642d48c8f118a3a4c6d7838923c5181639f80632b263a4c6478e9f027a48146b045db8c0a3a742ed85488efb0b1c91945db81ca3a2414b80df18da018c0718df1018e11d40cf87570eaa1d2c3c585db1a2e059c70f82c50395176e0718df1033e037c636847501ca3a242ed8e630e863a84a46938727c63f6caf383a505e2403a302c5db1d2a0394744829701be31b401b806301c637c4063840125ba1cfc3028e9f08ea067c3aa4605818e039406f8c6d01c637c42ed8e95006e100496e93e30e8a1e443a0874b0e863a2405880af0efa36bc0b1819923b6503403d80790396416c7318e991d0e107c12b83891a2e11cc296931d1d26013474b83430cbe196468383a307d218123bec7410e961cfc2ed8e9501ca3a2414b80df18da00dc03180e31be2031c3be95930eaa3a4c0cd8d6101fa1f342128e990a6255c40ae815f281a202e1a38e868f9b01f403d825b02be4cc4743477d815a02bc054847308de3a5c74c93ad0a62526c80b45db81ca3a2414b80df18da00dc03180e31be2031c6228e9708e6176c74e83fb25ba1cfc3aa87398332066c39acdaf0c8f37646b045db988a3a5c23980e51d120a5c06f8c6d00c6038c6f880c70bb61d5c3a593e308b7014401b94d90c02116ca0d825700fa387c20f8d1709ae2c022edc0e31be2067c2a4ce9f0b522fe222dc3d323ea107c68c8d168877339ca19442f8f16034c2cc8cbc860b119406a849910021f843a19188845f20dc8a64119885e19ec08c822f04ae116c38983050c9227841b486db08762ef490e87b507164f945e887cb0d0a17743d594a50cc510ee08c845b085e08bc12b83050c921b6c4f083690e26227c394921d0f6a4f945e883cd8d0a19a2182c42f02320c141e68119045e) (q (ReplayFast.packedGroup 6 0x7d46f880811b5e058468b8047001a008474a82bd046e038c044873f0faa3a6c054851b186a3a641d194e88103008474a823701c607d4044873f0faa02040068e9b015a040c0ab8df304c505060108e95046e038c0fa80890e7e1f540408df1001a3a6c0568163028236bc74c810302ae146c61a4081810236bc0af80211d2a00340fa8df1026e08dc0718e9b018e022401e8e010e7e1d14ab28c6d0eee1e4406e81cd1d12162c1c490171d26146cace813f01e63582040c15f00423a5400681f51be204dc36086bd0d8608dc0718e9b018e02bc0448e010e8631b406e82bd00fe02047448349275a3a1c74c84632d3104de0ce819b1d26039eace8d60804307d46f880e31d3602c409b8d6100423a7407387cc8283059c21540e789d25bb204ed53b1b5d00860fa8df1026e35840cd800d01c63a6c06392171d2e119407380dd1d1205043a196991d0e07fc010806900ca3a646d781030139008600681f51be2485c74b80e701ba3a2409b8d610336038c74d8465018e05043a196991d0e07fc36180ad04c23a4c1108ea30686592408193a9004105060068237018e017c9f18039028109860fa8df1242e3a5c07380dd1d12038c74d8465026e35840cd83892b261e2c13f97a4826f003405680ff05b604da0fac2911d2a02a405880af26523a24056924718da003435e86c3046e038c74d948d0e7e1e84216841f08463a641ce8ac91b5e07d443481651a2e03e40278033208607fc72192e71d0d07d600680af0152095c130825b1c863a1c0fa8051280e0952216c237291a1d043a5800d015e435c397825704b6390c74381f505ba0952148c0a9016202bc9948e89015a491c636800d0d7a1b0c11b80e31d36031c21482911b5e380486b816504ae098468b8e4301f20134821917d0726179c9ff4291815a02bc058924718da038c74d842901524ca4744823704be435a131c51b04c5097e00686c10d7a1b0c057825704b6097a131cc351d31097e1a48e8682df08dca46829118d905061788d16801b05bc63680e31d3603747448a0901c63a6c12f8e9708ca05bc63682631d2a012c0a08e9d01b637c406e8e89001a08dc22d92dd00025364217842d1d2510be0ce9593085d116e0718e9b02de31b41318e950096050474e80db1be2166406e8e89001a031c3a287911d4210b43988e92885b02c405680a9226645cc30f90f90a5e228a131c1411d3a05bc63680db1be2038c74d8599001a08dc15e808903e31d1c40281f113f505be2168e9504c602a4058800d015e05bc6f893291d1208dc0718e9b291a435c39f825b0faa3a1c34b8ea30cba548c74c442d84c602a4058800d015e05bc6f893291d1208dc86b825704c2096c7218e8700a2341c30094d88527118c74c4263883e00340718e9b08463a642148e95073a02a405880af02de37c499482931d1105be01b81411d3a003411b80e31d36166496e87410e8a1d1c3a58791100a505c6d7842d1d2a098c20f842302dd098e11b80e31d36031c0568d1900f6126468b846304c510b60a08e9d006e08dc96e8747100a1d043a580e31d36166400680ad085238c40f88d190bb510ae41b8d1687c7058c28d816d9d8e36ba0a0c3e304be3a5c00680b101ce38846f840e798da00dc0718e9b08ca13d411b80c703821ccc073874d0ef61e3c3f688010572523439f816d1d2a050424c9417083e108c1b2cdaf02df574474c414180c6038c74d8465018e2fbc2c58597202e146c0b78423085a3a642988daf02c606640e581410eaa0d94b0b416f818e02b468c807b280a176a0b6d48d0e821f5c39f87dd006e10a470092152a323464939816d02de19c425543e384be003411b80c701ba0af474a804b07c64f8c02f80391d42345c26b8b0101065ee21f1c73f0fba003412f80db057a3a546f880dd1d12038c74d8e9708ca08dc34b8ea31d420f8c749919f0c1e187c87e84cb25663a621f1c389121a564a15ec0db1be2037474480e31d363a5c2328237018e00f4745805f0c1e1cfc3a187d50d2e3a8c8cf8e93033a5ae4a91842b1d0d0a4606e94da84bf02c4006825f1d4109fe2c58bf884bf5ec48ce400d81c63a6c0588e9f001a16546f880e11d12097c74b94d904fe0fb4b2e900e84bf02b405780b101c63a6c74f85951be2491c63680e11d12097c74c8291083e10a474a839d0527536473b93e28523097c74c80ad015e02c40718e9b0b2a37c49238c6d01c23a24148825b05790a4605680af0162038c74d85951be2491c636803701c23a242338237018e21143a687e129b24f8c160887b0ae254641f18e950c1e1804325425f81c63a6c2ca8df101c23a2405680af0162491c6368467046e0e6421182c718a61d343a487e10faa55dc2b58408801b038c74d8e9f046e0034636825f1be20384744803705223a6414982bb20750a460708e8908b6038c74d8467046e031c14884990ffe1d2c2a4884485230384744806301c63a6c23380c7015a107c214865d1d2a3a1c1488a2d21161ea43ab93b1034a35846d780fd026128b61ce92e71c8639dca6c4825aab2358212fc06301c63a6c23380c7033e097c39990868857197474c425f833e116c34280e31d36119c11b80c701622fbc01b87330e9a20044128499083e108c215842d08523a6474a93b90cba146c743829b0af21b649a6825f02da01e2399c2370e86) (ReplayFast.packedGroup 6 0x28e0bd8df106ca3584021815f0266162c051841f00f61d3c3c881cd033a483c74940a382f637c4021815f0266162c1ef807b0e921d3c3ea8791039a028c0cf8e9f275a5b7c74c43df885210ac74d43658086057c099858b06ca13a42738e971d3e0f7c0bd8df122761e343a5807b083e10949d68e9887bf1214021815f0266162c6d781a101e60f7c20f842e87bf36bc07981a1090a04cc021815f0b160f7c217c07b0e921d3c3bb8791027e44ec28d91451be10f7e0398429084a3a6c74c85b10b5e3fac66f93e886cb04cc021815f07be1f8c3a783651c6201ec74b8e9b085b107c215c47907ef003425143df82be04cc2c590110f22504c89d8daf02f637c21b2c39507e6010c2c5957927960f7cabb8e9b1d3e028c2398e990b623a8c6f88e7504ae473c2a48e888693523406491d886870a3c0624319a91a536c734908d18d900463ee876b07be00440944007800e102a168c0d9006e52343a087450e961e4403d9305282e107c1b242bd833e03644008803147e1d0c3c8948d2bbe5e9463682bf1c8642347444291801a107c2148e7f18d909feb51894a84c70b5474442618b26205c96e413384c204cc9408e9c84c304cc28942379ff23582063c0fb01f20e6c06341ab9b56013c0d5910880831d3c0688065083e003472190e7008208ec0f28c6d1d123a8c22592b305a2385c14780a683570e6ca748fd705e904ce0998e9b03563a7420182371351097e2738260846f097c74b8237073604cc74d81ab1d3a1644130d1951d3d08de0998e9b03563a7412f8e971d2a4b1411b81f183e2589212fc1ab1d3a04cc74d825b87ee269412ac4e509d23a7c8fe8d60846f16642c88df11d3e06cc2428580835704cc74d8237083e06aa11bc1331d36135c74a83ff097e00f4b1287410fae49cc1de8e97072e27ea0d5c4d71d2a00342148c6d023a39fa0b6cc3b1d35055e8708e9e8267127c0b681331d2e55447ed413382da554474e81331d2a4b140ab4133826637c40b68e9d097e10e474c839903560fec84a87991d3d073e1fd81ce835710e474c81331be205b474e841f097e35841fd84e907324254abb91111d3e1f8c28d847b0b0a40440dc94131b5d04ce0b681332f3e06aa0ffc3fb03eb13a40e7d11f291906ae74e8e95258a3f8475e95591d3e36bc6b084e70ece4f2a0b6c41f097e135c74a803d02da06ac74b938724e61f6c3a3948d00be31b406990571d1106ae23c8f8282db3a54006816d1be1055e7ed8e9707e6269427484e51ac23a7c0de8fde8267107c25f800d02ae37c40d58e9d026610e474c81cf1fc63a5a0e7c00d07f60e6484a8ff31d3d04ce3db86bb0d8603ec7a181331ac23a7459f8e97127656e20d5c4bf001a135c74a816d82da3f8c9c3416d81a200f402f87410fae49cc1de8e9707263f6a0abc56302ae135c21c8e9d1d323fd426885351d3e3af46d7851d139a269c27e89c482af1c5c7c184772fee405209ac5bd141903fe8078ea081c755646f840c7a01e0faa040c1af206e04d203ecddf1ac1008623484671d46362c74f400d810231b406e8e8900423a7c03e8df101c63a6c06380891d0e003413b93e28113067c2ca84672a621e4465e400d810231b406e8e8900423a7c03e8df1033e038c74d859508ce003436086bd0d86031c05781ff04aa0d241a18daf1d2601941c490668103008474f807d1be2038c74d859508ce08dc063808909321ffc3a58081006e01ea040c0ff1a2e01f46f88081015a057c0b1816c8113038c74d842901123a5207fc0e31d36008474f807d1be216542338237018e00fc0b381411d2a0224a43807a811302040718e9b0162107c21193b91d3101f60108e9f001a02c405680af248e03846368e890112345c07f877b00fa095c12d825f1d0e36bc0d281ff04aa0594076916e80fb03fc3a680ad015e02c49238c6d006e02040718e9b018e4854629807d1d2a3a6420f93b881ff02b405780b1248e1ccc6364089801a0bc407093e28103146c04080891b5e03fc636816302ca37c468b80e102ae01349f14157801a146c04080891b5e03fc63681651a2e0084680815f0d821af4b9040ff80420034361851b011214f46d780810152036c6f881611a2e011c20d94e881130034040815f243d02060718e9b00423a7c233800d018e020463680891be2038474480ff01ce35840b795d502ae36ba0b7c03700c641c43a780a7057601e20abc0e11d1208dc12f886881ff008474f800d034a06a40d58daf1ac23a4c18c92e481cf03fc6ef4089810231b40718e9b00423a7c233800d046e031c0568595033e039c74980891ac2050474a81570af21f1c3c981cc82af008474f80b109da1f320a0c429290e38c2073c0211d3e067c0718e9b0b2a020463680c7039a008474f819f01c63a6c2ca806308ce08dc063878b0f26201424c871f08463a8c74c865d05361d52040c0e31d36008474f8467001a031c05680dd01b63a246f8808101123a4c1c48295039e28d43c5408981fe4cd2040c0e31d36008474f80db1be2165406e8e89046e031c0588d6122761e3c3c58743027a02240b78e970d2e3a542c186211d450086006823701c63a6c06381f51be204dc0108e95011200f439f87410e8a1ddc3a58791010236bc0a08e312aca0734636858b01ba405c744851b071204fc74980f301cd0506899814118da)))) (q (q (ReplayFast.packedGroup 6 0x31b4023823701123a740038e9507e656e2071c0891d3a001c74a83f301c656e46b040e3825204cc00380730abe038c33d845c8253022474e80071d2a0fcc020800d1cfe31b40948e99084a058c6b091db291a073c39f84e50faa556474f94051be206f41f1416382523a6400680411cfe31b40038e9501123a741f981f4825300340208e7f18da04a474d83d901123a74099858b01c635842748163290216c46f881ab2c3236ba0d5d629282d038e0448e9d000e3a541f98041291a1cfc3ee93cb1d3e55c40714163801a010473f8c6d01123a740038e9507e613a48d687e50e8e5232003c0891d3a01040038e9702c63a6ca308c6d03563a6412a81ce8357001c74b80891d3a0fec0b18e9b073a10e4020946118da001c74b948d0e8a1e4440a81ab097e55320d5c0891d3a0104099858b2b86142c6b084e501ea556474f8df30355058e0038162835736bca0b8df082c73a5c094c08904b63a72003c007188a3a6a003c00718da04a41cd80210846400c74c402181123a74201948d0e8e20143a2879101920104099858b0932119c23484631d3e3a8c74c8df300e218146d78e89282e00846f8400781123a74020800d1cfe5184220841f1d363a6423180d5080606ac40087ff0e861fac003805e82530e6c0448e9d01d203d407b8d611b5e06840b18c6d04be04a43ba880503570104a308e9b001a39fc0448e9d0266162c06a840300f5058e1cd80f51ac203dc6d781a101f603e407480891d3a097c09490110e8a5234201812f9d363a84063c47907d10226099812f0112031c74a804f09ae0e6c884954d0abe19fc6b140c7818e0034099808918da00dc0648063025e162c0d58e9b0b7a16a423c8df11d3e067c1498e9908da0e5c21281631b5e01b416097a505a21fc43a982bb0ebd0b4674c80410812146c76381b71d260e248798e888583032401b81631b5e01b4212819f001a1e343c5874b266e0aeeaec828f057603149018e8882c7058c55d42839fb6579c1d383a50c4a54a436282dd05050a4e0d58e9b2d6e04ba141c1fb107506ae097804308c627ea063c0c71d32456c09740c785063a6c020812f08c6010c74a8ea109ae031c0d54283801a04cc09784790a22346a044c00d026601049e88e7f0d06022468d8e9a811304cc00680411cfe157c9e8812f0916022426b914a811304cc00680411cfe157c9e880891d2a010c2338e9f0b563fda044c0890082011c097839b035652bc0638f08811304cc00680411cfe157c9e88683211a09dc149844d1d123a1c68d8e9f0b7e034c74d80891be104be099858b1d2e04bc74d97c108ca03540218e9509ae0a0c20f83050932183c40087431d425234aef8c6d1c86114c2af860125561932149c5a30b561132141c0431d2a035402081330b160034920954d18da0e74a468e990e8e108cb78412f825e3a54020946118da135c02781330b523a7c2de8df10b6a5fb45098121087236bcaf78e9902c614744a9412f826616f46f885a91d3e067c06894811d2e162c1fa803d00be1cfc3a28743027a1e446b097a5241e2294749836b210d010e02081330b160a44b1290ef10ed0106099858b02be010c6368187030237c46d7819900823a540978e9b01b207340e9c78f0e865892097c0411d2a010c63681871be206046d781990266057c2c5800d007a03440e6878f0e86017c20093871d3a11e4251844f1a3501060218c6d030e37c40c08daf0332011c0af8133001a010422593211d2e162c06881cd0f1e1e443a1812f1c86577c11d83fb1d123a746d18d1a825f4454225936904ee0a0c7448e87290254c2020c04318da061c6f881811b5e0664032815f0266162c74d80d9039a1e3c3c98743100a010474b846522ee5f04aef807b0582390c16b8e888083010c63681871be206046d781990266162c0af8e9b01b207343c988050f1e1d0c2b0800d0082577c72190d9255601ec16b91df29b501ee20f844105261262020c39b008631b40c38df1030236bc0cc81330b16057c74d80d9039a1e44023806b03a6100c7508e9d09ae16acaa695fb018e5c2c0208032808704cc0af858b00863a540978df106ca36bc036807b1d360b44be0840307363a742e991f485a30324a4682d10e8a3a7c3c8938080f70d946d7812f1be2010c74a813300f63a7426b8d1b08920f3c2fe86031cd101ee03680c902be162c006807b26423a5c1fd948d0e821d143a58791039a55cc0ce8e9f1d2611ec0cb91b506f33a1ca068e8880f700dc064841f089201ec7f3874f1d3e1e44ab94365825e01cc099856120d1074e9cf92172f8104be0218e9502be04cc0bd81d31b5e20940d0812f0b6216f474f8e9d04821db43bc95d50a3614747ee8e98825f03240318e9b025e028c232846313f63a5a097ce9b01921d2439f9305291a3a648ad97c0814706843b587770eaa41bc980828f06da0bfc19983791d25010e064813301463a741b28d6100860ebc0af858b001a380474d85bd1be204bc89d436581463a7402183af0266057c2c5800d01ea438474f8e011d3616f46f8819f039a04be3c7878d0e861d2ca46807b270e107c99040a386ca358405180e39b5e04cc2c58401291a1d143c8941701c5028e1b28d6101ea057c00681b502f637c40518e9707e60f7c21484251d363a6483f907b1d3e14c4826825126ba04ba1efc0430691) (q (ReplayFast.packedGroup 6 0x4c74f80c718da101c04e80d68027001c0638c6d011e110474a8d17002636bc076843d1d36001c68b80211d39023e24080071a2e004c6d780ed018e31b474e800d01f23a5404780930122057c00f917520b610743b080990a36464a047c0071a2e03e474a8481002636bc0638c6d1d3a003412b808f003e012420e8e430a361004a9d8df104b20a3c1238e8703ce090c3d287432c4a035eb158e9a811f03e474a80071a2e004c6d780ed018e31b474e800d011e057c8ba876101ae37c40c4812e81af001c68b8e9d002636bc07691750eca06648308e9b01ae06f4071412f8cfa057c29684811b5e01c4003800d031e0f5c12c81b30b66091c74391c11d264004a81983081f3031c1108c6c8027001c0978e9f0a6206e4009815f2a260562009c0f91d363a740638c6d025e3a7c240853127763a541fe80071a2e130402281b9001a01c406281711ac203ac8ba87610ed21e843ee87db2af23a5c7f5841f077a004c0b9965502fa37c42cc94ec82e70a3c1998251048a3a1a0b8c12f1d3e06e4298848100e2003407e815d23ae4974a13412f81f23a6c203809d81aa027207cc0c718da101c006843d01f23a7c097815f1a6e02740688df10cfa3fa40ee412f825e14ac00392a9001a031c63680f91d3e10f423b8e9d080e345c0b88d3728c2477404e8e9500aa034c2608a451d1219f4955933a82e300340638c6d01f23a7c203817d1be2034404e412f801a031c63680f91d3e10f423b8e9d000e345cab793bb1fd610740be8e951d2e0e4c6f884c107e6425207cc43d0a6206e4564802f003e178c82680910cfa496c7f3909e818f3a740038d1700e600fc0638df10196059c12f82371d3e03e46d785311fba3a54260812f1ac204342c588c4825f55c491788c481f3031c6f8825f1d3e001c68b8167046e3a74076819901c606f406b876522ea03e474a878d1fba1de4a3840d78f1e04ba063ce9d00e2001c68b80c922b63a5c1fd948d018e36bc0b2905b034608dc06b8e94818f101c0638e9f0a623f8420380c71d3e14c474e915b1d2e0fec24080c9000e345c74d823702be05c40b995711ff635842c582611d3e14c42d98df30b4e00bc8b0959884c313a4232813d0ffa204c24c84c70a19097e20380c78192027674e8e9900e2001c68b8039001a031c74d84030b22119c02f873f0e8a1d1c3ee876b102a2014abd84991ac2107c130825f1d2a13049e5850b1d2e3fac28d92a9013a03141478577008224bc3aa42618fba3a6423f84831d2e3a8c2728687215d097e74e80c71d3616442018467000e345c01c805f0e8e201424c841f0e7e1dacabd8d610e8a2054038800d2772146c954809d018a0a3c1808daf01fa0f3ca1a915b2b123a5c2ec84e50a1902760038d17035e06d404e8df0818f00341128e9d000e345c01c8e950802017c39f87dd2796031a12dc0071a2e00e423b84791d323a5c1fd84e5223e017a120c447094215741e74237800e345c11b824084ab456c74b42419d36033c0038d17007e090474c912d2609090674d80cf000e345c01f807322b63a5c86d863e846f03ac076873484430034220924100e20e74b9f934483eb10e40b141a3800e345c0b280ed0e7e1d043bb874b034604fa0e7c0071a2e36bc0b280c9001a3a54700905b1d363a7423b81ab8b7a12920d1c0071a2e059400681a503463a7c74984812736389c1bc416388ee0fda07cc0071a2e058407c8e9c82673464636412f801a41fc23b80071a2e1dec8a9812f1d1221cc1548336825f001c68b80ed03321dec09f851b001a41fc0978ea301123a4c15781331d2e0e8c97c85dd23dd04ce0cc806508e60882097c2ab056e3a240448e9281f3001c68b8199231a3a6c068957320b63a7c74a92171fba3a5c28d83fb2a75038e0cc80071a2e03b46b080d121fe416c3bd8e95027e035e28d8fdc818f5adc74b408981ae449a023c4ed0c8d01060208e9b07364f5c75183e70186003434b82628087001c68b81bd036606e46b08df11b5e058489d40419d2a162c0f88e9a804358943a0879b1ab5001e09980410112001c74a80e31d2e010c6b080f5008e3a6c14880c70042609463640c7a58a55642e281bd1f79011e0718e9708f20f9c0718e97000e02240208133074a4b3cbd9404381c63a5c0448e9d0082011c01780f901f603dc6d7812f00863a6c06383190e7e1dac12f94128087011c0718e97000e3a5402184690c623a8a097c0fb01f200bc0718e97000e3a540448e9d07fa04ba023c0071d2a022474e840102c636bc0d58df1000e3a5404480410266162c00681290e8a1e44a0b8c6d00d6011c9e88e7f0242554461397988357001c74a8041026600340e78e9f0b6616c474d8291004206ac63641cf82c636bc0448e9d048240443a280071d2a0104099800d2c4a523474d8c6d0b8206ae9e88fc71cfd058e00380890082058c75e921b258a055a0b1c1631d3e022474e84e7000e3a5402081330b1637c401e812904c21d1440a850b097e055c090815b25e6013402a4163800e022402081331b2633dc9678157824201348064129807a4b72071c0071d2a022474e80410266162c1f980e3097e157426d80fb0252358427495c310261f743b5813d2aee504c74f877d1d3104a609980e30aba001c04484db01f612fc74a83951d3a0fccaac8df1212a055a071c04101c6) (ReplayFast.packedGroup 6 0xa3c04d803e80f7003c0218d6100f2001c68b80eb00263a64236819f00d2034483b407989da01e2021c02100263a64007846d033e01a406880431b5e01b40da8ea101123a74622807b1d2e146c1cc8f8702ba029c5bd84f30b1615ac3f083e50c1e193c37f8956814f01b4006828f018a11f475182a3053a202c749408981a2004c74c800f08da067c034800d0b26096c1a18b7a80f7311474b80431b5e070403d80131d320344010800f08da067c0348b7b0eae162c3f59405083e127a03dc0fd036a01b4003800d051e031423e8ea3052e0a8c14e8e891d263a1c1a3933129e60442021c0d1000e345c01080131d32003c236819f00d21474a3690710eee029c3c5828f007f072c15f91e71d1100860038d1702be059ca308c6c801f004c74c800f08d63a5c23789e11d45003e0108e9d007e3a8c4dd803f1d46003c749819d00423a7474f80131d3201a40038d17001a00e406892dd01221d043a2829505361d2c3c88e89076201ec02181b918da16646d782731d36058482d91151d2901ee0ce80071a2e059c04e8e1f0112095c8e78e88807f003c749819d00263a6403480071a2e0a8c0718c6d007e032c048807b1d2a008474e8e9f07f621ba071c07b1d2a008474e80e3001a100c1fd8e9b1d2e112c99040e3801e3a4c151819d00263a6403480071a2e00e40688091a0b24b7203dc00f1d260a8c0ce80211d3a004c74c8069008f100406890590251003e0108e9d1d3e004c74c80071a2e00340df804708f64bec743800f1d2a0114260839708020344094873f0e821d0c3ea87d7077a1094636806b20023a8c5448dff0332066c28d8daf1ac2057407e925d23ad003e02380211d3a003c1fd8079988a3a5a007c0d1000e345c01c8e9f037e0034023847b25f63a1c96e87410e96003c636816700f2503412b97c91d11003e3a0879b0e7e1e840038d17007206fc006847b25f63a1c035911528c2400412b815f1d4642ec007810a808f008474e8e9f00263a640038d17001a3a6c04e80d90b3231b403590011d4600e4427840325ba3a5439f87470d2e012c3d088051d1201ec048933305ae095c7438e4303ce42ea010ce9f0042011cbe08e9f018f003423d8ce4808f3a7c0038d17001a011c01c80d100be1d043a580c708f616a4250841f089604ca063c0071a2e3a7c01c80d100be1cfc3bb876b00263a640108e9708d601a404e8c6d01c63584075819b024e1d5406381b9037e36bc749836d22a5038e74f8047013a31b4025806b134a008474b80131d3211ac1cc80071a2e00e4068805f0e7e1f741f086dd09ea01a40068bef037a031c0cc8137033a36bc74980fd25ca400418f8ea321ba184401981e30e5603bc07886b70961031e03580131d3211ac1cc87dd07c201a40068755051e031424480d6813b001c68b8167046d011e006804708f6031c253404780263a640108e9708d60e6474a80c7008e02741f080691d36036407187390ead038e307828f0d124b0475140c79d2a004c74c858b0b52213c74d409d80263a640108e97073211ac3ef87e11002011c2c585a91d3603642108498808f1fac0098e99001a010474d847b0942107c538840880831fac5388c34804300340108041008e0034010816c811f30542bf4047890a0f9c00680070042522c0208512804312146724013a2b6004c63680211be2001c68b8167046e023c74a804502c6107c9c38348802709540108df1013a10f474d80071a2e023c74a80131b5e0194076819902c2031c02380e300e2003414780c5037e3a4c151812d0535031e23280d9008a1dba009c047013a111422180130e3a16ac4624047813a10f474d808f1d2a0fc423280211be2036420f80071a2e3a7c063819f0b2a073424c8161100236bc3f080472a31038e04e843d1d36023c74a83f108ca00846f880d9083e001c68b8481081e3a7c063819f0b2a073424c815f02c21ff46d7813d1f0e358204ec0211be2023c74a81631d36036404e846108fe120c74b8ea30d0e3a2a04ec25502c63a6c04e80e3004237c40038d1701d2162c462886d1b5d03a60b18e9b011e3a54b1287450f22119407180211be2036403880071a2e003402180c5051e03a44338dae81d301940cc816116f5038e0108df102c63a6c06c808f1d2a001c68b800d17de3a7c233819f0b2a031c0e6815f02c205ac0b480931b5e0ffcb1282bd09321cfc43587dd1f72038c74b813d0f8635847829225101a4b92071ce9b011e07c474a40c7811e074c74a409d811e3a541f882548043004c006809d18da008423b843d0355008674d8255011e3a54b12873f0fba1d0c06a80130f86031c6b08021035e36bc03280e3034a3a7c2408e2081c71194038800d210e0a3c062848301af1a2475140c788ca004c03e808f1d2a589439f876b0e860354006821b1d3e16b446282591b5e0a3c03281a1210d01f60038d1701d203ac03e409d811e02748ad9386813b001c0478d17013a36bc0b28e95008a0d2420f81ce813b018c00980071a2e00846b080eb04663a7c0d4809d20fa0a3cb5b8e97290213b40649076813b004c0108d6104663a7c0038d1701d6023c74a8e9b04aa0fc42328099843613b43ba87e52359023e00980071a2e0884636915b1d2e07d474d8237019e059c0b28df11b5e5f042f5873f0042358409e82331d3d008607e8dde8027))) (q (ReplayFast.packedGroup 6 0x448c198812701ba04a4675865106960c3409682f3041e08240ba830b061e02bc097803323f60eac67d97f8825f00bc175841d236260c2006cd4f19ba38fc6cc800d247504b6167917105ba43ac8918331024e037469a4129849a0b3a093d25d2e8d048e89190eb01ca479c439935c822b448cae240e786be039a088c841181a50f2085c6452c0503fe34393da81fb304466e40cf819e050207cc41f12a903c616d931a81df4a2c387915681db0b2cb3840eb8c8a1c1a074cc9d1e66382c79c8ecb1dce3c9c236819f2461039e2a9867710a5038e5ba8a8f145e2d0c03b82c517b250aa06fd42f18be5a4206bc9b92b6e256206ac57d0a7103361e3864c818f48fc1ea40a78bba5b02052cb052ad5028eb8d83c7205e0452044c1911f96037c044409d81960334703409b8bae1e0410582132c82106c0194099b0622c2c9ca408d8dc61c32040c57316c501f61b09255158d01ee36888290c2d01e66858ae280bf157c955403d96ee046417882f3021200f42458079134a5e3402f86d31a46216c403966f27de26fa03cc93b2bce3f6c1d2900f1e9d017e4d28b7d171a2d0c8b392d3038e0d8403d8608807b0bcc5bb8f2b007a0bc40848f45264a2694bc6805f00f22df45c68b43058a459c96985c7038e0d8403dd359145d01e6bc6851b134a0464691885b10b2201c7dc966f137e2ce4732856f22ba3d047a687c5162d017e084805f04222a2c5478da71509017e1798f2b0212017c5c88b7d171a2a3c6f6827f22cd017e08c8d2310b621644038fb92cde26fc59c8a85214e15bc8ae83611e9a2c5c9ac95f080970b2c33695550f3a1f2c11e959120910116b0280068087046499f4041865e00fe164835b04ae4034167820517e2305a01cc35b058a00961b493e480434b94ad8945b0a6d004e56e877e80233c6411d8e84801f048c7878e38801b3dfc66e84251f21001e0078df1004a3a6c0038011007d001e0128e9b0042001c74a800f1be2003420090f71d3900460128e9b0042003c6f88011291a0cac6364011934a004c74c846d0022001c74a83970e7e1f5403c4011804a3a6c2168010804b004c74c80071d2a5894427873f0e82162c3ea8041186a15b474f4021800e3a5400880131d3211e42428e9b1d3e0ffcb12884f134a1cfc2b58154800f00441cd83e727ae52bc0078df100fa001c07396dd1e8603fa003c011090a3a7c6228e9b01aa3a8c230800700263a640348d610352008474482970e3e41d474982ff2a264242010c00d224100460078df10022001c04040119ac23a5c0098e99000e345c01c802100220094abb4011800e345c0088d6101d6004c74c8e97073211acbe080431d3e086cb43876c8087003c7fa8df0804300446b08e97001e37c427684e91d3e3a740d985ad0042481cbe04021800e345c01c80131d323a5c1cc846b018e3a6c06a805f0e7e1f542054011800e345c6b080eb00263a6474b846b001e37c40108e9b00223a549c38099007f3fd474f40258fc61f948088747279a5432008cd6100423a6c20f8e97002231b40098e99004a07fc74e4025801e47e46f840119ac2008474d841f00263a6474b846b001e37c40038d1728c205f46d781a1004a3a2401c80d3002247e474e401187f613a402f80110e7d0096a30804b1b461162010c41f00263a640078df1001a108c2108c6d1d2a012ca0f9345112a057c6d780d50342001c68b80eb1d2e003c6f880131d3200843b690790ef213cc09f828f0a3a3a7c0d9924709123a8c14b829d1d1209cc74340218916001c68b80eb00263a6474b846b001e37c4034821b1d3e06ccbe0803900be028c39f400f801e008474d859501b2004c74c846d033e01a40038d17007e0294843875722ee1e2c83c908b02be05840b5816903a236bc04d8021013a31b40128e95001a11440258e9b0026003c2b48bef073601146b080431d46490c34b869501823a247ec92130b4a2f4a022c00d0042027463680251d2a012c046825700d603f47c39225006650b4199834703c6433c743403f804a3a5401f8d6100f6026c6828ea3052e0114744409b80425f043a180211d36036400394d11a2d01ee010809d18da009474a804b00d6003c74d859501b2067c2b48013000e345c006878f039a07440af8161058602342288daf1d1209cc13e80fd1f0e47c49e98534807f0a3c006803f04c5010e0038d1701d6009474a8043001d01161478021013a31b4006829d11763a1a01fc0211d361a5c01f8ea28087086c45f403f800e345c07580251d2a003c0108e9b0b2a03640cf82c31d4207440f2878f1d2e41e410d40258042003c74d85950026213c74c402180423a540098e99000e345c0128c6d084a34643a5807a804b00840128e97270e00fa012c025008500fe01f80071a2e008474a8045001e067c0098e9901a213cc3a1805e804b00347ed801f08f20094044c44f0a224ad203dc03f00263a64007846d033e01a4068875680f315cc2044043807e004c74c80211d2a003c236819f00d2011c74e403f804200fc0038e95001e00340218e9708f23f6c1f683a500f65bac612828300f101ee250948b0a2501e62dd96eb0e121452021c09b051e004c74c846d1d16183ca5480d6807f3a5400780071a2e3a742c984c1080226a484289a28043003c0cf80071a2e00840218d6100f248ac83c878f00f6) (q (ReplayFast.packedGroup 6 0x2b9407687cb0f56177437188a723c2513c102804d299609bc2f689a70a8e00da01cc99106b619c416588a7007225d4371832f00824784a278205009a2e3c1b0837706ea412468481d50f9626b411f87ab0bba09bca6585ed22be269c0af80378a8a00da01cc99103e20bfc4c8825700721a1416e835b05961b842ee91e5173a18ec3e587cf0c8a26ac07083452d7e19ec4d041f1827a26b20f7c21123c1079e20b808f24f9079633e93e90dc25884521923683c31c9c28781e083c71aec0f0c4df0e15077634288f683b31c4c2b784f7070d074e41a926f294217d20e8c507232103be24b86d90ade03ba09bc3c7026e16da091c2cf0245073e2a284af0ae655047b8887d106a206c28f940a839b0cbc81041cb8912023a0ddc7171cf204920dbc2db069634e4a89900d03e64d2c0a9804d14e5026eb1f809a835f19fc5e740398db600e201bc037069106ae0138bb483531b54c1f41a5a24a10ea0d1c39f1565005e33e8016817b153c05e4093b08e024a0b7c35b02dd068610790a8833b150c8f640d58aaa03520cdc5e11519060e0db818280771a3c01d418f893a2b2a0c4c67d0d5905d62af980e82e719bcb234171861251020b7c67124bd05b62ee865282d7137c384416989be5dba0b3c1c711310596371832f2095058e5088a4882c30c5c17c41558cde1cdc3fc8839273a0edc0a0c5cf086104ee09d90b3253104fe10280ba827b1b7c343803882671bb442d88610f561cdc088412d89664a6c723912b0302567a093c66d1749038e1aa87150f821abca2492990aea07bc3d1409b8136251206fc795023a3b22069c4170cf658b42ac9669042a5d946fc861f171614ea064c2dd007a0bdc198929522e2194432785f90bfe4ba484c80c9069a588c08286231fae0ea433040c98ca200f46889295041a0b748b882f70662193c97486010bfe610c10880c921ca3ecc84c86e501ba0d8483983772d8a44bc7db868506a21974a17851501a60efc7e2805328de3c52069d42f0a2a488406f81d900a607e2064c03d252a19441068d1122e20b7417b83310c9e4ba42ff86e501920ea4019952d020a41cc1a8865d2d890326328803d252a0b748b882f7066217e432786010bfe4ba4c2190e50dca466c73792370c461a3c5668361068e498c42f8fbf178d00f601e80dd05ba45c406488890412083c1269285254a03dc3ae8032819300f406e82dd22e2032409980e30bb2175c33c80d3040a01346fc820d027a5eb409386cd29b61bb43278601201e187c42d812d2ada1eacb3a82ee827b45c47ae85d2826f04741e04133819200f406e82dd22e2038c2ec85d70cf2034c6fc86c5024e536c3278601201e04b44af41278cf2175c16e812681c7032401e80dd0ca2038c806947329b5038e16e833105e63934189830b2882089c45985dd2f5a4b8c02a40c992de267c540803d01ba0b748b880c90bae19e4069900d1bf2038ca6d8127a0aa4ba460c40e38bae0b7401e917101a640346fc86c5041a01341028a8101ba2fc433c864f0c02403c30f83ad025a4a74089944281a7175c01e833105e635248d4864f009e1b94bd6825305c903263288eef05e642e410389da807b0b7401e80c906621b94069865101c64ba407d85d51226049a094d3fd06b635943e54127807a0bcc06991a90ca1038e01e82f301a619442ec80c906620b7497486e5308a4dbc26884cd099e2f1c85e87172fe1034e01e833101921b9417980dd05ba17746a488890d8a034c37282f305ba45c472682272fb642940298e5f1e065db4070840107fe3502070c9ab040e257a069c03d05e6352419880c90dca0b742ee86c501ba22248b88a811c9a089cbed90a5303a3c0a064c03d06620bcc06e82dd0c9e5104726403d85ba03248f28127019200f480680e103e6013416e91712e96034c2ef86c5025208441e09609305619e480682110d9a081406e8d7721ca04b40719675101e56f467e412d92764fc468d97c482530b748f280dd2f8d034e16e80c923ca037475640c9825a037416e80c924723ab2064c03d201a03840f9804d01ba0b748b88cd10c1e1b948b5832715ce598418b8f112e421754316903f23463d447778ca71b0a3cbc79d922d1baa0a5c0698063072a0684815403da01a03840f9804d01ba0b748b8833302be0474089973b025204b401e8ebd030e0d340998cd1063a3cd48fd942f0a2a3d0479b8dd319463bac6c1846b03424c04064816e82670b7491c864f025f50bc28a8f4e825b04b416e81bb2fad04b618d8321171d00f617f900d03e60b748b897af19a21b949768327285e145401e83471ba6383c6c1858b17bd04a608e82dd23ca049e06e97ae81c3037416e953906a25e0412e811d01c250bc28a812380a63baa070d0c101bb0b7416790eb01ba544c806827d04e208441a88ae30ca2048c6538f4901c2049c763815f2b360f3c7008f2e824f4034a89804d22e2082407b803305ba053c3ae40e1aa260b741a880f7201a0824026975d02ae189cbc040dd859e095c89190eb05ba45c419882ff0246049c05780e101ba04a41a5835106c20c3c1868ceb0ca204b410282f302ea182c097841f09aa282c8af8fb7005e1b142e785cb0bba19949e2980b026607842db88ad1dda146466b4133b0160ebc5e0843f09ba13d4378885b106a17c49b389d8825f0b3c8b882dd21d6) (ReplayFast.packedGroup 6 0xd9c415881b21a62d8a077c0ef02ce2764364866d26ee27420f2c14102c619ec0b3815f0666162c2ac841703ca11c435f86c10d7249f496a81e717f23fcc24481ed091e2e1c3328277271d079620b85590cf6177401d86e114921b0c2598b87094e0634b8c414182c619ec077816706b207942a6858b13ba17740a08559082e59a452486850d761b0c2598b8716ee122c56d414186b207942a6856f03e220ac4ed86c90cda4ddc0a08b8883e30d640f2854d103606748698bd681df059c1ac854d18ea03bc4d5416782c6059c1b3835903ca15342b78037092e03bc27e8adb0b3620ac40d90d30d0a07c494e8b6683e31a1494e866916c9059e2a6816722b2125c01b4167a14e22143e9835910fa0cec27a84f709fa574c59d97771671058e0f8816702c507c60f8915d132507c61ac854d10fa22140ce87d32ba62d320b1c1f10a9a057c0b18b37092e13f41e68ada83e30d640f2854d0b162dd47d184fd22b20d9c5a841e58a9a13fa0b1c6d902c607945b98687261a2cda0f2c1630a9a125c07784fd22b20d9c5a74163947203bc5114141892e13f42cd40ef89fa03ba091d36b179103861ad86750f5659dcaaa408d8f9620d41ff93828097008401a86e1024500d60b1975f0e2225f4025808d006a2624010889d059619f40a088810e6e0384351869b1302122c3428fd313ea22a455c87ef0e065cea0a0c1632ebe012c09180351312008444e81410d0a195c4b881fb03ca551c4c34141806a05044c4416392fa012c0f9898b0d92048c010889d0cda0b2c0b1819d267e21244b8869b0d0a195a025c97d12b600d44c4804b12e207c4a1d404b92b65da416281f31316081c01a898900420cbc16d82cf0096395408c8541264e261a0b1c0351312227408c85410a9615344c38981128e12cc861816283e7048c01a898903e626042a584950cde00843229603059e014c4be9769257107ce09180210c8a5cc404680350a25048e4c68035131207c404684f5006a262401b86d7092e455c38791d4811b00d44c480210246251c2a6897d03b65d7c0e3808d05963a343e587cf033a1cdc0f9898a811b02340fd837b1c3907ce01a89890042191401b898d092e1a1c350419d8d92458a091c1f3033a256c01a8989004225f4a1d897128ea0cbc4c18eb1024507ce01a898903e315bc4c2419d806a26240ce85670ab615944c08987130640e401b419d806a2624010803712fa0b2c1eb819d1306140c0ea898b26f208440f786452fa21c0473341d5892e19b49cc9396833b05a408e96d4828349e44c2403580421c9c01a897d2ebe5da4078c56107ad00d601b80f1131606744c080350cfa014c4ad8207007100d64c083b70ce600d401092cb128e154c42a93630ff21cdc0a0419d8cf6017c01040f192fa00dc01a80210e4e227416580f1130605cc4c0855f0cfe067495e895b0ce22134989868703f61ee44c6419d80421544965894682e7153c8de40f192fa0b2c01b803500421c9c287816903c6251caa489810cde446a01ac0210e4e1b2c4c1850f208a07ec1bd8bfd17ee1bec0f0402183e21a1c4c685dd00421b9401a898302e603c44c3417383e6261201ac1f10d0e26342ee868503aa262c0b9885b1036201c4c2898f12e626046d88035130e101c2b9819c83e715cc4c7802103aa07c4343898d0bba1a144c284af0dca00dc280840507b252c2010c98f03aa262c0b988591f7226144b88415130225f40fd837b084e4f3c6e38983131215a42b9855d130e008493383311afa13b48ad8f1c83e307cc0ea898b02e6218439b898f0d9e4c5c0f887d912b507ce4c7817310c21cdc0ea898b1a26122c42c8fb9130a4f7c4c383af204e26041db803683e3263c0b9885b106a07544c588591f7226149ef898710c21cdcb1982b91a26122ca07856903e2173c40382050bd227cc4a3805522f627944c141f18cda35342f783af040a409c4f9805483ab00dc0b988610e6e216c40d898503e226046a386851b2a101c0ea89870ae615147d441d5931e17640b988610e6e26046a386852ada07cc0ea8989130a216c4039439130615749aa898d0cf2175c42c8fb90fd22274a7c9343251a07d42b481fb208d07d64c08d470d0a2e0433789972bde251c94d8553075e10c20f8c98f02e621647dc88610e6e22740f88987253a1a140fa82ed079507d6514895a83e3263c4c2817310b23ee442d881b0ae64f7c3428d95080e3ea40ce854713065d144a341d5931e2614280817310c620bc2b78c6f227a125c342898127ee4a744c34173a15a263a070c2cb02e50106104828c807319b41db8e44806f00dc4d78991059642b442d886110ca20d43cf87370fa643244bf803d01920b7417d9513040a0cc411e8219007226ac33694f52b4a17bc4d686850b9e52aa01cc991059600dc4d790ad10ca1f4c864897f05ba00f417d82050d9e0844099895e806f264445382cb006e257c01c89750dc60cbc16d81ef23c2513c4d58205041e082441989ad0bba195c3628f4b0d0a36047d98d251362277cb90403985fe00e44bf82dd24ae0d844c88a071a1226b201cc99105960d54a6e8fc320821f244d6823f1f724844b10403793220b2c12b82cf007200dc4bf899112ea0d8c1bd84df1dc500de12b82cf13220b2c19780371dde4db4325403793220b2c12b82cf065e2fc44bf835b0ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x21647dc885b1036267416d815102aa4f7c2b986851a8a0d841a58d39269604e45668e150d72101c604415590ca1f4c42d87ab155e2f54162835b294d03e685688591f72216c41a86e904ae05540cc81ab01f219b443f82a4835721647dc81dd27bd06660aa90ad05b6282c0cc8a5515d22f520ccc155141642b442c8fb90d9e0b6c43f983905f608143368fcc82ab26740cc815514aa2eacb9c835d098d066616d90ad0332083c1048257237208bc0e481230aca06ac019958907421e020e4c6e9200e302c5dc8ba1084e03e20ccc2fb00aa042408e822f200e302c9a98bb882ab42b442c8fb90d9e1ba4126887f24aa19f41b08da90e4a444c2b485730d0a23dc02a8205041e02ec72e8ba122fe2e9a07cc9dd156e08bc5ea40f38dd203cc0aa81d1050d03ce079867301f210540cc8a7b14c62a2c36a86ed10c21cdca5d926c833303cc07c81550392296c41686cf033107262f386d5033220b41c241998ad20a1c2f38199144a5aea0ccc54b0ce615941db850909221bb442d88630fd220bc21b85a100e60704a3340f381f20a1c0aa815f082a074c5418a5d152e1b54376885b10b21eec3d980f3033215a46b9983c833303e420a81d314ba1b5437688591f72371c53a40f38a121b5453a8a6919ea5584a7f8f0d161e07a45e582990332072407987a70f4641c48f5848d205a408a0f5c6bf096e12cc25a81f51af22d5401941d3850e055437481d18aca07e20aac415023205540e989bf28fa07ac5788b71244e141c0e8885b10b221943888835100e1ecc3e984c30d621ad4a3d82430be107ae20a81d3137e51f408c85e70ce607441c241d383a607ac2f3838503a60ee496b86b10a0a1bc442d88350be2055443287d30232464438888590f6612b435a8a53082a0a1c07c8a93046651ec121c235203d08ce1198aee83a7055420a828701f2074c5b68aed04860c0c0ec42438a12105457686ef10ca1f4c430873715222e643368497046e1a644ff8b1a83a7074c2f3838483a7055408c81d32039055608c841501f21ba45ac8243048a2d1453b8ad1167219f436a86eb02aa2182122c41503d62cdc56c866d2321090e3748b59023210545a5972d2bf226fa11bc35529b90766548817b1635074e08c8415050e03e41aa86cf0dda216c42c88631f7220bc0ec81d3137e08dc0bd94cd214e2c8a11bca5f279e2a720ecc35503b22a5c0bd898883b30d5411b817b1636076458e42379522076454941d38ce60eec0f581d3131108ce37888650fa60d3cbbe8abd22261cf4a8090c90d0a15a40e082b90fde08862ad89f32e3e265a0f8c2dd23c905ee16e8a2681f307c433a86e901f242b442d8835023a535410285f5075e4802096c33121a903e6856885b106a19d4367822104ae2dbc67e81f102f6179c07c8233142a4eac0969382846742b443287d310b620d40f88ae52706592caf5812d875e04b2110c1f102f6179c11082570dd203e44a68729301108860f886cf0cea1ba408e9295040a1bb442d88350bea0ebc28b944483e305ec12b81f106b60d5c1198221131249acbb34233943a286450b422185ba07c41ad8fad0de2216c4038119044226fc5ae885718162d2c3248b60844307c41ad8fad0de204640bd825704422d4c40e8aa503d619245a3422185ba12a4ba48da883e3046433a935a810f159c33d968b08be021c0f8417b840e057c12b85e702f60d7c33a86ab02320154856885b10ca20d43e985ef0b9e08844f293aa82f70d7c33a82870d56493ca0d90ad0a9a046433a885b10ca20d43e985ef0b9e08849d5817b16d1088607090ca82f74d0c91140f981f208140bd8673044208cc1af89768467088407c820502f608cc50e835b058a42b41a2885a846703e41028673249e0a1c16d854b03d61aacb7b8b6f06b6288436790ad0dca02ec99386b10a42286a110c0f9040a05ec14386e90ce6493c11089ed13e21b3c856854b03d61b9467e88632dee20bc9938075228225942ce42218ce603e410285530d560d744ae417b883e5cac51b817b13de29f425e8635083e1b1c1c887cb15321fd20bdc677083e28dc0bd421b8c560fba109d63f0d0217dcc1a80328417340c01b41ff81ca127c3418f8a83f31ca41eb41f5806207b633e85e5049607b20f9c033280e582a0f8c071140107b633196450ccd079e9a5984d0cc90796035806f00da30849c288de838b02bc87140bd98d61ac405e41c38c024c520dec3611d5d06e6595836716bd05eeb95935a82cf0b2c4cd41638596287a0abc0f7243605ec0ab414184220bd2077c2db206e45acbcc4091858e01d64a1895d038e25a2023c56f0a9a03bc33784950db20d640a0868b0d1a058c9bd8fd10b3e0dc443887fb1c26011c2b7854d01de19bc24a86d906b20504345868d02c64dec7e8859f06e221c43fd81c51c2613f403a8090808f011c21b416381de107c337849502821a34345858b02c615fc72c851b02ce07140e181e52416161c5fd81b9037a0dbc5f48eff17c507962408485180630040348e4882cf162c0b180ef083e396424a815f18362fb20b1c0ef083e12542c5856f093e30120a0c56f0db24092077c14102c619ec1ac854d066615bc36c81e501de17748d7803b0dc2059c364866d220a1a1445492f70cc251341f393d52286195c373416783ca059c2a6856f1356125c27e91590b36) (q (ReplayFast.packedGroup 6 0x10443c409f8002052433e906b0ab601a403184b90a6632b4664866100ba2f340348063186613b465c8c311995017648a8367120d005e00081490cfa0184034806300ce005c35f852f0a6632046648d750cc2091c65c8b19295233146ec81df1866318427690ec802f19f40a681490ab6000403081df032a005cb8f8041041249dc5c0841b0395005e33e828d002e0b52020c2f32e7d003e2ad800100c2003c0a4804103be519a020c4b3013e531c2ad83d70cfa003c0a680af00ba57b443c8bad0082562202ec4b3298e106c33e855b023649dc0b6824b051601743709042813f19f4007814d029212cc2ad8bf9118a023c24481df0fde065408d8b80801f156c0c88d010366155a000c08b04ae025c04f80a100ca01a4033800f0002043c48c8927127a262433785452532038c3df86a724b1043e032806900c6019c087400180024a1a007c0010116156c007812701160194033834f014a07240e88dbb1bae09dc13982af2a6e27ca0e8c06500ce125448192990f8222148ae89228393022c0e48495039f0d9c48141c980ca019c6dd827b27d237443808de6824f4aeca2b951e814b01840328067121e240470987f3212601fc92588f480ff513c0898606801f0004042808b124e19bc1a7855b001e2464030806500ce26241aa929906ce1f0444294c11186106c2ee807f26fe3cfc2b48add2aea23fa03fc67d00ca019c125949317ca36dca9b87151a020462007c91900c201940348be70a7614e425d84b3097215a408c81f30d5e2622000c1d10e2e003c0008149029a01fc042816d0cc2199c12583b1132d0006007817d0302022c12b815f00ca01a40318067014a0574000810f821a1fcc219890f120624948189298821b01940339093021a245c94c8908821b206403280690a45000604b8001013e028403280691232249c49e89890cde151407186cb17d62f840868bdc814b003c0e88717010a052c0b68780801f07a40e888c5257605f40428127014a14cc4cb90050de61bd400740a5824e07440f482771f9e06040c28085011602946c68065021e246c485893f12720d9ca3c410f83ea3fac13b88c50e2e018403381c911861b842ee8b070b72418c08741c9840a183c0e49371073a5a120e4c6d71b1a019403381c9039e15bc48794e11205029603f808500c2051c0a580a52d8e58c492a41cf80d2018c2e885f3077624ac0e7892c824f07440f482771f9e231438b807f010a022c12b8097013e028403080651232249c09389410d9207ac49e854501c626240a380a51186073c49b41eb9232019403394bd029e14cc4cb8e5d1312401434286cd16d507a60e888c50e2e0604042808b00c2019403381e903f207b448c8927024e25044c486c906aa4a643e08715023215140f5893d2bda46044cb41f980fe0214045834f028e052c1268889014a07d40b68e8e83db01840e881e9118a4aec38b817d03da00c401785e308360e8c82681f90cba082cb84864b1a19082e7b687010dfe082a0fcd0eb2b4107b603081d1118a1c5c042808b03f256840f68997224610720f6c07f011607b43f7814908322c647f641f982fa0614042824b04e6197c0198fc102061b1437986e30dc21bdc7d595e483d302140458fcf23523524125839d0dfe535c1e841dda532240a087d2810a26043c5bf8ee083a306141eb4003ab56000a0e4c9151272241c491892b0776153c7ba41ab98e6336c3098cbe80074b2c33d81ab259619ac2b0872700c6019c001850f0392137ca8982fd05ee1b0c35e82df05c21c24a1b85ff24320a04b8f85bd0b5a531c8ad86590c65000e0d592cb0cd6057c0328067274207240e8800303f2077432c8dbd080236e2001d2cb03564e840e8815f00c607a400141f98ac21c9c0be95a90b9a5ad20e8c1d1079d07a604b800900d2018c0f48659196e1d8c66341e9812e00240318067190a1d8c63e41dd812e002403280691bc233c43b18dda83a31c9c2fe860309be596438441aba59606ac0c08053059e07420e9c8a1058a22420e8c06900c6019c649865918ed07260318067121a238c48f891d06b60b1413583c883574b2c26f806500ce06ac32c8db4835701940348dce8333236c36d94e082ab2404a1d88f2827f05bca4490ca81fb230c09f806300ce322432e80fc827f01a40318cca827355ac46140f9804e00bcbcc8d3e81c303844ee81cd01c227748f0944f0dc60cbc16d820d19a22942070c0f9027e42b442d885910363ee4070815503320d8469c935902722abc2938aa68333055407c813f1a8a15a493d8aaf0ae62a9a0aac99d215a21943e99713133a03842ec8205215a216c3d582db02a904fe09f90ac82ab523c1a5413f81c2267416582db10ca1f4c07c8a21133a0e2c1b0834b047e176442d87ab12da0814420899c81f3223407c89c881cf1b3c43f813f305903864e490ad10b620d44ce82db01f206640708155181615cc38790070a8a37a46a290d517560d84443882681c3066407c90ad10ca1f4c42e899d01ce06ac070896c835719cc33a8a9a81c342b443287d310b60b14865835b040e038442583451471039e3638ab717564ff4073836126b229520ccc0f9215a267416d8199144206ac0aa82db0cf6105c23886bf0d721794a8781e7104e0a820d5c85b0f56146c60596cb0e1e151c11f89f128ee29520ccc0f9215a) (ReplayFast.packedGroup 6 0xdec47983691b6d005e3718034801715a4032806729c20d9c36b86db0db236dc1bd81bf06fe0acc6da8dad061a002c6a9400f9136019c0078023002e018c64381810082513c1bd88f506de3b4a020c00111220d9c02e400f800222440318067001e2624480856d121205bc3d787fb1c26105c481400f8002003c020856d00ca019c1ab833d0f7a1fe402e8917082e384c487405d80ca019c1ab833d0f761f2c57240418046005c043804100ba025e0c0944e8083021c020805c810f0da4874405d91ea0d9c479404180c6019c1978c788047005c000865d1b22010402e800f012e008ca8a88c3257e3e82011c659030a1c7432f905d02fa42c437f86f30e0202ac05780bf049e008c5ff86c502064bbc04380a529ee38442cc8f468157364498e93e2812f000432e804100ba018c66d8ccf0d2e0b3c64b405d8cbe197400b84770002063424f805d094d010600080170082025c0c6847717fe027c3708f070401027e34388c2812f025c02086590002005c1678001001e42c4031809f0156165434b8c59193205fc8d340ab80c6027c2c886971929027e031871f195d025e020865f0cb2000432e8017030a05f495d871d001e417404b817d0156027c37f8e32815716440e98e02813f38bc34b8e04812f196432f865d20ba36442c9809703a6381204bc6ff0e061bd4b52979111850106020801680bb02bc6d8909a8083018c000800f0cb219740208bdb00ba122c04b8c670b1e15bc475869f1229025e0008659001e010402e84770cbe19746c8806302fe41f4a9997071966352c6d8944d02ba4afc07e405d8cba018c66985910b2a3364633817f0e3a1bfc66e40418002003c32f86590cba06140be92bb0e3a417402085950b263e5c37f8f9a808338d471985910dfe38ea00bc0170cba005c000806500c6196432f8041189a37ac95d8de520ba1a5c6e640418082017495d806500c6313a02ec06500c6025c95d8c39013e312c2c9805c813f019403187051881025e23b8f828083005c32f86590002019403180411892017482e8dc91bce025c6d280db030e533c0118cf30dfe3e646ee8de30982465c1648910812f01942c98de30e0a374202ec001001d010600b865f0002003c2ca849500ba0104487856d1b62245a02ec8e51b6215b4476404180c6019c09f4017802e019c0328dc328d2000495d82cf1b761a5c6d9401780ca019c6df94690002005c95d8dbb00ca019c00785911b7a1bfc6e04017a8d2000403280670caa533c6cf800f0b2a4aec6dd400f80ca018c0338919131223bc004d2990f7a1eb40b74001813e000404b8c4700c601a40338c810012003c656904f032d003e034809700c6000400780411999003e000806300d2025c0048c472e0232b404f800f02ba30cc00b8cc900ba13b465c80ab00c601a403392af190102ae03180690c42332a020c0170081027e00780090002025c00b806300d2030c623815d186633248368cad013e121c0878cb8813f01a403180e2812f005c004800f0002018c04f80c30182120c23f837f0156025c0ae92ef17fe197c36286e30dc202b44618fab01fa06aa04fc0170012003c000809f015651a4080806300ce5c0463d811b271a43ac07b411b80ce018ca34815d1856321c7f59681021f13b402e40f7a09a00bc07b8fef25be1072080c2ab218102ae0009469001202ac86890c08157000400b811a813f005c004800f0002018c32e809f0dc61b841bd88c3257e3eac04b81ab02ba02aa04fc009001e197404f9271012e4bbc5ff829e812f005c000806500c6313404b8c50813f197400080610fde027c2b388a9020253ac0c9410191521fbc0008061035a051426a8033009a27d2055c0fd0159027e00b8009001e00047f5841d1ed200bc055815d2a2202b4087809f123103f602e80630e3e330c2768c36815b018c6588cab185a13b449b856d126902ae00b8009000201940318c4d18a21c7c62183071881005e007857e8013003c0008017015602b4a318008815b01940318067015a03040a38c3f2e164e6c69c400980020194031806700124b2204bc71f1885002600b91b70002057c04b800900c6019c07e8347271a321c63c951b11621c0c62b8c2b1ce2321207ec2490296000400b91b70cf603f46f6975d1572013c0dd40fd8156159c21c81ff0eb102ae33d806102024dca00bc0fd002e003c000925501560934a348183024e3da43ac86e325f9049ea278b0a8237018c0338c8b190e1c7c63d40fd8002018c0348067049a3202071cccd00831c7c66440178002018c0338d35049a0bcc63c400f869e003c000806100d2018c033841700fe27d464095a7263e31c411c8c92801f003c2ad800100ca018c033804101c6005c0c88c3f2a66310c0e78c4700ca018c24a84191f4a3122071c11900ca019c4938989137e19bc1aa92990d96461204fc367131101060528918802f19f42ad800100c2005c5fc809f0d7e178ca63865f0081027e00b8bf9016202bc2ad867d029a00040308063013e531c20d80410496197401980e32436013402782212352039407e86e1289a1b143bf83091942316c65288b881fb19f495f968301f9038e20d80610002156c33e80410cba02c405783d700c65a5c43c8bad28b217dc07192bf183203f632580fc81c71b84a2686c50efe0c246508ca90d2e3232020c28b0512))) (q (ReplayFast.packedGroup 6 0x24fc1a792991215025e03480651036021c92487bb012e0024000806100ca019c446820f00fa24fcb9492990d0a242cb63824d05ba5e1204bc0650f7600240008067111a1b3c94c890b049a557c020c3610081021e3d58001126217641028047111a239a023c00900c6019c1ad826c802f107c42c8fb90fd21eec3d580090002018c0338673010e005c14388f91f5e41944828685008e239c1ad9250808f19f41269395069e011a00bc0010fd2021c33988650fa6206c3dd800900c201940339299120a0b8c00b809726b6154c4698f5d029e2cf41a8825329d5025e004835b06ba239c1a788d2802f000433988591f72217400486c7125a554c1ad835d11ce039c00b408780d2018c33992a080ff1e547ae8fd680831c8c78286852c42230a01ac6e529963cd401940238ce2018c033984a8013000403180670046238433882c7215a216c3d58269040a081c0044023800200d4030802311a20104480835905b6223448d86cf215a19b467e96ef10b63c0429f85470aa2246441a890f07ae245c48894fb173612ccbcc9393271d010601a80012abe0d8488986850d0e04e2011c0350002017442c8fb90082557c1b091131e0a008a020c0411201017685680008083000401a806100ca01a403382db111a246c36790ad0cda216c3dd881b00820cfc389805d040a0824107924f1f9a230c2e786b10dca14947a5891680bb000401a90ad10b6201c41a888d12360b6c17d926113ea042448880bd121d010601a8001111a246c856885b008220d433686cf05b61acc19a8fcd054a0674102890f0a9e49844884041800242b442c8fb910b61eec33686cf05b60184032806722260d0478286850d66230c58987ef216e3f3201ac00100ca019c47a86d50dda216c3dd803511c2223448d828702f6240404382d8806b000447a86d50dda216c3dd87ab0dd2019403180670ce20b1ca7e826929062402007c5d9000100262ec891a800322840008009112100060008897058a018c03383690ce204a2000c05d06ba0024463800100c2019403180670dc60b240b782cf0f5a1f3c1c58361065e0b6c6e28327064a48940db8f868013002445c800f0082231c000806500d2025c2eb8035122e151c03f92491042220c0f78c13021626d447a88c32f16240203fc041122e231c393806512222454287872101d6027a01ac097001e026403f8035118e1c9c1eb855d125500d604c854706ba019403486cb24922064435803481330d74463867d0e4e0104000806500ce026449686cb0aa21c742af892510d6424c94c890904225f4a04cd2d1118d025e0078041013224fc020891706ba19f4463872707ae017c2ae8925012e24b204cc8c70e4e003c01a8099122a22f41ae809707ae157445740998a8e231c393806500d2018c70a881f0ff20f5c2ae807f12364a7c488407f80ca01a4257854700ce04eca3c872106c21a149ca804a806b19f4463805f1155003e03f8821001e00d203fc0410002005c46b40358002233433e800911b2234402088c70f7e220c01a9065049a1a1402f8098808f2c2cc18400f8082000446b80171042003a00bc06500d2385446a400f8f7e003a004c04100020194034800911a2235c2918017104623343e0800f806a01044638001008d002602088c7000200241ac835d1202245c16e925530720d84a27800f11e900264508041118e0004032806902ee071c3c18787103204343e885230012011e0f7832f12c10026004838c80830004020807f11a2026c5058901008e245204dc07f00820004468890f1c2619bc3fb87f30ff220c47dc9093014a240404d887f2fa6246c10285ee814b1534032806706b20cfc3548854812f01a4031867307760f243fc8c5480ff0194033804100ba05dc3c1909325323ee43c287f90f1215341ae88c7000201840348063086601fc04b8a0b1582242c47985d70786062204bc903013624a203fc6c91d750176000888a808319f4463805d0082246202ec67d118e000402e8a0b0136010449389410ce623641ae85530d920194034806310aa1c543fc8789086a05e41d783bb02124a6c4df405d8cfa231c02e804113110176032806725321eec3e5977880831c9cb3340358002019403388cf25322342011c9ff1185000e03280672531000646380030001005e1b4800f80ca01a429190ab2a8d00261b488fc8003003c004806300ce0b7400086e3289e0cbc5c78377002e0d4412e8c78802f1b8c1978b8f00ca01a41a380171b9d000600482dd0002005417b4001801e22840008109023a225c1b489630286225a007c00900c201fc005c2dd18790026005832f00160024032806900c6327c04b8dce80170024000806900c6019c1bd800b001e237447983691da232b416494211de5003e000800b00ca019c94c87c1110a003c47f915d11f5003e032806725321f0444287bd0f5a003c47793cf11d5003e031806702dd002e03288e11202246447a835721461f04442957d122900260008065001e15a4005800911c2240447a83572146431caba40098016003c2b4800100ca018c033802300120552011c06500ce066446e400b8016003c46280178dc601840328063289e044c19782db23c231041d58fd7207d002e00788c500ca019c0058017065e36d200bc90100ca019c1bd88f506de36da005c00f118a0194033800b002e) (q (ReplayFast.packedGroup 6 0xc018802f05b600ac1d2801f001a4bac1f680c3045a0304a1380b12bce47ec37180491eee145428b855d20c60bcc16a8e4c8093000c16d808323f5003600183a5003e00bc01582db001a47ec97595e701064fea006c2db061e47ea001c097010e0cbc02480c90006597c024925d090e0034043830b065e34ac1f585150a2e4f64b4a8ae706710126001909d07cd003600680c107cd00360438fdb1eee000c19783e7018603241bf40039a560b6c1f383eb0182000c10186290c365b42001c3e70182021c1978d2b0a2a145c001969b240a0ce2001c087065e14541f38461018202c405b915b07d64f5c7ed8d2b05b60bfc19686290c6e089c7b18fb3099a01748838d8f2fb6012400181d702be014c7898f031c023262001c001034e000c006805305465a2469440879fb6021a04bc0b107cd021e1f593fb1a560b6c807861b0c520b9c73d920d2471020e37186250c9d01fe6b5961080d30deca59807880cf4034174925280cb1c9c28781e3259d018e16382cb14f101762948fb2808f19c40e3963528a5010621c954c807309e468340238046270c01c804b133e0d9c88c82cb209201743e989b90cde011a011c0230072012c4cf83672232272c36c8d09059641249f289dd276a1f2c34285692f961eecb1095251a01008e01c8023133e25bc162805c8047267c01c804b12de2b943e987cb058a0d9c88c89b90cee01044ed80471386008c4ac80d70aa6562c09486a50825011e36591a0808326e44cf8039009625bc57287cb0bce1e5c020854f138501064ed802312b2011c4b7403985ba019403180670cf600e44ed896f040e0b1c33686c905ba267c1ad8041182e20f4428853f270650fc7d8871d075e1a1424584e32d665f0a033c03913b625bc10382c70d9226e457589590046270c4cf854f06b6305a031c03913b619b416e925706c20184102980b2ad6272c34286d90e46220439b943f133d018616e9257049a4594c168d3505520b5404197d2807300e460f896e80730184464803900c6085410682dd007a032417b91d10e760cc2031c2dd00c900e601c82dd13ba5bec031820500cb00f417d4063858e1a6c4238fb9265a0d84929823f10921eac420899e80c300e446489d512de01944ac899f00c6274c94e84110d0a0f1c03089c280c723244ea896f007201944cf89590bae19fc2a38063007e270c2e483c723920bcc2db40658bae19fc01181511386274c031c5430d960b1c16e899f06b6214c60b8809040a3e02030c6cb0aa2213201cc8c90ce219bc4b789d51371008e08e8023137201844ed8037133e535416582050071018601189b90cde04742b288c917625a7c71580370c0225bc06f8a81059e124c4cf835b296a4ae2011c99f0596017406480a3004501764e586d9133e012c88c8367276a4f942b498192f95008e08e899f11925d3417b8331006e0f6c011404793d226e2011c2db13b625bc33a82070046010441e8811110e17d4b1d83f50802274c27889ca8083081c33a835b058a1f4c3d88ae50716099c970804a8047276c4b782070cea0d6c4e1980d293e402441e85430fa6274c57281510095005e0ad8159005e02fc0608d42801f349c447800987f600da001c0d1013a3192000c001254e017400187ab0012018c033816f1121000e001824d001e0004374806124aa0b7494285292a72005ca3f982d201a4e3c1878f852d51005e001800f0412008ca8982dd040a4a1492a8361049a21647dc881b0082054c00b804700ca0004030852904123ecc36285dd11861b442e782050176411c492857312450196000888d00ca01a4ac68e15127d011e03085291f661b142ee88c30b9e000444688350dd2019c2db83af019a17c44d58e531db60f7449c4017861e005a020c0232a26093416e95390a52495403096c70eb60adc3b9402385ba018408e875d15cd000e00086e900421eec001401799d20002007c001002e003c0118041111a24c2001c0030011010600080090046005c490841510b23ee400787bb00ca019c367929905b6241492b824d0081008e42c8fb9002e003c40d806500d24924011804700fe22d433e80010dd201845058209041e545c79f959f24fa021caa5922501721ca493e8417014201a403394b90b5616bc2d9821b1ffa40fc76f8d6f1dae3b740d88dfc810f105c33e80010dd20ab47f3885e80ff1eec004800100ca019c36792991206093402081a0808f01a4032881b24921eec004800100ce011c02a8925069e0772023c06900ca206c92487bb001200040338047127e4a6420a890905c60934c1697812529011e50589f5008e1b0c97982fa808f105c2ac959f222e4a8c08182fa8047003c4468000801f206c030806500d2011c2eb800f040a01fc924802311ca23b42ac929d0e5a0ac498e815101a64cf2011c2050f56008a03fc7ab0012018c033826511cd011e3d5800900c6011c03f938b11cd01fe02387ab0012018c9c5806900ca206c92487bb0012019c47288ed253223740a888cb0cda28aa023c7ab0012018c033816f11e1005e42c8fb9000200243638017010e153c04b80470bb223c41ad967e808f1eac102804711e201a4032881b24921eac102804711da107c3dd800900ce4a6446e807f119619bc515407f80c201fa04bc06900ca206c0439249083e1eec04b80090002019403385d900aa) (ReplayFast.packedGroup 6 0x17f497490dd0192006cbaa84d12f760bb442f963f29d60b9432e82b10076063c06281b501aa360200dc013001e000c372800d002e0c4427793dc802f175437282db25d240dc16d90dd27da1344bdd91e90ba618048b8965f059a0792009c00f0dca003400182db0026005c00d928f009e03d485284d10d8a2c44975401b8036004a00bc01700370cbc328401780a21b9416d90dd0386186407c93a3004e00ca009c00f00061b9400682db21ba004c1888f6e80273cec1fd8f4f23ea0bda007c00f039a0b6c00982fb05b6003c325800d002e0c5486e830d00260ebc001820500a24c5401383d30ac6006c104805d2e661a0cb7394151bb21b1439485bf0b5613d468d85cf2b3e38b4a778bc300461c7c378885b10ca20d43e985f10372020430a838921922cd200dc0510c9645f46838d3f0d7e068c27584490056397200bd0370027003c325800d00060b6c00983210622437479d91f5003d004e007864b0006004c79d83fb247a016a009c00d001e192c00182db062a0bcc86e90a523ea4dd408e84eb0892470ca3087290936127426c8e4c801f003c00b801305e63522009c00f001a004c00b831126060b3c00d85fb1c99006e00b82db05f60034a938315041a0d4c0598130802f0b6c17b8003001e00340098f3b07f648f47a7401380060cbc9a3979d26fa03d4a27400f8c9e18048f0400d801a0cbc007864f002e0034009800f00360b6c93086e5065e42942ec80228037013c372801b2fce04842ea94ca8037013c37282db022e134400d832d2cbe4baa00dc6e505b6571a007c013001a0cbc00182db001e1b940cd90dd00360bec0278f0915ce01bc03582cd0256224a00dd0dd2c065354852937515ce1a0ca6f400f80260b6c007801b09ae0bea00dc00f005e0032007c00309d6004c006832f05b6005c00d800f003a50bc760401da4c234bc4fb80550045003e0148031003a49846a4946126ea11248e1800f2246039426c401b802e003416d8313003608b4014803103fa007426886c480374d2c006801702e20c4c027800309d6004c19782db016a02fc06182a704464374a758ae70066518496695fd23e650bc02080fb050a49142ec8c690b122aa47ce4017843a004e006832f0006004c35c86e50626504400b84eb001e09d4b284017801a0cbc17980130d761b9418783130036504436686b9075e13d428a84d30a2e009c01680170b7e458200bc20505b60bfc011803d2eda19c410492df24ae2e7c0838017207e09c46b6403d9b4227640b380fe805b13d410283af004656bc3788da110c226dc39b81672bfd006e00d82110c06003419780130dca504418986b905e6000c16796af005613ac28a84d30a2e23a4049871d0b7e04947168d3d19c235ea015d6af295211f41128e0c80370844301800d065e004c372941106260b3c00d800d065e004c3729411061e000c28a84d30a2e1c7468d802a8037000c007401385b6006c2fd86c5003617ec02882db041a00f4b2f8f4b001a004c1979411005a180c17983af00064a441a98515285e041427584470896064c8fb8c5f12a2008c4de955b129d00f60068013065e504400d802d041a17ec02882db065a4d04a7180b5017e030c7a58515285e1624a73402d841a17ec02882db078a00b41969341016a3ecc6fa402d841a0b6cb2f8fb30d89006e006832f0026504402882f300060b6c86e931507a6009c00d93f9087213ac265917d200a1b14083865f2182170c06e90d080370b6c009800d065e014486e83d305e6006c10b8d0703ee474a00dc2db262a014486e83d30ac6009c104805d2e661a0cb73810709ea145c0f38d1b0b560cb415683612b9e008c01686648027014416d801b2346006c00680030026014419782170ca2066a009c00d0036009c02882f305b60824b7082db00ba000c009830b06c20cbc8c7851709ea5ccc80c863d004600b63428fba80270cbc8c7851729161a0c00182db2c4608a4009973309f2346c30e802b8b5653bc5e1871f1f19009e02880292bb6085c341936080370b6cbe685fb00061804a9a82290c72180c00d806f00e202dc8d8401b8bf6000c3008639041a0b6c976901b0bf6000c30095350452003418582110c060cbc16d92e90a2a04142758d39116e10e46c891b0801b0b6c00686e524720c9c113965f05ea015c013801b1782070c2fd8a57268e3e22013c2270dca0b6c02b801b038604ba00dc2db1c6e03e2006c00305b6006c19383230dc64d2cb2c805128224d0405780c3056a0034ab691348037006c32782db004d006e16d801b004f1b8c194905123c1006e16d801b05e9007e1fd8f4e8037006c01e951280370b6c8288003209e427400682d329b50036bce81410a22090438e8f3b07f63d3c2dd85168007000c015802d00360e6c69582db2f560144006401b8736007c69582db004e006c92194af27ae3f6c06180b1213a0cb4193862f07060cbc94683d5285e1454b0191391f3d00b6001839b1a560b6c01694f1009100b600185dd295d00ae001802d0056012692180c1026100be19785148057490c00f839b1a560b6c84e832d044e0faa00fc01f0bca490c12997fe803f45c41cd8d2b003e006c677802b22da4a34921803b230500ae677801b073617742eb93c5178258749c7401d805a00740639434803f45c416d803325da0036027821c8007)))) (q (q (ReplayFast.packedGroup 6 0x2c7c7e18ba0807f1b2c00d87f510fa004c01f810b00822e845778933169101063658493076a05cc9c882b900e6534a01fc0350036293c5d18b670596446a01dcc631726154c51e4013806a004c01f8a3b00762eda01fc013001a00dc01a803f15622bfc5b39813174500fe00982cf006e006c031803b14f23b3c50d8b4900ee2fca01dc06300260b3c0068037003600ec01f836906ce27f45308aef148e2b0c03b911b012a2f6201fd0491a121f3c39b97172bfe2e8201dc0370c8a005c24f95571e25004e4cc8035002614fc33f82cf001a00dc01d8ab115022bfca35945d078e122c22a403b80c6006c009853f0cfe0b3c006803b255627e44f3813d178a530a01dc645283a005c77782f30075004e4cc82cf001a00d4009803f150201041988bf0807f19fc167803f008e2a7c68483c70fce2aba023c2c519f234245fa8bf10c8a1c14b2d8bb8807f00341b4836714c22b0c26f803e802719fc00680350d960104009836913fa2984023805f15f5004e01a800d0d96010400d96e914c2018c68486db004a2abc34286450dc2004a020cab115fe33e201ac00d050e00d201dc11911d228ca01ac6cf001a00d457e8ad50bb22234102813314c100d6019888d00c61b3c00d86ed10ca1f4ca3d8998803700d400d835d16c6012401d8040809342b400d835d06be01243888a79007b21647dc86cf10fe5244030401b943600ec527803514960a1c85688610e6e01241ad89eb2b4a006c342956b01c100ee01d803d00920b74025832f140d012e01a8961009100ee01d8a4d06ba2d9201dc03b1436012c75489fc809700d401d8a4b00920b74027403b80920b7401a835d00762d8c025804f865e478437182051065012e56a81bd24a900d601a8049983a2c341ac8a1a806b307c01a8c1f00750106527835d16cd00f601a803b86be0d7453c403593d60d6c50d403380660bfc143899a806700cc1b482ff050e1b54376911310ca1a143e9803507165b8c507835d2ad6295201ac16306d20d74824403386d24d9a018d5a72c3d00be0ce858d0d4500b68b882dd2a2640342ef90c5009a00e4bde402b801a0b748f29637201a0e04929941b155500a65148c0d2611009e10285d8803f220439b943e803b137c86a401b8d0e1744336807b01fe08d492740178e4e137c4a440138baa280c31d401186623bba000c00122ed003e0008756801b00dc001c00f065e005c00f801b0026007468d82750b520bcc00680030c9e3df433e80271c9a0044185871f2ead009e23e8026803f1b94007801b00260bcc19782db0bba557428a401d801e006c179832f001a000c6cd865121ea17643408a81059e3bea00dc013002e003c00680030036346c6cd9187181e0b3c0298efa8037003c19786790ca2000c0068017003600a433c871b0e2e19ac007832f0026007410284f51b36066c2de8281003e48bc23e802b2a6a33ec35f85cf015e0adc15896eb09461444929817500462dbc8d28a411c8100ae1978219004619f43788053219900a6007801b0026005c197800d000614542ae84e1096a12dc015864d0052366c104820f2d86346c80580a90a2100ae10a820d1fae402c32780a9205e5f62014c00d0006003c197864d002600ac27a80290de221943e9885b106a012c0169757005e0d9c4ae402f95ca2e5c4cd402d8056003c025800d0006366c00d8013002e346c13a832f0a2a5f7c27a80290de221943e9855d09c212dc94d82ff061a0c2c84e9511111e0224762837315ca35b2015c01309ea003c197801700521bc443287d310b620d400685150aba138425b84b5003a006c102800322e2209c0708fd72d860d843268d9b1a3619acc0292d927fa266a014c00f065e008a00ec6bb0039009e1678693056a393200fc6390d7e0076b7585148037003c19794d4802700340018641001e0cbc0098651181e0b3c0299228802719043a882f3002643d432881150d0217645409228802f003c197800d0006006c00b82f30ea21904245801f03b6386c00e89d70ca2303c9268074803f006c0068003001e005c3a8832f093e190432885ff10bd007600680030df9005e00d800d00061d44007832f0036003400180170c81006e007832f0a2d005e24f80138c1a1942007c00d00064fc449d800f026a3822007d1e9206e0134006800312764fc40078c9b0316004c00b8373023a144a00bd1e9001a000c9f8893b206e003c64d8017009a062c00982db0282022c0e2801a802f01340c5849f002716ec68d844d25e1003e00b8013001a000c9f8893b23d240dc00b8d1b04ea5edc0078073038215840c8806d0b52162c089811d02be032c02682db0072376428a86e3268e05940e695090412431401a86231e620a5ca5f80e900020fd4b9a8d7e802f40dc007811d001a000c289893a801f003c006800327e2005c00d93ed24120244bdb401b802e40dc006800327e248b48f397b7093e0244325845701de0c5a00bc0130006003481b8a050dc64d1c0f081608027003400193f1127647a468d85ff2459003e006800312764fc405780c3001e071468d851109460034001893b27e216ec16d8fc52d26359c502400f818602bc006800327e2129c06180af001a000c49d93f11a361444251800d000624ec9f885bb113e0594502400d801a000c16d800f0dca004c2ea8017065e0c449ee86430c02) (q (ReplayFast.packedGroup 6 0x5c52c89e3003603245b7401b911a176410686790d8e308c00d8a75026e299a00bc6e9111a0b3c2ec82c7002d006601b800b00221ba432790e5111a0b3c2ec86e90596005e30083312f6d004600580130dd2223436786ed059e004419891ca8023218439b885b0fd20b3c8e883af0cf254fc2eb971b006e3b3c0088a7508624d544218d470a8a29fc53d86850002005c740942880230b1c0084013802633a400585d90dd2007400c801f0c9d006610a8679006e474400c91831a36506200fc00b003a33a42ec8679006e1804872801f1a3624ea00fc00b0bb243943008ce900050076005801319d2176410a86e9006e127c00c86010c9e43949f84019806e47448c1979c8027002c446963f0d9e1bb442d880719d20b3c00e801300323bba009c6e900162234b1f8ce9004a004c36786ed10b6201c00e96f701921bb443287d3299a00641c5401d8dd222342ec82152eca009401b8507003e034c00e401399d2002c2ec963f111a1ba401b86cf132a141c375885b100e004c01080258ba6196c064965680430854bb28995003e034c8098ae10989007e2eb84710c9e46ac000401d8d3a0002009c6cf006e002c4ca85070dd6218439b885b0fd21eac67485d9040a22343748037059e3b3c0098a75058e00a477780c915a5004e33c85d70a9e0ed4218400b803a10543748651050e42b442d88350016047419888752dae3ca4339977d1e49002e01b801d215a21943e9885b100e1054374865100260a1c1e78021004a0ee4460800100160dec00f402595da2e7411b81d8804342b442d88350dd219cc1db93390bea3cbc10294a305ba0c1ca668f58803f0f3cbbe8f588027007407982870dd2007c01083311d0212cc6a890d51a625cfc078841b0025008601b801d132a0ee428386e9082a0f3c19892fe803f00dc00e8001003e26542838d1f1181007e00e80f3006e0a1c3748331082a4d44b6b93a126d64354a568b550ca219f402c8d1b2f39007600e86e9003e19f403e8025004215949b5811d23fe048cb6a80270b7e1ca2013c67d25be0654ad6808527f24544a838660804b05ec010401f803e0086019897a803f1ba4096801d803a1ba401b97250de221647dc897b13364194019835b06aa1a144b588f70041007601b97250de221943e98d9d1336059c1c540178cf2069401840138e3214d42d5808e800300044cc4003a7e200da000c0030002273a007c6e10e4e05aa000c001001e005c0098169003a042c4b38369023250ecb748bae803b00344bc400f801a25e4000800f001a004c754801d155e0bb45d0803702d219bc8038bb9004e0d54020401d8002003c7548013287619e49658bc4801f00340018afd1d522f52001c037001e000c4bc400f801e0d6c01a80630cda0da436d8013004a4fd423a815f06b60e2c3e587ab27161f3c39b8835005e4e0ca2e83ff019d003e009801d006a000454a801f006e2704bf993c9001d007e01a80010cda007454a8063059e0da417f86c90bce004c1bd8a6d1df23b8c076870527923e54a22401d802600d433680010d9219ec9658fd300c6007c1ad801d0085007e000801f0d0a00d403182ff0bce1a1c55786e10bba587c91b823f2b4e4104b528a6d0e0200aa00fc66d003d00d600080132b5600d433686c9002600ec16580ed003e1a1447b8037164a07544c4403b8002004c336946f1b8e21f441a84df10e900d6009800106d200d401d857f023a137c794946f1e4500ee00095ab002500d600080132b560462013c01302f62cc200fc01f20c9003e165867306d21b6c24995ff25064adc42488510d1a1a2c41a87e90fa60ecc6968437071e10340cf80cb0fd6003a000c023006a00340008ad50daa57cc430879f111a176403182cf14f2081411e81a90ce2086410f8685261e2d946ca848b2a2a00dc300915b1df500061658023006a003400990ad10b6218443287ab0e6e1f4c86480011586361c5308027022100061658023215a21943e988591f721b3c009815f06d241946e3947b071e1a2c3468711033e4c3c2ca80d9000100d6006803b00c600d401d80630046003433686cf0dda216c4308835107e0b2c56a8acf00921a141be803d161900ee011800d00761b3c33693110dda1a1442d8835008e03fc02480230cda004c36793110d0a23dc01186cf0dda218443287d3219219b439b8415007e2c7a024c67d0026003401186cf082a2d245b285dd2c4248dcad38feb0c862d6c44384fb1329011e01186cf0dda216c41a8415008e29e45a4949d006d011e01186cf0dda216c20a804714c22bbc1ad82070689011e01186cf0cda1bb443287d310c21cdc20a83692c0e2a5401fd5ff006d00ee006802316c62bf4af988650fa600d4556947a806b2bf401195f310ca1f4c5b18035046e2cba01ac17b0025006e856885b0f760df4afa8685014d004e01a80230036003401b8013139e26644bc8967173a0da4046945c8037003401b80130036273c4cc895312f21b241b4866d059643ec88d89cd182626ca00ac00d0029004e00982110d0200ec71585c9271e1dc408f82128077004c1088ced007606bc17a800d007e042c198403f801a27444cc86870dae006c165802512f100ee0098035003600ec01b800d008e00fc5dd8af3132a042c16587b51771011e0098211006a006c3378ba315de2d24be9810b0596) (ReplayFast.packedGroup 4 0x8ec77140118016003426f8015002600440f88f3b29b600940728078802b00548064013802a002c16e82f52a260134008800d03e245c400986e107da02c403c94da802747ec729910f27ae0304b9797228023002c16e80130e0a0bd4a89804d0df200ac8b8800d005a004401786c5201e177c00c80031426346c0c692c68023002c016864500261c1416e82f52a261be401580110dfe00340f891711382431436280310e3a009c1c0925301860adcb2e402d8016004c38282dd05ea1bfc01689c127c200c62b08512805b004c016864a805f1afc2669720805b002c16e870505ea544c02686f90dfe17fc2fc871d0d8a1324b904013802a00c4016800b2a26004c16e82f522e2192c7f886e10bbe070a016c031005a00340f880071c4a08e4017403185ba0bd400681f10422180416780531c4a00be00e8ee4805b0b7417a800d00d2019a008c00b001a00444e0806503b500ae26b81c2805315b44e34027ae3e00e2012c0211e91008e1fa803680430fe401b401f87fe00da00ec401006d006e2018036803317540164013873e004a005c00b0045005e2ee95a704561a44b3c401389a257f2008c2dd2a26055ca95400b801a002a000c5590001002e00580130bb20044300969f042a58fc1068fb3111a1ba401b864f21ca006436786ed10ba))) (q (ReplayFast.packedGroup 3 0x3fda00cc0211e39005e06180af0012000c253801b1e3d005600f8f1e8023000c00885730051004605f80c3000632d40048f232c260aa458a400380060026006801103f5000e0068003000b00441bd4003801600340018727002a00242878f25002e0bc42bd8005003e008478d95fb1e39005e0058f250df2070c78d8023003e3c7475c8f1e8013002c38586e11e42002400e8f1d295e3c6a00ac01500060824bb58007002e011200ac0531dc5003ebb580068007403400681fb0016003439380150dc21c2c287800f129240341bd952f002618a415390b523ce59cc0014015801a40340fd800d201a0dec6af40139cc2) (q (ReplayFast.packedGroup 2 0x4011801f1e3a3c7c79291e70c52003a001c009000a00440018f1c802300041188007000a00240108f1f23ce5daa001d4af2bce005478d4001800a004406180af0012000c0008007054e004c6ab8f250c52129c78e80211e3d000600580c3015e00240018f252ed6129c00b82cf1e3e3c8461d80010dfe) (ReplayFast.packedGroup 1 0x16137c006800100fe00140048001000e000c78d976b23ce448c78f92430031000e00180050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37965 : (runProg 6 (evenMask 217) (s37965,get4 s37965 0) p37965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h52 h56 h63 h64 h68 h76 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37965 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4966 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u4 Z1833 4),Z6633,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2602,Z7437,Z2602,Z2602⟩⟩,⟨⟨Z288,Z3884,Z288,Z288⟩,⟨Z1118,(R Z5245 u96 96),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z6976,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2816 126),(R Z7562 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4371 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨Z2250,Z7075,Z2250,Z2250⟩,⟨Z3115,Z7709,Z3115,Z3115⟩⟩,⟨⟨Z683,(R (R Z4815 u12 12) u76 76),Z683,Z683⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5673 u100 100) u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2449 u107 107),(R Z7252 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3449,Z7823,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z943 u3 3),(R Z4986 u96 96),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1925,Z6897,Z1925,Z1925⟩,⟨Z2645,Z7463,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z3999 u12 12) u76 76) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z5270,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u100 100),(R Z6996 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R Z7595 u28 28) u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4515,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1387,Z5535,Z1387,Z1387⟩,⟨(R Z2318 u61 61),(R Z7105 u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7737 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z5727,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2480 u64 64),Z7298,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3517,(R Z7852 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,Z5015,Z1044,Z1044⟩,⟨Z1957,(R Z6922 u28 28),Z1957,Z1957⟩,⟨Z2664,Z7489,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4030 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5422 u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2151,(R Z7020 u52 52),Z2151,Z2151⟩,⟨(R u121 Z2962 121),(R Z7628 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z623,Z4651,Z623,Z623⟩,⟨(R Z1473 u61 61),(R (R Z5593 u96 96) u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2351 62),Z7160,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3352,(R Z7755 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z758,(R (R Z4862 u12 12) u76 76),Z758,Z758⟩,⟨Z1743,Z5772,Z1743,Z1743⟩,⟨Z2500,(R Z7341 u52 52),Z2500,Z2500⟩,Z3596⟩⟩,⟨⟨⟨Z194,Z3862,Z194,Z194⟩,⟨Z1088,Z5214,Z1088,Z1088⟩,⟨Z1977,Z6940,Z1977,Z1977⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7522 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4203 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5444 u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2187 u122 122),Z7045,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3046 121),Z7682,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z653,(R (R Z4773 u12 12) u76 76),Z653,Z653⟩,⟨Z1553,(R Z5625 u96 96),Z1553,Z1553⟩,⟨(R u126 Z2390 126),(R Z7217 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,Z7788,Z3412,Z3412⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4923,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1788 u3 3),Z6209,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2548 121),Z7384,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z895 90),(R Z4970 u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1893,Z6885,Z1893,Z1893⟩,⟨(R Z2610 u122 122),(R Z7445 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z292,(R (R Z3974 u12 12) u76 76),Z292,Z292⟩,⟨(R Z1126 u94 94),(R Z5250 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6980 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u56 Z2832 56),(R Z7578 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z440,Z4391,Z440,Z440⟩,⟨Z1369,(R Z5511 u96 96),Z1369,Z1369⟩,⟨Z2259,Z7082,Z2259,Z2259⟩,⟨(R Z3119 u122 122),Z7714,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z693,(R (R Z4819 u12 12) u76 76),Z693,Z693⟩,⟨Z1614,(R Z5685 u100 100),Z1614,Z1614⟩,⟨(R (R Z2453 u107 107) u127 127),Z7267,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3458,(R Z7828 u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R Z4995 u100 100),Z961,Z961⟩,⟨Z1937,Z6901,Z1937,Z1937⟩,⟨Z2649,Z7470,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4006 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5283 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7000 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z2937 57),Z7605,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4531,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1391,Z5545,Z1391,Z1391⟩,⟨Z2325,(R Z7126 u52 52),Z2325,Z2325⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7743 u28 28),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5736,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2485,Z7308,Z2485,Z2485⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,Z5029,Z1054,Z1054⟩,⟨Z1962,Z6927,Z1962,Z1962⟩,⟨(R (R Z2714 u84 84) u120 120),Z7496,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4044 u12 12) u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u56 Z1197 56),Z5426,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2163,Z7024,Z2163,Z2163⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7641 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z629,(R (R (R Z4738 u12 12) u76 76) u96 96),Z629,Z629⟩,⟨Z1490,(R Z5600 u96 96),Z1490,Z1490⟩,⟨(R u62 Z2360 62),Z7167,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3372,(R (R Z7761 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨Z778,(R (R (R Z4871 u12 12) u76 76) u107 107),Z778,Z778⟩,⟨Z1756,(R Z5797 u107 107),Z1756,Z1756⟩,⟨Z2504,Z7348,Z2504,Z2504⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1099,Z5224,Z1099,Z1099⟩,⟨(R u7 Z1987 7),Z6955,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7529 u28 28) u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z387,(R Z4218 u107 107),Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5448 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z7055,Z2198,Z2198⟩,⟨Z3071,(R Z7692 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z664,(R (R Z4777 u12 12) u76 76),Z664,Z664⟩,⟨(R u63 Z1560 63),(R Z5633 u96 96),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2401,Z7223,Z2401,Z2401⟩,⟨Z3420,(R Z7794 u52 52),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z823 1),Z4927,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u100 100),Z6273,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2570,Z7392,Z2570,Z2570⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3724,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z908 90),Z4974,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1900 117),Z6889,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2625,(R Z7450 u28 28),Z2625,Z2625⟩⟩,⟨⟨Z296,(R (R Z3983 u12 12) u76 76),Z296,Z296⟩,⟨(R u7 Z1132 7),Z5258,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z6985,Z2041,Z2041⟩,⟨(R u117 Z2864 117),(R Z7586 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4431 u96 96),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1375,(R Z5515 u96 96),Z1375,Z1375⟩,⟨(R (R Z2289 u100 100) u107 107),Z7091,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u62 Z3192 62),Z7723,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5696 u100 100),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2459,Z7275,Z2459,Z2459⟩,⟨Z3472,(R Z7842 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),Z5002,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1945,Z6910,Z1945,Z1945⟩,⟨Z2656,Z7480,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5290,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z7006,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2945 57),Z7613,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4567,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5561,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2336,Z7147,Z2336,Z2336⟩,⟨Z3326,(R Z7747 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4849 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1713,(R Z5754 u107 107),Z1713,Z1713⟩,⟨Z2489,Z7325,Z2489,Z2489⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1064 117),Z5036,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,Z6931,Z1968,Z1968⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7508,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4071 u96 96),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5433 u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2171,(R Z7029 u52 52),Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z7654,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z641,(R (R (R Z4742 u12 12) u76 76) u107 107),Z641,Z641⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5606 u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2367 62),Z7173,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3378,(R (R Z7768 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4878 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1760 u100 100),Z5818,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2509 57),(R Z7357 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3876,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z5229,Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6965,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7541,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4231,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u90 Z1322 90),Z5457,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2210,Z7062,Z2210,Z2210⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7698,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z669,(R (R Z4799 u12 12) u76 76),Z669,Z669⟩,⟨(R u63 Z1569 63),(R Z5656 u100 100),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2408,Z7239,Z2408,Z2408⟩,⟨Z3427,(R Z7801 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),Z4932,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R Z6493 u28 28),Z1819,Z1819⟩,⟨(R Z2584 u52 52),(R Z7413 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R Z4982 u96 96) u107 107),Z917,Z917⟩,⟨(R u117 Z1911 117),Z6893,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2640,Z7457,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3992 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5262,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R Z6990 u52 52),Z2052,Z2052⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7591 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4443 u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1379,(R Z5530 u100 100),Z1379,Z1379⟩,⟨(R (R Z2294 u76 76) u100 100),Z7100,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u126 Z3202 126),(R Z7732 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4830 u12 12) u76 76) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z5712,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R Z7292 u52 52),Z2472,Z2472⟩,⟨Z3503,(R Z7846 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3780,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 (R u4 Z976 4) 20),Z5007,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1951,Z6917,Z1951,Z1951⟩,⟨Z2660,(R Z7484 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4023 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R Z5418 u96 96),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z7016,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z7623,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,(R Z4599 u107 107),Z599,Z599⟩,⟨(R Z1469 u61 61),(R (R Z5588 u96 96) u100 100),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2345 u125 125),Z7154,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3337,(R Z7751 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4857 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5763,Z1726,Z1726⟩,⟨Z2495,Z7335,Z2495,Z2495⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5209 u96 96),Z1077,Z1077⟩,⟨Z1973,Z6935,Z1973,Z1973⟩,⟨(R u117 Z2755 117),Z7514,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4095,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R Z5437 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z7033,Z2180,Z2180⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7669,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z649,(R (R Z4749 u12 12) u76 76),Z649,Z649⟩,⟨(R u62 Z1510 62),(R Z5615 u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2382 126),Z7195,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,(R Z7774 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4889 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1765,Z6057,Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z7370,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩⟩,⟨⟨⟨Z268,Z3880,Z268,Z268⟩,⟨Z1109,(R Z5239 u96 96),Z1109,Z1109⟩,⟨(R u71 Z2010 71),(R Z6972 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7550 u52 52),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4331,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5468,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2244,Z7068,Z2244,Z2244⟩,⟨Z3105,(R Z7703 u52 52),Z3105,Z3105⟩⟩,⟨⟨Z677,(R (R Z4805 u12 12) u76 76),Z677,Z677⟩,⟨(R Z1600 u96 96),(R Z5665 u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2423,Z7245,Z2423,Z2423⟩,⟨Z3443,Z7812,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),Z4955,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),(R Z6549 u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2590,(R Z7421 u52 52),Z2590,Z2590⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z4967 u100 100),Z859,Z859⟩,⟨(R u4 Z1836 4),Z6653,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2605,Z7439,Z2605,Z2605⟩⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,⟨Z1121,(R Z5247 u100 100),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z6977,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2818 126),(R Z7564 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4379,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),Z5489,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2253,Z7077,Z2253,Z2253⟩,⟨Z3116,(R Z7710 u52 52),Z3116,Z3116⟩⟩,⟨⟨Z685,(R (R Z4816 u12 12) u76 76),Z685,Z685⟩,⟨(R Z1605 u127 127),(R (R Z5678 u100 100) u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7253 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3451,Z7824,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,(R Z4991 u100 100),Z954,Z954⟩,⟨Z1928,Z6898,Z1928,Z1928⟩,⟨Z2646,Z7464,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5275,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6997 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7596 u28 28),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨Z493,(R Z4519 u107 107),Z493,Z493⟩,⟨Z1388,(R Z5542 u107 107),Z1388,Z1388⟩,⟨(R Z2319 u61 61),Z7121,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7738 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z5730,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,Z7300,Z2481,Z2481⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),Z5016,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1959,Z6923,Z1959,Z1959⟩,⟨Z2665,(R Z7491 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4031 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1191 56),Z5423,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2157,Z7021,Z2157,Z2157⟩,⟨(R u121 Z2963 121),(R Z7630 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,(R (R Z4734 u12 12) u76 76),Z625,Z625⟩,⟨Z1484,(R (R Z5596 u96 96) u100 100),Z1484,Z1484⟩,⟨(R u62 Z2354 62),Z7163,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3353,(R (R Z7757 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨Z762,(R (R Z4866 u12 12) u76 76),Z762,Z762⟩,⟨Z1744,Z5777,Z1744,Z1744⟩,⟨Z2501,Z7342,Z2501,Z2501⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1090,Z5215,Z1090,Z1090⟩,⟨(R u7 Z1981 7),Z6942,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7524 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4207 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),(R (R Z5445 u100 100) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2188 u122 122),Z7048,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3048 121),(R Z7688 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,(R (R Z4774 u12 12) u76 76),Z654,Z654⟩,⟨Z1554,(R Z5626 u96 96),Z1554,Z1554⟩,⟨(R u126 Z2391 126),Z7219,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,(R Z7789 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z811,(R Z4924 u96 96),Z811,Z811⟩,⟨(R Z1790 u3 3),Z6213,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7388,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z4971,Z897,Z897⟩,⟨(R Z1894 u53 53),Z6886,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2611 u122 122),(R Z7446 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z293,(R (R Z3975 u12 12) u76 76),Z293,Z293⟩,⟨(R Z1127 u94 94),(R Z5251 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z6981,Z2030,Z2030⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7581,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4399,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1372,(R (R Z5512 u96 96) u107 107),Z1372,Z1372⟩,⟨(R Z2264 u12 12),Z7084,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3120 u122 122),Z7715,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z696,(R (R Z4820 u12 12) u76 76),Z696,Z696⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5688 u100 100),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2454,Z7268,Z2454,Z2454⟩,⟨Z3469,(R Z7830 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R Z4996 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1939,Z6905,Z1939,Z1939⟩,⟨Z2651,Z7471,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4007 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5285,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z7002,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),Z7607,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z4555 u107 107),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1392,(R Z5553 u107 107),Z1392,Z1392⟩,⟨Z2330,(R Z7130 u28 28),Z2330,Z2330⟩,⟨Z3317,(R Z7744 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5738,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2486,Z7309,Z2486,Z2486⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1056 117),Z5030,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z6928,Z1963,Z1963⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7497,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4055,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5429,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2164,(R Z7025 u52 52),Z2164,Z2164⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7645 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z631,(R (R (R Z4739 u12 12) u76 76) u100 100),Z631,Z631⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5601 u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2362 62),(R Z7168 u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3373,(R Z7762 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4874 u12 12) u76 76) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1757,(R Z5800 u107 107),Z1757,Z1757⟩,⟨Z2505,Z7349,Z2505,Z2505⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3873,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1100,Z5225,Z1100,Z1100⟩,⟨(R u7 Z1990 7),(R Z6957 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2772,Z7535,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z389 1),(R Z4219 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5449 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,Z7056,Z2204,Z2204⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7693 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z665,(R (R Z4778 u12 12) u76 76),Z665,Z665⟩,⟨(R u63 Z1562 63),(R Z5636 u96 96),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2402,Z7224,Z2402,Z2402⟩,⟨Z3422,Z7798,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z825 1),Z4929,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6325,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2579,Z7396,Z2579,Z2579⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R (R Z4979 u96 96) u100 100),Z909,Z909⟩,⟨Z1902,Z6890,Z1902,Z1902⟩,⟨Z2632,(R (R Z7451 u28 28) u52 52),Z2632,Z2632⟩⟩,⟨⟨Z297,(R (R Z3984 u12 12) u76 76),Z297,Z297⟩,⟨(R u7 Z1135 7),(R Z5259 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2042 56),Z6986,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7588 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4434 u96 96) u107 107),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1376,(R Z5516 u96 96),Z1376,Z1376⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z7092,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u62 Z3193 62),(R Z7725 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4827 u12 12) u76 76) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1659,Z5709,Z1659,Z1659⟩,⟨Z2461,Z7283,Z2461,Z2461⟩,⟨Z3475,Z7843,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z5004,Z969,Z969⟩,⟨Z1948,Z6911,Z1948,Z1948⟩,⟨Z2657,(R Z7481 u52 52),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4018 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5292,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z7008,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z7614,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4590 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1447,Z5566,Z1447,Z1447⟩,⟨Z2339,Z7148,Z2339,Z2339⟩,⟨Z3328,(R Z7748 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4851 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1715,(R Z5759 u107 107),Z1715,Z1715⟩,⟨Z2490,Z7332,Z2490,Z2490⟩,Z3572⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3833,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u117 Z1067 117),Z5037,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,Z6932,Z1969,Z1969⟩,⟨(R u117 Z2746 117),(R Z7510 u52 52),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4083,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5434 u96 96) u107 107),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2173,Z7030,Z2173,Z2173⟩,⟨(R u57 Z3021 57),Z7657,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z644,(R (R Z4743 u12 12) u76 76),Z644,Z644⟩,⟨(R Z1499 u125 125),(R (R Z5608 u96 96) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2368 62),Z7176,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3380,Z7769,Z3380,Z3380⟩⟩,⟨⟨Z788,(R (R Z4881 u12 12) u76 76),Z788,Z788⟩,⟨(R Z1761 u100 100),Z5821,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2515 57),(R Z7358 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3619⟩⟩,⟨⟨⟨Z247,Z3877,Z247,Z247⟩,⟨Z1105,(R (R Z5235 u96 96) u100 100),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6968,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2789 62),Z7547,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4315,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1328 90),Z5465,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2212,Z7063,Z2212,Z2212⟩,⟨Z3102,Z7699,Z3102,Z3102⟩⟩,⟨⟨Z670,(R (R (R Z4800 u12 12) u76 76) u96 96),Z670,Z670⟩,⟨Z1574,(R Z5658 u100 100),Z1574,Z1574⟩,⟨(R u63 Z2413 63),Z7241,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3428,Z7808,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z843 65),Z4952,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,Z6513,Z1820,Z1820⟩,⟨Z2585,Z7415,Z2585,Z2585⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z919 20),(R Z4983 u96 96),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u117 Z1914 117),Z6894,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2642,Z7458,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3995 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z5263,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R Z6993 u28 28),Z2058,Z2058⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7592 u28 28),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z484,(R Z4447 u96 96),Z484,Z484⟩,⟨Z1384,Z5532,Z1384,Z1384⟩,⟨Z2295,Z7102,Z2295,Z2295⟩,⟨(R u126 Z3207 126),(R Z7733 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2475 u64 64),Z7293,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3505,(R Z7848 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3782,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 (R u4 Z982 4) 20),Z5010,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1953,Z6918,Z1953,Z1953⟩,⟨Z2661,Z7485,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4026 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u20 Z1183 20),(R Z5419 u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2128 121),Z7017,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),Z7624,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,(R Z4614 u107 107),Z609,Z609⟩,⟨(R Z1470 u61 61),(R (R Z5590 u96 96) u100 100),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2346 u125 125),Z7155,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3339,(R (R Z7752 u28 28) u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z5766,Z1729,Z1729⟩,⟨Z2497,Z7338,Z2497,Z2497⟩,Z3591⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),Z3859,(R u20 (R u4 Z157 4) 20),(R u20 (R u4 Z157 4) 20)⟩,⟨Z1079,(R Z5210 u100 100),Z1079,Z1079⟩,⟨Z1974,(R Z6936 u28 28),Z1974,Z1974⟩,⟨(R u117 Z2758 117),Z7515,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4195,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5438 u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2183 u122 122),Z7035,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7671 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z650,(R (R Z4770 u12 12) u76 76),Z650,Z650⟩,⟨(R u62 Z1515 62),(R (R Z5617 u96 96) u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2384 126),Z7198,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,Z7778,Z3386,Z3386⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z4892 u12 12) u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1770,Z6097,Z1770,Z1770⟩,⟨(R u121 Z2542 121),Z7371,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3641⟩⟩,⟨⟨⟨Z269,Z3881,Z269,Z269⟩,⟨Z1112,(R Z5240 u96 96),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z6973,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7557,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4335 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5481,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2245,Z7069,Z2245,Z2245⟩,⟨Z3106,Z7705,Z3106,Z3106⟩⟩,⟨⟨Z679,(R (R Z4807 u12 12) u76 76),Z679,Z679⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5666 u100 100),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2429,(R Z7246 u52 52),Z2429,Z2429⟩,⟨Z3445,(R Z7813 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),Z4956,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),Z6581,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2596,Z7427,Z2596,Z2596⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,Z4968,Z864,Z864⟩,⟨(R Z1839 u52 52),Z6677,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2607 u122 122),Z7440,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z290,Z3886,Z290,Z290⟩,⟨(R Z1123 u94 94),(R Z5248 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),Z6978,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,(R Z7566 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z4383,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R (R Z5509 u96 96) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,Z7078,Z2254,Z2254⟩,⟨Z3117,Z7712,Z3117,Z3117⟩⟩,⟨⟨Z687,(R (R (R Z4817 u12 12) u76 76) u107 107),Z687,Z687⟩,⟨Z1608,(R Z5680 u100 100),Z1608,Z1608⟩,⟨(R Z2451 u127 127),(R (R Z7255 u28 28) u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3455,(R Z7825 u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,(R Z4992 u100 100),Z956,Z956⟩,⟨Z1931,(R Z6899 u52 52),Z1931,Z1931⟩,⟨Z2647,Z7465,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4003 u12 12) u76 76) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5277 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),(R Z6998 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2933 57),Z7601,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z506,Z4523,Z506,Z506⟩,⟨Z1389,Z5543,Z1389,Z1389⟩,⟨(R Z2320 u61 61),Z7123,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7739 u28 28) u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z5732,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,Z7302,Z2482,Z2482⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u53 53),Z5019,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1960,Z6925,Z1960,Z1960⟩,⟨Z2694,Z7492,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4042 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 Z1193 20),Z5424,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2159,Z7022,Z2159,Z2159⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7636,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z626,(R (R Z4736 u12 12) u76 76),Z626,Z626⟩,⟨Z1485,(R Z5598 u96 96),Z1485,Z1485⟩,⟨(R u62 Z2356 62),Z7164,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3355,(R Z7759 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z773,(R (R (R Z4868 u12 12) u76 76) u107 107),Z773,Z773⟩,⟨Z1746,(R Z5791 u107 107),Z1746,Z1746⟩,⟨Z2502,(R Z7343 u28 28),Z2502,Z2502⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1097,Z5217,Z1097,Z1097⟩,⟨(R u7 Z1984 7),(R Z6944 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7526 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4211,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5446 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z7050,Z2194,Z2194⟩,⟨(R u121 Z3059 121),(R Z7689 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,(R (R (R Z4775 u12 12) u76 76) u107 107),Z657,Z657⟩,⟨Z1555,(R Z5627 u96 96),Z1555,Z1555⟩,⟨(R u126 Z2393 126),Z7220,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,Z7791,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z814 1),(R Z4925 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u3 3),Z6245,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7389,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z899 90),Z4972,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1897 u53 53),Z6887,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2612 u122 122),(R Z7448 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z294,(R (R Z3976 u12 12) u76 76),Z294,Z294⟩,⟨(R Z1128 u94 94),(R Z5252 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2035,(R Z6982 u28 28),Z2035,Z2035⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7583,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4423 u96 96) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1373,(R Z5513 u96 96),Z1373,Z1373⟩,⟨(R Z2267 u12 12),Z7088,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3121 u122 122),(R Z7716 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4821 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5691 u100 100),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2456,Z7269,Z2456,Z2456⟩,⟨Z3470,(R Z7832 u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R Z4997 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1940,Z6908,Z1940,Z1940⟩,⟨Z2652,(R Z7472 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4010 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5286,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z7003,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),Z7608,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z519 u3 3),Z4559,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1393,Z5559,Z1393,Z1393⟩,⟨Z2332,(R Z7132 u28 28),Z2332,Z2332⟩,⟨Z3319,(R Z7745 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,Z5741,Z1706,Z1706⟩,⟨Z2487,Z7320,Z2487,Z2487⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1058 117),Z5031,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,Z6929,Z1965,Z1965⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7499 u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z337 7),Z4063,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5431 u96 96) u100 100),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2166,Z7026,Z2166,Z2166⟩,⟨Z3018,(R Z7647 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z632,(R (R Z4740 u12 12) u76 76),Z632,Z632⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5602 u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2364 62),(R Z7170 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,(R Z7763 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4876 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1758,(R Z5809 u107 107),Z1758,Z1758⟩,⟨Z2506,Z7350,Z2506,Z2506⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3874,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1101,Z5227,Z1101,Z1101⟩,⟨(R u7 Z1992 7),(R Z6961 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7536,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4223,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1316 90),Z5454,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2207,Z7059,Z2207,Z2207⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7694 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z666,(R (R Z4779 u12 12) u76 76),Z666,Z666⟩,⟨Z1564,(R Z5653 u100 100),Z1564,Z1564⟩,⟨(R u63 Z2404 63),(R Z7225 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3424,Z7799,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z827 1),Z4930,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6329,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2581 u52 52),Z7404,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3729,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u90 Z910 90),(R Z4980 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u117 Z1903 117),(R Z6891 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2634 u52 52),Z7454,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z298,(R (R Z3990 u12 12) u76 76),Z298,Z298⟩,⟨(R u7 Z1137 7),Z5260,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2044 56),Z6988,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2881 56),(R Z7589 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z473,(R (R Z4435 u96 96) u107 107),Z473,Z473⟩,⟨Z1377,(R Z5519 u96 96),Z1377,Z1377⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z7096,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7727,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4828 u12 12) u76 76) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1663 1),Z5710,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z7284,Z2463,Z2463⟩,⟨Z3500,(R Z7844 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨(R u20 Z971 20),Z5005,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1949,Z6913,Z1949,Z1949⟩,⟨Z2658,Z7482,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4019 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5296,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z7009,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z7615,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4591 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1448,Z5572,Z1448,Z1448⟩,⟨(R Z2342 u125 125),Z7149,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3333,(R Z7749 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4852 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z5761,Z1723,Z1723⟩,⟨Z2491,(R Z7333 u28 28),Z2491,Z2491⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,Z5042,Z1070,Z1070⟩,⟨Z1971,Z6933,Z1971,Z1971⟩,⟨(R u117 Z2748 117),(R Z7512 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4087 u107 107),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5435 u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2175,Z7031,Z2175,Z2175⟩,⟨(R u57 Z3022 57),Z7663,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z646,(R (R Z4745 u12 12) u76 76),Z646,Z646⟩,⟨(R u62 Z1504 62),(R Z5609 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2377 126),Z7179,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z7772,Z3382,Z3382⟩⟩,⟨⟨Z799,(R (R Z4883 u12 12) u76 76),Z799,Z799⟩,⟨(R Z1762 u100 100),Z5823,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2535 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩⟩,⟨⟨⟨Z265,Z3878,Z265,Z265⟩,⟨Z1106,(R Z5236 u96 96),Z1106,Z1106⟩,⟨(R u7 Z1997 7),(R Z6969 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),Z7548,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4319 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5466,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2242,Z7064,Z2242,Z2242⟩,⟨Z3103,Z7701,Z3103,Z3103⟩⟩,⟨⟨Z675,(R (R (R Z4801 u12 12) u76 76) u100 100),Z675,Z675⟩,⟨Z1590,(R Z5661 u100 100),Z1590,Z1590⟩,⟨(R u63 Z2415 63),Z7243,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3430,Z7809,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),(R Z4953 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),(R Z6525 u52 52),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2586 u52 52),Z7416,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),(R Z4984 u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1919,Z6895,Z1919,Z1919⟩,⟨Z2643,(R Z7459 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3996 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5268 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,(R Z6994 u28 28),Z2071,Z2071⟩,⟨(R u56 (R Z2901 u52 52) 56),(R Z7593 u28 28),(R u56 (R Z2901 u52 52) 56),(R u56 (R Z2901 u52 52) 56)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4471 u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1385,(R Z5533 u107 107),Z1385,Z1385⟩,⟨Z2310,Z7103,Z2310,Z2310⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7734 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R Z5717 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2477 u64 64),Z7294,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3509,(R Z7849 u52 52),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3783,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5013,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1954,Z6919,Z1954,Z1954⟩,⟨Z2662,(R Z7486 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4027 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,Z5420,Z1184,Z1184⟩,⟨(R Z2131 u107 107),Z7018,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2957 121),(R Z7625 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z620,Z4623,Z620,Z620⟩,⟨(R Z1471 u61 61),(R (R Z5591 u96 96) u100 100),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2347 u125 125),(R Z7156 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3341,(R Z7753 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4860 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,Z5768,Z1734,Z1734⟩,⟨Z2498,Z7339,Z2498,Z2498⟩,Z3594⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3860,(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1082,Z5211,Z1082,Z1082⟩,⟨Z1975,Z6937,Z1975,Z1975⟩,⟨(R u117 Z2761 117),Z7518,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4199,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5441 u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2185 u122 122),(R Z7036 u52 52),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3032 57),Z7673,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z651,(R (R (R Z4771 u12 12) u76 76) u96 96),Z651,Z651⟩,⟨(R u62 Z1516 62),(R (R Z5618 u96 96) u107 107),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2386 126),Z7203,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,(R Z7780 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z4896 u12 12) u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1773,Z6145,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7372,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3642⟩⟩,⟨⟨⟨Z270,Z3882,Z270,Z270⟩,⟨Z1114,(R Z5241 u96 96),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6974,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7558,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4339,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5482,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2247,Z7070,Z2247,Z2247⟩,⟨Z3107,Z7707,Z3107,Z3107⟩⟩,⟨⟨Z680,(R (R (R Z4813 u12 12) u76 76) u96 96),Z680,Z680⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5670 u100 100),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2431,(R Z7248 u28 28),Z2431,Z2431⟩,⟨Z3446,(R Z7815 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z853 65),Z4958,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,(R Z6593 u52 52),Z1829,Z1829⟩,⟨Z2598,Z7428,Z2598,Z2598⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z877 20),Z4969,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1871,Z6884,Z1871,Z1871⟩,⟨(R Z2608 u122 122),(R Z7442 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z291,(R (R Z3895 u12 12) u76 76),Z291,Z291⟩,⟨(R Z1124 u94 94),(R (R Z5249 u100 100) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z6979,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7568 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z436,(R Z4387 u107 107),Z436,Z436⟩,⟨Z1368,(R Z5510 u96 96),Z1368,Z1368⟩,⟨Z2256,Z7079,Z2256,Z2256⟩,⟨(R Z3118 u122 122),Z7713,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z689,(R (R Z4818 u12 12) u76 76),Z689,Z689⟩,⟨Z1609,(R Z5682 u100 100),Z1609,Z1609⟩,⟨(R (R Z2452 u107 107) u127 127),Z7265,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3456,Z7827,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R Z4994 u100 100),Z958,Z958⟩,⟨Z1935,Z6900,Z1935,Z1935⟩,⟨Z2648,Z7469,Z2648,Z2648⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1161 71),(R Z5280 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z6999 u28 28) u52 52),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z2936 57),Z7602,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4527,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1390,Z5544,Z1390,Z1390⟩,⟨(R Z2321 u61 61),Z7124,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3302 126),(R Z7741 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z5733,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2484,Z7303,Z2484,Z2484⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1053 117),(R Z5021 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,Z6926,Z1961,Z1961⟩,⟨(R (R Z2713 u100 100) u120 120),Z7494,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z334,(R (R Z4043 u12 12) u76 76),Z334,Z334⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5425,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2161,Z7023,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7639,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z628,(R (R Z4737 u12 12) u76 76),Z628,Z628⟩,⟨Z1487,(R (R Z5599 u96 96) u107 107),Z1487,Z1487⟩,⟨(R u62 Z2358 62),(R Z7165 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3359,(R Z7760 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z774,(R (R (R Z4869 u12 12) u76 76) u107 107),Z774,Z774⟩,⟨Z1755,(R Z5794 u107 107),Z1755,Z1755⟩,⟨Z2503,Z7346,Z2503,Z2503⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1098,(R Z5222 u96 96),Z1098,Z1098⟩,⟨(R u7 Z1986 7),Z6945,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7527 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z386 u68 68),Z4215,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1277 121),(R Z5447 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z7054,Z2196,Z2196⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7690 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z663,(R (R Z4776 u12 12) u76 76),Z663,Z663⟩,⟨(R u63 Z1557 63),(R Z5630 u96 96),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2394 126),Z7222,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3417,(R Z7792 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z817 1),Z4926,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6269,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2560,(R Z7390 u52 52),Z2560,Z2560⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z907 90),Z4973,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1899,Z6888,Z1899,Z1899⟩,⟨Z2613,(R Z7449 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z295,(R (R Z3982 u12 12) u76 76),Z295,Z295⟩,⟨Z1129,(R Z5256 u100 100),Z1129,Z1129⟩,⟨(R u56 Z2036 56),Z6984,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2863 117),Z7584,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4427 u96 96),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1374,(R Z5514 u96 96),Z1374,Z1374⟩,⟨Z2280,Z7090,Z2280,Z2280⟩,⟨(R u62 Z3191 62),Z7719,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4824 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5693 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2458,(R Z7270 u52 52),Z2458,Z2458⟩,⟨Z3471,Z7834,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R Z5000 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1942,Z6909,Z1942,Z1942⟩,⟨Z2655,Z7479,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4011 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5287,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z7004,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2941 57),Z7609,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4563,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u90 Z1424 90),Z5560,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2334,Z7145,Z2334,Z2334⟩,⟨Z3321,(R (R Z7746 u28 28) u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,(R Z5753 u107 107),Z1712,Z1712⟩,⟨Z2488,(R Z7322 u28 28),Z2488,Z2488⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1062 117),Z5034,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,(R Z6930 u52 52),Z1966,Z1966⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7503,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4067,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5432 u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2169,Z7028,Z2169,Z2169⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7650 u28 28) u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z635,(R (R Z4741 u12 12) u76 76),Z635,Z635⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5603 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),(R Z7172 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3376,(R (R Z7764 u28 28) u52 52),Z3376,Z3376⟩⟩,⟨⟨Z782,(R (R Z4877 u12 12) u76 76),Z782,Z782⟩,⟨(R Z1759 u100 100),Z5817,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2507,(R Z7356 u28 28),Z2507,Z2507⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1102,Z5228,Z1102,Z1102⟩,⟨(R u7 Z1993 7),Z6964,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7539,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u1 Z395 1),Z4227,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u90 Z1317 90),Z5456,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2209,Z7061,Z2209,Z2209⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7695 u28 28) u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z667,(R (R Z4782 u12 12) u76 76),Z667,Z667⟩,⟨(R u63 Z1566 63),(R Z5655 u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2407 63),Z7232,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3425,Z7800,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z828 1),Z4931,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1817 u107 107),(R Z6409 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2582 u52 52),(R Z7409 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z4981 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1905 117),Z6892,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2635 u52 52),Z7456,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3991 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),Z5261,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2047 56),Z6989,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2888 56),(R Z7590 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4439 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1378,(R Z5522 u100 100),Z1378,Z1378⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z7097 u28 28),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u126 Z3201 126),(R Z7728 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z705,(R (R (R (R Z4829 u12 12) u76 76) u96 96) u107 107),Z705,Z705⟩,⟨(R u1 Z1666 1),Z5711,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2469,(R Z7285 u52 52),Z2469,Z2469⟩,⟨Z3501,Z7845,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3778,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 (R u4 Z973 4) 20),Z5006,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1950,Z6916,Z1950,Z1950⟩,⟨Z2659,Z7483,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4022 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5298,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z7010,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7616 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4595 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1461,(R (R Z5587 u96 96) u100 100),Z1461,Z1461⟩,⟨(R Z2344 u125 125),Z7153,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3335,(R Z7750 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4853 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,Z5762,Z1724,Z1724⟩,⟨Z2493,Z7334,Z2493,Z2493⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5208,Z1076,Z1076⟩,⟨Z1972,Z6934,Z1972,Z1972⟩,⟨(R u117 Z2749 117),Z7513,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4091,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5436 u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2177,(R Z7032 u52 52),Z2177,Z2177⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7667,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z647,(R (R Z4746 u12 12) u76 76),Z647,Z647⟩,⟨(R u62 Z1509 62),(R Z5610 u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2380 126),Z7194,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z7773,Z3384,Z3384⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4887 u12 12) u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1764 u100 100),Z5826,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7365,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3633⟩⟩,⟨⟨⟨Z267,Z3879,Z267,Z267⟩,⟨Z1108,(R Z5237 u96 96),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6971,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2792 62),Z7549,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4324 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5467,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2243,Z7065,Z2243,Z2243⟩,⟨Z3104,Z7702,Z3104,Z3104⟩⟩,⟨⟨Z676,(R (R Z4802 u12 12) u76 76),Z676,Z676⟩,⟨Z1591,(R (R Z5663 u100 100) u107 107),Z1591,Z1591⟩,⟨(R u63 Z2420 63),Z7244,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3441,(R Z7810 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z847 65),(R Z4954 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z6533 u28 28),Z1823,Z1823⟩,⟨Z2589,Z7418,Z2589,Z2589⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),(R Z4985 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1924,Z6896,Z1924,Z1924⟩,⟨Z2644,Z7461,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z3998 u12 12) u76 76) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),Z5269,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6995 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7594 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4475 u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1386,Z5534,Z1386,Z1386⟩,⟨(R Z2316 u61 61),Z7104,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u63 Z3231 63),(R Z7736 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5725,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2478 u64 64),Z7295,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3512,(R Z7851 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5014,Z1023,Z1023⟩,⟨Z1955,Z6920,Z1955,Z1955⟩,⟨Z2663,(R Z7488 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4028 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1187 20),Z5421,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2136,Z7019,Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z7627,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,Z4627,Z621,Z621⟩,⟨(R Z1472 u61 61),(R (R Z5592 u96 96) u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2348,Z7158,Z2348,Z2348⟩,⟨Z3351,(R Z7754 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4861 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,Z5769,Z1735,Z1735⟩,⟨Z2499,Z7340,Z2499,Z2499⟩,Z3595⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3861,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1084,Z5212,Z1084,Z1084⟩,⟨Z1976,Z6939,Z1976,Z1976⟩,⟨(R u117 Z2764 117),(R Z7520 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4200,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5443 u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2186 u122 122),Z7037,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3033 57),Z7674,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,(R (R (R Z4772 u12 12) u76 76) u100 100),Z652,Z652⟩,⟨(R u62 Z1520 62),(R (R Z5619 u96 96) u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2388 126),Z7207,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z7787,Z3390,Z3390⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4922,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1787 u3 3),Z6149,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u121 Z2547 121),Z7379,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩⟩,⟨⟨⟨Z287,Z3883,Z287,Z287⟩,⟨Z1115,(R Z5242 u96 96),Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z6975,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2815 126),(R Z7559 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4343,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨Z2248,Z7073,Z2248,Z2248⟩,⟨Z3114,Z7708,Z3114,Z3114⟩⟩,⟨⟨Z682,(R (R (R Z4814 u12 12) u76 76) u100 100),Z682,Z682⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5672 u100 100) u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7249 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3447,(R Z7817 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z854 65),Z4959,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1831 4),Z6617,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2599,Z7436,Z2599,Z2599⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37965 ok37965)
