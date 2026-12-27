import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s31105 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 8412697182392592056374) (lf 15369347237) (lf 15369347237)) (node (lf 119310502125705) (lf 138004279902246) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805189808295) (lf 891800691847462932) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42333143932933) (lf 14227767303) (lf 42333143932933) (lf 42333143932933)) (node (lf 792728653582860428) (lf 123158724870216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 7305541231908302716936) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 1071964473520586774) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 900805694495195164) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 15033253984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 7231871349203642138632) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 1044931881713664038) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736280084) (lf 8486421102795223040044) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8338874188302428700867) (lf 137999044263956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 891789696731086860) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342673) (lf 999917876880851032) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 918828891043889196) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 900822187169611834) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262142083443769480) (lf 1130512369932877872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 59930564976683) (lf 127555160375316) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7527046286980775231620) (lf 16643981323) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 8265096220299510841420) (lf 11745452199) (lf 11745452199)) (node (lf 6510223439) (lf 936823494652624904) (lf 6510223439) (lf 6510223439)) (node (lf 2039929) (lf 828753601236353050) (lf 2039929) (lf 2039929))) (node (node (lf 100065692762246) (lf 9150539909450900865052) (lf 100065692762246) (lf 100065692762246)) (node (lf 11584834534455804051482) (lf 1026943867457142880) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123159866671304) (lf 7969786148149640167432) (lf 123159866671304) (lf 123159866671304)) (node (lf 3490077) (lf 1044953871946547238) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 8265123224305089069100) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 1130500273559961622) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564843680) (lf 8191048000041778364428) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3490145) (lf 1044953874094030918) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 1008906381149601846) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 9150539925943575281722) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300426) (lf 1130511271360757822) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315497005) (lf 972891874627551252) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695903) (lf 8043555121041219354652) (lf 1695903) (lf 1695903)) (node (lf 1499315) (lf 8486511192379956658252) (lf 1499315) (lf 1499315)) (node (lf 1008921229322191048) (lf 7674521149379438624776) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 892989) (lf 127555698163744) (lf 892989) (lf 892989))) (node (node (lf 1269787) (lf 1026906484061798428) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 137997836255240) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967331868874) (lf 7453367386077380771848) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3424567) (lf 936849889374634032) (lf 3424567) (lf 3424567))) (node (node (lf 6509830161) (lf 102266795671606) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 1130514567479771162) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382180388) (lf 7969786150348663422988) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3457387))) (node (node (node (lf 79174032212100) (lf 1026922978950807610) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538393350181) (lf 1026922976736215098) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 138004682850378) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 1044926383081701398) (lf 958563) (lf 958563))) (node (node (lf 11879456909) (lf 7379535384781250838556) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 9150566961834990714964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 6493974564656153624584) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 7010555471708161441828) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 8412553061706957799468) (lf 120409073868947) (lf 120409073868947)) (node (lf 140750240546992) (lf 138004279656456) (lf 140750240546992) (lf 140750240546992)) (node (lf 6510338127) (lf 1044949471886704648) (lf 6510338127) (lf 6510338127)) (node (lf 3227973) (lf 127556101013566) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 8043699250522946633782) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 1130496975964553252) (lf 40136939708425) (lf 40136939708425)) (node (lf 56631493189671) (lf 936831191234035732) (lf 56631493189671) (lf 56631493189671)) (lf 3473785)))) (node (node (node (node (lf 548883) (lf 819740903416971292) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 8486511180285328752694) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 138001058709546) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076843046387410583718) (lf 747687700647411732) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017446539126980612) (lf 14630469639) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 136352864600136) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 675614712372822024) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 1044949472826228758) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 8043699236229295472668) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 136354743648356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 1044926382142177288) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 909828290939273254) (lf 3227925) (lf 3227925))) (node (node (lf 87971467575436) (lf 8043735273822407524396) (lf 87971467575436) (lf 87971467575436)) (node (lf 55530505183301) (lf 138000520839188) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517664) (lf 999876089398591500) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490133) (lf 130856783380574) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 94565113888779) (lf 1597587) (lf 1597587)) (node (lf 3288637449) (lf 8043699252721969889338) (lf 3288637449) (lf 3288637449)) (node (lf 58829979623499) (lf 1130525564072607792) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630362445917274154) (lf 118759604551700) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 1187979) (lf 1026940568519524363) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 9150539935839179931724) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 130851010674696) (lf 6510223433) (lf 6510223433)) (node (lf 206716307144792) (lf 127555698114586) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1543675913) (lf 126454307012636) (lf 1543675913) (lf 1543675913)) (node (lf 1126004372998013082) (lf 1117015860944126048) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1117015867454554312) (lf 882806691161735176) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227943) (lf 828759099868315690) (lf 3227943) (lf 3227943))) (node (node (lf 12819112095) (lf 9150566939844758159404) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853765) (lf 1130514567211335702) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 1044923083875680268) (lf 7181492323) (lf 7181492323)) (node (lf 3391845) (lf 1044953874362466378) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 100064887128118) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 126456320278586) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 1130525565012131902) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307430383788) (lf 127558247759892) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1140957193) (lf 774704904928591900) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 1026932872340865100) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 1071939183813246984) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056429) (lf 7969930276531855818784) (lf 2056429) (lf 2056429))) (node (node (lf 50031738707987) (lf 7527091331768779194412) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819292319) (lf 1130491476527284232) (lf 12819292319) (lf 12819292319)) (node (lf 6510321755) (lf 1044942874816839688) (lf 6510321755) (lf 6510321755)) (node (lf 3522875) (lf 1044939578966261808) (lf 3522875) (lf 3522875))) (node (node (lf 10805813393) (lf 837769593363054646) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 138004682457114) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307497681061) (lf 936849886958714892) (lf 130307497681061) (lf 130307497681061)) (lf 3441009))) (node (node (node (lf 109960827576454) (lf 918844280247222279) (lf 109960827576454) (lf 109960827576454)) (node (lf 90673421238059478307651596) (lf 8043699260418551283784) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 138004280311896) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 855785094336987158) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 8043618171436002656284) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957927) (lf 9150593983432754987092) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 7674566185375712411656) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 127555698196516) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 7822320301741961707564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 1130491476795719692) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756454942) (lf 1044957168468213768) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293511) (lf 972885284000301124) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 116560447045686) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 1130514568150859812) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777123) (lf 747682203089190932) (lf 131407277777123) (lf 131407277777123)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 10470121500) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1035927976967716918) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668971721) (lf 1130514568553513002) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608659657) (lf 101166210138132) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112710479126669) (lf 15301927012) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 9150566955237920948296) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 747672307484491784) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 6125039693076896153626) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 918820093004709916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2039993) (lf 8412724223781565628506) (lf 2039993) (lf 2039993)) (node (lf 6510288969) (lf 7969759126551875895304) (lf 6510288969) (lf 6510288969)) (node (lf 3490073) (lf 127555698212902) (lf 3490073) (lf 3490073))) (node (node (lf 2214846491) (lf 954857686116761644) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 138002265882644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025113761) (lf 5903633720499123699724) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473755) (lf 7969885260326791331908) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 900819985864507403) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 918836585679126586) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 138001998348358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 909835981346619412) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695889) (lf 125351439925259) (lf 1695889) (lf 1695889)) (node (lf 3288702993) (lf 126457528238156) (lf 3288702993) (lf 3288702993)) (node (lf 101553310987325458780586000) (lf 6124994647185017716744) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058410315186392) (lf 828753601639006240) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5972877321) (lf 8412697168098940895260) (lf 5972877321) (lf 5972877321)) (node (lf 4094009373) (lf 137997837049864) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 972878683709308936) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 936849888971980842) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 9150593961442522431532) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 1130491477735243802) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 1044925282898968588) (lf 15369789603) (lf 15369789603)) (node (lf 3539301) (lf 1044957173300052048) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 954865384912748602) (lf 319495) (lf 319495)) (node (lf 837765199679471754) (lf 8412697184591615311930) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458688525) (lf 1130514570298343492) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040706222) (lf 7231844335302459260950) (lf 16040706222) (lf 16040706222))) (node (node (lf 2214731785) (lf 7527091322972686172188) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 123159530176596) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 7010456377123196321800) (lf 5704933443) (lf 5704933443)) (node (lf 25636552798) (lf 828753601907441700) (lf 25636552798) (lf 25636552798))) (node (node (lf 85232590957989897410068490) (lf 8486322023603420708908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248542905) (lf 1130500272620437512) (lf 17248542905) (lf 17248542905)) (node (lf 6510321749) (lf 7969885227341442498568) (lf 6510321749) (lf 6510321749)) (node (lf 3211583) (lf 1044949474571059248) (lf 3211583) (lf 3211583))) (node (node (lf 1008894837821505680) (lf 109963377180726) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927851487757353094) (lf 138001058627616) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108474179749) (lf 1044953870201716748) (lf 128108474179749) (lf 128108474179749)) (lf 3359091))) (node (node (node (lf 352267) (lf 13691347020) (lf 352267) (lf 352267)) (node (lf 130304007577771) (lf 9150503904843137646664) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062962225558880396) (lf 630578715964833800) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023651) (lf 972878684648833046) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 837755299711893532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107859607) (lf 1117009263874359380) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 6272631650169745866760) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3178765) (lf 1071975469576552484) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 8412616112101741101100) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 1130500272888872972) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708908190) (lf 720652908340871180) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162443) (lf 972886383511928902) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 954863183674900534) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039078920) (lf 1130500274633703462) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 135805324288199) (lf 891797393312530452) (lf 135805324288199) (lf 135805324288199)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 85771235967004) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 109963645616186) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262142083443769540) (lf 130853293170730) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355080093924) (lf 127554489204756) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 6346382602072256233604) (lf 15436177510) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 9150611991234194735176) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 855758700151996424) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 8191075029336124031002) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856606773254) (lf 8265096193911231774748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 33539064422427) (lf 8486529214475047567450) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930389) (lf 828759097586614280) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277083) (lf 7969885243834116915238) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 125355869110316) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 1130488178931875862) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345375905) (lf 6272586616372495335436) (lf 141302345375905) (lf 141302345375905)) (node (lf 3318163) (lf 1044953873959813188) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 12214919222) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 8265096210403906191418) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410282221763) (lf 138003608961118) (lf 120410282221763) (lf 120410282221763)) (node (lf 893005) (lf 127556636950548) (lf 893005) (lf 893005))) (node (node (lf 1302663) (lf 7379472334386467536924) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 8412697194487219961932) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 7010438362724686807048) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056411) (lf 882806692772347936) (lf 2056411) (lf 2056411))) (node (node (lf 5972959241) (lf 8412724189696705167388) (lf 5972959241) (lf 5972959241)) (node (lf 4228341807) (lf 138002668888144) (lf 4228341807) (lf 4228341807)) (node (lf 12765561280206010400794) (lf 7305766411889671651336) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3440941) (lf 1044949474168406058) (lf 3440941) (lf 3440941))) (node (node (lf 8191210140627843104918) (lf 1116987273641803820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 1130500273828397082) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 7969759128750899150860) (lf 1876069) (lf 1876069)) (lf 3457383))) (node (node (node (lf 1368199) (lf 981886982677020730) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8412724206189379584058) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1130525565549002822) (lf 114912724082885) (lf 114912724082885)) (node (lf 24696946768) (lf 1044923084546768918) (lf 24696946768) (lf 24696946768))) (node (node (lf 5436088337) (lf 8264961085922410414108) (lf 5436088337) (lf 5436088337)) (node (lf 1458340) (lf 136353669906516) (lf 1458340) (lf 1458340)) (node (lf 14295916691) (lf 8191047997842755108872) (lf 14295916691) (lf 14295916691)) (node (lf 210014640521278) (lf 6494019616045590200356) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 120407060603027) (lf 7822257251347178405932) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248493745) (lf 1130514566271811592) (lf 17248493745) (lf 17248493745)) (node (lf 6241820701) (lf 8191264170624869285896) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 130857454403632) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 900819988146356278) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 1130517866417356832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1044961022799544484) (lf 792716001010696212) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375481))) (node (node (node (lf 1400971) (lf 1026932871938015239) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 8412670170690432434248) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 6124949611188743929864) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 7305766419586253045782) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 109961632350236) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 14630600794) (lf 105015642841239) (lf 105015642841239)) (node (lf 14497259730) (lf 1044925282630533128) (lf 14497259730) (lf 14497259730)) (node (lf 3293453) (lf 828755801064947750) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521685) (lf 112161729380396) (lf 51129505521685) (lf 51129505521685)) (node (lf 13624729795) (lf 1130517865075179532) (lf 13624729795) (lf 13624729795)) (node (lf 122610177917086) (lf 792710503452540940) (lf 122610177917086) (lf 122610177917086)) (node (lf 3342667) (lf 127556906319946) (lf 3342667) (lf 3342667))) (node (node (lf 11611185315) (lf 125356540198966) (lf 11611185315) (lf 11611185315)) (node (lf 119311039013063) (lf 1130512369261789222) (lf 119311039013063) (lf 119311039013063)) (node (lf 127008828350631) (lf 127553683800084) (lf 127008828350631) (lf 127008828350631)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 981884781439172662) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 130853024735270) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266394310) (lf 972865486348091412) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 42334217805837) (lf 14228185172) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907620) (lf 125357748158536) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 7674476113383164837896) (lf 14027448523) (lf 14027448523)) (node (lf 1126035161941164210) (lf 7674737329858134196246) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403111059) (lf 9150485866255372320796) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 136354475212896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 7305658325498614562824) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 855785095410728998) (lf 3260687) (lf 3260687))) (node (node (lf 85837127663781805736280076) (lf 918828889097732140) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 137999446966292) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 909804095509004300) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375445) (lf 127557845844056) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 11543830572) (lf 1335435) (lf 1335435)) (node (lf 3288653861) (lf 9150485882748046737466) (lf 3288653861) (lf 3288653861)) (node (lf 8560262142083443753096) (lf 1130514568956166192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 58830516477995) (lf 104465953177620) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385035) (lf 16644137080) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 8412670172889455689804) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 972852292208459784) (lf 53331750395977) (lf 53331750395977)) (node (lf 1693419988264583256) (lf 6494019610548032061466) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100066162565254) (lf 119857237147676) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911211163) (lf 9150612004428334268512) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354476007636) (lf 8191147077034557440008) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178785) (lf 1071975469710770214) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 8412697176895033917484) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 138001058545686) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214162190496) (lf 6272613637970259607564) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3514795) (lf 1044957172628963398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 1026920779927552054) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (node (lf 981896882577490058) (lf 1130512370872401982) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676941) (lf 127557308121108) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695919) (lf 8264916049926136627228) (lf 1695919) (lf 1695919)) (node (lf 1532083) (lf 1008918473831350348) (lf 1532083) (lf 1532083)) (node (lf 8265082710607389065360) (lf 7969669054559328321544) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 761917) (lf 130854233047072) (lf 761917) (lf 761917))) (node (node (lf 50029859676187) (lf 1116978477548781596) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 675614718748180488) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331868826) (lf 7674728314962298044424) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3359035) (lf 972878686393663536) (lf 3359035) (lf 3359035))) (node (node (lf 10625756950164884652048) (lf 8043618185729653817398) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027628456416746422278) (lf 1130517866014703642) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130307766132963) (lf 1044931879968833548) (lf 130307766132963) (lf 130307766132963)) (lf 3285391))) (node (node (node (lf 900799099506311300) (lf 102263910383674) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 1035930175990972474) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 1130525566220091472) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 1071950179869212694) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 7527109337371195686940) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 8412724220483030745172) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51132995625029) (lf 828750301493461000) (lf 51132995625029) (lf 51132995625029)) (node (lf 3227907) (lf 7305703376888051138596) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 8486340038001930223660) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140750240546976) (lf 138004682309640) (lf 140750240546976) (lf 140750240546976)) (node (lf 6510338079) (lf 8191327221019652587528) (lf 6510338079) (lf 6510338079)) (node (lf 3211591) (lf 130854635896894) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 8265060179407863906358) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 1130500274499485732) (lf 48933703852103) (lf 48933703852103)) (node (lf 65427854647335) (lf 972859988789870612) (lf 65427854647335) (lf 65427854647335)) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 837755301926486044) (lf 548899) (lf 548899)) (node (lf 3691307043) (lf 1008906379203444790) (lf 3691307043) (lf 3691307043)) (node (lf 128107668906181) (lf 1130507971483648042) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 792723697592205332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136398098442) (lf 14630838362) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 8265123239698251857992) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 693629111150739464) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 8191327228716233981974) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 8265060165114212745244) (lf 14161240211) (lf 14161240211)) (node (lf 1515703) (lf 15435907174) (lf 1515703) (lf 1515703)) (node (lf 5973385289) (lf 6494019600652427411464) (lf 5973385289) (lf 5973385289)) (node (lf 3227927) (lf 936849888703545382) (lf 3227927) (lf 3227927))) (node (node (lf 10537353356) (lf 8265096202707324796972) (lf 10537353356) (lf 10537353356)) (node (lf 55531042054213) (lf 16845832212) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944727638820388896) (lf 127552744226828) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359067) (lf 15973810360) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 1116987274916986924) (lf 1597603) (lf 1597603)) (node (lf 162730942447652) (lf 8265060181606887161914) (lf 162730942447652) (lf 162730942447652)) (node (lf 58829979639883) (lf 138004279984176) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355929156955920744490) (lf 122058139484180) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187975) (lf 1117012563684425818) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 119860458373196) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 5682272789415183171592) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905775456473) (lf 8191210137324945391642) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972877333) (lf 10469851164) (lf 5972877333) (lf 5972877333)) (node (lf 1126002723126591642) (lf 1035953265735155812) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1794139) (lf 891813890416492552) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 7969786166841337839658) (lf 3309863) (lf 3309863))) (node (node (lf 14966595743) (lf 8412724198492798189612) (lf 14966595743) (lf 14966595743)) (node (lf 125907571875973) (lf 1130517865746268182) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181459491) (lf 7010501415318493364236) (lf 7181459491) (lf 7181459491)) (node (lf 3424613) (lf 130857454616650) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1105927) (lf 1116992772475125814) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 12483117114) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132727140427) (lf 138004280098878) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040902862) (lf 15973810196) (lf 16040902862) (lf 16040902862))) (node (node (lf 2214731789) (lf 9150359765465805717532) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 9150611993433217990732) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229187940496) (lf 6125012661583527231496) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105581) (lf 1044949473497317408) (lf 2105581) (lf 2105581))) (node (node (lf 85231410240267290920763402) (lf 7822239236948668891180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 1130493675550572552) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241869909) (lf 1071964472581062664) (lf 6241869909) (lf 6241869909)) (node (lf 3178813) (lf 7674737344151785357360) (lf 3178813) (lf 3178813))) (node (node (lf 123705863938193) (lf 9150422830154240180278) (lf 123705863938193) (lf 123705863938193)) (node (lf 113812943986883) (lf 1130493677161185312) (lf 113812943986883) (lf 113812943986883)) (node (lf 125909316706469) (lf 127555697999884) (lf 125909316706469) (lf 125909316706469)) (lf 3457393))) (node (node (node (lf 109960827576452) (lf 13422878792) (lf 109960827576452) (lf 109960827576452)) (node (lf 90673421238059478307602444) (lf 8265060189303468556360) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 130856380178520) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 882806692101259286) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 8264979100320919928860) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 1026937270387376212) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 7969714090555602108424) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3482023) (lf 130854233079844) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539877081226) (lf 109962706092076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 1130493675819008012) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 130857454075912) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342663) (lf 127556503666756) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 8265096208204882935862) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 1130525563267301412) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726957799) (lf 765696601867108372) (lf 135805726957799) (lf 135805726957799)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 1008892087498440732) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 9150620988537844842550) (lf 127005338427555) (lf 127005338427555)) (node (lf 119311039013001) (lf 1130517867088445482) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915977) (lf 891803990382395412) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552868493) (lf 15435874311) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 1008916274808094792) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 765686706262409224) (lf 16040714439) (lf 16040714439)) (node (lf 974951) (lf 6272613645666841002010) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 9150503880653881835548) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8486511200076538052698) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 8191120055436793167880) (lf 8120967257) (lf 8120967257)) (node (lf 3522841) (lf 130854233096230) (lf 3522841) (lf 3522841))) (node (node (lf 2214846487) (lf 9150539918246993887276) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 138002668584980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441489) (lf 828744804203675660) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490139) (lf 1044943978355015748) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 900819990360948790) (lf 2483101701) (lf 2483101701)) (node (lf 32438747504683) (lf 9150503897146556252218) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 138002266783818) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742797) (lf 936857579513495572) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302667) (lf 136348770959466) (lf 1302667) (lf 1302667)) (node (lf 401453) (lf 13691076684) (lf 401453) (lf 401453)) (node (lf 114912858317001) (lf 6272568599774962565128) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410315186360) (lf 1044926383752790048) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214764553) (lf 8486484144393913319452) (lf 2214764553) (lf 2214764553)) (node (lf 1423171021246398492) (lf 137999045009434) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 12765570287955625001034) (lf 999900281473581064) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260715) (lf 127555698245674) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 1026915280154820652) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 1130493676758532122) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (node (lf 3359079) (lf 130857454665808) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8486484160886587736122) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 138004682801220) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407076245678) (lf 7305631311597431685142) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473609) (lf 7822239228152575868956) (lf 3288473609) (lf 3288473609)) (node (lf 12416606373) (lf 125358553464916) (lf 12416606373) (lf 12416606373)) (node (lf 5704933395) (lf 7231817306008113594376) (lf 5704933395) (lf 5704933395)) (node (lf 25636552766) (lf 7305658340891777351716) (lf 25636552766) (lf 25636552766))) (node (node (lf 102815008792731) (lf 9150404810258172526636) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819243169) (lf 138001058430984) (lf 12819243169) (lf 12819243169)) (node (lf 6510321741) (lf 8191246156226359771144) (lf 6510321741) (lf 6510321741)) (node (lf 3244351) (lf 8191327243009885143088) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 8043681236124437119030) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1130507970812559392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497435301) (lf 130857454108684) (lf 130307497435301) (lf 130307497435301)) (lf 3391859))) (node (node (node (lf 614411) (lf 981896878281670732) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 116561655005256) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 5534653800828964536328) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023635) (lf 999900282413105174) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 9150422815860589019164) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 123159932829786) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 828752500516749320) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3195149) (lf 1044957170347261988) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 900814490588217388) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1130507969470382092) (lf 13624713411) (lf 13624713411)) (node (lf 123160269373598) (lf 738667307118788620) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195211) (lf 127556637884486) (lf 3195211) (lf 3195211))) (node (node (lf 6778298403) (lf 9150539923744552026166) (lf 6778298403) (lf 6778298403)) (node (lf 114912455614661) (lf 138001058676774) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608413863) (lf 936833390257324052) (lf 128108608413863) (lf 128108608413863)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 1116978478823964700) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 8043681238323460374586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7969930299079227113608) (lf 138004682588202) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541542600) (lf 891809487940616212) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7526974222789667537028) (lf 1106026) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 1117002666804592712) (lf 11879702695) (lf 11879702695)) (node (lf 44535523156041) (lf 882780298318872584) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130743) (lf 6272631660065350516762) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985488019) (lf 8412670146501176623132) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576115755) (lf 1026940568922259546) (lf 34638576115755) (lf 34638576115755)) (node (lf 136903762026697) (lf 7305703361494888349704) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293467) (lf 1044943976341749798) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 126455380754476) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 1130491477466808342) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564909264) (lf 6493947545257412608012) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375457) (lf 7969930297422576746566) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 12214255627) (lf 4630618117) (lf 4630618117)) (node (lf 58827831861283) (lf 8412670162993851039802) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410416439491) (lf 16846225592) (lf 120410416439491) (lf 120410416439491)) (node (lf 892973) (lf 999910174259494932) (lf 892973) (lf 892973))) (node (node (lf 1433735) (lf 7527046286976412385308) (lf 1433735) (lf 1433735)) (node (lf 97318457409680) (lf 981896876067078220) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724066449) (lf 7231799291609604079624) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056379) (lf 891813892027105312) (lf 2056379) (lf 2056379))) (node (node (lf 1261056276323024916) (lf 8486511165991677591580) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 4228309039) (lf 16846274677) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066907) (lf 7969849198544423469064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457325) (lf 1071975469979205674) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 7379535399074901999670) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 138001058578458) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604257418382426180) (lf 1044928581433901068) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359083))) (node (node (node (lf 1630343) (lf 1008908580441292858) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 8486511182484352008250) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323595) (lf 138004682817606) (lf 130306155323595) (lf 130306155323595)) (node (lf 24696946736) (lf 7674584207470803320854) (lf 24696946736) (lf 24696946736))) (node (node (lf 5436219409) (lf 8412535038512355262492) (lf 5436219409) (lf 5436219409)) (node (lf 1507492) (lf 8265123246295321624660) (lf 1507492) (lf 1507492)) (node (lf 14698569923) (lf 1044919785072312328) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 7969759141945038684196) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073885339) (lf 102266124582956) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248493729) (lf 1130517864806744072) (lf 17248493729) (lf 17248493729)) (node (lf 6241755165) (lf 1044946173351772168) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 891817192172601406) (lf 3547567) (lf 3547567))) (node (node (lf 3422904355) (lf 9150485880549023481910) (lf 3422904355) (lf 3422904355)) (node (lf 1646665) (lf 1130525562998865952) (lf 1646665) (lf 1646665)) (node (lf 1062975421309026468) (lf 101165136265236) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408249))) (node (node (node (lf 1663115) (lf 1026932874555457612) (lf 1663115) (lf 1663115)) (node (lf 130304007577765) (lf 954873079279550536) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 6493884492663606050824) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 7305793441184017317910) (lf 2056371) (lf 2056371))) (node (node (lf 3422740499) (lf 8043681221830785957916) (lf 3422740499) (lf 3422740499)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (node (lf 118761551708356) (lf 6272640657369000624136) (lf 118761551708356) (lf 118761551708356)) (node (lf 3326221) (lf 828759099599880230) (lf 3326221) (lf 3326221))) (node (node (lf 33537319477261) (lf 8043699245025388494892) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161600707) (lf 1130525561656688652) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 101164465160204) (lf 1843297) (lf 1843297)) (node (lf 3178833) (lf 972891881070067792) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565667) (lf 126456051843126) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035271) (lf 1130514568285077542) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805726941383) (lf 765699900402040852) (lf 135805726941383) (lf 135805726941383)) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 1105931) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 9150566945342316298294) (lf 15369281669) (lf 15369281669)) (node (lf 119311039013061) (lf 138004682555430) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266394278) (lf 999887084514967572) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 14227767307) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 126457259802696) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 7969624018563054534664) (lf 14027448519) (lf 14027448519)) (node (lf 991349) (lf 7969885235038023893014) (lf 991349) (lf 991349))) (node (node (lf 12013723795) (lf 7822338307344378200092) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 126459138850916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 7674593206973476683784) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 882806693175001126) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 9150503889449974857772) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021443) (lf 137999849668628) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332287299617) (lf 936825693675880460) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391829) (lf 130856380727384) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 11543863340) (lf 1597579) (lf 1597579)) (node (lf 2617548809) (lf 7822338323837052616762) (lf 2617548809) (lf 2617548809)) (node (lf 1663051) (lf 1130517867491098672) (lf 1663051) (lf 1663051)) (node (lf 1630362445917470794) (lf 108863999754260) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 385031) (lf 1008926172627337306) (lf 385031) (lf 385031)) (node (lf 16040452267) (lf 8486457149184428113996) (lf 16040452267) (lf 16040452267)) (node (lf 5436448841) (lf 999873890375335944) (lf 5436448841) (lf 5436448841)) (node (lf 206716307161204) (lf 936849887898239002) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 819742003734659206) (lf 123155772080156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1126004372998078634) (lf 1035951066711900256) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136354006204616) (lf 1044931879700398088) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211553) (lf 1044957170481479718) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 8486484153190006341676) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 1130507970141470742) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913040483) (lf 7010483400919983849484) (lf 6913040483) (lf 6913040483)) (node (lf 3539297) (lf 1071978770393186374) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074117765) (lf 1035927979182309430) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 123157785346106) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982089117834) (lf 1130514569895690302) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676909) (lf 127557845057556) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574581133446) (lf 8412490002516081475612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 9150593979034708475980) (lf 1466531) (lf 1466531)) (node (lf 941365585509941392) (lf 8191029983444245594120) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711431637323710524) (lf 1071964474191675424) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 50031738724379) (lf 6863008545114027376684) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 1130485978969063432) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967331803290) (lf 7969876220142187741192) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3391803) (lf 127555698294832) (lf 3391803) (lf 3391803))) (node (node (lf 10805829789) (lf 8264979114614571089974) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 1130525562596212762) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425541) (lf 882806691430170636) (lf 128108474425541) (lf 128108474425541)) (lf 3375473))) (node (node (node (lf 900799099506311300) (lf 1116994970222804999) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 7822338331533634011208) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 138004280246352) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 7674638250666331865110) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 7822257242551085383708) (lf 10805715081) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 8486511196778003169364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 46734814781461) (lf 7231844327605877866504) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 7969786163542802956324) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 837764095804915756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140750240481440) (lf 137998104690700) (lf 140750240481440) (lf 140750240481440)) (node (lf 6376087631) (lf 1044953869933281288) (lf 6376087631) (lf 6376087631)) (node (lf 3227975) (lf 909834889216999492) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 8412634131997808754742) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 138001058660388) (lf 44535120453641) (lf 44535120453641)) (node (lf 1612353544697692230) (lf 999881586956746772) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820095219302428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691372583) (lf 9150593966940080570422) (lf 3691372583) (lf 3691372583)) (node (lf 119310502109321) (lf 1130511270018580522) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870067985174806694) (lf 891802890870751252) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 86321394720901) (lf 14630469643) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719403) (lf 8412697192288196706376) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 720650709317615624) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 1044953870872805398) (lf 991351) (lf 991351))) (node (node (lf 945853788618670227) (lf 8412634117704157593628) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622839) (lf 136354877866086) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 828755799051681800) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 972878685722574886) (lf 3277079) (lf 3277079))) (node (node (lf 10738704524) (lf 8412670155297269645356) (lf 10738704524) (lf 10738704524)) (node (lf 55531042086981) (lf 138001460477972) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 130851279110156) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391835) (lf 7969930293024530235454) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 837769595577647158) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 162730271342600) (lf 8412634134196832010298) (lf 162730271342600) (lf 162730271342600)) (node (lf 58829979607107) (lf 138004682637360) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941613) (lf 15570763796) (lf 1941613) (lf 1941613))) (node (node (lf 1302673) (lf 1026943867054456839) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 123158993305676) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 5903633718300100444168) (lf 5436416017) (lf 5436416017)) (node (lf 141303956054201) (lf 130857454223386) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214780937) (lf 136349911810076) (lf 2214780937) (lf 2214780937)) (node (lf 4094124077) (lf 1117018059967381604) (lf 4094124077) (lf 4094124077)) (node (lf 52233044189259) (lf 909828288926007304) (lf 52233044189259) (lf 52233044189259)) (node (lf 3457321) (lf 1044931881982099498) (lf 3457321) (lf 3457321))) (node (node (lf 10671579287) (lf 8486511174787770613804) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 1130525562327777302) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 7969732107153134878732) (lf 15504023779) (lf 15504023779)) (node (lf 3457381) (lf 1044953874765119568) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 918836583665713159) (lf 73735) (lf 73735)) (node (lf 837765199746654346) (lf 136351925076026) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921869) (lf 138004682752062) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040902830) (lf 5903651740395191353366) (lf 16040902830) (lf 16040902830))) (node (node (lf 3288473613) (lf 6863008536317934354460) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1117004865827848268) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 6272586614173472079880) (lf 1728595) (lf 1728595)) (node (lf 17181917420) (lf 1044953871543894048) (lf 17181917420) (lf 17181917420))) (node (node (lf 85232590831888008332066826) (lf 8043600165833586163756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819308721) (lf 1130494775062216712) (lf 12819308721) (lf 12819308721)) (node (lf 6241869901) (lf 7453376393276635529224) (lf 6241869901) (lf 6241869901)) (node (lf 3277117) (lf 7969885249331675054128) (lf 3277117) (lf 3277117))) (node (node (lf 15100813469) (lf 7527172402059630149686) (lf 15100813469) (lf 15100813469)) (node (lf 127007083520195) (lf 1130496975696117792) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307766132933) (lf 7453340366678639755276) (lf 130307766132933) (lf 130307766132933)) (lf 3482023))) (node (node (node (lf 106507) (lf 13422911560) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 8412634141893413404744) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 138004683014238) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13651122103079349665842) (lf 891813891356016662) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027071633) (lf 8412553052910864777244) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091735) (lf 9150611997831264501844) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 8191075019440519381000) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3514795) (lf 1044949473765752868) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 8043681230626878980140) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 1130494775330652172) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 675616911396077580) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408201) (lf 130855038550084) (lf 3408201) (lf 3408201))) (node (node (lf 12013887651) (lf 8412670160794827784246) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 138004682539044) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407277777095) (lf 792718200033984532) (lf 131407277777095) (lf 131407277777095)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 1008892087766876188) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 7527172404258653405242) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035209) (lf 1130525563669954602) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 936839987327189012) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835717) (lf 15436144742) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 9150593976835685220424) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 792708304429285384) (lf 16040845519) (lf 16040845519)) (node (lf 974903) (lf 7010483408616565243930) (lf 974903) (lf 974903))) (node (node (lf 3691175955) (lf 116558702215196) (lf 3691175955) (lf 3691175955)) (node (lf 34638710399019) (lf 1008926170412744794) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 1044928581165465608) (lf 8120901705) (lf 8120901705)) (node (lf 3195163) (lf 1044939578295173158) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 119858310889516) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 138003608223764) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709622460577) (lf 6051225687487578062860) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244383) (lf 7969930296323065118788) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630585349) (lf 918834388870463542) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 116560715481146) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 138002669437008) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742765) (lf 972886377069330452) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433739) (lf 6715389547731715719196) (lf 1433739) (lf 1433739)) (node (lf 401425) (lf 136353133035596) (lf 401425) (lf 401425)) (node (lf 123709085573325) (lf 6493929528659879837704) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315055288) (lf 1071950180540301344) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5972959253) (lf 981870487788011548) (lf 5972959253) (lf 5972959253)) (node (lf 1564735) (lf 137999447662624) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625000986) (lf 127555697967112) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3309867) (lf 130854233129002) (lf 3309867) (lf 3309867))) (node (node (lf 14966579351) (lf 9150611975841031946284) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 1130494776270176282) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 1044926382410612748) (lf 15504007331) (lf 15504007331)) (node (lf 3408231) (lf 130857454731352) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122439) (lf 12483387450) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 981886980462428218) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 1130514570432561222) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407076245678) (lf 7969714098252183502870) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957257) (lf 100066027552796) (lf 5435957257) (lf 5435957257)) (node (lf 12349489316) (lf 126458065109076) (lf 12349489316) (lf 12349489316)) (node (lf 14698586323) (lf 7305604282303086018568) (lf 14698586323) (lf 14698586323)) (node (lf 210014640521278) (lf 7969741127546529169444) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 120407194837147) (lf 7379535393577343860780) (lf 120407194837147) (lf 120407194837147)) (node (lf 17248542881) (lf 1130507969201946632) (lf 17248542881) (lf 17248542881)) (node (lf 6510321693) (lf 1044943974328483848) (lf 6510321693) (lf 6510321693)) (node (lf 3277119) (lf 1044953872617635888) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 8265042165009354391606) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 1130512368859136032) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1062977070778040516) (lf 693636807732150292) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3473779))) (node (node (node (lf 1155211) (lf 1008918475777507404) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 8043735289215570313288) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 5903588682303826657288) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 127555698081814) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 7527172387765978988572) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 125358956118106) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530437) (lf 7674584199774221926408) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244301) (lf 130857454305316) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 9150485875051465343020) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 1130512367516958732) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 747674506507747340) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244363) (lf 130855172767814) (lf 3244363) (lf 3244363))) (node (node (lf 6778363941) (lf 119858981978166) (lf 6778363941) (lf 6778363941)) (node (lf 119310502125765) (lf 1130507971215212582) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143526599) (lf 972862187813158932) (lf 131407143526599) (lf 131407143526599)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 837764092583575559) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 8265042167208377647162) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 1130507971886301232) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136355080093896) (lf 936845484885409812) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7527046280383705464964) (lf 1138794) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 116561923440716) (lf 12819243183) (lf 12819243183)) (node (lf 5436465229) (lf 891787497707831304) (lf 5436465229) (lf 5436465229)) (node (lf 16577781943) (lf 6493992588950267789338) (lf 16577781943) (lf 16577781943))) (node (node (lf 819742003734659206) (lf 8486457122796149047324) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 9150612001129799385178) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930377) (lf 7453277314084833198088) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326235) (lf 1044949473899970598) (lf 3326235) (lf 3326235))) (node (node (lf 6375596059) (lf 11543593004) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1130494776001740822) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976446263456) (lf 7010456379322219577356) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408225) (lf 1044949476047454278) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 12214951990) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 8486457139288823463994) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 15973417077) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 127556905418772) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695879) (lf 7822194192156302082076) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 9150566957436944203852) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 7305586267904576503816) (lf 123709085556881) (lf 123709085556881)) (node (lf 958557) (lf 936849888300892192) (lf 958557) (lf 958557))) (node (node (lf 1261056276323024904) (lf 1008892085552283676) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 4228309023) (lf 1130480481410842632) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 1044939576281907208) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522861) (lf 130857454354474) (lf 3522861) (lf 3522861))) (node (node (lf 6509830173) (lf 7527109351664846848054) (lf 6509830173) (lf 6509830173)) (node (lf 8412670172895966150788) (lf 1130507970409906202) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604257418382426148) (lf 828759097855049740) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391851))) (node (node (node (lf 139273) (lf 1026922976333217799) (lf 139273) (lf 139273)) (node (lf 24741897609229) (lf 1008908578226700346) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1130517869235929162) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317387923504) (lf 828753600967917590) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 9731940489) (lf 819740901202378780) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 8412697198885266473044) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 6051252706886319079432) (lf 14698569875) (lf 14698569875)) (node (lf 2105593) (lf 1044928583044513828) (lf 2105593) (lf 2105593))) (node (node (lf 120407194820755) (lf 8043618180232095678508) (lf 120407194820755) (lf 120407194820755)) (node (lf 17248428193) (lf 1130522262853320712) (lf 17248428193) (lf 17248428193)) (node (lf 1826911) (lf 7969930263337716285448) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 936853188446388286) (lf 3178821) (lf 3178821))) (node (node (lf 6644129827) (lf 7822338321638029361206) (lf 6644129827) (lf 6644129827)) (node (lf 44535120453701) (lf 138004682506272) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062977070777794724) (lf 891795194289242132) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424633))) (node (node (node (lf 1155085) (lf 112159515033676) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 9150539933640156676168) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 828739306377019400) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7674728322658879438870) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 8265042150715703230492) (lf 5570224147) (lf 5570224147)) (node (lf 135802505322647) (lf 125359358771296) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295908548) (lf 6494001586253917896712) (lf 14295908548) (lf 14295908548)) (node (lf 3162383) (lf 7305703377987562766374) (lf 3162383) (lf 3162383))) (node (node (lf 51129505521677) (lf 8265060173910305767468) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235342531) (lf 138004682342412) (lf 15235342531) (lf 15235342531)) (node (lf 53332690051161) (lf 855760899175251980) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211601) (lf 999913478834339920) (lf 3211601) (lf 3211601))) (node (node (lf 15369281699) (lf 12214681654) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614601) (lf 1130517866820010022) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805726941351) (lf 101165807435796) (lf 135805726941351) (lf 135805726941351)) (lf 3441023))))) (node (node (node (node (node (lf 286739) (lf 774704907143184412) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 8412724203990356328502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 1130500274902138922) (lf 128107132035269) (lf 128107132035269)) (node (lf 8781695141208057757862) (lf 127554086502420) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000833945388945089052676) (lf 1026937269984591879) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062944631225090188) (lf 13422641224) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 1044912088490803208) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 7969930271034297679894) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 112160655638556) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 15301689444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 7969741112153366380552) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 891813892429758502) (lf 3326223) (lf 3326223))) (node (node (lf 10738704538) (lf 116559775957036) (lf 10738704538) (lf 10738704538)) (node (lf 46734412161093) (lf 138000118136852) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 972854491231715340) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424597) (lf 127558248497246) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 1008900883591462956) (lf 1335443) (lf 1335443)) (node (lf 3288653833) (lf 112162668904506) (lf 3288653833) (lf 3288653833)) (node (lf 50033081294923) (lf 1130522265537675312) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630362445917470762) (lf 114361557975060) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 81605370723245044590002182) (lf 1026940568519524359) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 954875278302806092) (lf 12819226791) (lf 12819226791)) (node (lf 6510223437) (lf 127552475791368) (lf 6510223437) (lf 6510223437)) (node (lf 1693419988264583256) (lf 999900282681540634) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214780949) (lf 125354795368476) (lf 2214780949) (lf 2214780949)) (node (lf 1126004372998078618) (lf 9150621011627589025888) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136354476007624) (lf 855785093397463048) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244321) (lf 130857454321702) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 981879283881033772) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 1130512368188047382) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 7969714092754625363980) (lf 7181475939) (lf 7181475939)) (node (lf 3375461) (lf 130857454583878) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 100064618692662) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649251) (lf 125356808634426) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 1130517868430622782) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 130856379940884) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 8486276978811053899804) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 8486529206778466173004) (lf 1466515) (lf 1466515)) (node (lf 1008921229322190992) (lf 1044917586049024008) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105595) (lf 7969885240535582031904) (lf 2105595) (lf 2105595))) (node (node (lf 50031738740763) (lf 7379517379178834346028) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 1130488177992351752) (lf 12819292335) (lf 12819292335)) (node (lf 1126020317460381850) (lf 8191237149027105013768) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3473723) (lf 130854233178160) (lf 3473723) (lf 3473723))) (node (node (lf 15100813471) (lf 8412553067204515938358) (lf 15100813471) (lf 15100813471)) (node (lf 12027736546106405347334) (lf 138004279803930) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108474425509) (lf 909828289194442764) (lf 128108474425509) (lf 128108474425509)) (lf 3408241))) (node (node (node (lf 109960357789828) (lf 1116994971498381370) (lf 109960357789828) (lf 109960357789828)) (node (lf 90673421184014633310388236) (lf 112163608428616) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 138004682899536) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 1044931880639922198) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 102265050841116) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091763) (lf 1008922871877861460) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133264076869) (lf 7305631303900850290696) (lf 51133264076869) (lf 51133264076869)) (node (lf 3318163) (lf 1044931881579446308) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 9150422824656682041388) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140749837828256) (lf 1130488178260787212) (lf 140749837828256) (lf 140749837828256)) (node (lf 6376087583) (lf 1071975467697504264) (lf 6376087583) (lf 6376087583)) (node (lf 3260743) (lf 936856486981271620) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 9150503894947532996662) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 1130507971080994852) (lf 48933166964745) (lf 48933166964745)) (node (lf 1612353544697692198) (lf 127553415331860) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 1106053) (lf 1106053)) (node (lf 6912663591) (lf 1026920777712959542) (lf 6912663591) (lf 6912663591)) (node (lf 128106595131529) (lf 1130512369530224682) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835916005) (lf 792724797103849492) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 981894677043822664) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 738665108095533064) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 130857454190614) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704491029) (lf 8486421093999130017820) (lf 5704491029) (lf 5704491029)) (node (lf 16711622839) (lf 16643981418) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 7453250292487068925960) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 999900283486847014) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 8486457131592242069548) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 138001997414420) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179297) (lf 5682272791614206427148) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440987) (lf 7674737355146901635140) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 900819985864507399) (lf 872488965) (lf 872488965)) (node (lf 162730942431240) (lf 8486421110491804434490) (lf 162730942431240) (lf 162730942431240)) (node (lf 99739700883462732043010058) (lf 138001461477438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893035) (lf 891820483057057812) (lf 893035) (lf 893035))) (node (node (lf 1433745) (lf 1117015861950873696) (lf 1433745) (lf 1433745)) (node (lf 401455) (lf 125358016593996) (lf 401455) (lf 401455)) (node (lf 6510223377) (lf 6051207670890045292552) (lf 6510223377) (lf 6510223377)) (node (lf 136904835801273) (lf 1044925284241145888) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972959255) (lf 8265123215508996046876) (lf 5972959255) (lf 5972959255)) (node (lf 4094124061) (lf 1117019159479009382) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905995) (lf 936849886690279432) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522857) (lf 855785095679164458) (lf 3522857) (lf 3522857))) (node (node (lf 12819095707) (lf 1008900881645305900) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 138004682424342) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 8191093036038052151308) (lf 15369789635) (lf 15369789635)) (node (lf 3506533) (lf 1071975472529342544) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 918836587893719098) (lf 188423) (lf 188423)) (node (lf 837764100167843978) (lf 8265123232001670463546) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 1130512371275055172) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 828750302432985110) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957261) (lf 7379517370382741323804) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 119860995244116) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 828747002958528520) (lf 6107603027) (lf 6107603027)) (node (lf 7986733119) (lf 6272640672762163413028) (lf 7986733119) (lf 7986733119))) (node (node (lf 85232590957989897477251082) (lf 8264961094718503436332) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819308705) (lf 1130496974085505032) (lf 12819308705) (lf 12819308705)) (node (lf 6241869853) (lf 7674737322161552801800) (lf 6241869853) (lf 6241869853)) (node (lf 3309885) (lf 1044943977012838448) (lf 3309885) (lf 3309885))) (node (node (lf 15100813457) (lf 7822320307239519846454) (lf 15100813457) (lf 15100813457)) (node (lf 127007486189767) (lf 1130500274231050272) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307766132901) (lf 1044949472155140108) (lf 130307766132901) (lf 130307766132901)) (lf 3506545))) (node (node (node (lf 221195) (lf 13691314252) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 918844282260521032) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697804) (lf 16846274792) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056439) (lf 936849887629803542) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 8486340029205837201436) (lf 14027202705) (lf 14027202705)) (node (lf 135802505339063) (lf 1035944469642133588) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974708232082422267924) (lf 1044923083607244808) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3383707) (lf 1044953871812329508) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 8265042159511796252716) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 1130496974353940492) (lf 5033746499) (lf 5033746499)) (node (lf 123160269373646) (lf 693631310173995020) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457353) (lf 936857586492899398) (lf 3457353) (lf 3457353))) (node (node (lf 15235113123) (lf 8486457137089800208438) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 1130496976098770982) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407277777063) (lf 855768595756695572) (lf 131407277777063) (lf 131407277777063)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 1026906486276390940) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 7822320309438543102010) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906121) (lf 138004279935018) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129425608) (lf 972868784883023892) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552966797) (lf 15435874315) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 1026930673317609544) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 101164196724744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798647) (lf 7969714100451206758426) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691241495) (lf 8043735265026314502172) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399003) (lf 9150593986731289870426) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622493385) (lf 1071950178929688584) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244315) (lf 7674737338654227218470) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 123156845821996) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 16846274580) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345441441) (lf 6125012663782550487052) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277151) (lf 1044949475913236548) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 954863185889493046) (lf 1409392645) (lf 1409392645)) (node (lf 32438747488291) (lf 8043735281518988918842) (lf 32438747488291) (lf 32438747488291)) (node (lf 120410416455883) (lf 138003206307928) (lf 120410416455883) (lf 120410416455883)) (node (lf 893029) (lf 999907975236206612) (lf 893029) (lf 893029))) (node (node (lf 1695883) (lf 6862963500321660567580) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 8265123241897275113548) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 828744803935240200) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058409375531192) (lf 1044931881311010848) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5972860937) (lf 9150566931048665137180) (lf 5972860937) (lf 5972860937)) (node (lf 4228341815) (lf 138001997799494) (lf 4228341815) (lf 4228341815)) (node (lf 12765570287955624935450) (lf 130854232850440) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3391789) (lf 7969930282029413957674) (lf 3391789) (lf 3391789))) (node (node (lf 14966841503) (lf 1035922479409578028) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 1130496975293464602) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1035953273856082082) (lf 7453250294686092181516) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424615) (lf 130857454780510) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 981886982408585274) (lf 1237127) (lf 1237127)) (node (lf 33538393350187) (lf 9150566947541339553850) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388872717) (lf 1130517868967493702) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315529777) (lf 8191075027137100775446) (lf 7315529777) (lf 7315529777))) (node (node (lf 3288604689) (lf 8043600157037493141532) (lf 3288604689) (lf 3288604689)) (node (lf 1507506) (lf 14227947604) (lf 1507506) (lf 1507506)) (node (lf 14295916739) (lf 7674539163777948139528) (lf 14295916739) (lf 14295916739)) (node (lf 25636356158) (lf 1044926384021225508) (lf 25636356158) (lf 25636356158))) (node (node (lf 102814874558611) (lf 7527109346167288709164) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416589985) (lf 1130512367248523272) (lf 12416589985) (lf 12416589985)) (node (lf 6241820749) (lf 7674755336560062316552) (lf 6241820749) (lf 6241820749)) (node (lf 3309887) (lf 1071975470381858864) (lf 3309887) (lf 3309887))) (node (node (lf 2885984291) (lf 8412616117599299239990) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 1130514567882424352) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1062977070778040484) (lf 720658405899026452) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3252619))) (node (node (node (lf 1269899) (lf 1008918476045942860) (lf 1269899) (lf 1269899)) (node (lf 130303739125901) (lf 8265096218100487585864) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 6051162634893771505672) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 130854232965142) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 7822320292945868685340) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 126458467762266) (lf 105015642841255) (lf 105015642841255)) (node (lf 118761551708356) (lf 7969732104954111623176) (lf 118761551708356) (lf 118761551708356)) (node (lf 3260685) (lf 6494019617145101828134) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477269) (lf 7822338316140471222316) (lf 33537319477269) (lf 33537319477269)) (node (lf 15235326147) (lf 1130514566540247052) (lf 15235326147) (lf 15235326147)) (node (lf 123160269275294) (lf 765688905285664780) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260747) (lf 936859785516154954) (lf 3260747) (lf 3260747))) (node (node (lf 6778298373) (lf 123157516910646) (lf 6778298373) (lf 6778298373)) (node (lf 110514274869385) (lf 1130511269750145062) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526567) (lf 999883785980035092) (lf 131407143526567) (lf 131407143526567)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 837764098019508268) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 8412616119798322495546) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262138234951729288) (lf 1130511270421233712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136355080077512) (lf 972874282441244692) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 7527046286980976582794) (lf 16644104312) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 8043735291414593568844) (lf 16040468655) (lf 16040468655)) (node (lf 5436465225) (lf 909801896485748744) (lf 5436465225) (lf 5436465225)) (node (lf 136356019617974) (lf 6272640667264605274138) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 86871553228934) (lf 954848890023739420) (lf 86871553228934) (lf 86871553228934)) (node (lf 11584834534455804051498) (lf 1117012562409242714) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1117015867454554312) (lf 7674638242969750470664) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3440925) (lf 8191327237512327004198) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 136350985551916) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 1130496975025029142) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564909216) (lf 7969687071156861091852) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440993) (lf 1071971073811677254) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 981884783653765174) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 954865382698156090) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 927853687049044106) (lf 16846274744) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693613) (lf 130855440302100) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 8412724216084984234060) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 7453160220494521352200) (lf 123709085524113) (lf 123709085524113)) (node (lf 893021) (lf 972878685319921696) (lf 893021) (lf 893021))) (node (node (lf 1261056276323008520) (lf 9150593952646429409308) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 11732412989545260630046) (lf 74774642589704) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410684874907) (lf 7305793433487435923464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 891813893100847152) (lf 3359031) (lf 3359031))) (node (node (lf 53328528777233) (lf 7822257256844736544822) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670172896167501956) (lf 1130512368456482842) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076771388835266596) (lf 7010555458514021908492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3441003))) (node (node (node (lf 598025) (lf 1026922976333217803) (lf 598025) (lf 598025)) (node (lf 33538124898317) (lf 9150593969139103825978) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871749) (lf 1130525565817438282) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317387923504) (lf 7674593214670058078230) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 10805715085) (lf 9150404801462079504412) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 981901274113589332) (lf 34638307581975) (lf 34638307581975)) (node (lf 981901281160872082) (lf 6125039683181291503624) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2105569) (lf 828759099465662500) (lf 2105569) (lf 2105569))) (node (node (lf 120409073901723) (lf 8264979109117012951084) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954111648) (lf 1130525561388253192) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510338139) (lf 8191291192222633558024) (lf 6510338139) (lf 6510338139)) (node (lf 3195205) (lf 999903583229689918) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 112162400469046) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1130494776941264932) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 909809593067159572) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 42333143965709) (lf 1117004867103031372) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 119860189937736) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 7231754255613330292744) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7969876227838769135638) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 8412616103305648078876) (lf 3422773267) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 126458870415456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14497259716) (lf 828753600028393480) (lf 14497259716) (lf 14497259716)) (node (lf 3211535) (lf 7969786164642314584102) (lf 3211535) (lf 3211535))) (node (node (lf 33537050976269) (lf 8412634126500250615852) (lf 33537050976269) (lf 33537050976269)) (node (lf 15235375299) (lf 137998775795732) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051153) (lf 882782497342128140) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244369) (lf 127557308973136) (lf 3244369) (lf 3244369))) (node (node (lf 11611185285) (lf 136351656640566) (lf 11611185285) (lf 11611185285)) (node (lf 128107668906183) (lf 1130525563401519142) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407143297191) (lf 855771894291628052) (lf 131407143297191) (lf 131407143297191)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p31105 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44368358bba8f0b1fb43c2510b839a0d92883c0770d76441a884c1af0695441e127824d004e02fc821506b835a41aa882c2bf066e0c82881c12d02522e0c84d8b64a2030aac87ec4890ca143c681f90d5055643f45f98223044e2f945a9804121e143fe7f68b46a1fb0aac86a864d0bde30ea87dc4950ca143e624480c4a1ef0a341478beea147013c60a90a303420462876d0ed0695436e240847f21b543d635d81b305da0d2a879c22917bd42ee06e90ba96d30aac3284b6796d243cc5b2816f16cd43ce0ba817117012da65c18bb102e62da2878c05500c202c4328507380ae06cc83950ef88ea194286ad03f05564354876c0c10ca1435681f82ab0d764352875c05505da417403050d586160d2a5f0d0d5173206445cd4b6b97c22dac5b7501580824052874c1b70af1439e35c8c112026303a872c7d70e51438e06980cd16794386111822716952f86131825917c1437e02b8122a1bb037403050db97f6404c5fc509d809e029c84e8118a1b3036c05347438ff21d0a86bc0c1069543560c9819917612dae12a8b6aa1a71aec33d866f03520d3c182834aa1a31f9c3794fdf8cda1b147ef87d0a19f1b543fbc6c51fbe1fda866cfc50f4d432e62b90c118c5432607190c7808a0262862c7e70e61430e0e68366a183124485650bf832205c40538087217b1bf43f286f0a17701d401f8098a173015c03190b7807e062a395c4830e551ba63b580a70dd21c1a372c6e5216b1c0405350b38fae1d92858c05100a62fe2395c0750d721caa857c36f079142b635c8578a157009c12850a9a1362f3a853cc2320263082835c07720d542968098c58a14703cc07c907b176d3fde0208ff6a14319ec16b509f8fae1c2a84ec70b0fae1c0284bc199033a2eb2849c06f00e22eda840c2a700b20bac10c507d8f861c62830c6c701be0d9a81fc6c90d7641848498075207e4204153907d0506079c1285081a07e2fb48499081180a08945b1803f1ff140fe849906104f230b40229081207e30141139096a07f016415381df207e086284dc185210942661138c2ca12f3fe45b150958fce1c52849d06120fa1b2435d8285051201e41519090a103418436486bb015202bc15c9081050a0a24848c1e104a1420683082b9185a417436380df01ba0d9c8408b62a11f1ae4809846108ba316c6298c6706d60f748458c6d211b12342bc508b88f2014c0ce80a70e021b943b283c2a1131c54843c7e70dfd41868308c3ea0d3029c8348722a10b1aec35c908380ee059a840c2eb20ff089c602507b835e410a830c30b20f641bc60d905d20c20d3c1a68bdd185a095412c8bed16fa01145cb806102662d8a83dc6bb20f630fc1859061069602bc840507ba0f641fa840c2a7053a3014616822704462d8c5f6804100c141fe35c8994a0fb0d3461f506f8d7601e4837472b88ba1102373c6e70e5541ee36386b9016603040db81af035231b45e48bdd0abe14c48338c61088222fc4cb818908ba168283cc03f00c141de3fd90758fda1ef2839c2ed023941c607082baa0d71aec35c906aa0df0a8c126506d881a019a835c10302d541a63f286fca0cf05bc5cb50658d72120423f906398b6404c63050618d7602e405d834aa0bf41545f6505d8d76416e0569059815e0d2a82bc059054e41560ef821880cf0154033505380b20a9c0ef821a8f971ffc32d86eb8dd61f2a828c6c90cee010402185daa09f1a34826c6d31f8e1a8a825c043081141260728060a08f0e9c27b5045893211b2821c6bb0d72410603b816a9f931a347e4503f85d630fa3cfc50f09521e7a81ec3a109ed07ae0f481eb0d051a9e27687890d4e1bb637687e2a07715540de8588830305140c050398fb21bbe37787f7206f1a3436a503585820b5a819c69b0dba0c3c35a503183c20114103502f8d2a1b5239fc7f90e7d40b60618576a057161c3c287ed0f391c7e38f87878fbe1e1a388c6ed0e211e2e3fc878aa05307342d150278d760c9c19482cf0495072e04881cb0311409633b86cca0470a8c12450218542092a80fc643075a11b280ec6d10cb21fdc3fc87c48f3f1a8c2c384cb8fba1f7c3cf44c1898202c4265501b802600a41db41e383c607841955019864e0cac03c81e10546092a80bc05501ce018280ac055082e019a809c07b09160de422250118db6187a195c6bb0655403e05880c103a140361f18d5487a3016c1e8470d8ece1f0c386500b85860b52804c0b7017a00b2803c6c50f561f7c3f7500583c60794341500380b6122c1e8500180aa03b420980629fff12540624ffd8dba1ada7fdc0e51ff301540304ff780aa10540324ff58c3e186c34c86b50d8e1a0a7f9c0551fe3103c0324fef853e194a2ccc5990d993fb65ac853116bd3fae0d58fe983a23f9636f86cc8ae701ec1b98fe48adf15cc060856e9fcf06ac2c884870ae9102602a80e90812018a7f2c459090610f27f1c20503fa00b27f0c6910a261a9a7efc7f90fd13f76152824c9fb7079c1244fd98c6610a43144fd78d0a1a942de8fd58fb61ea63f687a88e771b1439d87cd0fe13f4e33c8fd18c8e1b327e7c54d085214e27e6c5490a693f2e25b84bf01893f2635286d31f8f1f647e2c7f90fed3f0e08581649f8319f433986090c060aa410c4fbf8d0a1a443534fbd89ae13640164fbb841e08aa351c6850d453ee625284a91589) (ReplayFast.packedGroup 6 0x31328bdd12d1816303c8a8917aa333419c5ee51978fae1b8a8cad17b1899464e3a99191a25a306a8c7c1b917aa04b45d35171a2ba31b40dc918ca2a7030405f86b90ca2419462c915322e1463629890638d72418a8bcc6b9188631248098531188945968738531182906e68c79179037206dc8b2812d174906e68c6918f22ba06e28c6d17922ba46320dcd117207e06e28c7d17922ba06cc626518d835231325d1cbd1025a2e8a8c5c447088146068c08bcca31345745ee51798ea644b48ae9179183546060b78b86a2f345748be91170ea644b48499179031e01348bd80a70dfe1f9c398831d230208f41299188a30345748be831d222e1d4c896909322f2063c026917b014e1c0c3e18755017e02e40e9912d22f6460410c5189a0be461e05680bf0575461602680a70e061f0c3aa87010fae1d941f0836b078a460e2ef821f23030b7419f517f802a086a8bed117179145ee14a8c1aa2f345742408c6d035606d48bbcbdd025a2eba8bac4451821417e82f80c1017e1944616516f86623f7a216c295063a00240058151085a090282fc0c1017e194481f8c4d0ea644b481f916122de445c3a9912d2126063c0268bdd227e06ac6369065014e1c0c3e18755067e08a482f5173873a176a8b8d01318bd45be06080bf0ca240fc363916d83760d928b5cc5b08fa31828b4c6fd014d459e3958c44a2c345541488c0a8ea7030405f86510ea530ae61585ed1841453e18e8a4e97771ae423f8481188a404c62147538ea606cc5dd8bcb980a0a5c6264bbb97761d4c0d381b3179602fc05986bb180a2f746268c6d229e306c12881e1044a2fb28a7d117179201bc0c7804d20ca029c37f87e70e2a030405986b9063a419c0a5814f001200042988c61202611042228c5b088e0dcc85f8c5316fa0f84395908b18cd42968528c5e97d707841128beaa12308948484be5976a089c5dc4bbb8ea6069c0688bdc8ea71d4c5dd4bcb8ea606d45ddd15d175d1d4e33d866f022604b48a79167066a0c2488b82270ea62ec45dd835717711d4e112822705be0a5c0c780c1017e01345f28bcf1796076418e833f0ea61f5c394821122b22f725f2c225044e0b7c05f9161063a42441ab8c0922522f928b3d14f025a459c5e98227185e0d5c60e5167817e044c096914f21a6089c5e8834d179d45960d581b717a51f4e3f687d30cd9458e0ec831d04a608f28b0c6bb1381453e05f80c1229d457e18e833ea2bb030405f8650a2b715ec2b751598bbe19528abcc1b22522fb28aac295051a30728a9c0c1017e11f462c8c6d22a317fc32a514f8ca2301286dc6b921b5417e16e80bf0172417a8a6c5df0435452e06080bf228f17bc32a5117a28e445a8a4c7c30ea92f2e5e691291795451e0d280c1017e04b43288bdca22f02fc88b51458d76450e14e9108a10f003405390870dc11c16382823d0e6b1e6439a4b8b82662e2a848c6bb17c6301c03c9090a27f44fc5e4512983c244a28a0c057036a047a89fc31d18351d863eb8760a27b1d643b5513b80ea1aec137824ca2730a7c32850bda17a029a89bc6ff014d422618e80a72112052a89acc07063a3072896c079170144a635d807904da093a840c1df2101449e0948b8aa22b0c7411e505580b24152563cb1908522b1a881c07104792e6e342911497031aec5c04b7f8ff61d163f6874482cf01dc35c86bb02ce063403e906b22062dfc0998b9aa2470bac1b2512186160c0a875c781218f1d6437d46f98e6a1e6437c4b9580ea038413c90c6970707c416c4b6796ce211a5c0c1e7054209425b3c67b06160b5a423d0eb22420cdc36390eb066a2e0c0dd8365108e061c46e8b6701c22e04890912d02662d1a423c6c721d60cd45c181bb06ca448435c86bb00ee211c5ca81b102ce063403e80e1224644b48818b40a24743ac8908b83024e211a5cad0eb22422e0c42383372246049c5ca51238d72280c0dd83350abe282c8938127172d211e19b86b9140641ac0dd8335108e06c45d6855f22522eba423d06b108d445e8359122908f2dfc03b86c7066a06ec1b288470d721aec0b39043031a004c0708061222d44ce14d8218a2631a94897c6c50fb61fb43f5472d8f9a1cb25c1cb8322420cdc8754b83970644bc42486b9140643ac89088470d7644c45c081a52086059c01381cd1716282c1ab855f17122e541138575170a030c10c5131a1d6448489788470252443c1ab91311732069c091513190921ae450186bb20d606948218ba102ce009c11381cd173a282c10c855f018615d45d6512fa25e212435c8a030d762d1c0d28167039a282c2af856f16bd44be89090eb01ca44b6423867b00c2010416c4b83909243ac8908847066a1ae436386bb06ca2ec45c1906b173604a45a480e722570184009803f031a05a2894d127141541a683481c2908f0cdc42351278d8e0d942d09125853e43f2891c0c10ca22eba890c6bb14951a9e34284cf0a1a152c35346ed8dda1e2282ac29b20a9447e1118be6a22b1a3435250eba142447c8759111222a2e3288dc279031943ae88f911b21d5447e33d82d8a23b1fec3c6c7ed0f19445688a812900822d5288dc6bb035e0d2c88cc2ab207d445e0998b44a1d72ef45c0834f1762049c0998b99168e01048755115824e04a45e98ffb16a91f763ef87dca2271c140535111977a41ac5d2510f9746)) (q (ReplayFast.packedGroup 6 0x3bc8458444989b01341f2807b0d72157c1e184b106d2111c221475d97ea089c60e4035801600d41c9d03f189900d6619807b001641940ce806f009a1ae4364906101860a2c2208445088e00ac00b836906e6439c896829b22ca3034603917b006a0f84069905f014e01f437e82850fca1bc43ae808907262dac2dc8206a1cf41848738299222d1cae06980d5217e1cac6125117801643d684c8c04a1cf002c60d50619866002c873919120c1439e03d81b90d76031c06980c901aa417c128801d018a120c612913b16f141860058335179630cc832819d00de013405386fd0fca1bc4830508f805e0222830c07b00de06e435c86bb183609341288253005607842218bed088e423c019808916f930ce005853118c1051e1138c33069a308a005c00b028e41848cc41478016418487e800b028e418614f82a917ef30a45f4c22717fd051e0a38650846f11dc026836f046d1b96026823787ca0f120a3c00b18be318c05b849318b21b946248147182a08dc8309096846f1aec0dc834b07ca002c62f836f08ee013411b8c5f08ee0354037804d0eca1f5c38080a7051a0a4c6148bff06a60bec5ed812d231d1b96005849318b20f941b780b708ee0354037804d0336051c60a8295014e1c043eb8765046f0f140a4c5df0c99051e35d8b81046d002e0a4800b05520a7c14580c3016a14c40ce806f0d722fa480984410e5611642228369217e192c2ef8147009a12043728bf6a17f034c0648b7097ef01343b283c507c22fdc1138c1e9873301c5f5c22717dd2fa6154829f00312eee12b8fde8293002c154829f0516030c05a85310d720064809844506d205243a9cbfd044e30920a4d17b028f2fe41138c208033308c1138bfa801743f432880190016051c298819d00de06e436386bb08ea123c62290bf18ba0d2c8c780d505ba03e42af909d148a0a342d083531845051e29886510d7602dc24781471821002e87e919902920a545f48531033a0064037804d231e317407c80d508f6029c37e86ff0e021f943f387d70ef61c5439887650296194462e847b01aa02dc05e80b1092631541f2800b177608f20a4c5310d7205243a9807b091e007c2224be9a1fa015c00c8753052a4664328806f0a62317406a819d009a11ec05387010fae1d9437f87e70e621c5437e87e50ef6015c0dc80b70162124c62a83e5001608f45dd814b01e6047a005c04d03a6002c0ec83c5229a2fea5ddc16d0d92094c5dd8099013e011c2364bbb98ba11ec5bb80830abe12c23a9c531029245dc8be90e682931aec6088079028f2e045f44019829200645d68beb189204b45ed834f187100660a2814700de013400c8753093243d4145829f05560a9488b8c0b17763074064802f04b242f4042508b803e03123a9c01900de1ae4364875300f6123c220844506d20dcc239807d21ea0a2c1559117211645e287ad1990ea700642988149231e31140968bd7069e30ca00cc5310d721aec18e8753003a006400f80bb017a09448ba414982922fac62482ab20c343d461c4beb8d760c7460a807917020a9411bc25117d62ffa0a4c0570ea605248bc82ab2335052602b87530a6205240a2814700de013435c848120c2467424c84892202445c62280c9005e01ec2208445088e0da404386f50de61f5c3f386e30dfe003411b80a6a33b14c402b87530d721b2485f807b091e1104222836906e611cc03e919b05160aac8bd9116a33714c485f9199891e194285fcc45055642fa830d0610912464c5b48c0aa0c3015c0dc86b90d92466403d848f088245dc2228c0b06e60aac87a8473018a038483051999822311415190bfa1ea30ca3a9c5310d760c7485f916500f22e04152825103c21d4c8bbc6bb00f20a94128802b0d72123c22247538ea62fea85fc31d0a6205140a3806f0372013435c8481217e45dc24c80ed0912464c608905f00f61104064802f018a111c043828b217945de29881b90d721b248b3807b091e1104222802b06d20dcc239917701be45ec06282a5182542fe240853100de013435c917d093212248c98c11179a417c03d844101a200bc22390bf051619428c9c48923130a94328517d8a6206e435c86c90d76459c03d848f08821114015836906e611cc03e917722f6417c1528250a2f701bc845c0d507ca422a8bbc6bb05160a44062825101c2301a8b3c6bb182201e45c082a517d309445fd81e10ea708945f441b9817e03040dc865122f906e60dc86bb0d72290c8c980bf018219443a981a9233506e68ae81b901aa03248b8916718c145c65be872b18cd459e3a981ab22ba454e2988c6ca22f31246238b730a62459a82fcc1516de304c298872b18211d4e0dc80d1231106e63a99117018202fc0dc905f177e45448be505f8372445c3a9912d2126063c06080bf009a45c482f81a7035206ac8bd9153014e1bfc3f387152332454460d8baf22ee31328cccba7181e310c8bbc0f9063a054282fd05f036a45748bb5193a2ba464a82fc75320be457405f80c1037240fc8bd505fa2ba1d4c82f81b922a645c488b912d2126063c02680a723320d340d98ba2a3331bfc3f387152126063c8cc814f1836466e18e8c4c8e0f1c1c0535171837245c40d5915d2319463e5d68531175146368c68c6ca2e31d4c06080bf22e206d48c7915122ed463e0da918ea2f745ec14a8c4322a2) (ReplayFast.packedGroup 6 0x295405386210c461b3c37f87e70e2a1cc43b9814f02a210b4627c42f0ab6001c08080ff22de08f2604c19b033a31225e6c06f009a313c0538bcd18120a546174c09800a44b45e68c088673126436381bb0b06168419c4c4f891e313a5e6c48f092a0014896806f009a46c462780a706ae2f4c14a8bcca3631264002912d001601bc02686c70376168462780a70672160c624829518290ce635c86bb149e2c5411c83391815313e002829b17a305245e7c7010fae1d9437f87e70e2a08dc37291b118892e2e3428fc8800b00141a6835317162f42002cbcf000a313a8b2c55b1fbd00160028bcf188e12241c94bcf83721ae45e784750af245948328c6ca2cb11d489c4bcf979e00148b24bcf833601bc0268bcf22722f2c8df80a6a38303bc85251bf8dfe1f9c38a819b001601bc88b91bd863a05448dcc0f7172d2f3e0028bcf179646e28ddcc5b090a319a8dccc05033601bc02680a70dfe1f9c3b987310e2a002c35c86bb18da2cec63391170906318418e81d9085a29540a78151047a46de21786210c461b3c2ad810101fe45ba5e7c0c303360014037804d091e12242498c5d17fa315c14b876b814e1c043eb8765029242ba002c76b000a06e435c8bcf0af1458e3b190c78fce1dca3b5c76b08ea11e423b913920c51dae00281b90d721dac2bc50a580f20a64062444180f611023b5c005092a2f2c24a80bd00de066c02680a70dfe1f9c38a800b0372445c18e815101e603e408f8bae800b00143b58c4fa2720e4a5bac6b908f611dc852476b800a44e48a78357187d00163b580051886124c1c940058ed60134005800508ea01bc0cd8bcb014e1bf637e86ff0fce1dcc38a819b08ea02c405b800b00de418c88b842f063a111c224844d029e314c5be816d008e026a37ec6ff0fce1c540cd800b00de431a002c19b08ea030c05b806f0d76123c2498c5517f20a5c05386fd0dfe1f943f386f10e2a1cc43b98c4f085e00142168c0f006a09345ba82530111313e14b80b1016e01bc2238449089a313c5ba8035008e303c8b1809c8ed71dac89c83930ed644e45e583e508f201bc026819b014e1c043eb8765236d453e24c86c70b42002c35c86bb18da2f7488b8583229d46de1e1836906de4694630476b8ed631245fa819d0726030c23c800b00de01342478c4506de459c8dac149046d459e3b187650fce1f5c3b98701085e029c226829316e600d4605476b88f201bc026819b0ed62f2c05387010fae1d9437f87e70e2a066c1f28479001601bc02683c3218f00240a8831d222d048e33d866f02460d5c180476b891e066c06180b707ca11e4037804d0d7646d40538295052e459c5f7836f006a09341e18b6d04a61dac22690c7211d46d602686ff0e021f9c3eb87150eca46c41e151b3817a047c8c0c19b018602dc03786bb004e03cc1288151029a0c748c051b18336002c037800906de054418e9166847f2da41c9400b80161ae40dc823f0af146be35c8c471fce2f4a8d6c65105561d725f0c1410d7606445f08bd323570bec1a551a98d723f9c1a98c46a34f3f9c0c451a58d72111603d8444a343089c5fc519b844e2ff211fc23f00162f3e24a8392847f002c11f80d101aa034c5e7919b2341468e02c829b0189468635c913918ce3f9c5ee4bcf8d722f3c7f38c24a33f2de401a8c12a33b306c01a8b7ca33708fc06a915b0015462e8739062a2ff1ae424683350d8e44e43a9917d9fce0d9211fc6b9001606e4846823ea2f70fac258515180f61ae42228373003e1104364829b20be03140708472847f002c0dc86b9047e11d42bc514d8552454211fc23f229945d614d8650a29b1ae400581b9229a15e28b8c64b1857089c615472b833601bc395514d8922125462d508b8162030c15d423f8016422c11f8c6121331254873423f801606e435c9099047d422e845917100311ef63de87ed0ff61b42845c00b22ea0a6c11f90fb18c108fe02c908b052a01bc0cd804d014e1c043eb87650dfe1f9c39886fd0fca1dec18e800b03721ae435d9165046e45342ef8447085211348bf8863047e15e412980b1092a02745be5175801645c46198c60a2e3422c14a806f0336013405386ff0fce1cc437e87e50ef60c74005916503721ae48a68429048215e40ec8495180945960dc86b90af2456e243849518cd453635c83e522b612c289dc29f06c942660618578a117002c8458c1b00f22e046029099222f306c03c8b81180a08948ab508b892a422c873c2a90ca1422e24a8c33231230e2830d06118aa303c23b919318ad418623e84791822464c62e4c4d85220a5c5f84c33892a44e2395c0f905be427201ac2992275002e0058c6d006a002c619906107260674037908b05361cac845829b1899422e845829521ce31368328295009a029c38087d70eca1bf43f2877b0de21ae48098c5b185a313403d86b922e2319c12c84832316423a873c1b920be419402680a70e021f5c3b286fd0fca1dec35c901318b631346335061801630cc830807b0d72030c222837306d20a2c8099065033a01bc02690e72116029a873c7010fae1d94832804d18b6314c1f083c2a0c3002c8308392a0bf01ec35c905ea0c3002c6198035033a01bc830908b819203548b85061852a419402680a70dfa1c043f287d70ef61d9487a86b92026316c03d906503723134633905f8906))) (q (q (ReplayFast.packedGroup 6 0x8fc8be8c6c828f002c0a382a921dd051e0a380050d721b1c8be870f17d21b92387c00b0dca089c86d470b84b225720a3c00b028e06e435c8c470e16315c8098c5d08fe432a385c00b08ea439c0a3847d090231748bf8c628dcb002c23a90e7000a307400581b90e1e3084372847f0e151c3e0058147000a11f42408c2322fe30a211fc14718cd002e005903f00160aac0a381b90d760d2c11f870f051a2cdc87e82dd00de2ff417d8bab01f2066484e470f847e051c0059101182601e45c0919a80172ce41c98b6d1672051c42b806f009a08fc002870f225a458405386ff0fce1c5400591bc96db2ce48c8870e9673051c42b806f009a08fc002870f225a458405386ff0fce1c541548b3916da311c24486550bde312a5b6c2a9028e002c037831d02a203dc87e8b9296730aa48968c13091219542f78c168e1f1c3c6028b37844e08fa387c1470e1e215e0cd8191235e3022387c8570e1e00148aa823f001601bc02686b90d76029c37f87e70e2a1cc41138bf5063a21640a8814f000e05b411e825304b209545b690c917bd215e11f870f23262faa387c23f028e466a11fc005185a1c3c19a8147000a3094244823e8e1f00146168005183a066c0a38c2523261c3c6034147800a06e40a3847508f211dc5ba918b0dca430423c91a08ecb0c7416f89c28dcb1ae48534147828e40fc372470ba18230a2372c6e5028e1c2c89691950726066c037804d014e1bfc3f387310e2a44b40a388568e171b940a3907e8dcb00146168147828e06e435d86e505560d2c38590e705d62f32385c0050e161d945b4470b9842124c5b446e5828e0014005806f009a1ae435d86e50e1644b48739161092a123c2498c09166e315462c8c43181e029c18e86ff14aa1f9c31086230d9e1c543988773085a05442178007020203fc2258bbb04791c2e0a386e503721ae43b28c31028e1b943b280050e1645c45fa470b80de01340a386e50522029c37f87e70e621c5438581470dca1d9432882a517d51d9624991a08dcb00146108493229a45c45f841478dca40fc0a381b90d7230c437283930dca1d94896919500de013405386ff0fce1cc438a8005185a215e60d870b863a1c2a3b2c00521ea1b960a38b69000a051c87386e5033646b2372c00500de01343729155014e1bfc3f387150e621c3c385831d044e2fd2387c06f009a00148aa80a70dfe1f9c38a8231001606e435c86bb226a215c0a880f301f2047c5d046e5800a1b943878c4d051e2fd2387c6e5028e01bc02680a717d645dc1529159179d1b960028c1d180e45dc1528bd0828f1b943ae8005028e44b4372903f185a4654037804d014e1bfc3f387150e62306c385831d07251c2e005806f02a2001c159823c8dcb051c06181b90d7612543728c092356425a372c48f092a051c89680c307ca002c0dc804d0d721aec372834b05ba0bec387870b15f208e4521470b87ca01bc02680a70e021f5c3b2870b17491c3e6088b9f06de428c387913d07851b9624780c3000a01bc0268b39091e051c89680c3000a01bc0268c0b180e0a44372475d83360e4a0a3c00521ea001424a8147033a2fda0a3c00517c208c40a390f705262fc20a3c0c30eba123c627814717f5313e037804d014e1c043eb876523692f8635d80c3016e00140378c3904a207846278be1051e43ca5f0c0c3000a2f82627c0c3091e013405387010fae1d94627864d0bbe089c11b8bfa989f030c5f0d09117e11d7624780c3000a1d745e8c00500de013462686e496734554372cbd1014d00160dc800505361b9423a8b390ca241940dc8c6d2182316a59ccb3908ea0a6c1e0847d17c2417c89c916a97c3454462e4b3988ea11e423b9063229a454462a46e5800a0a6c0dc86e51672066c5f083532352302259ccb390dca001414d912d00b2002c0dc8c530ca20e4c60d86b90d76313a629d1bb0912124c62b4b399672314c89c903e98a72ce400281b905361aec1a582fb05ba1b94896800b207e01bc35c848918262eac37e80f915f208e484e4b39800a0a6c59c86510726001414d86e51672194402c800b03721ae435d9117189f0c7442c80c501de319a59ccb390dca2cec8ad8c6c967712542448c6296731b94002912d0016013459c9195072601bc02680a70dfe1f9c3b987310e2a1b94002829b00b2002c35c86bb222e0c7452a918502a2053c3678c530012001c08080ff1676319c2b9823d18c20cc431a862322ca10ba59cc06f0d721aec247848918ba311c59c8c1306de0a5418e80a714aa1bfc31086230d9e1f9c38a87310ee60544627814e986315e460446e58dca44fc61881b90d7215e4636513fa2de0e4c3728005053644b402c800b028206e435c86bb229e03ac062913f10b1453e2ae914ea2df1b94618d17500092e8e22688728dcb001414d81b90d761b941a9834b069a0bec5d14bcd892630c25d2c3c300120dbc08c8ba88dfb1ae435d8a428dcb1b9437e819b1812124462146fd979a0e4c002912d179a4654037804d014e1bf4372c00503721b940cd819922de2e92372cbcd072600148968bcd232a01bc02680a70e061f0c3aa87010fae1d9437f87e70e2a0a6c02c800b222e0c740a8800923061b928b7cc2f00b20bc4899802702492f36002912d001601bc02686b90d761254247849318122f346218b37181e316462a831d052a) (ReplayFast.packedGroup 6 0x2d1a018c019006a124c05886bb00f20a641288005006206fc5aa403585321942018c06f0062449400c807905321aec1268253006a44a411890b120c2017489c80b10d7601e414c81bf04a102261b78039089a033c044800d232e1bd202ec00500ba2d620dfc01d028f0054030405d800a2d345ad8b4b167a0a5c01c844d019e42f40444019803200c43ae8bc8806300c45de8c33028d00c66198c08803300c41c9803118c201740188bc90cf619bc00c8309037242b4243831d0d721aec0df823f138506fe18e8167037e08fe60282df175d06fe05880bd0d921aec4e48429137a11bc2368c6f007e3fc20dcc31d22a61bf202ecc1b006319ec3378019061201745de8bc1176e2ed45cc82df16ce188c3108b330d721aec6198bc5138227d43678315063600c202ec01900ba06e402d83c109264304892829f0cf619bc18486b90d92048c07380c500ea11bc0df8c4522f2311c5d18b72837f1ae435d831d105a2164431884f231e10a416f8bfa8373449433d866f0612424c35c90b1227230cc23a81b9188a2fd46218c49188e0dbc29889f5185e083c1e4916706ae04020dccc330d760c7437e918f037e06e45fd41bf8d76463c2988bff03730b7c4e041238cf619bc18480050d721aec5a68b4516aa43fc3b2405d8cf619bc1848c0b18222fbc5cf82df0d7230cc60a853113e9006600c8167037e06e400c8bc900ba048c0b3839317920c7486083c101ce1ae435d8bdd231a125c1fe90b9047e23a40b88b7c892f31b436384968247059c25580570cf619bc09144ab82ce0e4c63080570d7215e4120c66f0cee183407386c718da14c46378241092f16842558c6680bb00640b381bf0032424c02b81b902ce125c860848700ba0e4c633831d216211d45ee80d9014e1bfc3f3871520ce46e40a54497892e0f042428c610d8e1684636853118a60e4c255c6b90d760c74527858317b9125e05886770cde183424b842d98de090620a861b20a201920b3c00516c5048e1ab830102ce047200cc123003106fe02b811f02cf004c824412380ae048a068c7730e621c542988005169a2d5459881d9063a10b4120816702a246dc0a74019a24a01740688bc31762036400c913881a344e489281b900ba424c23a84950926006408081bf01a22f6c06c8b3a837f317406c8bd681a30c7485886c70b421ae435d853101a2293c3f3876303822f545ec836f09560f0a080cc4701b22f4a068c7730e621c5429886b90d760c7421680d1047a293c1208151029e10bc36786350c46040407f855b066206fc59a8fde8dcb00145a480d916b506e60dc8c1a847f00fc073805700c901ae021806a8373015c89c8c11224a304c23b8bef00a200145a7805d2126125424981b9014e033c5b7803f21b906e66088c0f06de2edc60a853108ee00145a790930dfe1f9c3b9842f089211346068b6f0086437202ec05d052a0a4c5fa405d966e302a00cc4932162125423a9093014e1bfc38087030fce1f5c3e187150e521d5402e801882cf08f4068c00703b205445fd853117fd017624a80b100ae001402e82dd01a2059c5a340d18162015c00280d116aa059e0308013023903460588057000a0474009918100c243fa02ec493216203448af805d1769034624990b117ea017614f81d90292084200cc6ff0fce1c546058c11176e305429891b2800b017400c81b90d760a9c1a582eb224e00640dc86bb054e0d2c1758005221d017600c805d223206e4835801921a6059a02ec6e5003200140dc867b0cde1aec14e834b069a44341824019800a215c00c805d1672123c873405d847e006487a80050372123c8d2802920862f9200ccb3900ba439c02e801901a22fe432585ed1801034611f805d00321b9403b81b90d721aec0b5801b0052089c11f8c2118560f62018c52f0a5a3f7a00cc05d21ce01743878753047e034432882a5006200623a9c00503721ae42bc814681a306e406880d3215242fa018c36f08fa01cc626906b009a029c37f87e70dc230e40188b9d02522e12018c6b90d7601dc0dc816b01e601340ec800d0062089c5c4470f80ba439c11f86e5800a2f9202ec23f09262db4835876b047e1aec06180b70d7206e45b6816b004e0944387906b000a12540a38489017a017410d85df0bde1b92387d15522c2301a372c6e518c9017611f84890ea6006423a823f189a001424a814709121c3c061805c96db001424a814709121c3c249847501862ee45e08bc3177e0a4402e423f847e2ce659c906b175e04a45cb46e581aa11d400586e4967300145e44b37852e2fba11fc23f000a215e8888129171908fe14f91250e1e08fc328470f800a06e406880c901aa2f645bc909b178508fe0028495028e124c2478475047e0a54892829f10ae1c3c5e1906b175604a45c94857800a2efc835876b974e04a45c7470f800a01745e0906b0dcb2ea40948b90847f449411f912d000a2edc8358b9f02522e1a11fd13910ae0a7c00280b7091e1254249870f047e1b940a382970ed5215e06480d5233d1dae0398475053e01343b5423f800a06e435c86bb177e08fc607470f800a06e435c86bb176a08fc5f746e5800a06e435c86bb1782304411fd0ab02d5051e0cf81a3175a41ac5e2405d8292002e02680730dd208da002c05d000a40fc002800b08ea2da2002c00b000a1ae4363814720ca)) (q (ReplayFast.packedGroup 6 0x150e35c85428a8b1ae42a245478d72151a2a0c6b90a810f4e02d83d2824b015c092406980aa01a204dc0750135026603a8098813f01d404f411f80ae047a032c05500c90ca635d8328864b1aec192470f80ee3f0a0b2c07702c9058e03b816282d301dc0b443d580b60f521ebc05b07ad1c2e1bc90028e0b03a47fb4703800a2d7a380c00516b91bfe0028b568dfb00145a846f3800a2d32372c00516911b3e0028b448c4700145a04621800a2d1a255c2ab21f1126e32186cc8243015c090449780de03dc0b7814a88130d6c3668643040d047602b81a702390fde36f8fd087b3191c23643c18b2e1b321c9c1ab0b1e07420b5c05b07b105263cc8756814f1d643bc4061806a0d3400c403180da0334131803901090066018801900ee001435c86bb00c206940b5801b002641245ac8b5500e60694842816d213641ac00286b916a22d148718b3d16820a44027819f006e052404286f30fce1bfc31080a716b611fc7f38b5e829300141298259220e2d3a030c6c706ca00c60188059003241ac03b86b90cf619bc35d8061034a05ac013913306ae0c0a030c6c706c600c402c8019061644cc00a8027208602b40308031000a05245b1433980520ef211fc077036206fa0a4c23f020100c6018867b06ae0b5a01ac00516a500c600c8031000a00d45aa4031803200c401ac0e700aa01dc35c86bb225500c68358077000a2d345ac8b49168a0a5c0ca82df16c601cc02880050d760a7c8928b5b0dca11dc05387010fae1ca4018821103a607641288b4e80630a7c0a44019803200c45e482a90c9a17bc5e34031867200640188035183a00145aa80e5225a302c62280590d9209040308be7050600fc85b804304aa2e345b98393188100d60028b5501ca44b402c86c900690ce601883390cf6090416c433986720c740b38019000a0aa435c86bb21f643fc521433980620064896833900b200145a780e51822301c364824100c20a0c01f90b700862e1c5b78b6b181a0e4e2388173089e22ea19cc031003244b402c86c901d60ac401ac339006a03ac14d82ba867301640209048856300141ab8b52847f0a6c2f7864c80631b1c0188364847b077c10341b9815a048e058857880630064091803100320a6c87d4101800a2d82018c019225a424c6048031188a31242988393189211fc0028b5501ce2f4c8968059224a06e4623810118860ce4029836f014e1bfc3f38773085e1124620804300c100c600c80310247048c0b34031803244b48928123006106e6249914c8247051c073829b225a016436482bb006b41e41434031800a2d3c18e8034803308fc0188019176a2ee40028b470482088c5d940d180f23f72018c019006208fc5fa8c1d000a2d54120911e80630064018823f000a2d8c6168241180a088c5f640318d9200640188079054a1aec126825103c20a2400e801501a2437435d82a500f209440f0806281a3001486e8b5080c700148708b4c8063457400c8c4d033601bc002803116b22fec608805103b20c740dc84971822308c0028b590d721b2435d828516ee0964066895d047a1cc43f386ff014e159462f8fe718ba11bc23c895718aa126c22b895507ee3142018c0190d7200c411f8fe70956018c1e084970d723f9c00c8c4d033601bc0028b4d024643fc5af805103b211fc06887e70dfe1d440538057063a066c037915f05ba047407981510e321f0c39982b104790f0618e8019189a066c03786b90d921aec142840907820964066895d103a2594298842b17fe029c0ec87048813001435c86bb21fe1c2c59e4063863a03b435c8fe7000a1b2435d867916a230a402a853110b209041418be312ba09745b8803f013a018c2049001207a2e2460f8c2709d228da255c6b91fce31340cd8005169e301c5f78c1500a211fc2988497000a2d3c35c8fe7182a03b40378b6f019a029c38187c30f2e12ac0e8857b0ad112ae85b8ffa87fb1c0c0534031803200c411f84ab07f9188623b90d88957125485643fd87fa125e01f8ffa885b00fc02a90dc87fb1ae436486bb050a11bc1fe831d078210b46128c6304b214c44ae43c18d920a1435c86bb16e22dec29883c112b910b635c86bb089a255c51482590a6230a21fec6c9050a1ae46038b6f182a304c298844d12f60f065b5824180823fea11fc01903731b1c1b24031989a066c0378005169a2d6c5a78b5100a2036c23b831d03b2029c37f87e70e2a1cc411e825304b2095459e8b4b00ea011401880df1682026407b816d029500c618e86b9006a12542bc4019803200c48ae8bc8828f010480b40318032051c0188167018202b405c86770cde01840348017080618141ec4147a2ba006201ac6c70b42001435c86bb21fe2d7c5ad8b490b06293a018c019018244e41c980310032030489c80ad017219bc33b860d000a10b45b140318032030489c8c610032030489c8bcb031e00d401881ab22d601bc6028baf18ce2f7416f80f901b24272018c0350032030489c90b1017e02cc35d81b918360934128825303a600c201ac019018244e405f80b901661aec0d381b502ce090401a8c1a8113100c0324035806a0942018c06f175e319c8ce915718b603e404440198d76006403c829904a20074018816701ce051a0dfc0ef00bb121c062403581ce06fa018c6bb003201e414c8251000a00d40588031037e) (ReplayFast.packedGroup 6 0x13542a34dff80ea01dc0c54da79b4e0b7c6ea8e4d02ea363a6e6c55d0a6917a62f486829b4f01d403b8e911bd205d46cb4da58ea631be37586588e8f1e5c3a34c6d80ea01e403b8d991d2605d46f54c678f2e189a632c5a70b79318e100828697472e8c31347f78fee1b4a0f7c32d03dd316633f82d898af01d403b8c5918ae37fc0b98da498b3316474a4857828a215c1904c61899211ba62fc55f0a691bb637684ec98bb0084059812498b71bac3a94bcd979a13aa5cbc685172d31666f781751b39315e0b781711af931560b98da698a70a840f3821a98a3011c04e41ef8c6a08d43aa8743063d07b60f681ef0d05313e038828d222531360ef821a989711f41b783c922c610ca2c2c07308fe1dc22c0c5810b0a357a624c44908ae3732623c1af0646058a622c6930da5310e0758c418352031261cc45f0d9930ce2a18572986303ac617c1ab018930b67b483eb1ef530ae24284c498530a641368c2783c20922612c63717c9308e2e08c219faa1a922dfc5a70b7d307e22684491afd307632d8c1b8dd61f8260bcd87026235b260ad11d0a69304e1138d74982303b406f8d84981f00bc22680868df3096404286f9220530363cc875c981701e415180c498130a9c10c4c0788d2131a602c049005930062d98bff8d3a1a0a5fec0b1015e19425fdc5db0c8619140504bf9835a040c0924bf78c4e200619a823106491e4e3c988010f221e5c31286630da12fd613e8bf181c202725f7c34105920c922b2c5650da12fb619b8fbf1f8e1b525f5c09703192fa614e834a967b2cf41b34be79f8a1b4259ecb3d0b452f962d285bc97c70c445f0c2c305ad2f7e33786cc97bb13dc33e85d497b7135481e4bd989aa13da5ebc5bb17ab1e843df43bfa34a1b321dac3b5002e0efa5e9c6dd0d992f46071809c979f19fc2ed4bcd8f121d725e5c6db0d992f262af85490b112f1e26a84f8978b1f6c5cd462b8c6218aa5e1c7850f5216ec33384ea9783135427e4bbf84020b625dec20117770b0c16c4bb9812e056c0c546298c6a1d543b98628976f0e9c27f4bb58dbe166a5d9c643175d2ec61d685da975f1ae47f24bad8dbe07341b14bab8f3a161a5d4c15b0a852e9e2d8802c974b16c42d7802c97471dcc3aa4ba189aa15025cfc07300e22e7631786289713152c5c44b998c5a1b325cbd12f0d452e4e161832497230784125462b80e601c43154b8f8fba1efa5c6c7dd0d4518ae2d3862a9713133c29c4b8785460c8c8844b8580ea037c0624b8186e20fd41e8466d8bce1e043364b7d808e026a5bdc1ab01da0172386c04f0f761c3408c4b7982ea02125bbd11302920cfa5bac03f01352dce14f84890c9d0476081811c96e306b4081816296df191c2384b6d8a761c3a5b5c29d05752d9e08482c302c52d8e0738b6180863fca5afc207058a0b5a599c37116652d760b19083021615025adc2bb018613125acc5930d992d5e0d9811e8bf703bc15d45f58bea17ec3414b558a5615e25a9c5b70d052d4616f875086fb0df41bd8682969f01c414a9088969b0d743664b4b85820b525a4c3590d992d1e0098ff8968b0a7c15d4b41868a031259ec29d036e06fa59bc1b7166d2cee2c284b096730dac1e144ab8366015c2554b3785563ffa59ac49107ad2cce24883d09663115c0434a43890a0f42514c5d113931abc30f49c184fe1b3242bc7430ea91fe601583b88feb1abc29347f3a00a081a3f8c37102d51fbe161832a8fdb01047fc47eb86d60f123f4c6370ead1f9e3bd84b08fcb401c2df47df8746190c81285d48faf17441dd47d58366437a3e8c0e308ce02721bbc37706ea1a0a3e6c04504fe11ac04e43078d5e187217fc2ff0cea0c1a399c73322920cfa005c47d00151f0e03891148f8303548bd472b852e1caa3ddc47f215d1ee635d90188113016c04447b780da423a3d9c00521fd1eb61f7900c8f5700147f645bf8d0e16fa0a5c06f02950536037814c82a301bc0a843c580a60f12042c06d010910c603984308787014c1e143c980a60f221e3c053078d053e037814e842301441084119809e0462217c073085d021e0368086811701b404544ef8d1213ba279c68909e513c634484f089db1a24276443380e610ca352c6850d491aa634286a889d71a2427545c18d0e17022ddc6870b7516f634385bc8f471f7c3db47418fbe1d023d0c7df0f551d5e3f687568e6f1fb439b400d8fae0032384c7d70e111dc63f291688eb71f943b847498eb61d2239ec75b0e791cbe3ad872e8e271d6c38947998f461e823c9c7a30f251e263d187888e431e8c39047978f9a1f023c0c7cd0f711dbe3e6876e8ef31f343d6474b8ff21d2a3b9c7f90f751dae3fc87b28eb31d643c046e38f321b8a3a6c7c30e991d963e187968dc31f9c370475f8fce1d7a362c7f50d891d763f986c48eaf1fac36247558fd21b123a9c7f10d891d3e3f786c48cdb1f54336474b8fa219b2199c74b06651d363a683328dc71d3c199400d8dc60032370c6e100191d4618e819b052a0cfa24bc191092d1cc602c91328e5301e4810471980f2408a21ec07b0879028603a80a0813b01d404e421980b2086221fc07b087d110e03d844284430164110421d80b2087210dc0590435087e02c821e84a301e4128424980f20922125c0790495093603c824c8e2b01e47ed424f80f2093a193c6bb064d)))) (q (q (q (ReplayFast.packedGroup 6 0x3f6c7c3851b10d63df4254888e9f0f3e1c8068fdb0a42184c7fb50218f521f1c32d501984f61b3280bc117022a421a806cfdb1f0e1abc02c805519fe3f6c7c380590d5e015c72e80591fcf04a47084f8786223f9c7c350038d360c3c4054ff187ca35a2763c6450d993a1602d805707ca3a140968ec69fb70c447f84efd8d360c347ed4ed380b6016402a8d031da608a477e500180b6016402a83e307de340a7ffc223044a34827f9c88f0a2221aa7bec3111efa3f9c02c8f0f1fe61a6434d8ff7912a083c41c4ff38dba1ad27f8c0bd0172015c7f88ff3026215dc7394ff3817a02e42bb8f809fe302f405c80550aee34ca7becfe71ef9393e6fe8e4f192e015c02a8fed824e32da727c0571bfa01546714dfd9bfa04b40998dda9bfb37f40948e4e9fcf02f405c85769fbf04a47374f7d9efa0c447f34fb780ae01546628ced024e32927bec0b9017a15dc7be8fb71fbe22527dbc0bd0176177c3298fb69efb1abc2088f7c9fcf3dd47be4fdf817a02ec02d80590d3219443054de1825a04cc6f04ebb80b6015c02a8e6d1a5604b475d4edf844e089476f4fdd8c8a08045e7cbcf05a93f6e02c805705820c127e3c2251ac13f0e2d686089e7f016c02a8d2b044e3cfa7bac0bd015613227b6c41700d13cbe00a82189e5306b408f4ef786d60f7c1e14dbf807e36fa770c04320d91dd600b801f004a00ac7de84fa8ec311dc224842f07221d843ba43d389260f4a76cc5f318993ade75b82271d653b3e15082710575195605880af0ca93a8e1b9843c9d3f03dc0b9814c8a7714ec820400783d60862001c31d04b2000c0a58001000e1be2001c71b20fa1cd437b87c30006021274dc53102a11be614686f89d2b0d3c1924dd7852608426dfc0dd00c936f63a987970c491e463cb87909b57015c08f80210189369e02c821b004603126d1c6bb0d99367634786a29b370e2c6cac5a70b752f5e0d48c0a8f7b18bc2af8bd70cce19943de862498af40fc155864c97af157c3178793108522662d68d9a90b318dc2d38bd70c49211616382d8908715242af8532906f16a431248338c8e025c142482d87320eac016433980260ce2327c22b04be20b436e864f108a216442188990b4a18dc03a8079184a16ec0f882870c8e0b5441a867507120e3435a88330a3620da44cc82d0c9e216442186370dba1ea43e3822b016a02cc1a5885b86c20ab432d485998c6097a428cf6d1a6e0f847ba464f913208ac05a8023043202dc05a864f041e3c4a416c25f105a318c30c483d904a16f2416c0b5045602dc3278f8a904b1e843e4481f8d32202e36e86b284bf209462b8867045620b434886a510161a1440f8d950fb61d5c40f80b5015201d403c82bb056636f412f8f289017214442d8d971016153c2ac883c90a315442a4883d90a2393442c4825907a209411583371dc202d4059807906963cba6cdc6110ba920fe2a88689107d36462eb867f05a933ee02f8d28999b07d42e04c6d894a196262bc6dd045602d405980a906960aec1b04c4980f601dc2a24c0d8046086243ecc0d0b1120fe15f883e90c31a0416b483f866e07ba40ac78909d5114e3ed86a88457317418888a3102a08ac229882490131b143a4910488a701d403c845318ae210c31b8dff10120cbc40c85590a9e20dc726883e90331a346fd445390c202d4011821906ae0d341568c631bfe31b4316864710fa114a40bc55b0a9e21ca229c69100f601d403b8817101a206435285a70fb61f843d486eb0b76197c2298457189237ec18b8cfa98db1a4403a8079050e07c435287db0f5221f440b863718ca2062631c07500f2315e3228c6290fb31b462b831d1999218603a8079050a0a0431686470c8a218243dc51709ed21860f886851bfe21843318691106a210c40485bd065e156c80348618d4a1f6c3d4887d18ca21ec430881690fb206443e8861865e368a115c311114620b4348822b10ab1f6c352422b902a207c62e8311114620b46ff880b0d2202d403a8079004601dc3d482190d4a1f8439686eb10aa07c44308285055a0d341ab822b18ae333416f8dd702de05cc6c848618c5a19144318c6510c1215603a807905020a1c156862d0cb5205640a88549b2f01d403b8e949b2b18d44314d8f8d0a0cdc7e44cfb9b1e365c16f8d9c999b01d403b8da718ad205618888a31bfe0cb41298e9b002220541ab8ffb19f6333411a8d9b1f863652666c0b50046086403c80771d3e3a8c1138ccc99f700447fd83571bfe02d4011821900f236ac6df8ecf1db233ec1148ef69db308941118d0a9d9f02d4011821900f23b3c76c822719e136fe6d5835b0d9a00441ab802304a6081c2e7807905663cb26d5c34f06ae0cb41298075046a0c746df8dab1f87212440c86911f8536fe12e82551b7d3f0e1ad86cd0c5a0044011840910fa368e2ad8dfa902b0c444518dff065a1a146d18ee118da202440a8fe1057e1f6c3a28337063d3b8611a889c9d3b02dc059807b00ee15dc2a24d9b80ea01dc12e82551b3536ae6d582591dc137ee34291309b471b7c12980b5016602a415d834b06c931b603c8c6d1b4605c40b98dfa9b4731b403a80791aee05bc6d14e9b816a02cc03d834b00313a560e681889d271d3c3ee86a89d23133c2764e4d80f601dc7264dd79baa35b40b88dd69b2b01d403c80771b2a3a6c12c8e9c9c9b) (ReplayFast.packedGroup 6 0x1662673cf9307d63e72672c0bd015616642644805872620147004c838952204a640d0a900b63b4c1128ee2900b0e4c09980088727016c02a800900ae34ac65e83931905127e0ba849e8dc301c40ec86e0893f032c043439380b601546728d5100ae32f407a83db100a0e4c7ba8d4e8727015402d8057197a0d3c69c819f00b2340c1ab8d1b051e0b7c1c980db093e4274395806d19aa0614640480580aa016c02b8cbd01ea33946a881cd0727016402d80551a06015c65e80b901560e4c0e88d5306ae0d3c2ca81a11a3634e46a7828f01b60b7c23d88052139339602a805b00ae04ac65e4c8d8d9a178c8484c83824e339a63fc5d501f719f427e400987b602f405580090992017c07d8e0898fb016c02a8ce519d20f746734c4780b601546aa85819a920f746b0435999060f7463f400980be03ec1ac80090b02311c02a8e090b2a33bc35785931a020f6c637c6cd0aba3232623c58100be03ec1ac805b00aa34ac6948ce307ba165469745818b02017c07d835900120f6c02d8055032e31bc01a8d2b1a5212041ee836b1a5e384c6238e0b18f9311e37d80bd01560154025801b00da032c01d8707052e0a4c2628d271a1a111c043816d02e2311c6674e1380aa016c6958481017a02ec89e83c90bbe194c69b4e0b8b261b3405e80ab08d21312637c0090aba06ec1ac805f1c160f6c02a8ca718de3232379c28f0de5383e02b805519760f746604e0b801234047f24e0980aa38bc6504d018aba02f405c8055003e006c35c91a520861ecc4454c8d8d9603f42d0421184221aa2637c0550d5e329a379c2931a15130e1ed805700aa1b3c65d83dd1982331c2c986af0985160602f80fb06b20f6c02d805900aa340c67f8d0107ba341468485930d5e015402c86f309871b3407ec0bd0156400207dc35907b602f40558057191a03ec07e902507ca379c72184c30b2a04b470340fd86b2160435780fb191a140407e83e510de227c3548639042331bc3f040fd81f621bc1ed80bd0156015426284a5194103ee1ed835900aa188c07d80fd0422385c721421186b2160407d83830a021abc10883f10ede1f84354889e84230d641088580895b089c6bc421187b61abc10883db0c3e17442568059044e08a470444ad80b2383c1128e0a84230154311860a81fb03ec2c083db06b203f410880550c460f6c7ba86af095a3874305d06d169112b602c82271c29084605e80ab0c1503f602a80bd0156132465040fb80123234240858100aa0f946538e1300aa03f42e88c8f095a03ea07ec06d00e631c42308c9e81f7015402c8c9103aa03f402b8c890342012c85a90e51c3e084411182df01f5387e05e80bb00aa177c3298ca89c2732341f2858100aa329c1ac86af1e3132362c0835900b6015464e8e390d5e016470983db191a187a70dc6cd0d5a14a22c0c58107b6015401a8359017a02ac2648e17a12e2d6264dc5951ee9160602d8055192e38941f28e2686b3160470d835919360f9c70b82271c3d385e02c8e169c37016c02c8e1306b2016c70d822719353d0e1138f429c6702f400f91a5069e006264dc3db00b601543118c9d19460f7c64d90971c6539061ed8ff29c6702f40558fe50991160602d85811c8238d41f78e329c830f9c1f28e408b03016c02a908f19390d6684983db017a02ac02d805700aa0d642c08f691a5632dc69883df1a52132484b859921353da62c0909307b602f4055805b00ae13247b48f71026239b27b4c58107b6015c1f083e71ed2425c2cc90648b03016c851858107ce0f947bd45819ee20fbc7b7435980120d642c050ad9f260fb47d050ab87c20f9c7cc45818aba0d5c2cf85809d930f9c855458187b63dd42c08ec91fe601546758d5d0b06223a764c05707ca0f9c742cec9025a3a1a2c0c3db1eea016c2c08ff31d0a3e6a2c0c55d00b601546738d510b02223a855c3e51f59425e05e80ab212d42a615682271da5347e1118d1ea14f40e45cd50a380b601546958d3107c634ba84dc12f19c533c612c826319e1425e23284c4a12702f402a801f234a0182748c54b1d21424600f800f0776190c1db5001898a3f26321861e9efb0f6c2934be78d462f9c3ec4f1987b6187a78bc05b00b23c648008f169c1b3e741f78fa08013002402d805500be3272646c5d1044a3832004c05f0011178e5e385788bc31744647400980aa32941ed80091efa3fcc2938ca28013015402b8c89192e42446468193025e328c2c68ca1204a11e406c86af001103f602a805919220a5c14780fb99320d3464a400980aa0164648805719122cfc0258805113e3f2414b82df216a4274859800901f603f41e485e30bc2424a7e4c055167e3f22849c6a30e961f62848c58f0b22423e65183e3194142261ed8f74a10b169c31885bca0ff16b42eb50798c3e18742d685daa0db02ec055861f0c8a0aea305c4c91c85181e30586710c0d419e1f38f729d7339ac0968eb8a0cb39c40968ebe8faf007c00787d69ca717343664e0180b6015c72981291c01418e34686d08aeb14f42ba50618c8e025c239505f8b9a0ee2420c4a9108141461078e5ca093015469a502580aa329a811c05700aa331a806c05519dd333631f8ccc9cf70fac73d4f7d9dfa3df27edc0551a5138be02d8fdb07ca0fac7174fdb80b6015464e83dd1935393e02b80551c9d3e1e2a490ce9efb)) (q (ReplayFast.packedGroup 6 0x154367859882f3015c02a86cf07b6330c1f183df198232ec84b8e4102f22f2c44f417980ae015428a8cc281fb015c02a804b0dfe0e4c1ed8059061205e41ac8cb1195a326c07e8357204632d4514840886b30f6c05e80ab09920f6c1f2805700aa1b3c02c80fd1cbe3a2451486af0c16396c1118e6482f30c2402b805500961b3c37f839307b601640bc83e51eea397c74486af0c16089c73241798012012c02b805502f231cc0ba81bb06120f6c05e80ab031a320c2648cc082f30154025805716860c2428086cf0dfe0e4c00483db211203f4660902309521abc30588af196a11841ac881302ee05e435487db0cae1d5a230d02300aa015c02c8cb107b6007c00783b90ba210261118cae86b30154025805707b61bfc18490891982408c35786cf0c1632d425480970566209a184c04b072600241ed830906b20f842c9859500ae015436786cd212e04cc72843598612015c02a804b0d9e1bfc1c9835916b10efe2988cbe86b30f6c84b84c28613012c37f839307b603f418490230d5e1b84025805700aa1b3c7f243098726012c02b86ff07ca3a24357804b0726015c1f28e8907b6015436786ff0612182c73243098096015c1c983e500b2089c72f40fd80ae383c1f083e51cf9012e00481290726012c07e80090dfe049c1df83090d5a0f6c02a852509fa13542048c7d0b1e16041ee8d4708c2222c1ee80bd0156015400f800f10de10f46a0844d0a620d646698185013516062c780bd0172015400f801b1abe350c445846110de10f46ab8531089e335c1ac818502c9118662383db1f920f02204c3090d5a0f6c02a84990b2a164c2c68ced18de10221dfcf7d06130f6c02a86af0b021264204404b8012049c07e86ff0012012c230800902520f6c37f83bf01fa28a464d804b00b201541848d048de7152c26784ea88c30f6c05e80ab00aa04a4674909709921ab45ac43bf809603f400483bf02521182356c0551c661b92230c3db081301546b08c9b19dd0efe093800880970024093839307ca0f6c07e86ff00960efc20487f5201910260558055003e003c719835b08120ee436685cd0c8a0274643440986ae38cc02c8055001e0074366846b0c8e31e463d8409044631da1dfc04b07260f941ed80fd0dfe01541df8e330b2e1ab42308c868d5b1abc35686e18b9a187a356ce330d9911860e68d38877f0f6c1f2805900aa007c0078cdf0dca4034357860b19c20efc1dc85d1044633721dfc05507ca31d423083db201a1abc24c861f203e1492025c39307ca12641ed80fd001203d437f80370fae0efc356851900964034370901f0c3d1b8602a86e500b2337c1ed801f001e0ee42e685d119ba088c5a48ce080970f6c00f800f1c66165c02583b91ca60f9402a8d5b089a21ba025c58f019e01f4036847907ca12641ed80bb00b20154025801d08de191c12586f31a12356c68a8ff106de0a4c37081a1226d1bce036805900aa012c514835710ea33f46918d1d1a161bcc0d0836f190121d602a8cf110451ab61ed801f001e00743568e3306b60d5c36688750772191c20489c907ca016402a882090eb0f9402c80550b9a174c410cd091a4a088c67c46ad87ca0f6c02a801f001e1b9480686af0d5a0ee42e688208d5b126480f8874877f03f41c986ff0fae02f400f91a519ca0efc1d686cd0d5a0d6c43ac3e51e3240321dfc3bf10e9208600783db003e0ee403e8055201a17443058cdd05123384131882709462082672c0bd003e117c21f43bf872603f41f280bd003e0efc8068d03087d0efe07e83930dfe007c1ed800f19ca0ee42e686df003e02f41df4ce58fae007c05e91a507b60eb48088c388faf01f41f283db017a016402a801f001e0edc8488ce5234a33d468d86af0fae340c66f8cdd0c16088c6704d03803e02f48d28d029a370f6c1f29091003e02f403e8ce5234a003c1db8cf5201a340e2cb8c3899eb0f6c70d4ce587b6126400f800f076e42442374c8d8a5615c243ac4a5095221d2640c6e1226d21068818735189d137e26f8682900b05d40b78d9e81fb002409480fc861333d41ab8d1e81fb002409580550e021bfc1c9800907b6049c67583091a8a0f746ae8d651eea03f42cc430980aa00240938ceb00b2341c38086ff07b620146ae8c8106b60d3c69d82df0d9a0f6c02c8057212213e442086730d020c22640c3db00121bfc02a812719d6201438080bd01720d6c646859a900b0154380909719c91bfe00480550dfe2014094812b1a61201637f839300ae015465b83e71ce11bfe0048e4f00aa0e4c1ed80570dfe32dc1f28c9b1fbd1bfe00481290dfe0154727839307b63f6c1ee8c9b1a5d1bfe02a800902520f6c7278c9b1a5e0b6c00783db003e002409490490ba20ee400e86ff0c8e081a37fc0551c9e00d41e0805900aa00240948cff1c9e00d402b86cd06aa0bfc69382df10810e4e37f83930012015c02d81291cd91bfe402839307b6016c1ab8d031902346c7a683ef0dfe3d2a68dcc811a0620141c983db0dfe089c78b46ffa12e1bfa640c3db1a060e4c40283571a3628a46404d39817202ac00781d1013611ac7f24d1b86ae016c02c8d0d9e36089c7a74d03900a0e4c02d83db1a0642b464d8ce69a070e4c00488051a0604a402d80571cf63a0a681c3db1a0603f618880fc9a070f6c37fc0bd0156132402d80550dfe) (ReplayFast.packedGroup 6 0x15da630c07500f602a405b8c6099cb43fc6728d3915b1441e8648324a1ff2b4487f8b02a203152457050ff8a122a0287bc3d10c0d43d603b80231fe53d0e7868f431a6143ce743834102a643be08f82fe803f007c1d983a7073e0b0c6ff82d903fa4364873c00910d5438e2d48626803f2f045f1801ea1c3015402d80ab017a438200fc01f09fa37fc34084d709b20b6416b8fe303fa081405580bb013a092c74a818ca1c3131c20e5071853241c200fc64309fe13f42938dff0cfa135c26c8bb10baa1044236801f1fc54376193832900f2432286dc07700f20ca286cd0c9005a434e0ab8ff2a197145454050c9859e0b440164e1d9c3a11c2860c299049542fe34889f6a17b0dcc21f50b988521ef2824c62f209142de2d48bf7188942c6317863b134d42263179088a15f42bc3198635130942be4dc8641159942b60e48364a15710a47ec90910c4a08c419a8667065205047e750a9983a2e6a851c6090c0a426e24983d0a04f02fc0db9026a12f190c70050938c86368a3c9c7930a6514e60a08538a123189433186d2a11f06ec0c350898c7626e2839c5510a922b7a836c5550aa6244243ec1bd10f941961b98442a09318e431d8982a07318ec31b89b2a04b154c2a48abaa04715542a4893495eb157c57a50118d3a16d4341500d8abe2c0a800d001162e153c49f50018a92155449b4ff386560c9c151824a9fc30e0c27e4e938d0a3a4a7efc245050d3f6e7ed89130aa624fa7edc55b0aaa2b127e4cfc90aa615544864fc9957e156c49c4f9389aa012427e4f7d906e41dc6224f75931215244c54f719ee215242a789189ee32b6c2aa8916984318c46108d949edf20dc83b8d469ed318fc3ab48159b2a1ebe40a87ae9e5315647944f4f8cea08643064f4d871a0e2c5374f4b8a96154458a4f298a9615444974bcd899e2f3278dc38d17853c660fa8fd6956f152c2ab8551156d3c5e06f80989dc7088c6ba45b78b6e1eba769c64b06013b262ab875291b3154446c4ba78ed61f622eec5dd0bae0ec45d34bcd8d122f3274dc8010da53a5e02280a09d13141457e497f8c6225fa743c2c906820c9a741ce830c7e18f44c14e8393661904564497f8c6a18cc4bf490b92163a0c482855312313a0e2aa855b1541242e2ab85510ab2242a73fc9210ab62aa273ec4830b3539ee3198631159539967ea86a88b6f1e2427944539786114a1bfc37f0b6d397e26e81610a85396e241843e9cab0de4245843e9ca3106402184209c87169c3188e41a00e16f26dec5a70c6236f271cc3571ff200d2719c483099138be34c860c9c4b051447f4e1f9f7a13e270ec445090611ca1d7c3af09f9386e013802904a2030c2224e178f1a2eaa70ac6371d25384e25486589c1b12ec062401f803e3832707c1530311383605e84449c171324076818890ab16a434787d310a938261bf83730ba92e3e3478b8f0f6d340e68187fc9c030e8c44c4dd78606367e0d6810302c9366e07684c89abf41d46abc7c70cb1351e34986d09a83309432d82230bcd34e62878a729a47133c4214c2d985a34c23cdc78b0f351a9e08786a69a3f0ae414444cb89961aa268ed0390d45346e3f186a89a2b0e8c2ed4d0b8762341610185da9a071f745cd4d018eae2f1267ec5a719e133e65ea85bc99eb140c2828a9a99e31a347eb4ced8fb61a8a674c4a90cbd339e0f382a104a13396281850515111606349820f0b012dfe5bf86d299c318dc59640038522000a5f6c69517d92d3e0cd8b4e88131204204476186da1d8237cc0cd0df11c360d0870c8017035400548278932209a0c0c32f0301337e85590ac99bb067474d4cd38c62366a603c0e3180d1e4e31787929663033c5984c2b81de30aa621c29d18852de601b8b788f870a543e147bb80a61eea32bc4770cad15d60d88574893f00dc24f4cbb834e047a2dfc6310b7d32c60818f288f6f18bc41b408981ce0222064c0c90f6d32be35c86bb02d200a484180c1088a06bc00c47038172015435c80bd1a0215e43814c838d0a3f8229dc1b10a752db60d88b6c8e2b0a8438a427788c609dc641809d002a005c12580c3087d32b60ad85449937056c2a186810655320e05780b1049600ac21f4c8189222e0263ec2ad06c931ee28b859a98f307342d04c7783be0862134c73b04d131d628b8bd898e707d431f8be498df0a6c10f4c5583be08725e5c6370b752e3e5c786a296eb197c60d86a896870b0c1934a2983b2375a43ac54b10e9242631786390c6e2b22457c63b132121d62ac8557121120164028c551d2d209e1f28ce690270cac13687b88f5b204c6b087ad1ac9204e7648e0c8a77042c29d47f581ba2dd23ebc8bb118a0e3445e475f83c2081a394c4d50a8506062a781808dff16d401646e98d1a2f9a356c3711485195e1b68449085d19362f683d28c97079c394460b81ca3db22bac48d0ae9166608190728b27192c061864c8b031b4c3fe87410f460b8433485e689870a6c10d4461808e02621c8c3e908ae00ec067847906d63bdc3b190b30ebe1dfc1c88507096110260378053033a1ba477b439381ce3db2184c06900ce02c40bcc01707a103f631e85ba809718f47eb4009817a02ac02b83db0726012c07e817907ce0f9474384c901fa012c1c9800900ae05e41f3830906b304cc72a430987b605e41f3805707ca3a1c1f08e7f212e))) (q (q (ReplayFast.packedGroup 6 0x1a3416c81f11fad402e0ad8326a00f14344c54fbb873613f278cc049077200ac1034e6597c620f45814d039a06418a706c5a70c623c6268ec68d1a39348e73285bc979b13545e6483d803e0b5c16c81f10f72056c41e830b1c1a33a42af868d0f7205042a481f11f7627f46418fd70fb6199c6914fbb8d1a07c48034e0d8a261a347dd863f15f21a342898e0ca00f169c7eb4fbb934e3a0e3188e0c907b2f8c41e8b0f17c6267c2a48256907b2f8c76982d90f72056c0f889a9163e169c41e45378b7e10a43d3878b0a6d36761618d9d1d0508be159822e9da718fc31889b89d072fbc185864b21e5390e87584b09c270b0c3dc82d884af18fc34382570eae1d5472187c70ee6196c12a8bf690830a344204e0d8d463f546324b838f522e0c632472f8f621cbc7dd476587fa1d942b44e018c92368a6cec02721a5348e3c685349a371b0412bc1f518ca209412b4cf997f2048401382d185a23fca67acbf720ee1b5a130c6651f99095e2d3865b04ae098467c8bf6907b20f44b64ce98c5e40e2633c69513f1311e2a88f7497ef169c3134bcd82b62ea42a390271a712eae8038d94971f10e486447a58aa2152456e47138e261e925c4c38b17992b6e3a985a718cd2a2e2d4897f8d2e083c2f3496f896638323c8c7910c49210e1bb83b8900325fc74147cb8d0e390a3e2c2c3062244e23dec2a9000d1e7e2888a728f0f157485345878a162a0200fc01f0a1f0b0c0ad87b920162d0c0ad834f030d142619a8b9289470cd41188b92803f161c32184a31c020e8c2878509003e26bc39cc63b2219007e00f862f1086190c88689ad0a1a2e3c6ce84252089161e28791110a12161c88689a08b0f143c580850f22220b0c00f87870a121a3428791110b0e14345c645878f1e1efc3e487fd21562002287c7390946142400f850f0b0e269c858910c8a1f190c700850f21621e7c88689888f3f42c416185050d521f6c3f087d920ea1bac7e290b712da2692287c64307460b0c2af9109115e143a39cc01f0a1241243cf87bd13121ce454f47bd8a0a4434623897a8f3f161c28447398a261e222c3c55f0a261ba2284c5091602142425185872126190c70086dd165e26e458f855f21120acc3e58d468b0f14245f182c3163e157c00f8af1159a41cc2538507223e2eaa284c96f094614242c386431c021ce44d88b27058618d43c9c2b30cb61f1c89a87c48e731b7484945878a12007c55b8be3158a43fc214900d0f25142625185090586424c36e90890c860e8c2af850f8f7a10945fb846d09321962284c01f17c644fc5f1855f058615243de8429223e1fec89386d10dae279c345833517de0c2c7694503891a1102251c01f17c6143c2518503162a2b7c54789a719ea1a3435187e10dd642c467445038946143c161801f0d1a140c5498ae7135e14243548b8d0fb61ce43c286f3070e2b0c16b82d921260d6c1a881f1031a2e4c03e863b056608c413345038d1a15242af91090f3e29ea251c50f17c6007c5788a9b163e2ca42a885030abe128a287c5871712007c2878a8b13422b6c31a85091a3525b6159865a8a1f007c287896c99d30acc674450fa162143c35487e10dd6384a4b6c96d14ea18d42828d1b8d52317e1598c1c988f129c1084b898b0e25be5f18afa8f37120c2204789894e1e0e1598b748b0f007c2c387830c861e24317879b108744344c5479b8f3618bc3468509171a1e3c3e4904f0cb21a8c19a84990fb62d0c3c281410de643645c4479b8c5e44344b747898d1a0b0c2a4855f221222bc3cf912912d11e0e161801f156e1e0c88887890f0f262c3c38aa08f134444346879b0a122e343e4850910020e1c37987891a352006895865a8f3744441618a6b12de1e1e21482b31002196a3c1c68d0abe1e7c00f9109217229922c3cbe3058642242c389b10566196c8068bf68b0f4224161855f229212a45fb86588a0715248498643058640ac00f8503188e1e1c212858707061744379900b0f060d443c58b430282317a2c3c55f0a9241e423687b9093205042c3879b18bd1e1e28184cf0a92190c69188430f1e12643c382d90de617441ee83eb0a52019c23690131aa1452684482c312ea44a61599128a27f42e455451098abe15443468505171a1e3c3fe8c5f206e050419a8b42a1b310941c1846c988f140c2af8551058640ac87a91090282317c3c7878d0f0e1e74379858707060fac24c85d5188e4362251c4a3159944e63dc82d4a23f1e3462f8141223d44d683a8fc5216d0c361869034a057081416c46b78a421ada251c3870946140c81586f28f9f1e643e75133a23a011c0c55131905a1752542c693150944be1d585d8a2570acc4be512997ee196a848c1df0c112fde3e387c520ea3f1436886d70cc62fda400c7c70f8a41d47e28b9d10024242893c6950da14496246843e9b3b196460d8d9ca11f050484751178b5a176270bc44d0cb92ade55b91169087157c70b8842a23f3fcc00a911d830e062c06f809ca233133c7e743b7802a00ac1db5117a22e154c2a48a9ea22f2a842a68adaa21344243dc85d697ff16b45ff511594ca154c53b4c5f899e317a888d1110c6618d44be5111958619044d750d98b6216bc86c48af8c5e22ba887c6950da5443615990a8a21319fc2d88ff2962f15442a58b16a1ff2c5c2678ae8a04f02cc8134d39891a) (ReplayFast.packedGroup 6 0x281a5a5cb8b169642a2622cb4b0da53096610864b089219625a5c33522e121560d1847b16ed1de61a4835e8e671e043ff45e5988a4334612452f861640d223fc32f0ead112e342832f0ab6340218dc30b1695076e34686850b522e6c5c58d0321521ce43ed87e103460abc15a90750f021bac5cf87b70c4e17942f3865908fe014c1b7820f0e0e45bc0ed80a7062a2154680852f089610ba0edc31b03b61ccc88145bd8b4e1de43cb91770b792cc65988365055a42a28c6c6b90d99357e6af8624a317012476d4adb8d0e2b6a566c63d15994616121801ea30706940b1518183d6087277bc4791ded01760748055036e01727dbc47d06de0f0a72bc0f7032205321aac3550d9904660d081189bb304cc0968dd88edb1e143b64e0580ae3edc72b8e05025a379272bc1290266395a22dc05b00aa107422d90e09f2f0f847cb517f911e157c445517d98361a928bdc129024e33ba8bcc40b09f91bb637686a2a2ef2fdc0f88231050545d605e80bb0ca145c615683609a83169431b87fb0ffa1ffc3d487a30dd635028b7c68f0c5e1edc2d486270cb242a423f85e703b2036c4204f71812e2dba325c6310c952fde3188bf698f31b7c63c4f299e523dc2685c6471a1536563188d949763190c5d84c2b87f630aa5bcc0cb16f145563229154a0f71aec83d5017809e405a7b4c6871ed145ae15c82b7018945a62a6874ea2cf145c2cf5165858e0b5a38fc1f10b8106062a784cf021e13b438f818098630a7c6185163839e0d92738c62f0c722b32714ce291a6204a4738516185120a1c15b8250a2bf157c8174d1f811e347a8adc07500f611c28acccdf1ac9000e0668002996b04cc0938cb490db145443645fd8bfa1a0a88ac1cd031929ae88a85510aae29aa8abc69d0c113d261d98f48a2ab16c40fd85d6a2a706948205151a01a2bea0abc02d02ae43728a7ceef1aca08947904edf840a3b7a7f6c2c118012a862898aa084cb08d41324dfd9bfa338c7f68c96a1e343c437e514d873e135c27e512980ee01e41954ac5958a2ba42a98aa8958b15442ab8ac49db701ec8944dc1836e0c9a6dcc157031536b66d68f2b1b8209747724dad9b5a09541318db89b5b36b412c8edaa29315442c5481582b2205289fc299049944e6021806696630cd45c5403b80762cc289ac1e1049d44ae1a78b42a2530dcc016511f888616bc1b985daa2230d647018ca321ff04b46f14cc3841e2b921accceb06b2330a675c127025233aa151c2a304a143d619b8a16a0f700ac01386b9208241ec06091a500312d5e1828b57060134e669c8546a1e710e423650eba24a151a76fd03905ad3b4634e8f150d0534661b8903899e734646798edf1da1432e28990ca9fe30c147d8c1070d053e8e7d18ff11f6140e616282c700593d261cf90449e2b0b2c78a47d1808e1f4268cd0391a313c56166802c9a7b3d2469e82271e294366154821aa1a7199427550ab8aba1502822c84505b20b1401650398452088c67f4f459a6a3d141138f10a04f08041444efb812e11ba3cfc5070f3d346677d8edf1a313d4e0aa85469e3f1a6c78f47c58d1a1f1278fc2cd06013a2e3578f66964f083c5934b41811e062240ac4dd0a8512d631c8dfa83970d0c5a041238246007c28086df039a167c40a85a3096a0b0c0e585789ca31a3461044e78d1a1a1c61084e71a01384e3468e0c9c0312442104dcd8a1a2b5a63ecc7d15ad142e56c850b1511355e286898698fb142c5434c6597222e4a597c681075e056c5974b8f884239447fc4b2f8d0239345c785468f1f187c30146d586e20f52325c5a70c49048e091801f0d760b0c87a82d705b21ee40a9815b039a2f8c36f8ce90d9a36740c6864b008a081c0f08325066a192423584ff1aae1e1c28b8335031a0114103801d03e219244e48d57012215742bc8b370922181c3e286d50ff61ea43c789b918e62cba5c6cf211eaa089c6b2478f98ca433436b412398fa007c36f81230d760b0c366864903961a3456b8af90a96133c5c6878f0dbe07340c3818d028237346ab4c7d803e1b7c0e681230c62413c6b1833518f9358e60e86a882470b0c091483d871a20f25c4c54b1711355e36684690b411b6e36f86da99f31ea46ab4cad9ea63c7c1138d628247007c0918c5f8dbe380236dc6490d99048e09186da902b054c81346db961e007c36f8ed318be143c56c854b102a2a2425c8c790aba152c6ce8e130f8a050436d4c5f83962bea3e2c69513fd048e0e587c502a6048a60ac31106c5048e091801e8efb431c3be48158716205236dcc150da1048e0e686db06220d8c1b383430bf60aec0918c788397056c1938343068a43d400f815b1fe6072c00e80c5086e15ac656483d871629c2287c4cf15b112f625e84b50189007e41e850f003e2f8c5918b2113562f3631a910c8a1f0b0c41e801f0a1e2f3467c8549134633a481c8d9d18be411267cc50f179a40e441e801f05b2144c3468af50d461f643f18fc50f321b542c4833503762e4c818818c8c97415c3258b928a1f3674287856f003e20f481c8e8917c642ac2918cf915ea3a2c869902f0ffa1f7464150d3866a0b7c5c9864b1e3d3a267448ad2a15727b48848a00a08b320c5005039907a2f8c00f8b08907b0b0c41e4e658a9a2b0a37fc5b30dfd20f641e8e6516014046808802c9ccb399431885a72027)) (q (ReplayFast.packedGroup 6 0xd3465a4039998a050472b8c33077d00c628b86df0376168435684f50002032c2068175006e15ec017806d196230cc018819103861c94391909521a2395c24b8087010a022c07f80530ee200e469685311a6503fe6a985311a99022e2138d590902353201cc25306261eac14582330072344c2988d0e8073092401381ed05ea0482018c0cb081a32c4000802f006e05d42bd84e119b2333c0cb81c30e4e1c2408880f306160482017c133000306ec0ba86df0002168c28b8519005e017c20681750376000436f85a30a2e146401785a10af600e40188c88807332846408c9d194e11e402980cb00da32c46ec91411be63a1c0138013005203cc0c881c30e4a1c8c84a90d10ee2052c07f808b010a111c01c85e1077103fe1458253046646c2018c40d02ea06ec00086df0b46145c2bd80cb0326070c39290d10226329c8d589c90c4617342e88b49191e00c464a402f8dbe06ec2d085a30a02157403e91150dd2240a000c40d00fa44540ba86df000203fc0a7802f0322065c8e38cb11bed00be36f80cb081a05d403e91150376000407f802f029e167c28b85191206140424c857b03861c948688087010a19043c1414f825a16342fd81391bc503fe0dd80ff0b3e145c47c4001893206ec206807d222a05d436f83830af600046588b6d0a02146427a858d238e053c496868d0d461f843b783f0829f053c017805319620f6c31180cb00da070c392872321a20214129812d1bca120482f877105f6379a0a7ccb107b61ab464e812d1bb900061ed86ad0376032c206807d222a05d436f857b02fa06440e18725212a43440008c9d005e021c0428641029e167c3948e370a0214642b982fd1c61053e2c681391c69000606581750af610340be819103861c9486890c7212a171419a82f9000203fe2c685fb1921000659f8729194a15cc2408c9f06de14c4219814d029e10bc00080ff08a207bc04242f98b8a032c0ba857b081a06ec0be819103861c94868909507b6188c03e91150dbe00bc1f38087010a178c2cf87290a3215cc0968b9905f206cc370811f01e605325ccc6410322379417e8dde8bc7163424381b70bc5171606581750af610340be819103861c9484a83db1732322c2e2858d19220f9c87f4c91994604bc6444c8b9bce03e40a6852b0ae61b842c68ca707ce39125ccc175081a05f41ed807d222a17ec39485c50ae6248c370ce490a6238f22fdc58d036a13e426c811e8b8b014c06581750af606440e1872521a21c8c2068623037601b436f859f0e5214642b985fb194a38ec017847d010a17143b845fb80a6032c0c881c30e46188c03684810ee20a2c2fd8c99052e0a546488ca9192618860f385ef043517ee065819103861c94868802f010a171612982fa85fb14c42288937029e0cb474942fb851606ec17d86e106c90bee0dd85fb06bd05f61ed86ad0c46032c03681bb0dbe15ec6458df1009a0f9c6fa8df90b1a37dc0cb848103861c8c3b891ad05f237bc6f4836282eb06ec36f816d02e205d45cc817d07b61ab48b682fb16da37d41f38df085f745b45cc817d07b610346f5816d02e218840ba86df09ea16348e28df905f204b46ea42f980ae06cc3ea811f05da0bec17c82fd068e008400980291fe212f42e283b8a38f065c0c98de4a38b05b40ba905f835e32c41ed812d1bce417c2a0845988b2378282fd08302ca368c009802908ca417a8b6cb9902fa06ec206816d02e218840ba86df19162db428c916ca37714ac0b2516d96b20f6c8dd471983da1c62767c6a10c3d37b61a580af098937ae0dd86df1bd60d8a5b6c59f16da13e26f5c40d02da05c4310817d07b62e640dd86df238a167c27a8deb1bda2d248e1846501860304241854116ba05940138013005204241dc83250c8a092a6f6c6df22d937ae0b8817500be322a370c6e1169137a61488297052a37b46f48deb01de3b3c5a451c582da1b7c0dd8b9902fa0f6c20681710c42121c8e183648c4332bc31051c38d9a119407784c4a37f0a5c3b850bd87e61ab2819c36f08fa0f120bec175081a1b7c311817d0d9925c631d863712e105f685e84f90a2e1404819862d02f605f474951bd8d2227428dcc0ad0182131285ec1bb081a05d40b8816d0dbe13d42cf8b6d191604e46fa503382ea05c40b6840d03761b7c54485192066167c27c8dd916da46b26f0c48321792e660dd86df0b46145c28c8b99151210340dd86df0b46168464085170a3246e40b881751be632c46f091bb8dc2329a8dcc1750c463f926f0c12d1bc20f946ee51b782c646a600991a89be737c46f983e5191546d615f8320973310340ba81bb0dbe168c311850102f605f45cc8e92a36742945c951b18492324a8d7c1b102c537660da90de996b376465a8c94a35b37540968c8aa35706ec6fe440d83761b7c021840d01d2168c28b8066a35300a41dc504b824e35ea206c1bb0dbe10327adcf0705be3d6a206c0432096019420685a2a343079c1508218a33f31dc02080af1ff1467605f8124a337069c0c3448ba1be0484056801300c90de6245837902d52cee1f18b3aa32f0dcc8925195809e014417251938cb2195c32551918ac21b428c7c2a9043d39f62b58e7d0a8145de4c985071361401e2899006a2e3355c4cf516fa0c6449c506510399f242122f2cbe50bca1ea442dc3350f8e216a680ca59066e) (q (ReplayFast.packedGroup 6 0x2b47b68d8a8e572d646c2847916c21cac6ba4d0996b2361423c8b611aea04bc6b8872b991a06940d48c711ade35f406a872a96b3362c5ac8c71082a3416056806899b335ec1a684ac96b32d846ba8d8b16ca332c6c684ad082246e406080ad09922d143238b5899af04b46b640d783da0942069c0d701a633566b88c9318e105e62f9821a80cb10040bc806496c32d846c64cd1815a362c0978069082e361a667c3571ae12d868a58d8a8813361c05680bf199631c46498d711ff204bc00a8d6d1af610246ba82f1043110266c38ccb18e2324c6b8812f1ada06b46b780ad052e362c09c8c7116c235fc0348403082a36046c280d90811332e6c38c170272069c6b8426d84da0aea664c2dd043133166c280ef045235e2660cff918e132fe249816a886306cc092436d88ee0db42184c939b1632fc646cd75191a088c65e4c8d848235ca60fcd71025e361a602c2a91b192cee2f78d8a966b04147d843fb9b0a0fec6c5477f802201ec0548d831b16019420a8d85080601ac6c043c580aa039c062429580e20a5485a428d851e0a4c6bc91c11aed06461bb8c0480d7079c06c805308ee01cc1468d7903d201ac0c890b4851b2d8c60f8d7f01b211dc1c98d8716761dfc8598ef6823b42cc7db406b88ee0dbc85983c50bbe0364029807303d201ac6c481970b061dc43bd828d023918863298d8c80d701ac0c8c193032235b4109ccb11add01ae0f4805300e611dc06c9137218e1dc43bd836f21660f142ef821301b211dc6c38b3b183e103c035828d8caa3632109c417202a35cc1468d81042615ec77080691afe02b40588c8d0cad0a3659a85f31dc5084e23b877b1dc235fc60f83dd096107a6145828d051e35dc6ba86211b19079e1ee8d7f00860f6c033411d88f212c45b08c1e80fb079c0ef82810426085402c811d1b0a03bc03e84891b19047624c81e703be0a046c2847900a6094c65c8d7101b20a1c365818d023a074e1a68d7a823b079c6bb807103d2074c0138d7d064a0d8c08e829502c644dc6498d6e80bb120402e8d88997f363415485ef043600547fd4cbd9af232e61ab8d7a823b06540cf819b1ae235b46b782f1023932ce1788d7a85d70bac6bd405d88fa11e46c18d8500f60172655cc71189a32a61148d72994b063c86f45e98bd617a2651c08f03190f861f08d4507ca3e521f0c3dd07c23572650ca410a0e297a64fc2291ddd3276803917699333ae46944c959b5a022c4644c93a18a1f0a648c0490779323e0af8b4299173ba478882251a6906be19581af064900e66e18039190d322675b8cee98c3388465382271c3125a64b485591171312e1f283dd1a9130ce2ac855b154930c6253858a90c7190c61844ed899e043c276480580f601d403c8077010636dc6cc8429028a218a045c805011530c61d6915a914b145c5db4877914a21dc2a48872914b15342a988a48f77145c27c4791885218cc3c885328c9f1a1c6de423b8cea19fc30142398a2e40f20a6c1291c4503e63218c610746456a040c7ef0c9d01fe0cc80f906de11f4298870d0f76312c3b19095218e33740a6842f047208ec03f8081202d1fbe03c80770fdd177632185dc984719d416a4bb18c86175207dc3ad01f62ec2606c6330ab61d5a475cc0d11d615444724c0d8aaa156451c4bd18052136c5d5c547235e15025ccc9210aa224fa5b6c5550aa2246a42cc47308de0e0c2128858967f2cfc1229106967f00b40b090dc965f1aec0ad8b2f03120d5419349c98c8a3f92410d0251cca2c523fcc645076634123d5c5b103f62ec23c5d023127a153c58a476f866215543ab47598c6e196a0a3c14706cd1c9e31b8b968e4b090c19247238c6e308a37dc15b1d0d117622e80e309061312374c1cd0b3d119e2338b7c8dc318c45d545fb8d2a0cdc19787f68bc71b4c86690848bc3382421f45bd855a16f22e2c2a720ae08640f482d48ae707d4842453786020c140d98ff1023d09961968264893f3a2c7ca4433978633b20f5c6830c1a07ac2194497848a0caa228c0150ff110ce15382f70431109e3989055081b0b1416a43bf8c8a080483f42fd8c8a175a17dc3ad09ed0be624a8c3085eb06c46e042619042098411382251dcd098676b82291e010926026804f00a632f2119c2231a11070e2af906282fb01145e84175866e0afc18f41718d221a920a7c49516d1052e152825081ff157c7e2878b04c21b42065c6890ab21d5a045cd871bea05c47014087a2fa197a03ecc0d018900e61138db4806300941dc402f8a9a14da000c40d03761b7c0008135005e168c2cf85fb222100be00080cb081a05d401b84e10af6049c017806d006216346408039196237648a080f300fa06440e187270e12044203eccd5199e335c029847905da0bc46688ccb032a0a5c8344039819601f40dd86df0af633043678cbd1bfa11e401c8195032232e4655834d00ee03c40438cbf089a127c37d87590962002459b8cc8810f30e4246853d1d4500e601b80cb03861c9484a90d1010e111c2268cbf091a3a8c295853d1d3e32aa018c4f50a2e0004065840d02ea01f488a80370af6049c01781bb00da1b7c2d086ad006233143678cbd1bfa065c029848103861c94391909521a21dc40438085088e00e46558de1011632cc07f8cb90522332465a8489238503fe0d7832316b9022e14a82591972) (ReplayFast.packedGroup 6 0x1c46bb82231aea17bc629406b992635c43bf8d8d031e36146498d7100ca02240bc8d8100d6360a0c7c415031d05e6247829f078905ae0198b58823b11e41ee87ea8233362c5b08178821712440b5802b21b23632082cd7b05e2335a079c10501d231c40798d791b16122460980af228d04160798d791b16122403281031aea089c0e98c7082070aa42f78da681e7362c2448b6501de0a7c07984c51af603bc5a48647057503ce3828c710822361c0da8d7a81a7065c2c2405d81de1022019c0650042006c01483d31b0201746b7803308ea120423e84791b1a36246c18d850a7a10f42ba84bd09720aa414f8d751af2063c1fd40a39b0a304407481be806736340518d750066362400d802101a635c464982f90e2d034e0818d6d002604b40828c70814730141464033804e042c6ba80a3054e33240858d7501460a9c0818d6d034201746b7803301e6034c84e80711aee0c8c67340d3804e0462051c10b1aea009c08e80a301a635e414d81198442177c10d40a39afa03cc0818d6d023a046484f810b1aea06840278033213a0a546bb82a10146363208ec10b1aea0b740138494821736340858d79020635b40d0803301e60a7c30080a3213a047416f81519ae20d4c6be40a380ba35bc014802700e201cc6bb80a31b0504760858d79053e18040818d6d034200cc079909d0986412a085c1031ada004c1138c71192635c4082c12f1b0e343c03340a3891e09440b0844480bb0f4c6c081031ada013c019806f033204746ba81e71af2042c06985df00ba36242408707227a0f1c1e483db06d635fc113913918e101760828d7d03ce35e4051811d1aea0f4c6c0805d020a35f401081e71af2028c00d806501a6075406281031ada0664037804f006603cc89b909509560b741a58313063a0542255c06f020635b40cc81e71af2034c01980f3213904160f38d79023a35d40818d6d05be04120f3cd8d020635b400d802100ca0a7c30081e703ab36340818d6d033201bc1e98d81009e00cc23a848f09121c1c6c18d85227a0752085cd8d020635b40cc806f07a6360402780331af2034c2558707227a042c24784891b0636140eac36f03aa0f0a085c0651b1a35e405180210036042a255cd790146363400d802100ca11d4085c6550189017602e83fa820b028c069811d1aea009c082810b095617dc6bb431d8a5606e2082c3d31b02006c010806508ea11e40628d8501d20fea051c0d31b1a04746ba81031ada06641e98d8101e6019406182ab054a35f46bb82df063a04140858151090214ac05144c385be0d346be422187a636040818d6d01e6006c0108065018e06b40628d85090e120c6c4870d1b05047601385f5023a034c2618d78823b05042fa8221004e0a3415082a71aee35f408e810a851b17d4146422187a63604081801b0042009c0328475090236346c482a904420314166810d09ba06e22facd8b0bd317bc6c644ab820635b403781990066013c5bb410b820635b403781990066013c88981490ea10426084810b0bf11256602821887a7124c01483d1020635b41e98c71182e0ffc6c543d39926100460f41e7818a0f1407581bf98e206760968d70823b0b7410e41058e3605245a84103820636341548d75002602bc14f8d79044e3302081cd8d07a604146be81e71aea01440818d6f00de00cc01080b108ea06fc2498d811b1a12ac24a848f1b0a36246c1819d03aa047485a4493892636321feccd918e106fe3008d8c820b040c6b7810501e6009c19a8d8d037e41f41fe8495091e36246c18cdd063a17f21fecd8d07a7041c0828b650c4217a46c541bf9b1a18040818d6f0336079c6ba805100de041c082803316ca0ff40df847908ee36046c185f506f106fe0148105020e36340818d6f033601bc01981e71aea014430083fd0042006c0328475018a0f4c6c48d85037e03a438bcd7907f7089c63843d396ca11ec2408d810bea0fec1e946018036008403280c7035a03142448d848bfb35dc193825083cf32cc0f345f98bf2180434145f786260942146c0270435079e0138218806700cc6c641d587ca079c638403380660a2c0138b3b043502962fb85fc814715e46c44033851636343288d75052635dc145802704a236342478d83092636041b784951b12006c1468d85052635dc1478d79052e35f405280a301e600a40098021062643241918d6f0a62337438b871d014e195c6bf88131ae60754006803318e22d8c6c5428d9b1a0194244828c96c300ac65f8d8c842735f40cf8d6d0336084a5acc065023d1cae65c8d708113124c032829f078a00440448d8a860f177c6c58417060d1c1620a80ef00d1102614f90f883a7088c6b987051b1506d609c8cce8367074c6be418f81d201a2032c72b1ae22d6463880651afa06cc6688d6c80cb2d64638872b1ae2063c6c080c1015a33446b68065036a10246c44b599b16063c6c08d8d0bda35ec66583ff060d1cae5b08d75191a31c41138cbc835b035406c8cd4831f2d846ba872b1ada06cc6be8297031e06b46b7806f16b236140d38d7101b201446828c7107ca11e485a90b3018202fc6894d059a0a2d646c284790e5635b40d68d6f00de063c5b08d7500a2069c6b880d9036635f414b90b52166030405f83db1a270f1c2ef86209a1f105c6c54d09a31235da395c72b1ae204b46388d091b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0242bd1552261204e703917b1cb11fce512850514551fc633f82cd22611fae2868aa08f130a046298260829719fc33a867b0d0207b4673814b0c091c3619b902e81db18f4386406581da0192276c54b09d9179e34985e68dd310e45e846ad8c5e189a132c63504c908ce1148232824716e409140038336000a1b6c44906d9177636f86e88a17191c8c644e784de41c2139c2732061119e071846687df18c427343ed8c6233d21f4c6410f110f9e0958cea87c7177428543e18af6311a1bdc37106f613f21efc70b0d5a11ba06fc0df16f907560ea83e107ce0f8c1ef8d4283ab07541f783ed07d2353a1f7cf8f07de34fa0eac1d51f211f4e32184b9074611b229ec6dd0a79103e20a840f20c11e7e153821e8867154c1c685050865132e28984cb20751dfe2a98c308ed3007c3238da28e8f07840a5473b821e04fa047c08f01e11cae21187f108411abe309881e83cf3b2c3578ebc835706ac0f342e98c720ba238fc5ad1f864264301471d857a1f4a38dc6df167a2eb238bcc1d0d491c362ab8f1a8e0b043c37646e7866218ec3a740658912019232ac2bf10ad07560ea8f9a8c9b1ae426a8f930fe5188630790028c0318bc6b145fd9d8639dc0968d368bef122426445e78b52179a0cac197032a34722fac3310106156c39d826a85e30acc17845ef8d0e1a2453c45e98c6e33e46ca45dd8a2a143453945878f3e161c5684585853a0aec0568be88aeb173430d453d86220b5433a86b48987155445e44bd866e259a256c2bf0fa504f63e487a312fd013e027804d027912ae2bc815b0695125636e8c14892717bc8c7447d86620cbc4b3447580b6346221ec16302d206c42a0440986fa0f421dbc02700560edc2ee83ba813f037c04f43fda24e0fee8668d9487bb1b7c6d143d3808a062a0dac23503690f263138747063d0f1e1608fed20210f165d2820103590c7616b8e6f058e0482183c4dd09b63f8a17cc3230a750bce0138013040d0106020806685e318ec8108c7285d70cbc5cb42e9894e1962154c63115b50a967938ef5044a35aa150c2a11d5e3bcc2c18eec85430a8415282251d66160c79242a599de160c6b442a19f8e3c7214bc38d01f90a4e2d68611225d0a3e0ff8bba851b156447d426d9362129c4c242218442098e286851315a1095603d848d185d00ce0198dc31b6209546dd425d8d960d82110c221160508de25c84728443141c56c42139cde389c0948d2e83d338a40f48ddb026e32da0f4c1310256325a0f3d00f0aed07561f083eb1aa1074e32384c4837f053c81f41b58c5e438a0d9c3a109fd06b632285da82f30e9c0bc41a18a022f1a0cfc35b17d506761c184251ee1066611a82bf066e0cb418f41938cea19cc27e818f85b20e0c38f41798a4e13e20b5c3a10a4d05467c98bba823307e47ef410b83fe0b62082cb990ab2155457441038c8e007a079cb1722022ba2063c6cb08da11c407180988147191c77d406b88f6068c3b8406585563102019c0331e5a0974773403384c6096476e400b801600cc6ba828f052e06cc6bc40338016031c6be829100ca35e2005c06b006603cc6c0800b016236346c585ed1fdd01ae01980a31aea01ac38b40a3801601ac63880a31ae633140798d8108f636246c685ff021503ce0b58d6d001601ac23c80f28147077c00580af0bea086a019c033014635d4063c2eb02d635b4005806b18e2415c6b98229018d028e019806b07f900ce0b58d6d001601ac6388033018d01960358c71001605ac0518d6c806700cc0358c710452089c0328d7303be35d2032c00b015e01ac6388227043235d2019cd7d00ca00cc6ba40c79af2028e075819c806700cc0388d771b1617a4629403382d635b40cf800b018e02bc0358c71009a42d485980a3020a00cc6bc8d7f0452362c6b98ed9189a36042ef811c814705ac6b680a3001503ce6388c11033900ce0358c71001602ac054803316ca04146bc8d7b05d20bcc65481df032101960b58d6d001601ac638812d1ae203ac256400b801601946ba806b07f501966028d8b0bd2002c0358caa801735e46c5800b00ca35d414d85f3023101960798d851af2002c02d806502a2040c23b8d8d1b060a7c03d80c4820705e40a881031aee0a4c038806b18e235ec0798d85035a35e4005805b031e013403290b521ca28a416e8d8d053e0314115834d21b505e66bd8d79069a084a0a8cd790926002a081c06b18e208940bc400b81e6002a03ec4c507ee1322005c07d1b02063c0328d850342360c0818d7700f242948d18d7500ae35b40358c7102a2002c14b81b282a3064c0cf8150820736040c7806b18e236140d08d83046e1da437381031aea0a4c514819900160b746528d6c820701f46c58065020636320d0cd8500fa019403d91a31aea36040c78d8d053e031402b8d6d1a12066623c806b18e206b40268d7b069a35f410982df052a439451441058e5601ac0828c7080fb360406182bb00d631c4032819904f635cc1128d751af60d5c6b8810518de01f4398419996ca2d246bd40f381e636320c7c5df0b263632021c0431ff101ae0358d8a82f335e46b9829904d90226152860680d736340358d810806193400b806680d736340358d7903d2063c6c281ad192635c40b58d6d0326013c23c812f1b0e105c8259139202a35fc6b98089216a42cc183811c8113) (ReplayFast.packedGroup 6 0x1bd68308f71182203bc719426584ca1ec2376c32d1bf5028605086e7808a2eea2b8ca7d107a2a62277c7cf05d109160048c9b1752091421844d1a2a6063202cc64308e5015e1cd84f680ab1a8c60d8b70801f2cd408f4009801e0c44004886b001e3bf400788390d5e225402c80551fee015c150cfe719fd015e02c805720a1074e36e81118d6a03d633a82d6819b2fd40c640bd840219146c840bb83a60aea05cc637019502ae3218fe480b71b7c861400f801e439a01bc2b30e2d007630f8260803715742ee400f8dce006c5ea801b001e015c02a840b03d1003e00d80370e06016402a800f003a3d14645820704f62d34727403780361b9c1d38bd480371b9c01b801b00b6102c042cc1305b1016e373856900371b9c05580b9017a006c27e84d50ae200dc381805b0b9e1b341ad917f1c09016e33e867300b601640428618815700dc373805b00b20e9c20584f90c3219cc33e8085a2ea183201bc6e700361c0c05c80ab00b2015c02a800f003a1bb405d826118c20a84103825309a213bc64481d106b605b44e08039006e033404286f50e12044407a8cc7044e3982150cb79074e438205dc6ed0e06016c02a800f003a0d5c5a480bb083a0e9c3ca888f017a02e402c80550aee0a82376c0bd0156016c02a841f08420e8426346e7803602e405586ed03a21b9a22dcce31a66160c69740bb817a02ec0558411080a301c22d82bb16de131a407cfc50e191bb640786ed0dce006c05e80b90442148c2bb882322fe1bec41c482396fa0d5c7c0480f913e006c44786e703761bb464185130fc61e645e485231116016402a815b180a44ac1a98f428ddb1bb429788388ddb1bb419b88528ddb006c447889f0a26413a373c01b0a46006c02b8055044244422b4c56905b116464e09114846718dc0cbc1cd0dbe2cc209dc09d2229006e00d830b206a006e41c86df0e06006c2ae813b0a02163c366889f017602ac68e8bed066a0d9415d82711726214a09dc13b032e2f7444f4197832e006c36f8703017a02e436685a30c5a08cc1e1cbd90af108ce24c8383080e0e9c02c8055113e2244348808704661c8a0cbc01b0e0602ac02d8055039a16447f5842108360e0c2e6889f11221a440cb86a48277006c38180ab00b6015409d81cd0b223fac210841b0706173444f88911f7e065e7ea889a8277015c02a9110803704ec44f86910dbe05c43ed87dd0f0a065c63d8bdd0035065e0b887e10dd6126425c886f0c72196200dc8830d0a1b7c38180b9003631e44078559021e13b4376888b099a150c37385a10d9a058c411834f172609d45dd413b9672065c09d889e832f163c727413b8a023efc28b83db0fc61c443ed87850af6016c02b8883182a305c09d83c31cda0b7c5cc413b822e39cc0cb813a982f015c02a810f1bfa073440743c38af60f0c7154b999d762e641a98f3e982b016c02c805700aa39747838cff1e1e045c09483c389020f0a44dcd9511352ce602b805503d11e5613d82068ad31a0427c44ef80ae01540938133198d134602b80551a4a04a473341118a46138408843c39d2215a43ca90b316720f0c26884ee98271a0427e4c11812e191c14444338c7a10ca602c2c320152f76286888297ab218427e4b9980b6016402b8b9897a31a6435a4b999eb639e25c1c63117052df602c805519592d7e2a7847e968308a4683453583922d02299c0970a56157436185330a6a10940a091a70145209e26a870e8f7b0cb419788ca8c13209c6b08f971f3908ee33f86750cf61a0430487bd047525160248b5e91730cb419788b8904f209c6258d54919b251419888cc96f3190c1d68c7e8d6318541d3851b0d621b2c5ee41d983b219625bbc6730a36411a5b8c63918d92d9622680c896c32f543254b599d8239d40968d348e7b33947c142658e7a0992069c58301a52d46297919e96771a1c3448aec965b145c27f4adb9f7a13f222ac6b90d0610c626e84db005904261e68109005906fe0df8018829b053469343699caa1502069c47701b2034c3f3425981de2d14244807c842702b406084c883b31154224862482e7156c2ab88f6824b185c7c141139cfe15642ab891281bb0cc44ac406f93d214344ff400d9e72373c12c8f508007389c0898be104262dc475280f700de40d416d82d718ba0b1c0018f41172a30a482a8dc91e623c2c0ec8051001a461c092400d806e0b1c02b825303fe40e41b4800d0dea2de456d400385ae0b1c1099035000610c47ae400385ae0b1c16d90351c4e044c5f0821316e23a9459680dd1b9205cc0018f31233a309a596c2d7058e0b6c81a82131c4e07fc09280ad034e3fe459d8ebc84270b6c596824104250376089804501ba0262596ce271cde049c75e411382262cb459ec42d03192cee0998d2e965b0c7408940dd986a02bc07080dd1e8234bc81a82d70d0219d400382271e152c5e1ca90f28227044c109431d84820b6a089d03502260c7256dc125034e3af2550c0ef09910a5e2ab838d0b6e0a5a514d0cb151214462888b02936b06c4246904300524692302c6750cfe1812230c46f08c211b24b3c967159619044da49678c7e18f44c248fb9da626d431a8b2c8a0f10243064181837a141c0c046e18d0e18dc23f466b8d0e1b82190c7450f1a0c843358fcc8063129c32f4011802200c214dc61120fd086e10d8c530536)) (q (ReplayFast.packedGroup 6 0x1b4a08ec27504e2468413040c981922e6c3f086eb0fb641d43d48a8301721a1431b875704660474270828d1526064c2a48647012e2cbc547428d8c6e1a346818c21210a1964325803d0a59064e549855314dd047653586f51526154453d40c98192047486540c981722a0c36080c917ae047606480b915062e6c36087db0f521b7c35d8193179503261468ce515062e6c3ed828d0c2e177c30f816d04a602e4189852905860a3c3a680670ece1bdc3bb8d65023a111c04b80c91ba104761da84c11f323eb408e8fa11caa3ea45c1836c8c2f185c2c985291f692026189882f10621d645c58d030cb20a4406d88549007072c5be47058a1a1c12190c32f066e457c2af814506421fea3c3c1a920b207423a5c7cf0aaa29da32ac32d1ed117be53f855f150115c604b81888a670cdc7e28743205e157429991b4817302e454445398abe3e1a299c1410e51133e0a2854f101104ae36f910a817302e44e886911506286438185010ad213fc0f8872281732a2429984cf025617bc05c868d0ae214e453c89cf066e18dc5bf86548e4f200c369465591ee05d42fd81730aaa299453b86df14f6142c11a89688a7314cc2678a830c6e23e42ac8818817314e434686a90fb61f647e286550172309c4e740b98d521f6c38180b88cab29e447f8c07019502e605c88ce8a73287c50b88e10c6e1564749453387c614cc267853914e618dc74985510e06065c4ea4533899e287c50b850d13761a5431b8b970aa2065c50e44cf8a66133c511832f1205133e29984cf0caa0cbc47b850d0e05195650f8a1711c215c433283310d5228544aa87e10c8e16f45104533825614cc51183e3065a25d44ed83370d2a2a6453e865513b61a5454c852910a6191c54d86d30e2f16f43ff46558d861b0436f850b107a2f0c3fd86d28a6704ac29986550a0230bc19b801b19c9195629c86a90fb61ea419687030d7227344a387170dbe1bd44ec45398e06275a299ca1f142e14344dd86910d861aa43ca87db142a1ea41468a2104ae1bd44aa428d8d82065a095c12b051a276c5118903066e0cbc32a428d8a7204ac14685ef0a661c9c3a587870a1a29d447b8637028a20223c3c50d14f11d2e0958539185e14ca393ca1f0e3718dc40c4533851a14cc348871b172e1aa419b87db0e8a46d431b8c1e8e371c9c50f4539825614e42b8832f0a1a23da2b8c50d142d14e609584cf0e0604ac26786910d461f6c3c28a1711c213b450d44cf93760cbc467412b8bde04ac29c8a7d1532276c5118a910d2a18dc15f84cf0a961d543a585a7153514e609585390a0233942ee855d185e30d485345398bde14cc34886a30a7215c4381c3370d2241322b8ca170e06286a29cc7db0f1a1e1453c8a8d0a96133c3798e9310720e0c29c89708a6717bc4eb8a6d1c290b8e0e68d970e361772095c6c30f0e29f454c89db14462a4434a8337065a0afc2678975221e1fec3fe87850f1a15c43a082e3186214cc41e812b09e115c653e84cf15321b0c360878d17860e0c29c85708f0f2e6c3ed87d91f8a30a43c389d3185e30d628690f4985f14344e749d393a60cdc3c686c30d82285c50d8bc301da133c1c18a150a72255412b8a208f0f30bc3c38c318a021774672401b8036429a617cb9b0fb23f1461487db13a61a4436949d38f1a1b0c36089cf1376274c4e68bc3065a133c1c18539128d30a650f89d70d1a309e19b86d2983f3894546428d851a307c47b46558bde29f454c89db14462a44481828d0c6e1952536c9cf0a96274a41cc7dd0fb617bc5368757107229d48b48a64939b273c33289cc983f15642a78a7483db07b4127472f8e5e31ca60ec5551bf5306e0248882982f1e9c3b98bf68e470e0c3914c158d0213da605c4fd010a136426b81ff03f200b2603c6370c5e2a5a602c23b05ad29b631c863714d911366028c07089a11246e24c079eca115c6e34c059b923ddc2278f6689a313440c54bcb85862f2c5dd4bdd83f2220a5ebc6a90fb61ea416182d903e217041c1852709fd141e33e86810a0d14b62968760979737fc7e881ff03f2210c0044bc982ca0bcc5dd4adb839e168a004c00915b511560048454821300240844431801210c242bc00910ad1fc600487f080cb0024032471b80121c6a183c009060d0f1600483c484ab002412a43b780120eda37fc0090dfd0f1e00483c6832300240c84ba98012462a02ec00900b92cfe0048b3e974b00247684b2f80122cba5ccc00917492e1600491b296fb00248834b7b801245aa0abc00902ad2de60048eda96df002476f41cb8012072a59cc0091c3d2cde0049038966b00247a44a9580124112538c0091e2925be004896e94d30024864482d801220b247ec00917ad23d60048c0a913f0024621489b80122e1244ac00916f522460048b36847f002411f488f80123f8a062c0090189222e0048fca805b0024016488380123ef2437c0091f8121ae83a87b48deb3654842838303e21bd2429c4c1076a1ec653885710f622a5241cc54b0aae29a2411c5590aae23d23e7c5590aa223f23d7cb5d0a891996361838d0f2a198c33287af179510ce3238bd281fb155c1c684330cc619943d780fc8f63129c7ca479581da33b229cc0971ee2062c2128538851b152c146426584ca421238bcfd1128d1c263238097050d16f637586370b7a196a381c54b1c29) (ReplayFast.packedGroup 6 0x58a294c52915ba153c48d470995a6156449346e985921ba453846ff98021bfc5d240d798221c2414c80d6906f1afc41b8d47084a42aa0b5cbc702d62f020abcc111066418405181e100f201241b98ba902ae205470d48d192e623442a688d6984f252c2a8894e957f2afc2a8855912792e0e0fe80089587309c2ab8551158513c63d487850b76199c278428780f201d41434a938402191c16c8a930cfe45ca549c20118c60b6454a867f1a151c7634286a30fb6169c38e8b828c8318cc32047a595261e942a58b109907453404283b3152921de726887699032c442a7893892fb155c4be4b639b7e2d8c1444c7f8aa6289259bc20118c63f7416a839907562cda638c379083506460fc819098db07e454a4c65875a2f0262ecc6304020edc5df914d07662cda625c64305b241e41ce8b3698932cb453e81f90ad10ebe1d782d6988f13548758728988b0eb45f84c438c5e2062620c01f14712bce492854f15e530d610083a7076d30c61c18c3098672f546ff839f16dd30c6266887a985f415c8d08b92985b41845bc80a298530b6c4a28bd4984f2a9c2a98ae696572cac4a04c1f94c21e545184c0da1be2fe48cd4c079d1a437c24581a71c8a35940998ecc878b18d43b743b7908a0f140d6867f02150ebe34083ae81931a8406442459892091207ec50501f9008e01183b683b718bc0ed4b35966a2fc66ff89ce943b37fc50e49cd8dbe40a247bcdff139916be2d788f696771a1459d4bdd89ae3eea5ebc63723252e160e58b8480ff01cc03f4bcb8c5e357a1dbc015076d1e462a687908e3341bc38c4bc38c6e440a1e2cc6307892cfe86d8b3e96df2dbc16d48e58662264206ec8e5065e0372472c8e5065a22f25d8d16502412db65b68331065a23c25bec32f11692db64b2832f11912cd66ff8b34965f143451a4b2b92221e5448f438987160e2454e4a9f8d022a7a57bc4c118592b965cd85bd0fc1210e085884295b729f443d4acf9bfe2b1e04289e305b12b060948e8c957f2b9c2aa891e957707c47f085c0954b24542a78ace954715242aa8930953f3eec1d74a9b91b6153c50049ed91da153c52849ab93da1544503498d935615444c64a919e962a421d7c3af166d28de51b854914712a4e3d28ae2952341cc5734a8f8f8e1fec622865a80df01bc7494a8d951a24d42a68910951b153c2ad8aba94ff3a4c6fd8513217d275e83689d70ab62b0a53ec3a914f7220c3dd41478482051a53cca7911da0cc44b04a79865a0cbc4624a77931a0cc448d4a758a262bf2537c1fd13c129b61d08c0a939f021427e8205139d299628b856909f22cb436f81cd222a19e448786cd19461f32527c8cf144709e45f84a21a1be1f540d3836285270814149497184760f3459b496992e2156c4b44a1f8c8e11cc2368095012610dc0e58b3e8eb321d43ac855b1277153c54f48ef91de15442ac893a91df2b942aa891c907323bc6198838942f285c48f85571221285e2ac855b154d1d6643a8759120d1c9619784ce8b1706f42c546058e4a0312003c6810cea001c3024a0995ea2bf2210cb431726054c8c280c4877b108421183cd0779202650b880893a71a3c4e947cf95ee157c57f44a389461f3c55f48099012246a477cc331239231e47788c7065e258a477c331065a23ba4f7ca090a0a27ba168c16105a128765ea82d713c70ea41cb8b3693bb27744f1855713d5282e505855113e127762a9855113b9286e59b82d691b323644f5855511a5285e2ac855712192856286891893c30b1416c486fa12221ba4ebd06d127927564ea89dd0ab6234a4eac5590aae23421b6cb6d06da2b8a4e9c69113f527460618218939f07f444149cda29a15a427c84d9111d26ee0dc85a092e7156c2a789e092e324c42a6890c92d3153c55c49178c864632487d0290fa24452481c62f0c7625ca47fc0bf068a319246cc55911b1214e2e5885287c30f847ba854b134123de1ce8bb091c32dec8b148cf808a0632434c371214520c6317863b136d1c7e4188ac10aae2b921f9d11707e6101483f86cb222e168c43485a087e741fc36591170b46167c1f9871e9117191481348578c8a215a37bc0af0186131a2ecc6f70bb121a6640871e90ab43c400c45f797fa17da429c4f50d0520f62868ad29073155c48748318aa2154c552482f958e2caa411c02b002e081a404c55b15451f3e2ab8ae28eef2f048db87288ecf0b04890430585da0c123acc54d122d046e34e83010606085c08d8daa8e9b07240c3474b82162f7237bcb5108390bb616082ed05ad1bd62a58551149d19066069169122d185e4458adb018917d616483411bae3a1a2b6c6410be914b62d1859f0ada222a294c5590a9624c2270c21522ad128e2a9855115450d261a480c486db2db42ac893881932e6c0648a830d1a02e4146873912e50a363ec8fc50fb641d45fb84a30da509c66b2914f193e1cc47aa41938f9e1d2c47b4173904605cc532411d839a1b7c346801b0b460cd424c812b055a021a064ca8317361f8406486470b7a2a1a064c0b915062e6c3f086eb0c6e202406487e30f321f647e287db20ea1ea4129831303262404537811d1526144c119c1bd0efd064e31b868d1a0630848428bf70da6192c3ac865908f6075c19e80db089221a4420411d81720f745cd87d91f8a1a34161810b0c3e019c08e8b93066a))) (q (q (ReplayFast.packedGroup 6 0x1eb42c78e9523062e8400643af85a60e4c36f830b07e23f4434f884287371eb42c78fa3075e0e6c78e82271ea10fc618580490f5a13d4103869f20090f5e6778001190d00363d683570b1e3e8c1d7839b001a267a1d7cd5b19b614c457d439b87ca34321c9c041227202121c5c07d0c3e003c12cc0bb04b219e427e42598dbe1b342e7808481770e7c1d985d104dd01f600786df071200d4366830500fa290c24290bd09ae13dc2ca836706c603bc14e80ba80fb0e2401a81eb0dbe09648ac859506ce0d8c077829d057601f4244885084b30e2401a81eb08ce3e0c6e5859500023b020f5c6df0d9a187430f83f10156173c2e1859505aa0d9c1b186810cea096461581ea860b0e2401a838b060a0e4c7bf8d3507d63daa1c9c6d506e20f4484d80c305ae40d4003438b801e1b7c1c4803507261b3215cc39b075d003e288800e84df0c2c54a8bbb0455003e293826f001e05ac3d68fb50572426a0b5c5f71f69003e29384a90e02187c2d6816b09823ee41c58d5d17fa45742f581d1001e3a121c5c4c11f723eba1c4c04105b50ae61b8877484df010489c81e7982a0b620d2c3110dba1db436e83110572079c0d286b50d321c4a0d2c2b9034a06ae1888be10dba2ff48ae81d1092a0d9c2978be8834b0ae418886dd04de12541b081ab01d607440d287290bde3e22137c3110712207c1378be10a5e2ec43c385fc87131b7418885930c5e30f454088f90aaa2a14547847f17c2286215cc3110a3230dc2ba41e78dba0c4415c853d0d6a3ff433986750ce2079c7fa42b986220ae434c881f04de00d436e8389092a0d8480780eb03a245740d382970ece109c2838e2f170213f21c4c3110572207c1378be10a5e0c445d8878712762da42fe42b98dba0c4415c849506c2403c0758aa107ae074403480bf0576317430d83059a6a3dfc1f28f7285730c445f08311060a2ec436e878706ce161415c8c5d00d2186c5ac430586220c6c160869b068e313418243878cfe0e0214bc67f05ad074e0e986df052e14041f181118622044214bc1d3052e2a240e982970c5e0e2c185838915b21a2449689ff0ab2017c2fd8387149a2ad435d80aa89171b7c86f87d51bb2122c05f80ad0182071c1b2859d0e0201f415d44a98b2618747da438987122b621c5c1d3052e14947c28bfd00d2017c6984389925a0e2c5844297862203d41c483110dbe12a434c860f0d6a09bc01a8a73150623e42d38559021e095c14b896b1fa2299a254c3110a5e164c7c28c3f0c3609bc5378d37043a3c4c5e985cf044a3baa1c4c31101ea0c445f083110a5e1b7c1c484a90c1e1a243178587151e1ea46698a470e1227e42fd89268b0f1a54633838b11a912a636f8389062214bc30d8a6f0d6608745f08585039e01a401a80ab0b0e12a21c4c3110a5e1b7c30586990c1e1ad4137803507123f4416b82c313bd0e261da8ad3071233ea4efca3515a6261c494c2b303ea0992305cbe113d228d456a85b7866e1602254c8d50952277a2c3c05f0b0e33fc10789288b0f017c1c38cff041e2ac2254c05f070d0e2e2ac810f071616dc669426fa02a0b6a0e9c58703a60c445448ad91606182c49641d383a62a240e985870a422bdc254836306be1b2c7c28bfd22ba17dc14f8f7b233243ec7dc846108de3e048a8826f17261eba254c5210b0e403c6cd8f7b09522c0a5b5c6471fd12bde2c3852115923afc8078b691f09074e29081d295932c0c0de892c955708d44c94a978ab2152c49b493b8186435a252c14f03d5116e252845a92030e9c30882931706445a252cb0f06221b74252876d8a020442252c3110d5e1294389c5931f09129618886af0a3a129207ac0f51015129629786dd06221c4c24a836101d607440d28b43161612944fe833714951c4e2978335161612962c089fc88b7116c5878501093f0c440e9445b80062c3a1c3c559094a0e1a1f8c5cf0b9a305416a43939276187a001c6dd0622000c08842fba01e366a0f3c5d105f6010457b4003950e14bc18886dd093e0c445f083f116020c4436e8bb107e212a4001836706c60e4c5f481b70426116c0f3812d1cdd000e254900f1b36000a359c20105b5182e25481bd00be043c8a48713027d0fc636e831107e204422bac3110dba1ad434c86731ffa13dc2ba86cc87e3146456b83110dba0fc424f458586ce16141b143f187e20c4435985190eda2c1c2978bb10dba240430580350d9a24ee2e782da92030d9c1c98dfc8edb16e47a6861b076a3daa359c3110d66190c7f28593187d1ace36e83110c36127e07a86b287e3146456b8311103e183c28c83f1142e127c5648a971282129402f8386893f0c4440f860f0a320fc41da852f17621b743b68f4d0c1e14641da8595093e2acc2528a868edb3d341b3839319310fc6188881f0c1e2c1c31b86890622207c29786dd07e2163c30581c7006a3f4416b868105862d9c5b685430eda292c4fe84cf15f11db64808b8912690fc6188881f0a5e1b741b38363072600d47e88b6b05ae02b41618be8827b04f41744387870e043c1f8876d09e524be35c8ec682d705ac22249059556153c4834445888a03ea3d5c5530a9a156c497444590c60eb4321914d1c3a011400487ab013202c40718445203d19063618641127624125d4c8bd0ab625da538ca710ab615344604a719176153c4bd49738052) (ReplayFast.packedGroup 6 0xc2c18882d913c208ec0738525043a3d5477782231e41022e0018dbf007a31f41c48041227201a418882d91776278483c80af015a039407385250c3e09443228b671929000e01e800318fa022c18d89e104e200f4001808b0a7a0c6c63e87010c3e032c1c5845b01be03c40558a1720922eec0c940f1957e2eec5b68a7f0c3e18b4824840920f1037e001808b0a7a187c322861d0b5a06b401e89e1063631f416c8bbb15260b1c8b0812101be4442045c03d18fa000c078808b000600f463e87010222187c2e78fe48223022c36f80030221022e01e8c7d0006022c078c52f0137359404d8e4481df0c447fe408b807a000c63e87010116187c30e8a6f040a174454380cb05a605ac17d80f103aa00a4077416b807a022c30f8201157e000c63e852f08b617442e7820502d644440c988ff21bd064e5b68e9282d7412488890df015a084c04c84728197000c0f5408b893e000e01e850100061492033d05520ae0d8201ec03d1b7e074c35083e30a4a010403380691776278400980af015a0394073825102c6022c1408dad117d026e0948c06807b032c0e986a107c6149401e8d650e02064c18d8eef05b6026c0558bbb1392029411483571ea9026e0c981d30d4214941f1803d019629bc18d829905b6026c5dd816b07a10a6688b821d229d064e0658a6f03a61a841f18525007a359410083050a5e0d6434686a107c6149435187dd053205ac0c98903209e14241cd4299a342092c14c8b8c82d705ac3d6837121363ed2182c1d30d420f8c292803d1aca14bc1ac81d3019614bc34682010d420f8c292803d1aca1a8c3ee83050326240c1cd8c2f1e42089c30043059f3235948ac83eb1f5a13042d78a4282e73a341828d648197074c350852507c600f40658d6502e60d662458e8d060b04a4722417386160c12065c1d30d420f8c292803d1aca032c18d82d91c8a0b1c0908ac0827f0fac5218fac8197074c350803d07c61494065852f0092027c06440cb83a61a8401e83e30a4a0c1418580c91c8a027c1dd802906e204843d68e8d05f60f9a04fcd651f320fac0b58fac807b0df45dd81d30d420f8c182830b1d9e1494380835901561b7c1be8a6f1392093c72990490d420f8c34686a30fc21bac3ed8525014a06ec1a78357013e36b401e86c302e627545d480cb16e21c0c471403d8d420f8c29286a30fc61c443ee868507361d3c02f8d111a8a33dc6428d3b1a4204fc0eb8315007a05fc37c40a58dbe168c2cf80a52372121c6f6836486b30c141ac834f03a63b3c350861d06fa0ebc537827f04962e4c807852507c60f44328805f1acd0d661be8bbb03a61a841f183050d520c2c1ea83831d9e18741be83af0a4a1a14213901b2092242c090835907e1109e76786a1071610261d88c4a87e31f6c3c287dd09e603743a743d583a61a841be90790d9618b459843af8b5a06b404dc64503a61a8429283e30e022d244458283008e2eec5378251015e2a4c04d437d83a63b3c350852507c61c042e78fe506f90e6e342874f117228621bec1d31d9e08042e8830505a61a8430e852507c61c041be900f04fe0bec5c88e9507360f421bec1d31d9e080410285d1060a0b4c18586a10c3a16b4537852507c60df41d783d516860f965fc911087ab1a841f1861d0a4a1c041e881d50be203bc341810722210f4635083e30d521f6c342819312061d5c45c873912a90ebe0e986a107c60cd4827439b83aa17c4204437d8616074c350852507c6084c86f911084ff02bc13f430583a61a8429281eb83d607a213fc0bf03a1086e061829f21ed07ae81a8bb0834b081c15d802b01622ff487b40f1a01e0bec1e881d481df17c41be9009081101f615590ec80672d84842400f80920b6a003c1d3034a003c003850100fa13fc280830b072603bc0f5846701e214040f58101043609848d082810066267a10dc6df06ae470c243859e83d72ed459987ac81df0c2c36f861f075a17347f2918d1b46419400c834f20ba24ec26285a280fb14040078389060a00d40f5807d09ee135c5218cdf1a6901f61c490bd20ce34d2003c1d3034a003c03e800701de086c04283930616003427e837b04fd0e2e18587ef04550dee33e867310dd09fe2c9805f1ad5086e077846701e2086c1cf83b304dd09666b28c9f1ea9086e18590bd07261b7c08086cd08ca1924228821b04760b6210dc21b0f122dcc15240f188b20e4c07883ad0ba6080405288551fc903c602483930dbe040436684650c921144008827b110613e42ca8365210200066448001007103be12c861e814b03bc5ad407f8b9e13f433c8fe4800f074c0d2800f00fa0e4c185838b000e1824042800d89fa0dec339867d07aa0f4485180c318ed001e1c9810107260c2c36f800d0daa0dc41e8909b01861244003859b0b4213d41ab85f91ad63c9c1138f58801b1b7c366800d073e0ecc2e9826e801b0e4c3d684f50dbe1b34185800d05b22eec33a823b0456460454f864900fe029413e8260814b0f5c2c98fa707ca3eca03fc35704c100361c987ad09ea1b7c366830b05a601241d7800d1fa209fc13d827503f246a40088b79024201fc2d080f106ca2244840860680ff177c3d6858f1d2a460c7d18ba1073602947d38e8f1ba63eac79e807f1d59003602486df0c920bcc3af823d08d630e4303800d0b42053c89d90fa801b)) (q (ReplayFast.packedGroup 6 0x11a427e800d0b42182429d80c902462a6200ec0010006149429391150dbe07341c5801d17e2317464182050fa202742e985a1015a02c48c68578803b000400185250a4e073488a86df07160c2c30f81011fca008c023845117ea022c00e89c11e31008e0428bc11816233c0be89bb0139000e24f80010006019c03282e300460e7407c8b6e80470004001806700ca01fc1718a290e02008c02483bb004a00a41ba805f078e049202fc06500bd01fe6ff82b880cb019c001800100ca073436f8beb121d019618580651452026a011c56907c6000c0328023063609c2033c0670002000c00888f700ca0f8c7c140678002000c00888f700ca0f8c185809a80230ed400884510ad2306c27c406580ca000c30f85d105b50196001838b0c3e174420480030c3e173400088f707c60c2c80d812100ca1c0436640038a5e000c27f83e30135000e297800300bf2ec40f44003800213fc02f89cd19ca000c1ad83e5030d000e00084ff00be273467287010006126c001800109fe017c4e68ce50e02019c5358ec70d9a18b42e7801f05b21a0415e8675058e07b40908a8922220d5c67291bd0d461f6439f8111172e01fc020820909260b940948e4680ff33dc688825b12d5019e001861d000213fc02f89cd19ca1c040ea85f30d9a173c16c82c7024244441ab804080bf000c00084ff00be073436f82e30bba0c2c24383e30e0202ac76391b9098a038c0c485dd039a15e40ad80a480bf14bc27f8ce50e02130400186430d9a084c86f805f00cb0d6c888405f8002130432180f101f23f745e78b6f0b8e007c05d88610701000e30f800109fe01fc36f8ce500be000c0338ce5017203240329061003d017e00084ff00fe1b7c672861f0d9603c48ac805f06161cf2078c4c10e1612142388091099102ee10984c1005210e422e84352082382a03fc00109fe0f8c38080bb0d9a01fc4e68469222901fe05d800109fe0f8c3b4861f01e2000c05c807f063503c6078807f8c3e000405d876909fe0f8c3808fd1104601fc29780b881e302ec00084ff07c6187c3b4831b017245642428aa104b102ee00080bb0bba273424384c501c6445205dc4ff07c6130430f800300ca0324033c30b1f05019626087b080073e647d683eb1ac900060018393000101568bd8cc680030194188830b00aa009c16281210002019c09f81fd03f2077c0f080b9019225d45c98e9505660d3465a8c8880cf019418880550c3e07f405d400786622062000c00300ca01540158311027e07f40f281df0c3e04040788451000213e433990a30daa1eb42328fe5169228a45c640018006015409f81fd01e2114403283110c3e04040fc830b058a140427a81a5200a18b422f846b000e1a2c35187db0f522aec34f85270c3e07840ef801500ce00041a7858f1d2a34f45d08a7910322a6c19b89ec81e3019409f831100aa07f430f802701e104fe0328055017700ac00a826e80ff3e648ac813f1ac901560328311061601540d5805f81922a2202ac00300ca01fc1c581ad0092220c27c81ab00fe06b40248065040e000c16980bb0622040418581a50c8e210c34f8003035a01941c5807f0092220c05d8311035604040d2862d05a6081c32388430d16140400386a30fb61ea455d87e10e5a0ee41b885270dbe270413a827b03e20154104805f04590156280860722ba00e463080010b1e3a543bb89691bf601540bf890c835b06b42b48002835b000c032830b00fe02ec18881010a4e069416c81d3002e011c0f5821d04c20d5c0d641eb8cfe19d411d90a313a22e020e9c38b05b22a7c185847504760874130835717ea06b602f83d6835701fc0018065073e0ecc1c5826f0ba6220c05d810109f2069603283111fca149a05dc3110176187a0b5c49916e901fe03f8085000504464ed8947179a276203fc07f00ca000c1c58009002603c600180650616003427e837b0242164c7258e8f025235aa003c00708b501fe032838b0622000c30f820500fe220c29384fa80cb0e24032409f801e01ec1b98a1a80cb0b6c032800302d6012429780ef013e01944a2816a81df1fbc12f409f873e286a033c61f040e08f4015821b0349019616d806700ca080430d81011fca09ec12e90531e89019e03282010c36019c0778a290b263ed2033c0f50a4d0196032800303fe01ec50d837303f207fc03d800880cb027c0ff81f90402000c0b580f10d921b2c323825d06ce00448d483b911060f1c1b88067035606b4088861f0c0e019415590fb0b3506b628c861f180906ae04f816b01e21b2c00186c903fe080432391a903f2004444183c700ce06ac088861f1e8906ae04f816b01e2191c36580030d9207fc10091a903f2004444183c700ce0ee41b882970a4e06ac71740f181e242847f240f183fe07e410080f10222187c2978be105ae052c11d828500ea11d20b5cbd50005044636e8bd081e3149c36e80e506c209fc80781a911360a145f082a2813f07e413d82b701e204047f2809f0a5e0b5c10c86750cfe21a411d409f903e149c5ca847109821134533809f21961442078c27b0402187c16b867b17a5039e18880f481cb0c4436e836681bf3b346b2812d1d19032e1888c231015022e3988c0906c901060208fff19ee089c77240419dfe2d0476a403d9ebe39cc16f8f0e8007022c01e8c7d00060e24020830900d2) (ReplayFast.packedGroup 6 0xf5e18d800107ae03bc56342bd8d42096c15e8b9a87cb0acc01843d78e720f5c4c389790d1a355c3ca43d7835626621eac38d0b810f4e28b856887a3275c488847f1461082634286a5041237ea1e3cac303b61c7a1ddcbef1d0e314c1dd43bf8c5e42a21ddcd9f05fd0ee60d382fe876f151c8cb85428757447c00c437b86820a8a1bbc51511f104462058110869b18441f94345880e102c2cd42938afe1962123c40b0a3d06ae03783b700de318c1a640e98bba104463c406f977601ba071c247100501be18d80ef00de000414982d880df0c6c0748b350d4231641bb806f20920eaa037c37b01d22cd42ed86cb05b201bc34086a90fb61f643a290751f8a038c3619049039a06ac0c3855702821ce44a4910512ad01be824868d1662073435187e10dd64124350806f06890dee18d837a8757065c34683b5200d0e660e68b3086f703bc1a6c00107560e6454a41ab8d1a00dc0d5894a84d7412474940e986362eec074424fa1820d3419240e981de1a840748001212e31641bb41ab9b1e0dea0c9c55f099503a60c980e903560b645268681004a2cec4b381130d8a1d243e283bb13fe0cdc88290cf028215742a141ab81d2064c16c82c50d02000456d8967004a06ac3438b0883573f6c3aa8a4d077614cc4ff40e98326320c08987c5004a0b641628001052642bc22d824f0b2603a452687530f2e06ac19b87f68357254c0da8a1283270b640c983bf100219ec1e38b9b0fc21bac3ed87370f5220041dc81ab22e22cbc0fa8ccd05660cb4274865f04d6115c54e41ab8772200434681ab0db6242a0d5ce9301ba114c27281ab065e0cb43eb43c794f2202441e8e92877f0b64000808593c602120c9c2d9058e1a040008293077e0dd482481931756109440c8359118e0a645b643bf858e0b14000882d18250ee61df868d0772242c36f864923190efe3ac868d0773200440c80dd14f21a943ed84f1071a0ee404582eb120d0eee4968b090d0e27fc2678afa8773239c198895a86eb20e40ed8a16864324b4526832113fd03c616c83750c990116179839709a2011407843778c860ee42eb425b84b6267a1b9c37706e5092e59f839504950ee668a861c84cf0acc13343b58c7600da1d9cc1721090ebe7f980550e1d0e7e161832b035e2f221cdd00516a50e5e1e9911c872737fc60583a9072e31b401642978aa615444bb406f93a6088435187e10dd601bc1968997133a0a5c1748948852f01bc1968297070f0ba44c04345868a0e1c1c9829712c60fa4517439392ca0fa451843878726296a18cc78d20ea1d5c18c911882f305e41c084d1070e02b4820874c870f0274628838687270a5c52e4389808a288a1c3c04501090e06179884486330c647ec437b86f628f20bcc17916690df6376899086f728fc14b89be86eb2cd461988f717e20b4c42941d583aa3a4a05ecb370c3a02f20eac1d51bf50dce64882d886e3144c50a42e394b2144c171435d894e144c2c54359919a0cb45be4345938a0ba44de4309841e294a182c305126e153448943058ab6153c55e42fb946a199451342e58c220efa171ca59138e23b45168171057b06f43f187990efd0a4e149861112e101be34287570fb605c403742a9846a0aa215ccc1f147d0a663db886b15150a5e0b88ba71515087610e8c55081909c628989248437086c63d426f98ca111212fc99f01062ad212dc513132d032620c841f090603220c9c75913a6064c12d9170832741244e986a30fc21bac3c087db0f0a064c5cb80dd118e2a2c4b688b509da253212dc63b0dda2cba12ccaa319010946277877e82f307f41028009110605e20e9c4d103a644ca125c6470fde2e4c59f8c8f048625bc879423b8c5e338210dce010e5503a634480e91831084e34387e48413285c43a87db0fba1902103c37709bd07b62ae83ec83d7198c04f41a5834a15642a7898883d331c423641e59002242c3ab41df946a141452241d58d1e1a444f741d3808e03c20d6ca3b14a21a9c47641ab8f2a1c1447141a5917a152c460417d8aa2296209fc5571471048673d8acc80ab02fc12581ae801b003402a8ca68223101c2d140f58a96156449140f189a20274056904081d32bc45558a4081c71c7c5618837156d03363408386819303a426340bb952e2b842a78920817320ac11a8866814b18e431b8aca813f1a1c720409b93720cc44a1408b8a1a2a7203fca61065a26ca03ecd390a85019e48e8331131d017e0a9805e80cb0d740c4405f868a2d0a024c2db03fe286a012c7bd08fa23ca011ce6f1eba0b7c785401d8d7604ac03e903e801f2efc100867f05f900364098133025a379a001c7b911fe2f22000c003000201a46df81c90319000e0008003001a0c44007801d0a42073402d8bad0a5e2f848a18186803b37fc15c8bd4801f00040068311001e016c0e682db149e4452007c001001a1b7418880030a422f5407a82db18662f8416b84f523521aac33d809f0d9a00740e487cd09a22e8436e831105ae19ec3668bd5001e37fc23a867f18660b6c07a8c290c3609ec2528360803b1b7418882d70cf61b345ea800f019a0392006c0030002003429381cd1b2e016c5d6852517aa40d40c68187001e45147f282b917e9003600180010a4a00746228001000614941c5801d153e0b6429381cd17d6061c88a86df0616187c0808fe508d6)))) (q (q (q (ReplayFast.packedGroup 6 0x413c741862b20c6134c15a82af0376068c32c81f308f6013c84342818aa2152c14089ae857b1a3415e8bcd0f0627c45738a3f17da15fc1be42bd92961c0c4ac428d94c60cb44db42098d52413c19a82088497416c85642338c3e18641e7841a80bb457402e9199014508263ed87a91b2a0e0c3f086eb20ea192c32c865b084a1264156846d0d960d920f2cb9b0fc21bac3ed90750d1a30920ebc599030d064e1d081e48007000c5cd87e103ae191c2de819283cb1b7c7e9887a8327075c0018001125608cc104824b07420794580819315f107963f780010c8e0a340f2424b84961a3415e82e303262b7a171d10915f10af658a86a715cd092e3f780010c8e142c1468b17143e0e94125835117c10a363f782c3000212cc25d81cb191e181211cc2430189082600181d7125608cc4fe8b9b0fb608243c582e284132e6c3ec820914960cbc2994209957e2e6c10487da846700043238b9b0fb61a3436f8fd11fa62ebc1ee8847047208cc0a286a7147d08ce52a8adf0ab21b820f2cb17143d075e5cd87d91f8a1f6c3468003088e1a1c2dc8ce903ca00041ed87390466075c14682bd16be070c4af42bd9a062e6c3f086eb0cb211ec34687d91f8a1b4c0d190a90522036c3ed90750c563084343828117ae1554053847f103a1c1a0ebcb9b0fb61ea411990850b4e1ce400081e50b7233a43ec8fc50fc21bac83a868d0d0e0af45af85651a0642a414686ad0cb2159c06d881d03ae210215ec0030af60f6c2dc8ce9088e0a063468c2117361f8437587db20ea340c854865917ae036c23d875b0fcd08ce39c899c83d7145c0d941e597361a340f28739051a23220f2c68d03ca07ac7098d8f11b907ae6c788b483cb23c470688b68097012c2a4854f1185012e4d085551181000e01881f100061b042dc804b0d1a3f5c2d38ab2800716e401881f1000618dc0f5803103e233f44eb404b806207940f8863d00061a345cd804b0fc6169c3cc823313ae0a0422582bd03f207fc3f7888317361f6c3d48aba857b0d7452e428197361f8437582e9127908ce01881f10c7a2e6c3ed87a90b820e34346804b0b4e2b5a0f2c63d00062e6c3f086eb03ca1eac40c823305020cc415e428187ca22fa119c9250662265a0f2c03103e218f45cd87db0f5217041c18003071a2f045cd87db0d0a07941eb8b9b0fc61e641f583311316401c11940038002000c018868506b207e40ff86370502145c53d8bc70fde20d4439880d0e4a213a140c003006207c431b868d1fae199c2d38aa7050224421acc03106b200040f8880117361f6c3d485c107062cb21acc003006207c4400868d1fae199c1ac83e906620a044bb43e9806207c44008b9b0fb61ea42e0868d076a1f5a1acc03103e2200434681eb076a0e62001c0030d22000431e803103e2012c35285a70fb61ea42e08383071a0d640f583e903f207fc56b889d14f50fae34883b511790fa60008b6d058623fc3dc82cb18ea0f4e472891e86b3285c63a8a8c8007000431e803103e20f4c0f5800303f207fc31e868d1736012c3ed85a70f5221242e08a7b071a27c2001c64906b22ebc161800287af252c19888d287a700c40f889d511a2145c5ec83d18d1a1c8a1e3c2c30f710f0e1c18e5087332ea42ab855911750dc628b86df069e06dc2d18111096e0f0a090c5b90241015e26b805685f72ddc35842cd8d8e1ae42b785a309721e6c00c84b721d1046e166811a821301dc08442ed8c5e2cc2175c6370bc902a605488e085972f2484142818ab21c120ecc2ed0fa9065616587f081a725cc72d4085856615b2031c0630df900c6000831b00620f5c0d586a117361f6c3f087a920ea1bac4848085159e2eec1f480d31b2a42141c181950442148c5fb90a904620ab41148659050212642168d67084617b420d419597361f6c3d48d950b4e24243ec8fc50fc21bac3c090750d1a0f1c40c8bf70da6076418a89bd12fe28ba069c031010a0fa40008acf0d1a1a841108ad70f2a2aca042c1ab006200041ed81951776021406942e3925608263708a4a81fb144c580408580020b6416d838b0109034e4848b9b0fc61c443ec8fc50fc21bac3ed90750f521a34485881901fa169c6ca90850da642a46818bf703b208a414883150c9619643f98a2511c62134069873a81fb242c5cd87db0d0a0f4410483710dc2297407e8a3e84131a3415c82eb165506b617a8576832b00045dd83d3035624245cd87d91f8a1f8437587db20ea1ea434681ad041206542d38d950da62fdc0ec831501160bea0d6c6df17361f6c83a868d032a169c5988d030c4a071c2ae84250f5d065650b8dcd16561b8415c4031863600c40d58aae806306b40008031159e0b8a018c1ad17361f8c3cc87d91f8a1f8437583d704a606ac25182e302da2eec7448909103200c41748703140d00c63468a5910be2174371803123221dfc15782b5032a444a171cbbb035618e4171844b124d0b8e0d582e2835b06b400083e907a60e621f4c6df035607344848b30873306ac5cd87db0d0a20244868bbb145a242423f41ad80020f4c31c86df073218e40d58bbb035a236c6c788ec835b112c0d68b9b0fb61b7c583857b0fc61c443ec8fc50fc21bac83a852b107a2cc48549063209e06ec32c8b9f055e0ad40d1804f093a1d920d6c68d035907ae0f58dfa87cf155c1c690d30f29) (ReplayFast.packedGroup 6 0x2a443d2892902e1017655b8037002e07c402e864302062a443d281710566099202ec001156e00dc35f805d0f4a01f488680f280fb1b7430a87de80bb010407986dd06222f4c0a38034808314bc00e403783ca03e40208a930c8e00dc07982f10f4900de74e801702ea1bec35c81e50082025c3238a93231a0c2c02e867d0cfe19c406b9005006e20cc15b8065169a08fc0ac88cf0dfe0dfa02ec01700820794323809702ea0c2c74e86fb00ba2a4c07c807d0186030421b83fb024a082434e878e80fb005c02081e502ea0c2c0c8818b1d3a191c03e8571012605545bd407d8df61ae40e28355169a0a0412e807c8317025c29f818a83233a740ba8017033e19cc34084dd0636079402080171ee21ae40c8419f8a823d4c2bb417582ea07940208a9301f203cc00e87a482eb03e43618175003a0f4434a819f042a0cdc0dc814116fe44120dcc01703ca010404b818a8147095444a80a282eb005c0f28041152603e4361824713561a3474486a30fb61d140ba817d033f079400b8bb9008105f60be8a3a82eb1ae43238175220a08c40a08833169a15c2020c0f9002e067c00f80410a5e363c61341058d7e0a4c83140f98372092c08281e50dba005c1f086b9093626342958769008203e4188835d07b60a641868c268533169c35f86bd057e0a6434b820f151619b43da87a30f521f2484285bb0cb207dc271876086bb1b7430d86b6837306e4125c3110d5e00020dcc1e50372005c2198a930f4a025c3238c570032109454885a704962f2a0f2c1e506da277455b86b906ba1b7476384a315861afc74e8695062200040248a8f0d5e136c83a871f1a8220da1b6c30d06bb2b14297801d07d6128a178cae51521091e576855116450856520855114bd067e4c98551136104fe0cf813f1455067e2a88c7e80bb067c14f805c833f30443a3883282e31bd451b4105935a15444c740f9935e15444c8404192b215444af40178082005c1b68003020a3ca435c890b157e10cc0cf83bb07d1005e4858643002e041479486b917a5005e02088d902e20cdc47580f91e523a74831855d1cbe085400b888f0355085610a8f291216010446c8171066e23ac32180f920c6157472f8da31d3a2e642ed83eb018f223c21c80c6842b3ca4485804111b205c419b88eb066a1a541ce83b1167e0ed40cf41718082236434a86d301f3010446c81710ff901061788105081e0bc408286bf00820db418d81f10d1a3f5c2d38abe80831a74178810512163ca432180f9212e16b420682ad0566067c68586e908aa0d740fd821522aa091c6728b630081103e47781db157d103635f90a885e3400c206836d05e2184c00042f19e521ae448582f10866067a178c2f111dd103679486b91216190c5e9440980d61f9a11fc0a3047e1502203c61500010fee4b780a287e71a5419b853887cf1a541f343f1a12e17821a0c52b0add0496672851f02490b8e1a0830b05c50fb631d896c87d708040d543e98c7e25b21f3c199066e2dfa0b8c7dd02e1077e19b81df19410f966c982df1b650f7e25e895287af147400041d3978e13e427f84d903a5093600f824c826301d403d846e825f04bc0988cee87a327cc2a88a0c85cb0b9400043bb904a15ca1dcc38d0bd10ea63448ec8874b0e9c5f84397872e1df432b439788ee11243e0438f93820e5a140c1a70501086e28b821a84f319cc13c4389a2f213e21c2cf0709023c3a05cc0b91165040630c810086fb43f42ec435986ba0d6443d437b8b26059a1afc09522c10a1630a900281271de41af8285068e024a1aec6450b6207ec2ed43598cfa1fe444141b98d7210ca0bcc1b902f10d4623f87c6860716a45d143018c76316c4b642978dba0a5c1b142ff8706084a171c3bb0d3a17d215ecaf10aa22ca20cec5e9033a2f2a049c0930189067e0cf898b0ab2230a15cc2f316ae414c6268303017e047a14bc3b9052d0a16142828903c20dea12ec2ff04ba0d7c673818505090a8e1d484fc852f3c7c8774281996201f213cc67d0d0214da131c3fb0da5092e24c885884131c2c1ef847083cb0a5c4be898a833f15442614179a11a118203cc07900ea0a1201bc2a319ce0c0200ec003006e00c40bc819f0dbe44544e08279003906ee0e686df0d7227040c6419f806e00c40bc81ff03f207c4001819f1bfe0f44004419f8d42088401b803103e21aa43ed87a9210a1e1456b83e7156505e601b8031000616e40bc8c5f039a233c36f9115013a0e24125417981de1a8401b8003003e067c28081bb178e05e20ddc003003e1a842dc88010fd632740ef868d03ca0cb45618dfa833f000c00f86a1006e16e440080ef006207c469186a90cc6169c3ed87a90b820e0c0cf8bc102f1067e35487db0006007c2dc880115860ae46fd82bd0caa19944c140378d42000c01b81f3000206ec11081f3000206ec0cf41f3812e44520ddcdff14d9067e32380010a46067c20787010d9a2fac5a6835b106646847a1419f8c8e31a47c1819f0d9900de0018001006e013e25c8c790aba340a01bc001006e14040d98262806f16e4674800317361f6c3d48001009e2b3c34681f1210a00dc4ce404f8b7233a4001801f17361f6c15e804f179a06ec32a8a4a83771544580404f80020f6c2238b9b0fb61f643f086eb0fc61c447e2907505022674229838f070a1a3438e90a90412)) (q (ReplayFast.packedGroup 6 0x15e6e68bcd07d6355a010c1a100ae0084045863300b32e6c3ec8fc50fc21bac35082210a02418c32c855d09322ed202bc501178e3732010c50100ae008428086a104420f8c25c8059107a190c1d190970315016602c868d000618c42d382471fad0166350822107c612e428089cc8043140401040579b9a00865ed80008027015c28080130d7e0472009c01300b2004c361802101a6153c28a8889111a0722069c01300ae248c2a6890503d60dda02cc0f5154900fe45481c8804324ac2a78af8802700041ed8501178e004c38480211256156456b40218d860fbc48a888511020722009c501178e015c35c80d3007e0084009802909ba01641ba85ad11322e9432289d504520e6202cc6b90972190c84b805903d2272485d403f81a6015c280815d0fa612e421c8643212e01ec02c81e9007e42ec0168b9903f62fea0aec501178e07bc0ae861106e9057650b815d0b5a0dd2069c0570a022f1c1d18031142e17442e580d302ba07be408855b10e1057642b8bcd0731034e1d184dd076e05840ae8d030aba034c5da405780ae14045e3801680af340c2be8af30522005c280805703de0a4c50481ab03f6080c59c429380ae208400b86bf0a02169c67881f10ad1015e148857d002e140454980970c8e015c57e8e1d07862c02148cbc50afa265c148801f034e1d1458081990a5e27da148c57d15e50a167408d4b025a3b12140c18d085a003213cc20105a909966ff8c0a84bf1a1c3f4425d94fa13fa123c1f1063507263178b9b0d1a0efc40c87e1183a2e2c68182910ab61bac0e48658847f0cdc887418f959e287427f82d3031d05c6894817084531a441da4215819e303a109c3a706b102a636f80a8842316d4270420998c603ba0f7c877002d07963178a8e81c71b7c30b40b5816a038a0ecc681075d03c635c80f083a31fbc21040a9815a02a20e4c0db08f610220dccb27141903e619b80f8836b0eb400441a7836a297c0d3804114b1069e0da8a5f034e1ce44af41b58496296c188830d138a087408f41a780020fac52f8615001d067e39f87a6833b097c496419b874601620c8c5a70425062e239842d03d1034e0698b5c82fb009c16841759a8e1ccc2f3417183960c9202ec64700b905be197875281f308d407c81ee82ab145c624413f90c21eea09bc1b7095504d62a090408267090c1a18328824b18bc108411f841e010a08dc52f11b5036669b82271e8d024e049830d13d603646618093062203de10e804281e7101c06540d98496024e0498ae300822ba2049cae901260fac4c540d7861e1a6c000831b0582092c14282b88127035c5748017012618ec40c40d78126035c1878ae7002e095c57186210b2630f4180409384a6024a06bc9eb002e092c188859319860874601830081270cc41968c41123101f60cd829480df3d646b582291de901a62ef8592808f454400e8a088087035c0218f0b024a1054788404380d2011c021806f1d62024c5f981c700fa33fc06c8f171c22004c094811f1cb903665f9809300de3ac4021804700d2071c03e86df13823fa413e8cf280fb1fd45b590ba80d3010c216806f1d62024c02381d1034e01f2023c0d91e0e11e4029804300de3ac45f9816d030a384475080f701e633fc09481371cba3c340d38069008e076486f8279052e13f4291404799fe03545f9804706aa2d347818b4f1df23d1467985d104e5011e0238093023501a6021806f1d6238440798cff026e3c340498bf30b2e1b340348f05008e046e3e6846b17ea33ca034c04300de3ac40c28ea11c2203cc67f81371e1a163c78785970af601a47848531072d01a65f9806f1d62010c36680f319fe035470881851d4203dc0b680d91e0e11e4029846304ee0e3c77c8cf3169e01a2079c42d00850366021842d1c2233fc0378eb10252397465d802901b232fc78940d980de3ac467f81291cba069c09b8f0d21be32ec00083ff008601d404983cf0236227c7a2407d85423972034c3531e05010e04980691e0a010c67f8f110002102c03e406980d2035e67f8e1100de3ac40948e5d034e40d486f40699b663c440498069082e100c78683911e0d01be0798cb100de33fc0498e11026a3c345a38ee11e0a3a84708816f22823c3c09283db08261004785838501b2160c06b842d1b650496049806881e739740938e1081af115c721803a81272ff4789407d9e1a04dc708406f8266384202ec5a7012e216424c819c806f425c0004017802e1ce401b401780ba2b140008017006e01bc5869097048e24a415e406f806e0fb43e39075036a0af202ec05d00de01f42ab8aac80fb2b44037c5510aa62a7202ec311061a005c02e86b917a6190c01b80010d5e01bc0798a0b01ae0acc0fa872e80df017435c8bd30c8600dc49489ab057e017435c8bd30c86049200bc05d0d72005c01b825302aa2f4c09f801f0c8601f40be800106220c34357806f0ae61e9c3b58a8b012504fe5f1813e82ab00dc1298017003e0852092c017006e094c00f817d01e608d436e80f9066a0d8c1b081c9227e2d1479a40f98d7e1b0c18f83c90e92198c39340f39642154457540d7964a15445774093947a154452d407d802e00dc129801f147e154452e406f937e15444e2405d806e094c02e831b00fa024c079801d00de1e92049c31117a619ec16a407d956e00dc00b86430206) (ReplayFast.packedGroup 6 0x1a3400e80f3000e1a8c1378a090fb23f14831409b9612026c198808a8137026c68d88ca81e70e845e040e79a2e3ad40968e6281af1fb401840d593e2234c1e2894a814f1a040c5406d97da291a01fc3110496087401f40538a3a127a001c0030dba0c34188824b002627d401fc11f0195008615f80f880072bec020802100062bec5cd87d91f8a1a34369833715f62e6c3f086eb007e0fb406a81a100020c2c0294003804200fc57d800300da007c52a8bcd12b901b657d8b9b0fc21bac01f80030dbe073417683ed134d00fe1f58afa80432bec00180210dbe07341768b1a804300845288003003e2c4457d868d0d4a1f843ec86eb1f8a2bec3468003163618bc17483bf0da619648318ab9055a0cd424c855d02ad008657d852f01e5003e0e28e0e8007000c125800f000600040538311093e1b74280851b0a3a005c12f879d004224cc58987cf2075008631b86870d260082007c003001e0c34500824b025e2c62001c00315f5003e000803f0006003c30a8afa807f000c0538001007e26a405c80bb15c21a24180403f8002185407340038006029c01f90b1103100fe01f8003008201b4000909701ad01b601f82590a5207ac000403f800600fc0368a70807f00fc0538818807f000c05386bf0d1a12d431d897a800714bc1f5803f00062944079cd8f1401012e0258a7103d6069201fc1c9014e00041ed80f3114e24c401f8b1a81e70fac00087ef014e42c440c80d7212e24043ac40d7a16244340d040d594062f344a640a783d2035c07e80f30662268c0838b1d0d762e6c3ec8fc5014e00c43238fe516222bd483140a781e60cc406b81e9134607e40ff8107163a2e6c3ec8fc50fc21bac3ed90750f0a1b0407e8b1b05c62804000868d114e1fbc36183bf0da6196483182af056a0cd419e847b01aa2e4c05382310d5a2e743338657000e28242758a7b15b907a607e8bbb03d2041c58f80fd05c6281434a82c303e207be84287a1032907a607e81c985c6000a083cbe301fb03cc19780fd14ae0c3407b824b0612270a07ec0f3065e035c07e8a5081e7035c49880f301fa24da079c30d01ee092c46b820f1265035e06b810707d608040e4832f01e624da0e4c0f314ad041e08388c1065e2572083c32d066223a206bc0d7020e24d2097c20f01ed041e08380d70662269a083c0d705860fac13c8311163d035e06b82e501ae07a416186c1020e2c34297812f1409041e161810681af07a416186c103de072406b87931181035e19889a901ae03dc107894c83df07bc198824b135107be125893683d30fac0f48bcd118107a619889948393269419889328343269c0ed89a4832b1efc3fe8e9b17ed02a619280a90471045e4f082188193395406440b3816602dc2bb41158abe069a083c31104f1032e06d849f11260004188851d061a2ec457f89fb01ee0834105819503e20894065861508220ffc20b840b160a34bc6958cb71a5207dc25084af06d6045c08a8106832b036c188819517c229220cac0db00020c344fd8695093e146c56a851d15fe0c4419b8b0b107e266c59b85e31609036e5858b0d01b62c141f58bcd1335036e0208b0c80fb036c23d807c80db2f34546405180da01420a5c06d039101ae036806a825301b43b2410780da421a06ac06d0e0d020e036877080fb01b48894053834207a42d681ab0c2208448ab8f73042e001c7c1837d0c222d4469a84050ba63dfc0298f79091e0fc2029c0d508f2184402983db0bbe40cc1b787632166431c8688083059206540a582f700ee3ccc7b0807d1d51020e1d38611187616b434e8bff020e20b410380750a56372c2178b6501060852083c1071cea04a471641e98c2206842d685ff0086001c7c183f50802175469a862d0d521f8437582270cb506863088f8a82e712040b9405998aa01620c9c64515260eaa0c7c55f13ed062e085888281ef0c4412580f682e73e9423d8f9e80bf365c0e686df0002017c25f84b703962e141b2415d8a56228c0ae815522a1057629588a302ba05542b7415d82ba0514753830b069e3aac19b89fe82bb05140b68e9915921b7c8b340b9986a0e940ae8e4d0fde218c415881b115621fc05c880482bb0e9c4e7412f95161ed43c090750ffe42da039c269075218a43758e1680e318bc3ab406d825e01b4352868d025d01b629787db00e204bc00e88b1025e0fac0364071a0ea2e7a036c7db20ea01cc0388b9d025e00743ed8737116220a431d812f035607c4036807104cd04e61eb849e825f228436e831104960c340098897023e20ea08ec281048205ca07ec52f000503d61a3834881bf00b4534849680af037c097805681a7448c1b3408b933e00744cc406f854a31bc0374059a34231bc1414057998e04e472c405180a246fa010c7f70eae216a009c79f18de0d82003c0130a021a8402b80590116008453a88f707d609c412d8635000d00862808057004206ac0fe820509f22edc43688828043022c0098c4300ae016404580d3039a000401081c701ea064c01885010dbe1b040fc825d07162d2a07ac1eb14f20b2c1e3803081a71b7c176408b80ae14040008059160e0e9c27b84d909ae06ac44e888e80b3004c38d8059000203f402b8b9b0fb61ea444e86c1003a140418d818f04ba24ac0fc8331133901662d38631003a0b0480940579b9a015c41e863100b1))) (q (q (ReplayFast.packedGroup 6 0x68c2b287e10dd619643ed90750f1a01443bd84b1009601c40a08ff280ef232435383d280e310a47e786670c49012e3468dfb17361f647e287db0d0a2db406e86d320c6159435383190346014419940478dbe190c48b83a3046e12e404c8f170b4202b40bc4005835607c400086df17361f8439680470c863f9448b8005045e012a023c6bf0d8606ac0fe80d3000201c453d8517000e393440b8047101901c61cc8bcd142d013e1f5801a8083006c1f580412092065a020c04f000100c600d803103562ebc2e785d30dbe41245cd87d91f8a1f8437580010e72201c464830705da19648318241093215741b4841c80632ecc00dc001010e01fc038801b003a00c4411804100ee311a020c041003a20044b4881880ef001c038807f003a006c01882f300ee15748d781b1059619347c9868b0ebe1a8c5c987d9066a1bba03bc071003601fc00e803105e601dc5d082cb11fe05a203bc07700e2006c03f801d0062208c1798801010e0104221843f0182058c05a8fc91031021e038801b00821a84297808b0662249a03fc01b00e2010400083db00fe246c53b8aeb110e052a03fc04100fe25045e688c480ff01042ac89990662206431a8b0680e3021c03f86bb00e22e6c3ec8fc50fc21bac3ed90750d1a006c02086a120c618bc0ed86590da6157424c83350fde000436f82ed07ee2d2c63d81c7039e00c489582d301ae07fc5c980a9046209d45ce8baf078220bc0b283bd067208ca03fc01b00e200045cd87db012a01fc484857b17361f647e287e10dd61a34020852b0136217483183bf0cb21b4c15a82af08f6068c094409b92120f6c5cd87d91f8a010411f811b00820cbc2258879029502565cd87db0c8e2ebc03fc00300821a144938a470c5e2d7a038c07f17361f647e280710386000a038c04117361f647e287e10dd61f6c83a868d0d0a464483183bf0c5e1964369810501e215742b182b5093201c419a862f04a602542128b9d0c4a08c418a81dd1726217442040958c8e04c42378541012a01b4218407f97361f647e287e10dd61f6c83a868d00360104456862f1272418c1df86590da6068c15a82af08f601ac19a877b00fe000468083db09622e4c1188fd9025101fe5cd87d91f8a418c1df82af008222b434686d303461f84375865900fa052415a806b0ef611ec16e833f0896026c258401b80822c1c00d805700fe2e6c3ec8fc50fc21bac3468041077e18bc32c90630da60ab424c855d066a055c01881ff01e2069c1228a0881e30104079407f803601fc043c041160d01fe1898b9b0fb23f143f086eb0d1a015c02083bf0c5e196483186d3055a12646c7855d066a055c2978d0105d2279200dc04101e2006c03f82b3133101fe07a831317361f647e2868d19d2010438683bf010e2c8403f857f103103d602083bf0a5e283a00dc04101e233a407a852f00360cdc1df8a0e80372e6c3ec8fc5003640dc280855d02d631e207ac6df039a010417682b3136503c602080f101ea007c4b040f5808203c400f8bcd14c103c636f81cd00820bb458340d3840a06aa047cbc1000501be2a0800280c71ca4001404581e2011416c40618006157c4cb405b8c7a0f5200ac05b0d920054144842d00b61b2400a8283225a018a00ac6c900b6347c35d806122c201bc00a8e3880c30adc04b842d056210b403086e5011e41ac31181270d9d023e35c80030f6646640b3406f8d921aec8b0907b0311016e02d82411679016e01a90d50032016c1ab911a80b71ae402d8441091e059a02dc6b90d76025c4198e1b09a1015e00086df00ae24bc4e4864500b60a6c62b819280b7080402bc057085a445202bc1f300b600c402b405b81f603f436f859080af04040008053039a03ec095805b00ae0dc436f8111029e07cc0eb8b09050a2b641c68ab480af03ec0958101036e00040e6814f1b2e015c047806f01a603d202bc10101f60734095805b03ae015a07ac579018a0a9c0dd826081a704ac0e6805b0dbe030c1e786072102034c08b406f8002040407d805301fa016c09581f30dbe086c0378491083a0c2c49d869f05860dca037c1cd01f6023c0958101036e365c2bc80f501f604ac080814f037601ba02bc58d00ad040600080fb039a04ac02d81d701d2003207ed0f1025503ee000805303e60adc07d866f0cee040407e806118f203a41fc90fd0c05018635c850300c103f60e682cd0bb903ee7f2827d2229038e00e8000816b135436f800115b6054428b8e7d016a14b40e380e2816b00ac05780b4802313fc2b484f903a600444f1874a81f30cc443e40f3800e2abc253812481370f6c000406d83f22782023c3a717b23a4c2a68002803b007428d849e803b14bc0f580f9003a026c07980fb14ea011c03689f881f7218c07d81fd040a06d207cc1eb01f2026c07980030a5e0c8458140f994ca0e941d084fd09b2133427f85010a5e026c0798003008e134404b80f9160627fc47d8b09149a267c343832d07e503e600e86a90fb61f8c3c6879915fa15247e6908f0b11026e079809b01f20e840818bdd1c3a025c00f40f994ca026e0f580f30a5e03e4321809b003a1a340038a0917cd026e07c86470c8618b4079852f200245445848687013603f428081b281fb1d5c3ce87fb22de40ec49640f981f203cc1d0915b09fa302c5dd839f03c2076207cc0b90a5e) (ReplayFast.packedGroup 6 0x3fc03840af8486030c16180af02e100de3f782c30c8e025c1478db9023230b400084b30976074401b80c511ea0a74419403782a606bc47e8570801b038432280b70002039c1438213017a03c4141823101c2191407d8a9300ae003401b80db001216a405d859301d2189c04a80ad00d61e5c344816e81e302f400080e10c8a039c143821301f602dc02b80bb1526003415680371fde03a404a80ad00d6196c344835081d300240a784291c7d02f6070864507b902de07080b7040203a205bc0db001216a405b80e10002084c549855d024a03c43c88175041e02a418580bc81d3000407086450dbe03a433b8fe481d3191417e83450bb5039e10080e18c3200342c98e4a801714bc00580e100be011a070c2c30002002c1ee862d0f8a03840048047039a31e409083270aba062419587b9066a09dc118812f0ce60d3406d85a90c4e1e5c3ff86d881c3001400580e10176021c12b800881c30b0c0e6812103120cac13982d880170024005811b015600140b680bb0123095c025400b82da04140b6800d0142002a046c00101721922029c0c700960664060400d827e000402980c90002014c0878047039a023488a842d030e00040748cb1001902360e686df222a039c07090ad016202bc0c3813700ae07340c386df222a039c07090ad06ce05647f28091011a02c40d88d971b3a0bbc173853b0d06055c5aa811282af2e6432440e7839a061c02b911502ae32c42168dfd01ce0be45c3832305de1c62073d11502ae04e4073852f00ae1b7c49d86e700620272073c1cd030e44540ab8139196210b402b8d971122072c0734159936a06fa0abc1cd222a10b424a8057039a1b7c1b282bb030e06c4845829f222a32c46cb8b8506ca139c073c00901ce03040a8c235009504fe000813f00020e2c00e88a50f76055433c86da829f14ac220414b8a5605a2001c543000504c62a28002825f151c001412b886e000a094c15f0005049e21d8002824b15ac001412382c2000a090c15b0005047e26d8002823b1374001411b8d72000a008c8f7002102e617d80b88203157c7e280ff062e1b5a039c55700e503ee5d7800281c70b9406d40d585ca001205dc0e30176040426a80d50f760002071c0e3017702ec002811b01f502ee004811d03ea02ec043855900f902ee07d80d501761ae41fb411d81761ae407d80d5210a1ea43e383ed023a15641fb8086823b0fdc03e411b81aa038c5d980ba81ab03540718016822f01fc19b806082130424023411382b2000a002c005161104460028320821300140ae40b9800a02e2083c00503710416002819c820700141ef4101800a0c1207ec0050241029600280a48177001405d4025800a009207dc005022503d6002896681e7001413640f1800a143a06ec0052111035e002900c81ab00147ed40d3800a212a064c00515b1031e00289fe8183001452640b5800a2c0a056c005155102a600289e6813700144c24099800a2ad204ac00512250226002893e810f0014465407f800a27ca03ec005132501de00289b080e30014506406b800a28ca033c005139501860028a4080a30014433404f800a2192026c00511e5012e002899e808f00144964041800a237a01cc005124100de0028037152608ea01bc0051ce100c6002812321262c2200dc20f180500260028b0e800f205400140058a5e006c002800103560e9c06981fd04120022002c01b07d6006c018852f000a00dc34686a50fb61e1400081ab000e07f410480390082007c1e98047070620b4379817d0005011e0d5801f212e3a5c0fe80070c221a84161801f17c2148c12780c91f3237447228f551f52113c0bf82b31175010601c801b0a5e00c400280370d4200040d580070c222db46068523023900e600d8031000a00040039097002e09aa01bc00117361f647e2868d000a00dc00d80310a5e06ac5e686d320c60cd403090db02fa18446178b93111e2e441e68088806f00c4002801b17362f343f086eb0072069c174803712ad00e65cd87e10dd62f3400280310a5e006c6c7894f00020ba484b8978806314bc0028017006200e40278831173607543ec828d1f8a2f344b1823f12a100e600d83eb0e72076c4ce403180360fac018852f000a006c00f80390412011c39c8041135d011e104801f03b601045e689ac80831aec00081ab01a644241d18003093605f4063403997361f8437580390e72260c17489ae80732e6c3f086eb03b62f341c389ac806314bc00280170d0a024c5cd87db0fc21e04027801f01aa22bc3ab806715160f4a002c01b0356013c026804b175e173c2e985c9008200c435c868d000a00040698047209237ec74b81fd17361f647e286a1000e01441c5830b05a60c1c22a869f0072150c2ae9062807301c40bb817f1b52374412083570b2a01ac01c4071801639140bd8e0704820d5c2ca8c6100d7042420e40519b9605fc716404d80362294000404b8d1a006c020804f000a00040698047209237ec0258331179a24aa025c0030d1a006c020804f000a00040698047209237ec0d581fd00960efc03b404b8d1a37ec0f8800107b61b7c5cd87d91f8a1f84375872d0fb641d43c6857b056a0abc03b86d320c619642b28b4b03460b4c025822d009a01ac03e877b0e6a12c421480711fb218942d587c280972e6c3ec8fc50d1a37ec03b90630da6)) (q (ReplayFast.packedGroup 6 0x2c000801d0209008606b8341029636840a280c080370b6404781f105fd004600b80ef0016000400e80b9014a0014343864900362b3c50e801105a601143398bdf054613f41c4835b047a0fd40108bfd0c0d005e0058001003a02e40528009001a0014343806d002e006c6ff8acf072628741328c0d014e07c4169810d0706050408980d7005e026200dc0bb008e03042fd80c6802f002c05c8009000a0b0c5dd81f10f8a07ba006c00b0002002400d8155002e1b7c00587c5000202e400280510456034c00681e48037000405c801d0db6145c33c84f8802f002c000801d07ba023400587ef02a900362d386870f5212b46188d94801714bc00d80c7066e003418987c50016009400b80790fee1a240644021831a233c04e400b8012002c015400f817e40b2005c00f0036005c00080790a460884010832d046a00b400290970b2631ac005402d865a0aa2015c00f00360c4c006802d0a4608840188037005644d438a913f1de23c8c1118f56806f0884291801b0626003406882ab053e14bc01b80f3046a0acc795403786263cdc7c68235020500c6007800d0a46006c016801700020934015859317fa19441e78b8f0c220244002402d801a1bdc12690fd00570034291822102a23cea007c009001a005c007804b04ae00ac0328004801f006c006807d07ce003a015c00d003601e4344804b01320cb411a82b300e5006e060800d0096006c0008007001a03243448079006200ac0029097056600b43b78046805b01e43e3865d094e0262015c009002e095a00dc009002e008400d825700090086006804a8037001c00680c90d1200840238bbb0096006c04c4021800200340329097006201da00dc1f10109005e00680170036000405d852f0012001c25c8c790aba1f1436887fb0e8a014a00dc0bb000e1af4006807b0012006c2ab809b004214bc054401b801202ec003807b0d7a003403e8021001f14bc03f400d8a5e00340f88201000a003c03f869500120ecc2f18231066a2e4c08b400f818e003c0068201000a07c434a83370bc60022007c0c7001a080400281f1001e006c0358695058607bc004401b801a07c4100800500b61e840638695018200241618194801b003c00682e5000a006c0548bbb00ce002403f838d0aae0ee433584a7065e01c402b8040803700340158bbb005a015c17280050036003c03c803700120e3434a8263066e030201bc0bb012a17ec035402d80ae02ec00d8079007217ec5dd806080570324015800f013100ae006802b001e2eec3fd87c700f2196411f80aa80570b94002822101d9003600680db0d26031c00b801b001e094c03c85b70b022eec03581a703be160419d833d0b6e0ba4253813d04a21f246d2901d0cd206f40e087410ac2465404183328037003c3448661167602b410082e5012e0c6c06d8093027a01fa007c647001e1a2459d820105ca0c6c06d80590b26006c03f400f815e003c212805d00da0134027803700ea00ac54a8029023e017a015c03700ea017403680af009e0134004800f084a02ec000807903e20804002808907b20e0c1ca802b0b7e00b43d3811d1f8a01bc1d9855d0a5e0ff436b831500cd0226100800503e2002424c8bc2806f0024057800f084a01b43239161006e07c4100849917860012027c64703fe0d7a026c00f084a01743238001009a0fdc25c8caf037e1ecc216846e809b002405881f104020014007842b015e017405d864700f216f484287cb07661ffc3d387a9016a1f1c32d82b50112157c08080ff0dae013402781430ea205246274089834e0cbc04440b180120c6c057805d0c8e02c405980050e2e02d611f8115224d02ce17280db01ae083c0ba40b18082019c038818100fd02be007842500da191c00083dd016200241618bbb03fe080400280af16860cac0988335046207b2057c7ef0252048c016839507b202bc4b7400f801e2eec100800503e200cc004400f80ba02ec03c800f0012030419787530c9e1e5c00287b701c5003e02e804d0012003c020831b03e208040198004801f0cdc2db869501b6003c06a40b1816e2eea02ec0091526017400240ab834e129c03540a381b601dc0d38071020e0cdc15f82e1033e31ca032c0010156019484b842d06f5025e172800c80f701842ab806a80f318bc00440658972066a02fc43d025d01562ae8062806f191c237403181ba002406d82c30f25009e16187b9004e01548dd402b83220022013c027059e078c0f081af2375007e85b80088017036c1818008800f00ac161902b000e00dc018801f00be002c63c8065016204ea015c02b07ba00c40038c5e80631b2c003803080cb0b0c17a8b54806f1aec7f2802b803e001e02b8006801f1b4c83b864a800f00dc09080070c8e025c3b4806500f2003a003c0370242001c05e812f0166028a003c0b5066a00dc09081330a6a3a1c5de800501fa0024212807b1caa46647be81cb01b6049c246802b000e19cc33e80df1e5e183205acbbd000a03f4004803702420c9c340812f000600ac212855d1ede036a01bc037016a002485c809881471a0408f811d0216037a015c1331d0e04bc0018e5523324494246802b0b663d3c0d6400f812e003c0908571026614d405180c5025602f60908130816f2f8418582c303e208040028009210a0ecc3d387a10462065419586950282) (q (ReplayFast.packedGroup 5 0x177c10f8043001239dc7c584171a6e04b40018f631d860d4c06c4007800a001c14e80e5063a171402182ab01b1001e0028003017e437c73486dd06c60c740a64003800a002c19a86dd06c60d84075852f001a001c001800f031e004414f8f8880230014005824b0dba0cd41b1852f001a0d8407580070006003c0c78f89091e194a007c0050a5e00fa001c0050236092c00683790dba000424f852f1442004c19a836106c603ac007816d0d9a0b5c34086750006202c0c28615082e102c20882db049207c413d82bb168a0a2c00a803d0346004200ac00504960034212852f13f2001436e803305d62842008c005049600341bc86dd0a5e2884009833507ca00f40b980f700460b7c0678e6b01061bc401d400f800a1b7419a836106c603ac005827f05760b6c00286dd066a0d8408d827b17a5003600286dd066a0d8400c800d00161b341b1827f01d60aec13d82da801b001436e833506c20d8c075800b001a030c0e8800f038a004416b8681058e04d2008c00b001a003c09880050016003400786dd0a5e0cd41b0829f049603dc7c480cb041e063a006c0050dba0cd41b181c5049614bc040800106c203ac062800d0796012415d400d800a1b7419a836306c203ac15d8005049614bc0408001093e012416b8675019a102c405400b82720012004c49f0009001e0078254800b14bc00580010172001400e80090d3e0054003800d002202945dd82c301b607c40108fc50ee6007a006c0010016002434f8015000e02e400b801b1046003435d87b911fe209c1cd40218f4e2f9200dc01705b10036004800b000202e407080010016002434f8015000e009405c801d01ea1f140028687008e00ac00680a2802f002c000801d01720054004869f000e0b0c162808113c61a0456d80470056005c07a80bb0f8a001434381e7011e140406b808b01f2028a00bc04700163a5c010808e800f002c05c801d000e2b3c1c98a1d05a6011200ac00b00121a7c00080b900520e0416384d9108a005c00a839a802f002c000801d01720294002800901b6169442281f109b20b1c014869f0176005c023809f065e030200bc6bb07350046005801d0172001434380a5008e02ec008801700c60504060832f0eaa1d0c88280c6802f011c05d855d01820cbc3aa880f018d0046005814b02120302006c1bd0176002c3aa875d1f8a1c840c181410182044406380550e190026006800b000202e400e80170702004400380a10012035c1a08027020a00146d781f5009500260008011000e005c005801d0172001400485a7014a00b402580bb0586002c198801a805b001c05d800b0172001412b80868057) (ReplayFast.packedGroup 1 0x283110a5e0b6c002800700021b740a3803517c20d2c0d480e520321612000c0010012032a000c0050002000c3098f60801300040348bb1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31105 : (runProg 6 (evenMask 217) (s31105,get4 s31105 0) p31105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h43 h52 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31105 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z908 90),Z5482,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1853,(R Z6444 u52 52),Z1853,Z1853⟩,⟨Z2659,(R Z7075 u74 74),Z2659,Z2659⟩⟩,⟨⟨Z265,(R (R Z4553 u43 43) u107 107),Z265,Z265⟩,⟨(R Z1123 u94 94),(R (R Z5673 u43 43) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),Z6724,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z7271 u55 55),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4998 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1389,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1389,Z1389⟩,⟨Z2242,Z6810,Z2242,Z2242⟩,⟨Z3385,(R Z7586 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z675,Z5263,Z675,Z675⟩,⟨Z1706,(R Z6108 u74 74),Z1706,Z1706⟩,⟨Z2461,(R Z6894 u74 74),Z2461,Z2461⟩,⟨Z3696,(R Z7763 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4210,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z5528 u117 117),Z969,Z969⟩,⟨Z1869,Z6508,Z1869,Z1869⟩,⟨Z2729,(R (R Z7126 u52 52) u74 74),Z2729,Z2729⟩⟩,⟨⟨Z298,(R (R Z4615 u43 43) u107 107),Z298,Z298⟩,⟨(R u71 Z1167 71),Z5710,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2038 56),(R Z6743 u74 74),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3071,(R Z7322 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5019,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1470 u61 61),(R Z5839 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6835,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3456,(R Z7628 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),Z5285,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,Z6192,Z1749,Z1749⟩,⟨(R Z2504 u110 110),Z6929,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3762,(R Z7828 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,Z5549,Z1049,Z1049⟩,⟨(R Z1921 u117 117),Z6572,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2792 62),(R Z7163 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4929,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5733,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2077 u120 120),Z6759,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 Z3192 62),(R (R Z7451 u28 28) u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z599,(R Z5043 u117 117),Z599,Z599⟩,⟨(R u96 Z1580 96),(R Z5960 u74 74),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2342 u110 110),Z6857,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3575,(R Z7692 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5422 u43 43) u107 107),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1765,Z6272,Z1765,Z1765⟩,⟨(R Z2586 u52 52),Z6988,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4400,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1087,(R Z5573 u117 117),Z1087,Z1087⟩,⟨Z1957,(R Z6672 u55 55),Z1957,Z1957⟩,⟨(R u57 Z2935 57),(R Z7225 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4967,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),Z5766,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,Z6782,Z2136,Z2136⟩,⟨Z3319,Z7513,Z3319,Z3319⟩⟩,⟨⟨Z644,Z5229,Z644,Z644⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6024 u52 52),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u63 Z2409 63),(R Z6876 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3635,(R (R Z7739 u28 28) u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),Z5456,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z6356,Z1822,Z1822⟩,⟨Z2629,(R Z7048 u74 74),Z2629,Z2629⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4064,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5489,Z917,Z917⟩,⟨Z1857,(R Z6456 u28 28),Z1857,Z1857⟩,⟨Z2663,(R Z7082 u74 74),Z2663,Z2663⟩⟩,⟨⟨Z270,(R (R Z4589 u43 43) u107 107),Z270,Z270⟩,⟨(R Z1128 u94 94),(R (R Z5678 u43 43) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),(R Z6731 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7285 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z5004,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R (R Z5805 u43 43) u107 107),Z1393,Z1393⟩,⟨Z2256,(R Z6816 u52 52),Z2256,Z2256⟩,⟨Z3415,(R Z7591 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5269,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1724,(R Z6128 u74 74),Z1724,Z1724⟩,⟨(R Z2477 u64 64),(R Z6898 u74 74),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3713,(R (R Z7767 u28 28) u55 55),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4239 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z982 20),Z5534,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1879,Z6524,Z1879,Z1879⟩,⟨(R (R Z2743 u55 55) u61 61),(R (R Z7133 u28 28) u74 74),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4627,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5715,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2047 56),(R (R Z6747 u55 55) u74 74),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7360 u28 28) u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5024 u43 43) u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1497 u94 94),(R Z5848 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2294 u76 76),(R Z6840 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3501,(R Z7633 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z739 71),Z5290,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1753,Z6212,Z1753,Z1753⟩,⟨(R u57 Z2518 57),(R Z6944 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3776,(R Z7838 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4356 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R (R Z5554 u43 43) u107 107),Z1070,Z1070⟩,⟨Z1925,Z6592,Z1925,Z1925⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7170 u52 52) u74 74),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4933 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z5739 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2081 u120 120),(R Z6763 u55 55),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3197 126),Z7479,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z618,Z5211,Z618,Z618⟩,⟨(R u96 Z1585 96),Z5972,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2351 62),(R Z6861 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3596,(R Z7703 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u96 Z798 96),(R Z5427 u117 117),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1791 u43 43),(R Z6292 u55 55),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2593,(R Z6996 u28 28),Z2593,Z2593⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4469,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1100,Z5655,Z1100,Z1100⟩,⟨Z1966,(R Z6696 u52 52),Z1966,Z1966⟩,⟨(R u57 Z2946 57),(R Z7248 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4971,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1369,Z5772,Z1369,Z1369⟩,⟨Z2151,Z6788,Z2151,Z2151⟩,⟨Z3328,(R (R Z7529 u28 28) u52 52),Z3328,Z3328⟩⟩,⟨⟨Z650,Z5248,Z650,Z650⟩,⟨Z1659,Z6044,Z1659,Z1659⟩,⟨(R Z2423 u43 43),(R Z6881 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3649,(R Z7744 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5464 u43 43) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,Z6380,Z1829,Z1829⟩,⟨Z2640,(R Z7055 u74 74),Z2640,Z2640⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4088 u43 43) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R Z5499 u117 117),Z943,Z943⟩,⟨Z1861,Z6472,Z1861,Z1861⟩,⟨Z2695,(R (R Z7097 u28 28) u74 74),Z2695,Z2695⟩⟩,⟨⟨Z288,(R (R Z4598 u43 43) u107 107),Z288,Z288⟩,⟨(R u7 Z1137 7),Z5685,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z6735 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z7294,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z465 u26 26),(R Z5008 u117 117),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5817,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u12 Z2260 12),Z6825,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3437,(R (R Z7595 u28 28) u52 52),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z707 7),(R Z5273 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R Z6148 u74 74),Z1734,Z1734⟩,⟨Z2489,Z6902,Z2489,Z2489⟩,⟨Z3738,Z7799,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4323,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5538 u117 117),Z1023,Z1023⟩,⟨Z1894,(R Z6544 u28 28),Z1894,Z1894⟩,⟨(R u62 Z2777 62),(R Z7152 u74 74),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4679 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1194 20),(R (R Z5720 u43 43) u107 107),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2052,Z6751,Z2052,Z2052⟩,⟨(R Z3118 u122 122),(R Z7413 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u12 Z555 12),Z5030,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u62 Z1520 62),Z5874,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2310,(R Z6844 u28 28),Z2310,Z2310⟩,⟨Z3519,(R Z7647 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),Z5296,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,Z6236,Z1757,Z1757⟩,⟨(R u121 Z2542 121),(R Z6957 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3783,(R Z7846 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),Z5560,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1933,Z6608,Z1933,Z1933⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7194,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4955,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R (R Z5754 u43 43) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),Z6770,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z7491 u28 28),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,Z5217,Z625,Z625⟩,⟨(R u96 Z1639 96),Z5988,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u62 Z2360 62),Z6865,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3608,(R Z7725 u52 52),Z3608,Z3608⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5445 u43 43) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1813 u107 107),(R Z6312 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2602,(R Z7032 u52 52),Z2602,Z2602⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4520 u43 43) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,Z5661,Z1106,Z1106⟩,⟨(R Z1975 u110 110),(R Z6713 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2955 121),(R Z7253 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,(R Z4975 u117 117),Z386,Z386⟩,⟨Z1375,(R Z5784 u117 117),Z1375,Z1375⟩,⟨Z2161,Z6794,Z2161,Z2161⟩,⟨Z3372,(R Z7563 u55 55),Z3372,Z3372⟩⟩,⟨⟨Z654,Z5252,Z654,Z654⟩,⟨(R u65 Z1689 65),Z6060,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u107 107),(R Z6886 u74 74),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3661,(R Z7750 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z864,(R Z5469 u117 117),Z864,Z864⟩,⟨(R Z1844 u52 52),Z6408,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2647,(R Z7061 u74 74),Z2647,Z2647⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4108 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R (R Z5523 u43 43) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1865,(R Z6489 u55 55),Z1865,Z1865⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7105 u52 52) u74 74),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z294,(R (R Z4604 u43 43) u107 107),Z294,Z294⟩,⟨(R u71 Z1158 71),Z5696,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z6739 u74 74),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z7304,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z519 u43 43),Z5014,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1455,Z5823,Z1455,Z1455⟩,⟨Z2280,(R Z6829 u28 28),Z2280,Z2280⟩,⟨Z3446,Z7614,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5279 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z6172,Z1741,Z1741⟩,⟨Z2500,Z6920,Z2500,Z2500⟩,⟨Z3756,(R Z7813 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4334 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,Z5544,Z1038,Z1038⟩,⟨Z1902,(R Z6560 u28 28),Z1902,Z1902⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7156 u52 52) u74 74),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4925,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1222 96),Z5726,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2067,Z6755,Z2067,Z2067⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7445 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z564 12),Z5036,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u63 Z1568 63),Z5934,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2320 u61 61),Z6849,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3530,(R Z7680 u52 52),Z3530,Z3530⟩⟩,⟨⟨Z754,(R Z5308 u117 117),Z754,Z754⟩,⟨Z1761,Z6252,Z1761,Z1761⟩,⟨Z2560,Z6978,Z2560,Z2560⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4392,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5566,Z1079,Z1079⟩,⟨Z1951,Z6644,Z1951,Z1951⟩,⟨(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R Z7200 u52 52),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4959,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5759 u43 43) u107 107),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z6776,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R (R Z3237 u55 55) u61 61) 63),Z7501,(R u63 (R (R Z3237 u55 55) u61 61) 63),(R u63 (R (R Z3237 u55 55) u61 61) 63)⟩⟩,⟨⟨Z632,Z5225,Z632,Z632⟩,⟨(R u96 Z1650 96),Z6008,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u62 Z2367 62),Z6871,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3613,(R (R Z7732 u52 52) u55 55),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R Z5450 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),Z6332,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2610 u122 122),(R Z7042 u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4529,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z5666,Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z6718,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),Z7258,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4993 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1379,Z1379⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z6804 u52 52),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨Z3378,(R Z7568 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z665,(R (R Z5259 u43 43) u107 107),Z665,Z665⟩,⟨(R u65 Z1698 65),Z6084,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6890 u74 74),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3670,(R (R Z7757 u28 28) u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z5475 u43 43) u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1849,Z6424,Z1849,Z1849⟩,⟨Z2655,(R (R Z7066 u52 52) u74 74),Z2655,Z2655⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R Z5484 u117 117),Z909,Z909⟩,⟨Z1854,(R Z6445 u55 55),Z1854,Z1854⟩,⟨Z2660,(R Z7078 u74 74),Z2660,Z2660⟩⟩,⟨⟨Z267,(R (R Z4554 u43 43) u107 107),Z267,Z267⟩,⟨(R Z1124 u94 94),(R (R Z5674 u43 43) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),Z6726,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7273,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z5000,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R (R Z5800 u43 43) u107 107),Z1390,Z1390⟩,⟨Z2253,Z6811,Z2253,Z2253⟩,⟨Z3386,(R Z7588 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z676,(R Z5264 u117 117),Z676,Z676⟩,⟨Z1712,(R Z6112 u74 74),Z1712,Z1712⟩,⟨Z2463,(R Z6895 u74 74),Z2463,Z2463⟩,⟨Z3707,(R (R Z7764 u28 28) u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4218 u43 43) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z971 20),Z5530,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1870,Z6512,Z1870,Z1870⟩,⟨Z2738,(R (R Z7128 u28 28) u74 74),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4616 u43 43) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),Z5711,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R Z6744 u74 74),Z2041,Z2041⟩,⟨(R (R Z3092 u52 52) u64 64),Z7332,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5021 u43 43) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1487,Z5841,Z1487,Z1487⟩,⟨(R (R Z2291 u76 76) u107 107),Z6836,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3469,(R Z7629 u55 55),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),Z5286,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R Z6196 u28 28),Z1750,Z1750⟩,⟨(R Z2506 u110 110),Z6934,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3763,(R Z7830 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4348,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1051,(R (R Z5551 u43 43) u107 107),Z1051,Z1051⟩,⟨(R Z1922 u117 117),Z6576,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2815 126),(R (R Z7165 u52 52) u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4930,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5734 u117 117),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2078,Z6760,Z2078,Z2078⟩,⟨(R u62 Z3193 62),(R (R Z7452 u28 28) u55 55),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z603,(R Z5052 u117 117),Z603,Z603⟩,⟨(R u96 Z1581 96),Z5961,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2344 u110 110),Z6858,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3589,(R Z7693 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z782 u32 32),Z5423,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1787 u43 43),Z6276,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2587,(R Z6990 u52 52),Z2587,Z2587⟩,Z3823⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4408 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1088,(R Z5577 u117 117),Z1088,Z1088⟩,⟨Z1960,Z6680,Z1960,Z1960⟩,⟨(R u57 Z2939 57),(R Z7237 u55 55),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4968,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),Z5768,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2141,(R Z6783 u28 28),Z2141,Z2141⟩,⟨Z3321,Z7515,Z3321,Z3321⟩⟩,⟨⟨Z646,Z5230,Z646,Z646⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6028 u55 55),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u63 Z2411 63),Z6878,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3644,(R (R Z7740 u28 28) u55 55),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),Z5457,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z6360,Z1823,Z1823⟩,⟨Z2633,(R Z7049 u74 74),Z2633,Z2633⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4068,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z919 20),(R Z5490 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1858,Z6460,Z1858,Z1858⟩,⟨Z2664,(R Z7084 u74 74),Z2664,Z2664⟩⟩,⟨⟨Z271,(R (R Z4590 u43 43) u107 107),Z271,Z271⟩,⟨Z1129,Z5680,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z6732 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z7287,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),Z5005,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R (R Z5807 u43 43) u107 107) u117 117),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u12 Z2257 12),Z6818,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3425,(R Z7592 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5270,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1726,(R (R Z6132 u28 28) u74 74),Z1726,Z1726⟩,⟨(R Z2480 u64 64),(R (R Z6899 u52 52) u74 74),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3733,(R (R (R Z7768 u28 28) u52 52) u55 55),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4248,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5535,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1885,(R Z6528 u52 52),Z1885,Z1885⟩,⟨(R Z2744 u61 61),(R (R Z7134 u28 28) u74 74),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4644,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R Z5717 u43 43) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,Z6748,Z2048,Z2048⟩,⟨Z3105,Z7367,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1498 u94 94),(R Z5853 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2295,(R Z6841 u28 28),Z2295,Z2295⟩,⟨Z3505,Z7639,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z740 71),Z5292,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1754,Z6216,Z1754,Z1754⟩,⟨(R u57 Z2525 57),Z6950,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3778,(R (R Z7842 u52 52) u55 55),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z88,Z4364,Z88,Z88⟩,⟨(R Z1072 u117 117),(R (R (R Z5555 u43 43) u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1926,(R Z6596 u52 52),Z1926,Z1926⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z7172 u52 52) u55 55) u74 74),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4935,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z5741,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2082 u120 120),Z6766,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3201 126),(R Z7481 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z620,Z5212,Z620,Z620⟩,⟨(R Z1605 u127 127),Z5976,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2354 62),(R Z6862 u55 55),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3598,Z7713,Z3598,Z3598⟩⟩,⟨⟨Z799,Z5429,Z799,Z799⟩,⟨Z1792,Z6296,Z1792,Z1792⟩,⟨Z2596,(R (R Z6999 u28 28) u52 52),Z2596,Z2596⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4478 u43 43) u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1102,Z5656,Z1102,Z1102⟩,⟨Z1969,(R Z6697 u55 55),Z1969,Z1969⟩,⟨(R u57 Z2947 57),(R Z7249 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4972,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,(R Z5775 u117 117),Z1372,Z1372⟩,⟨Z2157,Z6789,Z2157,Z2157⟩,⟨Z3335,(R (R Z7530 u28 28) u55 55),Z3335,Z3335⟩⟩,⟨⟨Z651,(R (R Z5249 u43 43) u107 107),Z651,Z651⟩,⟨(R u1 Z1663 1),Z6048,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,(R (R Z6883 u52 52) u55 55),Z2429,Z2429⟩,⟨Z3651,(R (R Z7746 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),Z5466,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,Z6392,Z1831,Z1831⟩,⟨Z2644,(R Z7056 u74 74),Z2644,Z2644⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4094,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,Z5501,Z956,Z956⟩,⟨Z1862,Z6476,Z1862,Z1862⟩,⟨Z2700,(R Z7100 u74 74),Z2700,Z2700⟩⟩,⟨⟨Z289,(R (R Z4601 u43 43) u107 107),Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5689 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6736 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7295,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z493,Z5010,Z493,Z493⟩,⟨Z1447,Z5818,Z1447,Z1447⟩,⟨(R u12 Z2261 12),Z6826,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3439,(R (R Z7596 u28 28) u55 55),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z710 7),Z5275,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,(R Z6152 u74 74),Z1735,Z1735⟩,⟨Z2497,(R Z6907 u28 28),Z2497,Z2497⟩,⟨Z3739,(R Z7801 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4324,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,Z5540,Z1025,Z1025⟩,⟨Z1897,(R Z6548 u28 28),Z1897,Z1897⟩,⟨(R u62 Z2780 62),(R Z7153 u74 74),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4716 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R Z5721 u43 43) u107 107) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2057,Z6752,Z2057,Z2057⟩,⟨(R Z3119 u122 122),(R Z7421 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z557 12),Z5031,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5890,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R Z2316 u61 61),(R Z6845 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3522,(R (R Z7650 u28 28) u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),(R Z5299 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,Z6240,Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3784,(R (R Z7848 u52 52) u55 55),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4386 u43 43) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5561,Z1076,Z1076⟩,⟨Z1935,(R Z6628 u55 55),Z1935,Z1935⟩,⟨(R (R Z2876 u120 120) u127 127),Z7195,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4956,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1316 90),(R (R Z5755 u43 43) u107 107),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2093 57),Z6771,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z7494,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z628,Z5220,Z628,Z628⟩,⟨(R u96 Z1640 96),(R Z5992 u28 28),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2362 62),Z6866,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3609,Z7727,Z3609,Z3609⟩⟩,⟨⟨Z811,Z5446,Z811,Z811⟩,⟨Z1814,Z6316,Z1814,Z1814⟩,⟨Z2605,(R (R Z7036 u52 52) u55 55),Z2605,Z2605⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4524,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5663 u43 43) u107 107),Z1108,Z1108⟩,⟨(R Z1976 u110 110),Z6714,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2956 121),(R Z7254 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4977,Z387,Z387⟩,⟨Z1376,(R (R Z5789 u43 43) u107 107),Z1376,Z1376⟩,⟨Z2162,(R Z6796 u28 28),Z2162,Z2162⟩,⟨Z3373,(R Z7564 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z5254 u117 117),Z657,Z657⟩,⟨(R u65 Z1692 65),Z6068,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6887 u74 74),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3663,(R (R Z7752 u28 28) u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z868 20),Z5471,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1845,(R Z6412 u28 28),Z1845,Z1845⟩,⟨Z2649,(R Z7063 u74 74),Z2649,Z2649⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z5524,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1866,(R Z6492 u55 55),Z1866,Z1866⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7121 u74 74),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z295,(R (R (R Z4606 u43 43) u107 107) u117 117),Z295,Z295⟩,⟨(R u71 Z1161 71),(R Z5703 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2031,(R Z6740 u74 74),Z2031,Z2031⟩,⟨(R u121 Z3048 121),Z7308,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z531,Z5015,Z531,Z531⟩,⟨Z1458,(R Z5824 u117 117),Z1458,Z1458⟩,⟨Z2282,Z6832,Z2282,Z2282⟩,⟨Z3447,(R Z7616 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5280 u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z6176,Z1743,Z1743⟩,⟨(R Z2501 u110 110),Z6921,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3758,Z7823,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4335 u43 43) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1041,Z5545,Z1041,Z1041⟩,⟨Z1908,(R (R Z6564 u28 28) u52 52),Z1908,Z1908⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7160 u74 74),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4926,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5728 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2069,Z6756,Z2069,Z2069⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7446 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5037,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u63 Z1571 63),(R Z5950 u55 55),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2334,Z6852,Z2334,Z2334⟩,⟨Z3531,(R Z7684 u55 55),Z3531,Z3531⟩⟩,⟨⟨Z758,Z5419,Z758,Z758⟩,⟨Z1762,(R Z6256 u28 28),Z1762,Z1762⟩,⟨(R Z2581 u52 52),(R Z6980 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4396,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1081,Z5567,Z1081,Z1081⟩,⟨Z1953,(R Z6652 u55 55),Z1953,Z1953⟩,⟨(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),Z7210,(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4960,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5761,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),(R Z6777 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),Z7508,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z635,(R (R Z5226 u43 43) u107 107),Z635,Z635⟩,⟨(R u96 Z1651 96),Z6012,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u62 Z2368 62),(R Z6872 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3620,(R Z7734 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z828 1),Z5452,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1818,Z6340,Z1818,Z1818⟩,⟨(R Z2611 u122 122),(R (R Z7043 u28 28) u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4532,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R Z5668 u117 117),Z1115,Z1115⟩,⟨(R u7 Z1986 7),Z6720,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z7265,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4994,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1384,(R (R Z5794 u43 43) u107 107),Z1384,Z1384⟩,⟨(R (R Z2186 u74 74) u122 122),Z6806,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3380,(R Z7578 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z666,Z5260,Z666,Z666⟩,⟨(R u65 Z1700 65),Z6092,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,(R (R Z6891 u28 28) u74 74),Z2454,Z2454⟩,⟨Z3689,(R Z7759 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z897,(R (R Z5476 u43 43) u107 107),Z897,Z897⟩,⟨Z1850,Z6428,Z1850,Z1850⟩,⟨Z2656,(R Z7070 u74 74),Z2656,Z2656⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3939 u43 43) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z910 90),Z5486,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1855,(R Z6448 u55 55),Z1855,Z1855⟩,⟨Z2661,(R Z7079 u74 74),Z2661,Z2661⟩⟩,⟨⟨Z268,(R (R Z4555 u43 43) u107 107),Z268,Z268⟩,⟨(R Z1126 u94 94),(R (R Z5675 u43 43) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),Z6727,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7274,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z5002,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R (R Z5802 u43 43) u107 107),Z1391,Z1391⟩,⟨Z2254,Z6813,Z2254,Z2254⟩,⟨Z3388,(R Z7589 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z680,Z5266,Z680,Z680⟩,⟨Z1720,(R Z6120 u74 74),Z1720,Z1720⟩,⟨Z2472,(R Z6896 u74 74),Z2472,Z2472⟩,⟨Z3708,(R (R Z7765 u28 28) u55 55),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4220 u43 43) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z973 20),Z5532,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1871,Z6516,Z1871,Z1871⟩,⟨(R (R Z2740 u55 55) u61 61),(R (R Z7130 u28 28) u74 74),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z4624,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),Z5712,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2042 56),(R Z6745 u74 74),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7357 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5022 u43 43) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1495 u94 94),(R Z5843 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6837 u52 52),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3470,(R Z7630 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),Z5287,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,Z6200,Z1751,Z1751⟩,⟨(R u57 Z2509 57),Z6937,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3764,(R Z7831 u55 55),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4352,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R (R Z5552 u43 43) u107 107),Z1054,Z1054⟩,⟨(R Z1923 u117 117),Z6580,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2816 126),(R (R Z7168 u52 52) u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4931,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5736,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2079 u120 120),Z6761,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7467 u55 55),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z609,Z5208,Z609,Z609⟩,⟨(R u96 Z1582 96),Z5964,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2345 u110 110),Z6859,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3591,(R (R Z7695 u28 28) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u96 Z787 96),Z5424,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1788,Z6284,Z1788,Z1788⟩,⟨Z2589,(R Z6993 u28 28),Z2589,Z2589⟩,Z3826⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4413,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1098,Z5653,Z1098,Z1098⟩,⟨Z1962,(R Z6684 u52 52),Z1962,Z1962⟩,⟨(R u57 Z2940 57),Z7243,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4969,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),Z5769,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2145,Z6785,Z2145,Z2145⟩,⟨Z3322,Z7518,Z3322,Z3322⟩⟩,⟨⟨Z647,(R Z5231 u117 117),Z647,Z647⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6032 u74 74),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u63 Z2415 63),(R Z6879 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3645,(R Z7742 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),Z5458,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R Z6364 u28 28),Z1825,Z1825⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z7050 u74 74),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4080,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z922 20),Z5492,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1859,Z6464,Z1859,Z1859⟩,⟨Z2665,(R Z7088 u74 74),Z2665,Z2665⟩⟩,⟨⟨Z284,(R (R Z4591 u43 43) u107 107),Z284,Z284⟩,⟨(R u7 Z1132 7),Z5681,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z6733 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7288 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z436 u74 74),Z5006,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u90 Z1424 90),(R (R Z5809 u43 43) u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u12 Z2258 12),(R Z6819 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3427,(R Z7593 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z5271,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1729,(R Z6136 u74 74),Z1729,Z1729⟩,⟨Z2485,(R (R Z6900 u55 55) u74 74),Z2485,Z2485⟩,⟨Z3735,Z7787,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4316,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5536,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1888,(R Z6532 u55 55),Z1888,Z1888⟩,⟨Z2772,(R (R (R Z7135 u28 28) u52 52) u74 74),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z320 71),Z4649,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R (R Z5718 u43 43) u107 107),Z1182,Z1182⟩,⟨(R u56 Z2049 56),Z6749,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3116,(R (R Z7397 u52 52) u55 55),Z3116,Z3116⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5027 u43 43) u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u62 Z1509 62),(R Z5858 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2297,(R Z6842 u28 28),Z2297,Z2297⟩,⟨Z3512,(R Z7641 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z742 71),Z5293,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,Z6224,Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z6955,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3780,(R Z7844 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4377,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5557 u43 43) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1928,(R Z6600 u55 55),Z1928,Z1928⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7173,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4952,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5748 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z6767,Z2083,Z2083⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R Z7484 u52 52),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨Z621,Z5214,Z621,Z621⟩,⟨(R u96 Z1637 96),Z5980,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 Z2356 62),Z6863,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3602,Z7714,Z3602,Z3602⟩⟩,⟨⟨(R u96 Z800 96),Z5443,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1794,Z6304,Z1794,Z1794⟩,⟨Z2598,Z7003,Z2598,Z2598⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4480 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z5657,Z1103,Z1103⟩,⟨(R Z1971 u110 110),(R Z6708 u55 55),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7250 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4973,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1373,Z5777,Z1373,Z1373⟩,⟨Z2159,Z6790,Z2159,Z2159⟩,⟨Z3337,(R Z7559 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z652,Z5250,Z652,Z652⟩,⟨(R u1 Z1666 1),Z6052,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,(R Z6884 u74 74),Z2431,Z2431⟩,⟨Z3653,(R (R Z7747 u28 28) u55 55),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z854 65),Z5467,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R Z6400 u55 55),Z1833,Z1833⟩,⟨Z2645,(R Z7057 u74 74),Z2645,Z2645⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4096,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,Z5521,Z958,Z958⟩,⟨Z1863,Z6484,Z1863,Z1863⟩,⟨Z2706,(R Z7102 u74 74),Z2706,Z2706⟩⟩,⟨⟨Z292,(R (R Z4602 u43 43) u107 107),Z292,Z292⟩,⟨(R u7 Z1143 7),Z5691,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z6737 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7298,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z5012 u43 43) u107 107),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1449,(R Z5819 u117 117),Z1449,Z1449⟩,⟨(R u12 Z2262 12),(R Z6827 u52 52),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3443,(R Z7603 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5277 u43 43) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,(R Z6160 u74 74),Z1739,Z1739⟩,⟨Z2498,Z6918,Z2498,Z2498⟩,⟨Z3753,Z7808,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4328,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R (R Z5542 u43 43) u107 107),Z1032,Z1032⟩,⟨Z1898,(R Z6552 u28 28),Z1898,Z1898⟩,⟨(R u62 Z2781 62),(R Z7154 u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4922,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5723 u43 43) u107 107),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2058,Z6753,Z2058,Z2058⟩,⟨(R Z3120 u122 122),(R Z7433 u55 55),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5032 u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1553,Z5894,Z1553,Z1553⟩,⟨(R Z2318 u61 61),(R (R Z6846 u28 28) u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3524,(R (R Z7651 u28 28) u55 55),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z749 71),Z5301,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1759,Z6244,Z1759,Z1759⟩,⟨(R u121 Z2548 121),(R Z6969 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3786,(R (R Z7851 u52 52) u55 55),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4388 u43 43) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5562 u117 117),Z1077,Z1077⟩,⟨Z1936,Z6632,Z1936,Z1936⟩,⟨(R (R Z2877 u117 117) u127 127),Z7198,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4957 u43 43) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5756 u43 43) u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2115 121),Z6772,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7497,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,Z5223,Z629,Z629⟩,⟨(R u96 Z1642 96),Z5996,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u62 Z2364 62),(R Z6867 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3610,(R Z7728 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),Z5447,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),Z6324,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2607 u122 122),(R Z7037 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4526,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,Z5664,Z1109,Z1109⟩,⟨Z1977,Z6716,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4991,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R (R Z5790 u43 43) u107 107),Z1377,Z1377⟩,⟨Z2164,Z6801,Z2164,Z2164⟩,⟨Z3375,(R (R Z7566 u52 52) u55 55),Z3375,Z3375⟩⟩,⟨⟨Z663,Z5256,Z663,Z663⟩,⟨(R u65 Z1694 65),Z6076,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),(R Z6888 u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3665,(R (R Z7753 u28 28) u55 55),Z3665,Z3665⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5473 u43 43) u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1846,Z6416,Z1846,Z1846⟩,⟨Z2651,(R Z7064 u74 74),Z2651,Z2651⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4197,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z5525,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1867,Z6500,Z1867,Z1867⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7123 u74 74),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z296,(R (R (R Z4608 u43 43) u107 107) u117 117),Z296,Z296⟩,⟨(R u71 Z1163 71),(R (R Z5708 u43 43) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2033 56),(R Z6741 u74 74),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z3059 121),Z7309,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z540 u76 76),Z5016,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1461,Z5826,Z1461,Z1461⟩,⟨Z2285,Z6833,Z2285,Z2285⟩,⟨Z3449,(R Z7625 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z6184,Z1744,Z1744⟩,⟨(R Z2502 u110 110),Z6923,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3759,(R Z7825 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4336 u43 43) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,Z5546,Z1044,Z1044⟩,⟨Z1919,(R (R Z6565 u28 28) u55 55),Z1919,Z1919⟩,⟨(R u62 Z2789 62),(R (R Z7161 u52 52) u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4927,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5730,Z1235,Z1235⟩,⟨Z2071,Z6757,Z2071,Z2071⟩,⟨(R u62 Z3189 62),(R Z7448 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5038 u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u63 Z1572 63),Z5956,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2336,(R Z6854 u52 52),Z2336,Z2336⟩,⟨Z3534,(R (R Z7687 u52 52) u55 55),Z3534,Z3534⟩⟩,⟨⟨(R u12 Z771 12),Z5420,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1763,Z6260,Z1763,Z1763⟩,⟨(R Z2582 u52 52),(R Z6982 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4397,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1082,(R Z5568 u117 117),Z1082,Z1082⟩,⟨Z1954,Z6656,Z1954,Z1954⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z7217 u28 28),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4962 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,Z5762,Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z6779,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7510 u52 52),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z638,Z5227,Z638,Z638⟩,⟨(R u96 Z1652 96),Z6016,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,Z6874,Z2401,Z2401⟩,⟨Z3632,(R Z7736 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z830 1),Z5454,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1819,(R Z6348 u55 55),Z1819,Z1819⟩,⟨(R Z2612 u122 122),(R Z7046 u74 74),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3860⟩⟩,⟨⟨⟨Z247,(R Z4540 u117 117),Z247,Z247⟩,⟨Z1118,Z5670,Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R Z6721 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7267,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4995,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1386,(R (R Z5796 u43 43) u107 107),Z1386,Z1386⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z6807,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨Z3382,Z7581,Z3382,Z3382⟩⟩,⟨⟨Z667,Z5261,Z667,Z667⟩,⟨(R u65 Z1701 65),(R Z6100 u55 55),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2455,(R Z6892 u74 74),Z2455,Z2455⟩,⟨Z3690,(R Z7760 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5477 u43 43) u107 107) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1851,Z6432,Z1851,Z1851⟩,⟨Z2657,(R (R Z7072 u28 28) u74 74),Z2657,Z2657⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4056,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z5488,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1856,Z6452,Z1856,Z1856⟩,⟨Z2662,(R (R Z7080 u52 52) u74 74),Z2662,Z2662⟩⟩,⟨⟨Z269,Z4565,Z269,Z269⟩,⟨(R Z1127 u94 94),(R (R (R Z5676 u43 43) u107 107) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),(R Z6729 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7283,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5003 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1392,Z1392⟩,⟨(R u12 Z2255 12),Z6814,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3390,(R Z7590 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z5268 u43 43) u107 107),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1723,(R Z6124 u74 74),Z1723,Z1723⟩,⟨(R Z2475 u64 64),(R Z6897 u74 74),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3710,(R (R Z7766 u28 28) u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4226,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z976 20),(R (R Z5533 u43 43) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1873,Z6520,Z1873,Z1873⟩,⟨(R (R Z2741 u55 55) u61 61),(R (R Z7132 u28 28) u74 74),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4625,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5713 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2044 56),(R (R Z6746 u52 52) u74 74),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7359 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5023 u43 43) u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1496 u94 94),Z5845,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6839 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3471,(R (R Z7632 u52 52) u55 55),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),(R Z5288 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,Z6208,Z1752,Z1752⟩,⟨(R u57 Z2512 57),Z6942,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3775,(R (R Z7832 u52 52) u55 55),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4354 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1060,(R (R Z5553 u43 43) u107 107),Z1060,Z1060⟩,⟨Z1924,Z6584,Z1924,Z1924⟩,⟨(R u126 Z2818 126),(R (R Z7169 u55 55) u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,Z4932,Z334,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5738,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2080 u120 120),(R Z6762 u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3195 126),Z7470,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z615,Z5210,Z615,Z615⟩,⟨(R u96 Z1584 96),Z5968,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2346 u110 110),Z6860,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3594,(R (R Z7696 u28 28) u55 55),Z3594,Z3594⟩⟩,⟨⟨(R u96 Z794 96),Z5425,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1790 u43 43),(R Z6288 u52 52),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2590,(R Z6995 u28 28),Z2590,Z2590⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4416,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1099,(R (R Z5654 u43 43) u107 107),Z1099,Z1099⟩,⟨Z1963,(R Z6688 u55 55),Z1963,Z1963⟩,⟨(R u57 Z2945 57),(R Z7246 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4970 u43 43) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1368,(R Z5770 u117 117),Z1368,Z1368⟩,⟨Z2147,Z6786,Z2147,Z2147⟩,⟨Z3326,(R Z7520 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z649,Z5233,Z649,Z649⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6040,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u63 Z2417 63),(R Z6880 u55 55),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3647,(R Z7743 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),Z5462,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,Z6368,Z1827,Z1827⟩,⟨(R (R Z2635 u52 52) u55 55),(R (R Z7051 u52 52) u74 74),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4086 u43 43) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z926 20),(R Z5495 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1860,Z6468,Z1860,Z1860⟩,⟨Z2694,(R Z7096 u74 74),Z2694,Z2694⟩⟩,⟨⟨Z287,(R (R Z4594 u43 43) u107 107),Z287,Z287⟩,⟨(R u7 Z1135 7),(R Z5683 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z6734 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R (R Z7292 u52 52) u55 55),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z453 12),Z5007,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u96 Z1427 96),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2259,Z6823,Z2259,Z2259⟩,⟨Z3430,(R Z7594 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z705,Z5272,Z705,Z705⟩,⟨Z1732,(R Z6144 u74 74),Z1732,Z1732⟩,⟨Z2487,Z6901,Z2487,Z2487⟩,⟨Z3737,Z7798,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4321,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5537,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1893,(R Z6536 u28 28),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7145 u74 74),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4666,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5719 u43 43) u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u56 Z2050 56),Z6750,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3117,(R Z7409 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u12 Z553 12),Z5029,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u62 Z1510 62),(R Z5864 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2306,(R Z6843 u28 28),Z2306,Z2306⟩,⟨Z3515,(R Z7643 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z745 71),(R Z5294 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R Z6232 u55 55),Z1756,Z1756⟩,⟨(R u121 Z2541 121),Z6956,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3782,(R Z7845 u55 55),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4380,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),Z5559,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1931,Z6604,Z1931,Z1931⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7192 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4954,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R (R Z5753 u43 43) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z6769 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z3230 63),Z7489,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z623,Z5215,Z623,Z623⟩,⟨(R u96 Z1638 96),Z5984,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u62 Z2358 62),Z6864,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3603,(R Z7716 u52 52),Z3603,Z3603⟩⟩,⟨⟨(R u96 Z804 96),Z5444,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1797,Z6308,Z1797,Z1797⟩,⟨Z2599,(R Z7029 u52 52),Z2599,Z2599⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4518 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z5659 u117 117),Z1105,Z1105⟩,⟨(R Z1974 u110 110),(R (R Z6712 u52 52) u55 55),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2954 121),(R Z7252 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4974,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1374,(R Z5779 u117 117),Z1374,Z1374⟩,⟨Z2160,(R Z6791 u52 52),Z2160,Z2160⟩,⟨Z3341,(R Z7562 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z653,Z5251,Z653,Z653⟩,⟨(R u1 Z1672 1),Z6056,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6885 u74 74),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3656,(R Z7749 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z856 65),Z5468,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,Z6404,Z1836,Z1836⟩,⟨Z2646,(R Z7059 u74 74),Z2646,Z2646⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,Z5522,Z961,Z961⟩,⟨Z1864,(R Z6488 u52 52),Z1864,Z1864⟩,⟨(R Z2713 u120 120),(R Z7103 u74 74),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z293,(R (R Z4603 u43 43) u107 107),Z293,Z293⟩,⟨(R u7 Z1146 7),(R Z5694 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2024,(R (R Z6738 u28 28) u74 74),Z2024,Z2024⟩,⟨(R u57 Z3033 57),Z7303,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z499 12),Z5013,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1450,Z5821,Z1450,Z1450⟩,⟨Z2279,(R Z6828 u55 55),Z2279,Z2279⟩,⟨Z3445,Z7613,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5278 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R (R Z6168 u55 55) u74 74),Z1740,Z1740⟩,⟨Z2499,Z6919,Z2499,Z2499⟩,⟨Z3754,(R Z7810 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4332,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1034,Z5543,Z1034,Z1034⟩,⟨Z1899,(R Z6556 u28 28),Z1899,Z1899⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7155 u74 74),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4923,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1210 96),Z5725,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2061,(R Z6754 u28 28),Z2061,Z2061⟩,⟨(R Z3123 u122 122),(R Z7442 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u12 Z561 12),Z5034,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u63 Z1566 63),Z5926,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2319 u61 61),(R (R Z6847 u28 28) u55 55),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3528,Z7678,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z751 71),(R Z5303 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,Z6248,Z1760,Z1760⟩,⟨(R Z2556 u117 117),Z6976,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3787,(R (R Z7852 u52 52) u55 55),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4390,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1078,Z5564,Z1078,Z1078⟩,⟨Z1937,Z6636,Z1937,Z1937⟩,⟨(R u56 Z2894 56),Z7199,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4958,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R Z5757 u43 43) u107 107) u117 117),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),Z6774,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7499 u52 52),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z631,Z5224,Z631,Z631⟩,⟨(R u96 Z1649 96),Z6004,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u62 Z2365 62),Z6869,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3611,(R Z7729 u55 55),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z817 1),Z5448,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),Z6328,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2608 u122 122),(R Z7038 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4528,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,Z5665,Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z6717,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R (R Z7256 u28 28) u55 55),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4992,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,(R (R Z5791 u43 43) u107 107),Z1378,Z1378⟩,⟨(R (R Z2183 u110 110) u122 122),Z6802,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3376,Z7567,Z3376,Z3376⟩⟩,⟨⟨Z664,Z5258,Z664,Z664⟩,⟨(R u65 Z1695 65),Z6080,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6889 u74 74),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3666,(R Z7754 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u20 Z880 20),(R (R Z5474 u43 43) u107 107),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1848,Z6420,Z1848,Z1848⟩,⟨Z2652,(R Z7065 u74 74),Z2652,Z2652⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4200,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),Z5526,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1868,Z6504,Z1868,Z1868⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7124 u74 74),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z297,(R (R Z4614 u43 43) u107 107),Z297,Z297⟩,⟨(R u71 Z1165 71),Z5709,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2036 56),(R Z6742 u74 74),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7320,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5017 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1469 u61 61),(R Z5833 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2289 u107 107),Z6834,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3454,Z7627,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5283 u43 43) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z6188,Z1746,Z1746⟩,⟨(R Z2503 u110 110),Z6928,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3760,(R Z7826 u55 55),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4340,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1047,(R Z5547 u117 117),Z1047,Z1047⟩,⟨(R Z1920 u117 117),(R (R Z6568 u28 28) u55 55),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2790 62),(R (R Z7162 u55 55) u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4928 u43 43) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5732,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,Z6758,Z2074,Z2074⟩,⟨(R u62 Z3191 62),(R Z7449 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5040,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1574 u32 32),(R Z5957 u74 74),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2339,Z6856,Z2339,Z2339⟩,⟨Z3572,(R Z7690 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z773,Z5421,Z773,Z773⟩,⟨Z1764,Z6268,Z1764,Z1764⟩,⟨Z2585,Z6983,Z2585,Z2585⟩,Z3805⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4399,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1084,Z5570,Z1084,Z1084⟩,⟨Z1956,Z6664,Z1956,Z1956⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7222,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4964,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5764 u117 117),Z1358,Z1358⟩,⟨(R Z2131 u107 107),Z6780,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7512 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z641,Z5228,Z641,Z641⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6020,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u63 Z2404 63),Z6875,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3633,(R Z7738 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5455 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z6352,Z1820,Z1820⟩,⟨Z2613,(R Z7047 u74 74),Z2613,Z2613⟩,Z3861⟩⟩,⟨⟨⟨Z262,Z4548,Z262,Z262⟩,⟨Z1121,(R (R Z5672 u43 43) u107 107),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6723,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7268,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4996,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1388,(R (R Z5797 u43 43) u107 107),Z1388,Z1388⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R Z6808 u28 28),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨Z3384,Z7584,Z3384,Z3384⟩⟩,⟨⟨Z669,Z5262,Z669,Z669⟩,⟨(R u65 Z1704 65),(R Z6104 u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2456,(R Z6893 u74 74),Z2456,Z2456⟩,⟨Z3691,(R (R Z7761 u28 28) u52 52),Z3691,Z3691⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z5479 u43 43) u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1852,Z6440,Z1852,Z1852⟩,⟨Z2658,(R Z7073 u74 74),Z2658,Z2658⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31105 ok31105)
