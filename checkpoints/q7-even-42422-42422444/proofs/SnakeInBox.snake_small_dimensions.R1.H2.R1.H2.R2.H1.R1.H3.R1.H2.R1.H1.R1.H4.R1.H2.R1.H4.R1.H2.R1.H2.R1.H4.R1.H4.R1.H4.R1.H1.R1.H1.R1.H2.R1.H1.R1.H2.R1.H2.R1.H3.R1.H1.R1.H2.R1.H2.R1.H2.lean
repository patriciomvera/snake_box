import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s39153 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375445) (lf 7305703371390492999706) (lf 90117)) (node (lf 2617548835) (lf 1035913683047514136) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 8412724216084984234060) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474179749) (lf 909815090625380360) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1269899) (lf 3506557) (lf 909828290805055524) (lf 1269899)) (node (lf 33538124898317) (lf 8264961085922410414108) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302214727) (lf 1130485979237498892) (lf 5302214727) (lf 5302214727)) (node (lf 909419) (lf 130857453862920) (lf 909419) (lf 909419))) (node (node (lf 1204243) (lf 954857688331354156) (lf 7305793455477668479024) (lf 1204243)) (node (lf 11946721428) (lf 8043681230626878980140) (lf 11946721428) (lf 11946721428)) (node (lf 14295802005) (lf 1130517866417356832) (lf 14295802005) (lf 14295802005)) (node (lf 17249018041) (lf 6124994653782087483412) (lf 17249018041) (lf 17249018041))) (node (node (lf 1286173) (lf 954875280517398604) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 981894675969933370) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034767) (lf 1130525565549002822) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490073) (lf 828750302432985110) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335431) (lf 3408225) (lf 7231871362397781671968) (lf 1335431)) (node (lf 6778363941) (lf 112155286781976) (lf 6778363941) (lf 6778363941)) (node (lf 58829979607107) (lf 9150593983432754987092) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805324288199) (lf 882796790993436680) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112710479093893) (lf 85770966892568) (lf 855777398829170726) (lf 112710479093893)) (node (lf 130304007577741) (lf 8265042150715703230492) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1130491477332590612) (lf 1712209) (lf 1712209)) (node (lf 7449747505) (lf 7231799293808627335180) (lf 7449747505) (lf 7449747505))) (node (node (lf 46731190542357) (lf 918834388870463542) (lf 999906881764573252) (lf 46731190542357)) (node (lf 105015642841255) (lf 9150539918246993887276) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745097) (lf 138001461329958) (lf 1745097) (lf 1745097)) (node (lf 7986864223) (lf 6493974571253223391252) (lf 7986864223) (lf 7986864223))) (node (node (lf 121506840682651) (lf 1008922874092453972) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042086981) (lf 1008926169741606970) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332555735073) (lf 747674506507681800) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211559) (lf 1044926383081701398) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3539303) (lf 7305793446681575456800) (lf 4630618117)) (node (lf 819750800901554310) (lf 1008918473160097816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162635) (lf 1035951066711900256) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835899593) (lf 891809487940616200) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187979) (lf 9060565016) (lf 7674728331454972461094) (lf 1187979)) (node (lf 12819243183) (lf 954848890023739420) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 138001461198870) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023651) (lf 7453205258689818394636) (lf 2023651) (lf 2023651))) (node (node (lf 30238650343447) (lf 116557292929082) (lf 936857586895552582) (lf 30238650343447)) (node (lf 1414163272302936090) (lf 1008906378532044854) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 12765570287955624935450) (lf 138004279935018) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326211) (lf 855775198597922836) (lf 3326211) (lf 3326211))) (node (node (lf 6375596059) (lf 1117012563684425818) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 8265060189303468556360) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821457) (lf 101165002031112) (lf 17248821457) (lf 17248821457)) (node (lf 3391803) (lf 1071961174986047510) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3473779) (lf 1044926384021225508) (lf 1237127)) (node (lf 58827831861283) (lf 136347495776280) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724033677) (lf 137999715434504) (lf 114912724033677) (lf 114912724033677)) (node (lf 893035) (lf 909834881834975240) (lf 893035) (lf 893035))) (node (node (lf 1140957193) (lf 1026906486007955484) (lf 909831589742592042) (lf 1140957193)) (node (lf 97318457409680) (lf 7379517379178834346028) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 1130512368456482842) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 1044931879968833548) (lf 8121147447) (lf 8121147447))) (node (node (lf 50029859676187) (lf 918844284475113544) (lf 1044957172628963398) (lf 50029859676187)) (node (lf 17248493745) (lf 9150503894947532996662) (lf 17248493745) (lf 17248493745)) (node (lf 6510321693) (lf 138002669437008) (lf 6510321693) (lf 6510321693)) (node (lf 3326221) (lf 8191237155624174780436) (lf 3326221) (lf 3326221))) (node (node (lf 53328528777241) (lf 126452897759334) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106338197510) (lf 9150593976835685220424) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1035953273856082082) (lf 999881586956746760) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424585) (lf 6493974574551758274586) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 936849887898239002) (lf 548875)) (node (lf 6644097059) (lf 94561892663320) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035271) (lf 8486529206778466173004) (lf 128107132035271) (lf 128107132035271)) (node (lf 1044961022799544484) (lf 1071944679626637320) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 24740957921293) (lf 3408255) (lf 127556100849700) (lf 24740957921293)) (node (lf 90673421238059478307651620) (lf 900805692213379100) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731143) (lf 1130496974353940492) (lf 7449731143) (lf 7449731143)) (node (lf 909359) (lf 6124985642184786214924) (lf 909359) (lf 909359))) (node (node (lf 5570224147) (lf 1008900883859898412) (lf 7674737344151785357360) (lf 5570224147)) (node (lf 65424633159703) (lf 9150485875051465343020) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728711) (lf 1130496975964553252) (lf 1728711) (lf 1728711)) (node (lf 958557) (lf 7305586274501646270484) (lf 958557) (lf 958557))) (node (node (lf 51129505521691) (lf 1026932874287022156) (lf 51129505521691) (lf 51129505521691)) (node (lf 13624729795) (lf 1117002666804314170) (lf 13624729795) (lf 13624729795)) (node (lf 6376087631) (lf 1130525565817438282) (lf 6376087631) (lf 6376087631)) (node (lf 3244315) (lf 1044923084546768918) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1044926383752790048) (lf 1597579)) (node (lf 15369281699) (lf 125351036928024) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385788735498) (lf 9150621005030519259220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726941383) (lf 127554489204744) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7526974222789667537028) (lf 100064618266648) (lf 1044931881713664038) (lf 7526974222789667537028)) (node (lf 1062946280693907596) (lf 9150485866255372320796) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436448841) (lf 138001461182484) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260282928) (lf 6125012663782550487052) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10182981046450943836164) (lf 981884783653765174) (lf 936857586492899398) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 9150566939844758159404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040009) (lf 1130517866820010022) (lf 2040009) (lf 2040009)) (node (lf 25636487262) (lf 7305631310497920057364) (lf 25636487262) (lf 25636487262))) (node (node (lf 121506840682637) (lf 1035944469373550603) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 1117012562409111610) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401323032608) (lf 882782497342062600) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3457321) (lf 7231916392896497319958) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 1044942876427452448) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1026937269984591896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947140) (lf 9150621013826612281444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425608) (lf 1071953475719790600) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695889) (lf 136347495104523) (lf 1044943976341749798) (lf 1695889)) (node (lf 16040452267) (lf 981870487788011548) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 1130517865746268182) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056403) (lf 855774098549407756) (lf 2056403) (lf 2056403))) (node (node (lf 10256632915856606773254) (lf 123154631229498) (lf 130857454518382) (lf 10256632915856606773254)) (node (lf 4094124061) (lf 7527172402059630149686) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 138001461411888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 1044926382947483668) (lf 3514795) (lf 3514795))) (node (node (lf 12819112095) (lf 1035951066443415563) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167502018) (lf 9150503904843137646664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005126304) (lf 936830091722391560) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3350935) (lf 8191237156723686408214) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899020805) (lf 3424633) (lf 7674611236765148987428) (lf 4899020805)) (node (lf 90068884532267569981440010) (lf 7527046286976412385308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 16845832200) (lf 130305886822541) (lf 130305886822541)) (node (lf 893029) (lf 1071964470836232200) (lf 893029) (lf 893029))) (node (node (lf 2214731785) (lf 85769020735495) (lf 1044943976610185258) (lf 2214731785)) (node (lf 3959840787) (lf 819749697295401004) (lf 3959840787) (lf 3959840787)) (node (lf 1744981) (lf 138004279803930) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 909828289194442764) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738740763) (lf 981894679258415176) (lf 1044957172897398858) (lf 50031738740763)) (node (lf 140750240546992) (lf 9150539923744552026166) (lf 140750240546992) (lf 140750240546992)) (node (lf 15101305051) (lf 138004682702958) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 7674755343157132083220) (lf 3260687) (lf 3260687))) (node (node (lf 10625756950164884652048) (lf 1117019159478976523) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13893165251) (lf 9150620998433449492552) (lf 13893165251) (lf 13893165251)) (node (lf 13134604257418382426180) (lf 765696601867108360) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195211) (lf 1044923084815204378) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 7305793443383040573466) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1026915279751708696) (lf 15235063971) (lf 15235063971)) (node (lf 15638012101) (lf 1117004865827848268) (lf 15638012101) (lf 15638012101)) (node (lf 61029808136231) (lf 104464610787336) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217805837) (lf 3539327) (lf 7674737337554715590692) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 1008892084880883740) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966989007) (lf 1130511268005314572) (lf 14966989007) (lf 14966989007)) (node (lf 7449960527) (lf 855765302456254476) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161191059) (lf 94567328989228) (lf 1071984266475061296) (lf 14161191059)) (node (lf 1396180759362191382) (lf 8412634126500250615852) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1826967) (lf 1130511269615927332) (lf 1826967) (lf 1826967)) (node (lf 1711431637323710524) (lf 5903651739295679725588) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 51129505521685) (lf 112159515033676) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235375299) (lf 112157300195386) (lf 15235375299) (lf 15235375299)) (node (lf 15101321423) (lf 138004280361054) (lf 15101321423) (lf 15101321423)) (node (lf 3440925) (lf 7231862349700968775702) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7674638256163890004000) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 954873077803057176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 9150593986731289870426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394278) (lf 104465013489672) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253969) (lf 109960223064088) (lf 909828290939273254) (lf 253969)) (node (lf 3288719403) (lf 8412634117704157593628) (lf 3288719403) (lf 3288719403)) (node (lf 6510223377) (lf 1130534358286712852) (lf 6510223377) (lf 6510223377)) (node (lf 974947) (lf 855768600991186956) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 1026920779927552054) (lf 127556906319946) (lf 14295408787)) (node (lf 1515703) (lf 9150593961442522431532) (lf 1515703) (lf 1515703)) (node (lf 136354475966664) (lf 1130500274902138922) (lf 136354475966664) (lf 136354475966664)) (node (lf 3162371) (lf 1044923084412551188) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084556) (lf 1117009265149542484) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289283) (lf 1117015860944044090) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321425) (lf 999876089398525960) (lf 15101321425) (lf 15101321425)) (node (lf 3391789) (lf 882806692101259286) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 1044949473497317408) (lf 13221666949)) (node (lf 3288637449) (lf 1117012562409111576) (lf 3288637449) (lf 3288637449)) (node (lf 121510062301387) (lf 16845881461) (lf 121510062301387) (lf 121510062301387)) (node (lf 59930565173323) (lf 111063023042568) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1302663) (lf 819740903416971292) (lf 828759099868315690) (lf 1302663)) (node (lf 8781505959783715651750) (lf 1008892085552283676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 1130493676758532122) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 828753600296828940) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 9060565050) (lf 8191291225207982391364) (lf 13745439023113)) (node (lf 105015575691422) (lf 8412616117599299239990) (lf 105015575691422) (lf 105015575691422)) (node (lf 9224371956382669815962) (lf 1130517867491098672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 104465953882132) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 1117015860944044043) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 954873079279550536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806339) (lf 720658405899026440) (lf 6778806339) (lf 6778806339)) (node (lf 3227973) (lf 1044943975268007958) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899151881) (lf 3539321) (lf 7305703376888051138596) (lf 4899151881)) (node (lf 94569476931722) (lf 8412490002516081475612) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132620) (lf 111058526748680) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 1071965570347876360) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 1116978477548142603) (lf 882806693846089776) (lf 5436088337)) (node (lf 12282388643) (lf 954857684640153644) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262509879316) (lf 1130496975696117792) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781943) (lf 909831587729326092) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897410068490) (lf 1026930675532202056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1008906379203444790) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 138002669486160) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 6051225692985136201750) (lf 3227925) (lf 3227925))) (node (node (lf 123705863954589) (lf 136348770959466) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646665) (lf 8412670172889455689804) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382180388) (lf 127553683800072) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375437) (lf 6272640667264605274138) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 7674584212968361459744) (lf 1335429)) (node (lf 12013887651) (lf 1026920777309929496) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 9150566961834990714964) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608643239) (lf 127554354970632) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 95118293082253) (lf 112159246352395) (lf 1044949473765752868) (lf 95118293082253)) (node (lf 95119232770189) (lf 1116978477548388380) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1130525561656688652) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 6051207673089068548108) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161240211) (lf 900819985864507399) (lf 15570813112) (lf 14161240211)) (node (lf 105015777091751) (lf 8265096202707324796972) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161600663) (lf 1130534359360454692) (lf 14161600663) (lf 14161600663)) (node (lf 2105581) (lf 855768601528057876) (lf 2105581) (lf 2105581))) (node (node (lf 85837127663780156267462668) (lf 1117004867103031372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042021443) (lf 1026937269984591930) (lf 55531042021443) (lf 55531042021443)) (node (lf 1008928926708908190) (lf 675616911396012040) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 7231871356900223533078) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 936849888300892192) (lf 2483101701)) (node (lf 6912663591) (lf 1035937872303685656) (lf 6912663591) (lf 6912663591)) (node (lf 981897982089117834) (lf 9150621008329054142554) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9076870067985174806694) (lf 999892582073188360) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 123154362794008) (lf 1071957877524906022) (lf 385055)) (node (lf 7449468971) (lf 8043735265026314502172) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 1130494776001740822) (lf 123709085573321) (lf 123709085573321)) (node (lf 811059) (lf 6125039685380314759180) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 1116992772206690358) (lf 130857454469230) (lf 14295408773)) (node (lf 33539064422427) (lf 9150620983040286703660) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909905947) (lf 1130512369530224682) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 7674584206371291693076) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 1035947770391609434) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 1117019159478976570) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025113761) (lf 720657306387382280) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424567) (lf 1071957876451164182) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3482023) (lf 828753601907441700) (lf 73735)) (node (lf 1400875) (lf 125351439925272) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 82471224000520) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355938164705535475754) (lf 130854232637448) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695903) (lf 981870489734168604) (lf 909828291207708714) (lf 1695903)) (node (lf 401453) (lf 1035913683316555804) (lf 401453) (lf 401453)) (node (lf 14698586323) (lf 1130500273828397082) (lf 14698586323) (lf 14698586323)) (node (lf 958549) (lf 1044928581433901068) (lf 958549) (lf 958549))) (node (node (lf 1261021641035644936) (lf 136347495383051) (lf 7674755370644922777670) (lf 1261021641035644936)) (node (lf 12819243169) (lf 8265060179407863906358) (lf 12819243169) (lf 12819243169)) (node (lf 6241869901) (lf 16845881528) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 1071957876316946452) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104918) (lf 125351439925259) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630151028807) (lf 9150566955237920948296) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789635) (lf 101165136265224) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 1044957169407737878) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 3391869) (lf 1044931881579446308) (lf 221195)) (node (lf 33538393350187) (lf 819740897981153308) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465227) (lf 138003608223752) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 999913472794427400) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 900814492534374444) (lf 127555698294832) (lf 14026940557)) (node (lf 12013838485) (lf 1035922479140782124) (lf 12013838485) (lf 12013838485)) (node (lf 14295916741) (lf 138001461280800) (lf 14295916741) (lf 14295916741)) (node (lf 206716307161204) (lf 1044943974596919308) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043492070650799079562) (lf 109960491778120) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570617411) (lf 9150620988537844842550) (lf 5570617411) (lf 5570617411)) (node (lf 14832803997) (lf 1130517868833275972) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 7674539171474529533974) (lf 3277079) (lf 3277079))) (node (node (lf 15100813469) (lf 954848888546885656) (lf 15100813469) (lf 15100813469)) (node (lf 44535120437257) (lf 8265123241897275113548) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497681061) (lf 101165807435784) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178833) (lf 6494019610548032061466) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 1044931880908357658) (lf 155653)) (node (lf 2885984291) (lf 85769020735512) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 8486511192379956658252) (lf 13490512069) (lf 13490512069)) (node (lf 130307497435301) (lf 936836688792256520) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1400971) (lf 3539325) (lf 936849888569327652) (lf 1400971)) (node (lf 59926403964941) (lf 8412535038512355262492) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 1130491476795719692) (lf 6375989323) (lf 6375989323)) (node (lf 7449960495) (lf 5682263784414951669772) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 981879282806915079) (lf 7674728336952530599984) (lf 1543675923)) (node (lf 12349374612) (lf 8412616112101741101100) (lf 12349374612) (lf 12349374612)) (node (lf 121510330671253) (lf 1130525562998865952) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712016057) (lf 6493929535256949604372) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143888236565) (lf 981896878281670732) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1008916274136809530) (lf 13624713411) (lf 13624713411)) (node (lf 6510338139) (lf 138004280164422) (lf 6510338139) (lf 6510338139)) (node (lf 3522841) (lf 7231844335302459260950) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597575) (lf 3440993) (lf 7305658338692754096160) (lf 1597575)) (node (lf 6778298373) (lf 116553870163992) (lf 6778298373) (lf 6778298373)) (node (lf 99739700883462732043010058) (lf 1026937270387376212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608413863) (lf 891803990382395400) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552835717) (lf 85771235328024) (lf 828759099599880230) (lf 112711552835717)) (node (lf 130303739076749) (lf 8412616103305648078876) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 1130494775867523092) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315529777) (lf 7674521151578461880332) (lf 7315529777) (lf 7315529777))) (node (node (lf 10182728842672787832836) (lf 954863185621057590) (lf 127556503666756) (lf 10182728842672787832836)) (node (lf 105015642841239) (lf 8265123224305089069100) (lf 105015642841239) (lf 105015642841239)) (node (lf 2040021) (lf 1130511269750145062) (lf 2040021) (lf 2040021)) (node (lf 210014640652382) (lf 828750302298767380) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 86322065875085) (lf 1026937272333533268) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505150469) (lf 1026940568519524410) (lf 55530505150469) (lf 55530505150469)) (node (lf 1585320401457348688) (lf 765688905285599240) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 6494019608349008805910) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3359083) (lf 7453367399271520305184) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1026932871938015256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 9150621011627589025888) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117020816129425608) (lf 936845484885409800) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187975) (lf 7113736203) (lf 8191237165519779430438) (lf 1187975)) (node (lf 16040468655) (lf 9150539909450900865052) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322191048) (lf 1130511268676403222) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023635) (lf 7674566187574735667212) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 116557561364538) (lf 127556637933638) (lf 84022336846697872777953286)) (node (lf 11584825526706189451290) (lf 1035927976698921014) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765561280206010400794) (lf 1130534359763107882) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3350935) (lf 7305658332095684329492) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 1026943869403299936) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 8412634141893413404744) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101206689) (lf 104463536914440) (lf 15101206689) (lf 15101206689)) (node (lf 3440955) (lf 7305793441184017317910) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3252619) (lf 6494019616045590200356) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 6715389547731715719196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 137999849668616) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742821) (lf 936856480001851400) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731789) (lf 1026906486276390940) (lf 127556100898858) (lf 2214731789)) (node (lf 1466419) (lf 7822239236948668891180) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1130514567479771162) (lf 1728659) (lf 1728659)) (node (lf 974951) (lf 8781442889593360089100) (lf 974951) (lf 974951))) (node (node (lf 32437539397651) (lf 954873081225707592) (lf 1071984267951456326) (lf 32437539397651)) (node (lf 17248493729) (lf 8265096208204882935862) (lf 17248493729) (lf 17248493729)) (node (lf 6241820749) (lf 138003608961118) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 7674737328758622568468) (lf 3162383) (lf 3162383))) (node (node (lf 53328528744465) (lf 126450951569419) (lf 53328528744465) (lf 53328528744465)) (node (lf 13490512067) (lf 1026930673317609544) (lf 13490512067) (lf 13490512067)) (node (lf 1876069) (lf 127553415331848) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 828750302701420570) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 127555698114586) (lf 286739)) (node (lf 11208532131) (lf 900814488306286616) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 1026932872340865100) (lf 15638012103) (lf 15638012103)) (node (lf 1062975421309026468) (lf 765702099425329160) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 42333143965709) (lf 3441023) (lf 7305793448880598712356) (lf 42333143965709)) (node (lf 90673421184014633310388236) (lf 918820090991296540) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449862223) (lf 1130500272888872972) (lf 7449862223) (lf 7449862223)) (node (lf 7449960551) (lf 6272559594774731063308) (lf 7449960551) (lf 7449960551))) (node (node (lf 10134659219) (lf 1035922481355735084) (lf 1044943977012838448) (lf 10134659219)) (node (lf 1396146124410372118) (lf 7822338316140471222316) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1728663) (lf 1130500274499485732) (lf 1728663) (lf 1728663)) (node (lf 893021) (lf 7674521155976508391444) (lf 893021) (lf 893021))) (node (node (lf 15944730714125) (lf 1026932874555457612) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 1008918473160097850) (lf 14161600707) (lf 14161600707)) (node (lf 6376087583) (lf 1130534361910591562) (lf 6376087583) (lf 6376087583)) (node (lf 3277083) (lf 6272631657866327261206) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3539297) (lf 6494019613846566944800) (lf 1335443)) (node (lf 11611185285) (lf 7114014744) (lf 11611185285) (lf 11611185285)) (node (lf 120410416455883) (lf 1117009263874359380) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143297191) (lf 1071947978161569800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 100064886702104) (lf 104465954029606) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 7822338307344378200092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223437) (lf 1130514567077117972) (lf 6510223437) (lf 6510223437)) (node (lf 202317522141232) (lf 6272586616372495335436) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10182981046451145187332) (lf 1008906381149601846) (lf 999907981276201030) (lf 10182981046451145187332)) (node (lf 9076653869361651925142) (lf 8412724198492798189612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101239497) (lf 1130525563401519142) (lf 15101239497) (lf 15101239497)) (node (lf 17249018081) (lf 7453205263087864905748) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572181645) (lf 116557561544788) (lf 121506572181645) (lf 121506572181645)) (node (lf 112713432342723) (lf 1026943867054456890) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321437) (lf 891789696731021320) (lf 15101321437) (lf 15101321437)) (node (lf 3195179) (lf 7305703369191469744150) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3506539) (lf 8191246169420499304480) (lf 11074117765)) (node (lf 3288653861) (lf 116555346771992) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939109294114947084) (lf 1117018059967381604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355080093896) (lf 12752191496) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302667) (lf 136348770959384) (lf 8191291208715307974694) (lf 1302667)) (node (lf 12819226791) (lf 9150566931048665137180) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322158224) (lf 1130525562327777302) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056371) (lf 7674584201973245181964) (lf 2056371) (lf 2056371))) (node (node (lf 12282159251) (lf 125353654517818) (lf 7674737355146901635140) (lf 12282159251)) (node (lf 4094009373) (lf 7822320307239519846454) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675162) (lf 1130511270421233712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 6494019607249497178132) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 123154362876000) (lf 14966595743) (lf 14966595743)) (node (lf 7822338331541218279556) (lf 8043735289215570313288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 999880487445102600) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 1044942875756363798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1677860873) (lf 3449251) (lf 1044928583044513828) (lf 1677860873)) (node (lf 96218878664867) (lf 7822194192156302082076) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854109071898132676) (lf 16845881352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893005) (lf 936857579513495560) (lf 893005) (lf 893005))) (node (node (lf 3288473609) (lf 85769020735499) (lf 1044949474168406058) (lf 3288473609)) (node (lf 1499315) (lf 9150404810258172526636) (lf 1499315) (lf 1499315)) (node (lf 51132995625029) (lf 1130534358689366042) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040055) (lf 936849886958714892) (lf 2040055) (lf 2040055))) (node (node (lf 50031738707987) (lf 1008916276754251848) (lf 1044957173300052048) (lf 50031738707987)) (node (lf 140750240546976) (lf 8412697182392592056374) (lf 140750240546976) (lf 140750240546976)) (node (lf 14832853205) (lf 138001864179780) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 1044949472692011028) (lf 3326223) (lf 3326223))) (node (node (lf 10625756950164884619280) (lf 1117019160754192486) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503777987) (lf 1117002666804592712) (lf 15503777987) (lf 15503777987)) (node (lf 13134604257418382426148) (lf 101165404733448) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244363) (lf 6272631660065350516762) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 6125057710773940551712) (lf 1106053)) (node (lf 11476983971) (lf 94565113888792) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 8265123246295321624660) (lf 15638077641) (lf 15638077641)) (node (lf 13208400242012121219110) (lf 882795691481792520) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 80999653353768227677749252) (lf 9059893259) (lf 8191246171619522560036) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1026906483658801180) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 1130512367516958732) (lf 16040730831) (lf 16040730831)) (node (lf 7449927759) (lf 7231790286609372577804) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 1116987273641295883) (lf 107764891713604) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 918828889097732140) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023623) (lf 1130512369127571492) (lf 2023623) (lf 2023623)) (node (lf 2105595) (lf 6051225691885624573972) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 1117004865827602439) (lf 33537050976269) (lf 33537050976269)) (node (lf 8338874188302428700867) (lf 1117004865827602490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321375) (lf 1130534363252768862) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 7674584207470803320854) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3457381) (lf 1044931881311010848) (lf 1089541)) (node (lf 1368103) (lf 981894675969933336) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 1026940568922259546) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8781695141208057757862) (lf 882798990016725000) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385041) (lf 112159246352408) (lf 936849888703545382) (lf 385041)) (node (lf 3288719399) (lf 8486421093999130017820) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 1130488178931875862) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 7305604284502109274124) (lf 974931) (lf 974931))) (node (node (lf 10537312389) (lf 1035927978913873974) (lf 999913478834339920) (lf 10537312389)) (node (lf 16711622839) (lf 1026915280154820652) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 138001058709546) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 6125057704176870785044) (lf 3187075) (lf 3187075))) (node (node (lf 990878240020267148) (lf 1008926172627337306) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311491) (lf 125351439925306) (lf 125907840311491) (lf 125907840311491)) (node (lf 17248821471) (lf 127552744161288) (lf 17248821471) (lf 17248821471)) (node (lf 3457325) (lf 891813891356016662) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 1044957170078826528) (lf 13221798021)) (node (lf 162730942447652) (lf 1026943867054456856) (lf 162730942447652) (lf 162730942447652)) (node (lf 130306155323595) (lf 137998104625160) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930565173291) (lf 114361557975048) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1433735) (lf 85771235573788) (lf 855780697632538666) (lf 1433735)) (node (lf 1450033) (lf 9150593952646429409308) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 1130494776270176282) (lf 5704933443) (lf 5704933443)) (node (lf 1126035161941164210) (lf 7674593209172499939340) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 18143619768329) (lf 9329000506) (lf 1044949475913236548) (lf 18143619768329)) (node (lf 12819308721) (lf 900819988146356278) (lf 12819308721) (lf 12819308721)) (node (lf 1810525) (lf 1130525564072607792) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 891813891221798932) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 1117015862219309152) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167501956) (lf 9150539933640156676168) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778806307) (lf 738672804676943880) (lf 6778806307) (lf 6778806307)) (node (lf 3342661) (lf 7674755344256643710998) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 7453277329477995986980) (lf 79791760533807327459983364)) (node (lf 95668988559498) (lf 8486276978811053899804) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854107422429315212) (lf 138002265882632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 936859778536783880) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 1116978478823964700) (lf 891813893100847152) (lf 5436219409)) (node (lf 12282388627) (lf 981879282807029804) (lf 12282388627) (lf 12282388627)) (node (lf 12544308434414017740820) (lf 1130500274231050272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023607) (lf 127556100653068) (lf 2023607) (lf 2023607))) (node (node (lf 120407194837147) (lf 1035937874518523976) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 9150593966940080570422) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 138003609010270) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 6272586621870053474326) (lf 3162391) (lf 3162391))) (node (node (lf 15100813471) (lf 774704900767711256) (lf 15100813471) (lf 15100813471)) (node (lf 44535120453701) (lf 8486457149184428113996) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132963) (lf 738678302235164680) (lf 130307766132963) (lf 130307766132963)) (node (lf 3391821) (lf 828753601236353050) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 6494001599448057430048) (lf 1597573)) (node (lf 15235113123) (lf 100062672109592) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 8412724220483030745172) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726957799) (lf 765703198936973320) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112710479126669) (lf 123154362793995) (lf 1071984265669754916) (lf 112710479126669)) (node (lf 130303739125925) (lf 7527172387765978988572) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972615) (lf 1130534357749841932) (lf 14966972615) (lf 14966972615)) (node (lf 16040706222) (lf 6272568601973985820684) (lf 16040706222) (lf 16040706222))) (node (node (lf 7748434236364146507923) (lf 900819990092513334) (lf 891820490707484740) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 8412670155297269645356) (lf 105015777091735) (lf 105015777091735)) (node (lf 14966907031) (lf 1130496976098770982) (lf 14966907031) (lf 14966907031)) (node (lf 2105565) (lf 6051252713483388846100) (lf 2105565) (lf 2105565))) (node (node (lf 85837127663781805736230924) (lf 981901276059746388) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734412161093) (lf 1035944469373550650) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 693631310173929480) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7305658333195195957270) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 127555698163744) (lf 4630585349)) (node (lf 30239724199971) (lf 109958276907032) (lf 30239724199971) (lf 30239724199971)) (node (lf 1679437) (lf 1117012562409242714) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 127554757672968) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647199) (lf 125353386082328) (lf 999903582021730342) (lf 647199)) (node (lf 7449468967) (lf 8265096193911231774748) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 1130496975025029142) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 6272613637970259607564) (lf 679987) (lf 679987))) (node (node (lf 954848892909928580) (lf 1116992771199516683) (lf 891820491110137924) (lf 954848892909928580)) (node (lf 32439015923739) (lf 1116987273641803820) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 1130514568553513002) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 8191093040436098662420) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 119856096428122) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 136347495776314) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305041) (lf 738671705165299720) (lf 15101305041) (lf 15101305041)) (node (lf 3506487) (lf 891817189890899990) (lf 3506487) (lf 3506487)))) (node (node (node (lf 188423) (lf 3506545) (lf 855775199671664676) (lf 188423)) (node (lf 58827026571307) (lf 1117018059967332376) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 137998775795720) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355938164705535279146) (lf 108864402407432) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1695919) (lf 981870490002604060) (lf 936849888971980842) (lf 1695919)) (node (lf 401425) (lf 9150620974244193681436) (lf 401425) (lf 401425)) (node (lf 14295916739) (lf 138001058578458) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 828759097855049740) (lf 2023543) (lf 2023543))) (node (node (lf 1261025489527668744) (lf 136348770959418) (lf 8191264204709729747014) (lf 1261025489527668744)) (node (lf 17248542897) (lf 8412634131997808754742) (lf 17248542897) (lf 17248542897)) (node (lf 6241869853) (lf 138001998348358) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 7305793440084505690132) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 125353654567012) (lf 1318945) (lf 1318945)) (node (lf 12027628456416746422278) (lf 8412724213885960978504) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789603) (lf 882787994900283400) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 6051252716781923729434) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 3416479) (lf 104465954013220) (lf 352267)) (node (lf 26941055131661) (lf 7379517370382741323804) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 16846225416) (lf 5436465223) (lf 5436465223)) (node (lf 130307430383788) (lf 127557308121096) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11879587985) (lf 900814492802809900) (lf 1071957878195994672) (lf 11879587985)) (node (lf 12416491669) (lf 94565114003500) (lf 12416491669) (lf 12416491669)) (node (lf 14295916693) (lf 1130511269347491872) (lf 14295916693) (lf 14295916693)) (node (lf 206716307161204) (lf 1044946173620207628) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 981871590655615114) (lf 1117002667811340360) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 6644359235) (lf 1116992771199942710) (lf 6644359235) (lf 6644359235)) (node (lf 14832738461) (lf 1130534361507938372) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 1044919786011836438) (lf 3326231) (lf 3326231))) (node (node (lf 15100813457) (lf 981870486713761816) (lf 15100813457) (lf 15100813457)) (node (lf 1477224663142154308) (lf 8412697194487219961932) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 125909316706469) (lf 104464342319112) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211601) (lf 828755800259641370) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 891813891624452122) (lf 548869)) (node (lf 2886000675) (lf 1116978477548142616) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 1008918473831350348) (lf 128106595147973) (lf 128106595147973)) (node (lf 1062977070778040516) (lf 999887084514967560) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1663115) (lf 3359103) (lf 127555698196516) (lf 1663115)) (node (lf 33538393350181) (lf 819740901202378780) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731147) (lf 1130493675819008012) (lf 7449731147) (lf 7449731147)) (node (lf 909415) (lf 5903624713299868942348) (lf 909415) (lf 909415))) (node (node (lf 1812111379) (lf 981879286095626284) (lf 8191237171017337569328) (lf 1812111379)) (node (lf 1499191) (lf 8486403088396713525292) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 1130534359092019232) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315186360) (lf 828744804740546580) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143888236557) (lf 1008918475777507404) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1026930672914726970) (lf 14161584323) (lf 14161584323)) (node (lf 6510338127) (lf 1130534361642156102) (lf 6510338127) (lf 6510338127)) (node (lf 3162395) (lf 7674566193072293806102) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3473761) (lf 7674593220167616217120) (lf 1204363)) (node (lf 11611185315) (lf 119852807700504) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 9150611997831264501844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526599) (lf 936839987327189000) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552966797) (lf 94567060045848) (lf 7305703377987562766374) (lf 112711552966797)) (node (lf 792728653582860428) (lf 8486403079600620503068) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223439) (lf 1130500273425743892) (lf 6510223439) (lf 6510223439)) (node (lf 202317522370640) (lf 1044917586317459468) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 83418980732527781374738436) (lf 954863185889493046) (lf 1071964475802632260) (lf 83418980732527781374738436)) (node (lf 105015642742935) (lf 8486484153190006341676) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843401) (lf 1130512369261789222) (lf 1843401) (lf 1843401)) (node (lf 25636552814) (lf 855771900062990356) (lf 25636552814) (lf 25636552814))) (node (node (lf 88521223348365) (lf 1026937272601968724) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021381) (lf 1035947767908483130) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401457348640) (lf 792710503452475400) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260711) (lf 855777397755428886) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3391851) (lf 7674728328156437577760) (lf 4630683653)) (node (lf 1035927981061849222) (lf 112157300195352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 1117015860944126048) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080093924) (lf 999895880608120840) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302673) (lf 9329000472) (lf 7674737338654227218470) (lf 1302673)) (node (lf 11745452199) (lf 8265123215508996046876) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 1130512368188047382) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023603) (lf 1044923083875680268) (lf 2023603) (lf 2023603))) (node (node (lf 10256524826167014998022) (lf 119855827861562) (lf 127556906369098) (lf 10256524826167014998022)) (node (lf 1414162721943142426) (lf 100062672142390) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610379350219) (lf 101166881873968) (lf 122610379350219) (lf 122610379350219)) (node (lf 3449251) (lf 7674593213570546450452) (lf 3449251) (lf 3449251))) (node (node (lf 10805829787) (lf 1026943869671735392) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 8486421118188385828936) (lf 125907840311429) (lf 125907840311429)) (node (lf 17248821409) (lf 882786895388639240) (lf 17248821409) (lf 17248821409)) (node (lf 3473723) (lf 7453367393773962166294) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3375481) (lf 828755800930730020) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 774704901707366428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 138000118136840) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742797) (lf 999906875724562440) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288473613) (lf 1035913685262712860) (lf 1071961176328224810) (lf 3288473613)) (node (lf 3959873587) (lf 8264961094718503436332) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1130517866014703642) (lf 14698569923) (lf 14698569923)) (node (lf 974903) (lf 882806691430170636) (lf 974903) (lf 974903))) (node (node (lf 50029725442067) (lf 954873081494143048) (lf 8191291228506517274698) (lf 50029725442067)) (node (lf 17248428193) (lf 8412670160794827784246) (lf 17248428193) (lf 17248428193)) (node (lf 6241820701) (lf 16846225592) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 8191246162823429537812) (lf 3211535) (lf 3211535))) (node (node (lf 10625473221738958618640) (lf 126453166194790) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127007083520195) (lf 9150611991234194735176) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930162520133) (lf 720660604922314760) (lf 59930162520133) (lf 59930162520133)) (node (lf 3490121) (lf 855771900465643546) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 936853186433122330) (lf 548883)) (node (lf 11476967587) (lf 918828887084204056) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 9150611993433217990732) (lf 14027399365) (lf 14027399365)) (node (lf 1062977070777794724) (lf 792723697592205320) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 24740957888517) (lf 3473791) (lf 7674728330355460833316) (lf 24740957888517)) (node (lf 90673421238059478307651596) (lf 954848888547131420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448523) (lf 138001058463756) (lf 14027448523) (lf 14027448523)) (node (lf 61030076833871) (lf 6493920523659648335884) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403094675) (lf 1035922479140667403) (lf 1044946176036126768) (lf 10403094675)) (node (lf 1396180759362289702) (lf 8043699245025388494892) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1827015) (lf 138001058660388) (lf 1827015) (lf 1827015)) (node (lf 892989) (lf 8191029990041315360788) (lf 892989) (lf 892989))) (node (node (lf 18143888187405) (lf 1035940073541779532) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 1026932871938015290) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756454942) (lf 1130525566220091472) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 6493992586751244533782) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597587) (lf 3375461) (lf 7231916398394055458848) (lf 1597587)) (node (lf 15369347237) (lf 136347495383064) (lf 15369347237) (lf 15369347237)) (node (lf 120410282221763) (lf 8412724223781565628506) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805189808295) (lf 792726996127137800) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980976582794) (lf 9060171800) (lf 882806693175001126) (lf 7527046286980976582794)) (node (lf 1062946280693858444) (lf 8043699236229295472668) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223433) (lf 1130517865612050452) (lf 6510223433) (lf 6510223433)) (node (lf 202317387923504) (lf 6493947545257412608012) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 10537312403) (lf 1008906381418037302) (lf 127556637884486) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 8486511174787770613804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950549) (lf 1071947978631921702) (lf 16711950549) (lf 16711950549)) (node (lf 2105593) (lf 7674566191972782178324) (lf 2105593) (lf 2105593))) (node (node (lf 720662262378037388) (lf 1117009264881107028) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111478853827) (lf 1035951066443415610) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212113) (lf 909804095508938760) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244331) (lf 7674638250666331865110) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3539307) (lf 1044943975939096608) (lf 13221601413)) (node (lf 2617548809) (lf 1117009263874179096) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939107644646129676) (lf 1117019159479009382) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136355080077512) (lf 107764488110088) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433739) (lf 774704907143184412) (lf 1044949473899970598) (lf 1433739)) (node (lf 16040452263) (lf 8412724189696705167388) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229187940496) (lf 1130534358420930582) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859795) (lf 1044925282898968588) (lf 1859795) (lf 1859795))) (node (node (lf 819742003734659206) (lf 126452897726522) (lf 1044943978355015748) (lf 819742003734659206)) (node (lf 12819292335) (lf 8043681236124437119030) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029609626) (lf 1130512369932877872) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 7674638249566820237332) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 123154631311456) (lf 10671579287) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 8265096218100487585864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 127553281097736) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 7674737329858134196246) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 828759099465662500) (lf 40133852274697)) (node (lf 783720904639398026) (lf 8043555121041219354652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8117504253868195217548) (lf 138001863180296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892973) (lf 999907975236206600) (lf 892973) (lf 892973))) (node (node (lf 5435957257) (lf 85771235967004) (lf 1044957170749915178) (lf 5435957257)) (node (lf 1466531) (lf 900814488306401324) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 1130493677161185312) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 127555697999884) (lf 16712130743) (lf 16712130743))) (node (node (lf 85231410240267290920763402) (lf 1008916277022687304) (lf 1071984268622544976) (lf 85231410240267290920763402)) (node (lf 140750240481440) (lf 9150566945342316298294) (lf 140750240481440) (lf 140750240481440)) (node (lf 14832853197) (lf 138001998397510) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 1044957169273520148) (lf 3178773) (lf 3178773))) (node (node (lf 10625756950164750401552) (lf 136347495776263) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15503843527) (lf 8043735291414593568844) (lf 15503843527) (lf 15503843527)) (node (lf 13134604253569890156580) (lf 104463939616776) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260747) (lf 6493992588950267789338) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3162463) (lf 6493992592248802672672) (lf 1138821)) (node (lf 12013854883) (lf 1116987273641295896) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249747652) (lf 8412697198885266473044) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407277777123) (lf 891802890870751240) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000833945388945089052676) (lf 100064886702087) (lf 1044943976207532068) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1035913683047759900) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1130514566540247052) (lf 13893198023) (lf 13893198023)) (node (lf 16040902862) (lf 7453151215494289850380) (lf 16040902862) (lf 16040902862))) (node (node (lf 12013723795) (lf 1116987274916986924) (lf 108864403341382) (lf 12013723795)) (node (lf 101717107957927) (lf 9150503889449974857772) (lf 101717107957927) (lf 101717107957927)) (node (lf 1630359) (lf 1130514568150859812) (lf 1630359) (lf 1630359)) (node (lf 2056429) (lf 6125012668180596998164) (lf 2056429) (lf 2056429))) (node (node (lf 51129237020685) (lf 1117004866834595916) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 981901273039798330) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 138004683096174) (lf 14967070927) (lf 14967070927)) (node (lf 3522845) (lf 828753600967917590) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3506533) (lf 882806692772347936) (lf 872488965)) (node (lf 3691307043) (lf 1008916274136809496) (lf 3691307043) (lf 3691307043)) (node (lf 981897982156300426) (lf 9150612001129799385178) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9076843046387410583718) (lf 891806189405683720) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253963) (lf 116557292929048) (lf 999900283486847014) (lf 253963)) (node (lf 7449485359) (lf 918820093004709916) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 1130491477466808342) (lf 114912858317001) (lf 114912858317001)) (node (lf 974899) (lf 7453178237092054122508) (lf 974899) (lf 974899))) (node (node (lf 117108525670533) (lf 100064618692662) (lf 127557308973136) (lf 117108525670533)) (node (lf 16711622839) (lf 9150611975841031946284) (lf 16711622839) (lf 16711622839)) (node (lf 52233044189211) (lf 138001461362730) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195139) (lf 6493992585651732906004) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489035404) (lf 1035947770123173978) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182403) (lf 1117018059967332410) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321377) (lf 675621309442588680) (lf 15101321377) (lf 15101321377)) (node (lf 3522861) (lf 936849887629803542) (lf 3522861) (lf 3522861)))) (node (node (node (lf 882795696851353733) (lf 3441009) (lf 1071984265401319456) (lf 882795696851353733)) (node (lf 162730271342600) (lf 123152416636952) (lf 162730271342600) (lf 162730271342600)) (node (lf 114912724082829) (lf 81371712356360) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 122058139484168) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 900805696441352220) (lf 1044931881982099498) (lf 1695879)) (node (lf 3288719405) (lf 1026906484061798428) (lf 3288719405) (lf 3288719405)) (node (lf 5704933395) (lf 765696606900404250) (lf 5704933395) (lf 5704933395)) (node (lf 991349) (lf 1044926382410612748) (lf 991349) (lf 991349))) (node (node (lf 18143619751945) (lf 136347495383047) (lf 1044957172494745668) (lf 18143619751945)) (node (lf 12819308705) (lf 9150485880549023481910) (lf 12819308705) (lf 12819308705)) (node (lf 6510321755) (lf 138004279984176) (lf 6510321755) (lf 6510321755)) (node (lf 3260681) (lf 936849887495585812) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 1035953267681312868) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 8412697192288196706376) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 747680004065902600) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 1044946174291296278) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 3219847) (lf 7674638258362913259556) (lf 1138699)) (node (lf 1417261) (lf 774704904928591900) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 114357061681160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 999910174259494920) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 819749699509993516) (lf 909828291610361904) (lf 10805715085)) (node (lf 12416606373) (lf 1008900880973905964) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726246480931749908) (lf 101165808132128) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 1044942875085275148) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 1035937872303685643) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 1026920777712959542) (lf 5033730115) (lf 5033730115)) (node (lf 15101304989) (lf 16846225598) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 855768601662275606) (lf 3211543) (lf 3211543))) (node (node (lf 10805813393) (lf 819740897712504856) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 954875278302806092) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474425541) (lf 747685501624123400) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457357) (lf 7305658335394219212826) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3342687) (lf 828753601639006240) (lf 1138823)) (node (lf 1351717) (lf 1116992771199516696) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 8486511196778003169364) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777095) (lf 101166210138120) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552868493) (lf 126452897726475) (lf 6494019617145101828134) (lf 112711552868493)) (node (lf 97318390243469) (lf 7822320292945868685340) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1130485979774369812) (lf 16040714439) (lf 16040714439)) (node (lf 131407076245678) (lf 6493929530858903093260) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1220629) (lf 900819990360948790) (lf 909834889216999492) (lf 1220629)) (node (lf 101717107859607) (lf 8486457131592242069548) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568218308758) (lf 1130500274633703462) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1941725) (lf 6125039689778361270292) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397525) (lf 981901276328181844) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505183301) (lf 116555346772026) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690051153) (lf 720652908340805640) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277089) (lf 7674593214670058078230) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1071957877122252832) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1117002666804314136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 1026943867457142880) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608659657) (lf 101166881308680) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647215) (lf 126452897726488) (lf 127556100866086) (lf 647215)) (node (lf 11879702699) (lf 8412670146501176623132) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 1130500273559961622) (lf 114912724066449) (lf 114912724066449)) (node (lf 13651122103079349665842) (lf 855771899526119436) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1237015) (lf 1116992772475125814) (lf 936856487383924804) (lf 1237015)) (node (lf 1414163272303001642) (lf 900819985864540214) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 12765570287955625001034) (lf 1130517867088445482) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260675) (lf 6494001592850987663380) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 1117012563415990362) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 7822338331533634011208) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101304993) (lf 747678904554258440) (lf 15101304993) (lf 15101304993)) (node (lf 3522871) (lf 909831588400414742) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3359091) (lf 7305658340891777351716) (lf 319495)) (node (lf 58827831877675) (lf 126450951569432) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 137999044263944) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355929156955920744490) (lf 15570812936) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7600842271574581133446) (lf 1008892087498440732) (lf 127555698245674) (lf 7600842271574581133446)) (node (lf 11879702701) (lf 1116978477548781596) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 138001461231642) (lf 14295916691) (lf 14295916691)) (node (lf 991351) (lf 855780695619272716) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 918844284206678088) (lf 1044946177512521798) (lf 1269787)) (node (lf 17248542881) (lf 8486421108292781178934) (lf 17248542881) (lf 17248542881)) (node (lf 6510321749) (lf 138002266783818) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 7453367392674450538516) (lf 3244301) (lf 3244301))) (node (node (lf 53328528793629) (lf 1117018059967332363) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217785703672605851654) (lf 8486511190180933402696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 891795194289242120) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 6125039693076896153626) (lf 3342663) (lf 3342663)))) (node (node (node (lf 614411) (lf 3441021) (lf 882806693040783396) (lf 614411)) (node (lf 59926672416811) (lf 7527091322972686172188) (lf 59926672416811) (lf 59926672416811)) (node (lf 6376005711) (lf 138004682096648) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 1071971067906097160) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 918828891043889196) (lf 891817191635730480) (lf 14027071633)) (node (lf 12349489316) (lf 1116987273641410604) (lf 12349489316) (lf 12349489316)) (node (lf 14832804037) (lf 1130512368859136032) (lf 14832804037) (lf 14832804037)) (node (lf 16712130745) (lf 1044949472155140108) (lf 16712130745) (lf 16712130745))) (node (node (lf 981870491076804746) (lf 1117002668079775816) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5570650179) (lf 918844280247222330) (lf 5570650179) (lf 5570650179)) (node (lf 8265136760400524181660) (lf 1130514570432561222) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3408153) (lf 6125039690877872898070) (lf 3408153) (lf 3408153))) (node (node (lf 1008894837821505680) (lf 1008892084880637976) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1477220814650114056) (lf 981896876067078220) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 130307766132933) (lf 882793492458504200) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244369) (lf 855777398023864346) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548871) (lf 3473749) (lf 909828290133966874) (lf 548871)) (node (lf 3422871587) (lf 819749693805658136) (lf 3422871587) (lf 3422871587)) (node (lf 14027399367) (lf 9150593979034708475980) (lf 14027399367) (lf 14027399367)) (node (lf 1062977070778040484) (lf 127554086502408) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1155085) (lf 3383707) (lf 1071957877390688292) (lf 1155085)) (node (lf 26941055082509) (lf 9150404801462079504412) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1130494775330652172) (lf 6375989319) (lf 6375989319)) (node (lf 909391) (lf 6051198665889813790732) (lf 909391) (lf 909391))) (node (node (lf 1812127763) (lf 1008900883591462956) (lf 1044942877501194288) (lf 1812127763)) (node (lf 30239992635415) (lf 900814490588217388) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827027) (lf 1130494776941264932) (lf 1827027) (lf 1827027)) (node (lf 2056411) (lf 7231799298206673846292) (lf 2056411) (lf 2056411))) (node (node (lf 33537319477275) (lf 1008918476045942860) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235326147) (lf 109958276907066) (lf 15235326147) (lf 15235326147)) (node (lf 6510338079) (lf 1130517869235929162) (lf 6510338079) (lf 6510338079)) (node (lf 3195163) (lf 8191075027137100775446) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3490145) (lf 8191102054232423186464) (lf 1335435)) (node (lf 125905692565667) (lf 123151745237016) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 1035944469642133588) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 127008828350631) (lf 999890383049900040) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 94567328481304) (lf 7674638259462424887334) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 900805694495195164) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395977) (lf 138001058529300) (lf 53331750395977) (lf 53331750395977)) (node (lf 202317522370608) (lf 6051225687487578062860) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 10182981044251920580612) (lf 981884783385329718) (lf 909835988728627270) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 981879283881033772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040033) (lf 1130514568285077542) (lf 2040033) (lf 2040033)) (node (lf 25636552798) (lf 7231844334202947633172) (lf 25636552798) (lf 25636552798))) (node (node (lf 121506840682645) (lf 1035944471588290644) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926090784102505085681668) (lf 119853881704506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457250336) (lf 101164465094664) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326247) (lf 828759098526138390) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3441003) (lf 8191237162221244547104) (lf 4630814725)) (node (lf 1035927981531652230) (lf 1117004865827602456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 1035953265735155812) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 127555160375304) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433745) (lf 136348502523928) (lf 8191246172719034187814) (lf 1433745)) (node (lf 12819226795) (lf 8412697168098940895260) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 1130514567211335702) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056419) (lf 6493992581253686394892) (lf 2056419) (lf 2056419))) (node (node (lf 10256632915856673923078) (lf 119856096297018) (lf 127557309022288) (lf 10256632915856673923078)) (node (lf 4094124077) (lf 1116992771199549494) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 138001058758704) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 8191102047635353419796) (lf 3482023) (lf 3482023))) (node (node (lf 10805829783) (lf 1035951068658057312) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182341) (lf 918844282260521032) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345375905) (lf 891794094777597960) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522875) (lf 7674728322658879438870) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1677795333) (lf 3408249) (lf 855777398694952996) (lf 1677795333)) (node (lf 90068884532267570048622602) (lf 7379472334386467536924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 138000520839176) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742765) (lf 127556502716424) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435957261) (lf 1035913683047514123) (lf 1044942877098541098) (lf 5435957261)) (node (lf 3959840803) (lf 8486322023603420708908) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 1130525562596212762) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 891813890684928012) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 981894678989979720) (lf 1044949476315889738) (lf 50031738724379)) (node (lf 104465954111648) (lf 954863183674900534) (lf 104465954111648) (lf 104465954111648)) (node (lf 6241755165) (lf 130854232694894) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 1044943975133790228) (lf 3244303) (lf 3244303))) (node (node (lf 87046200935750735069642768) (lf 1117019160485757030) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503794375) (lf 1035937872572366920) (lf 15503794375) (lf 15503794375)) (node (lf 55531981545509) (lf 738675003700232200) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162443) (lf 7305631313796454940698) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548899) (lf 3440987) (lf 999903581216423962) (lf 548899)) (node (lf 12013838499) (lf 954857684640038936) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 1035940071595622476) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 101166075904008) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932933) (lf 3506559) (lf 1044942876695887908) (lf 42333143932933)) (node (lf 90673421238057828838834188) (lf 981870486714007580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448519) (lf 138001461116940) (lf 14027448519) (lf 14027448519)) (node (lf 61030076833839) (lf 828743704692031500) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013707411) (lf 94565113888779) (lf 1044949474571059248) (lf 12013707411)) (node (lf 1396180759362289686) (lf 8265060173910305767468) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 2023647) (lf 138001461313572) (lf 2023647) (lf 2023647)) (node (lf 761917) (lf 1044917586854330388) (lf 761917) (lf 761917))) (node (node (lf 33537319477269) (lf 1035940071326973963) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161633475) (lf 1035940071326974010) (lf 14161633475) (lf 14161633475)) (node (lf 15101321435) (lf 1130534362313244752) (lf 15101321435) (lf 15101321435)) (node (lf 3391773) (lf 828752501456273430) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597603) (lf 3391845) (lf 7305703374689027883040) (lf 1597603)) (node (lf 15369281669) (lf 918844280247222296) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300482) (lf 1008926170412744794) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9076870068535266394310) (lf 101166478606344) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046286980775231620) (lf 9328607256) (lf 891813892429758502) (lf 7527046286980775231620)) (node (lf 1433647) (lf 8265060165114212745244) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1130525562193559572) (lf 53331750363153) (lf 53331750363153)) (node (lf 958563) (lf 828747003226963980) (lf 958563) (lf 958563))) (node (node (lf 117108525670547) (lf 1026920779659116598) (lf 936859785516154954) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 1008900881645305900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950537) (lf 1130534359494672422) (lf 16711950537) (lf 16711950537)) (node (lf 2105569) (lf 8191075026037589147668) (lf 2105569) (lf 2105569))) (node (node (lf 990879889489084564) (lf 1117009263874179083) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571876035) (lf 123152416636986) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212065) (lf 936825693675814920) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375405) (lf 104465953898518) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 1044946174962384928) (lf 11074183301)) (node (lf 3288653833) (lf 119853881704472) (lf 3288653833) (lf 3288653833)) (node (lf 114912724082885) (lf 137998776573974) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030211084331) (lf 108863999754248) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695883) (lf 819740903148535836) (lf 1071984265803972646) (lf 1695883)) (node (lf 16040583343) (lf 8486511165991677591580) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1130491477735243802) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 6272640659568023879692) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 126450682773515) (lf 1044946177378304068) (lf 18143619768341)) (node (lf 12819292319) (lf 8265042165009354391606) (lf 12819292319) (lf 12819292319)) (node (lf 9224362949183415074970) (lf 1130514568956166192) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 1044931880505704468) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 1117015861950873696) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 8412670170690432434248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 1071938082556772360) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 8191246163922941165590) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4899086345) (lf 3506553) (lf 855780697229885476) (lf 4899086345)) (node (lf 95669055742090) (lf 8264916049926136627228) (lf 95669055742090) (lf 95669055742090)) (node (lf 8707800064226900869260) (lf 138001997414408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 127556636950536) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 1116978478555529244) (lf 104465954111536) (lf 3288604689)) (node (lf 1466515) (lf 918828887084318764) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509879364) (lf 1130494776672829472) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023655) (lf 1071957875780075532) (lf 2023655) (lf 2023655))) (node (node (lf 85232590831888008332066826) (lf 1026930675263766600) (lf 1071984269562069086) (lf 85232590831888008332066826)) (node (lf 140749837828256) (lf 8412724203990356328502) (lf 140749837828256) (lf 140749837828256)) (node (lf 14832853149) (lf 138002266832970) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 5903651740395191353366) (lf 3195157) (lf 3195157))) (node (node (lf 10805829789) (lf 136347495776267) (lf 10805829789) (lf 10805829789)) (node (lf 8486430125394151096454) (lf 8265096220299510841420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076771388835266596) (lf 891797393312530440) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342667) (lf 855774099488931866) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 828752502127362080) (lf 1204357)) (node (lf 15235080355) (lf 900819985864507416) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 981901274113589332) (lf 1663051) (lf 1663051)) (node (lf 128108608643271) (lf 936838887815544840) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000834017446539126980612) (lf 109960223064075) (lf 8191291207615796346916) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 85769020981276) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 1130517865075179532) (lf 14966972619) (lf 14966972619)) (node (lf 16040902830) (lf 7674512144379207122956) (lf 16040902830) (lf 16040902830))) (node (node (lf 12013756563) (lf 100064886734902) (lf 114361961480272) (lf 12013756563)) (node (lf 101717107957911) (lf 8043735273822407524396) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023575) (lf 1130525563267301412) (lf 2023575) (lf 2023575)) (node (lf 2056413) (lf 6272586620770541846548) (lf 2056413) (lf 2056413))) (node (node (lf 85837127663781805736280084) (lf 1117004865827602443) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55530236715075) (lf 1008922871206674490) (lf 55530236715075) (lf 55530236715075)) (node (lf 14967070879) (lf 666609712007053320) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 855775198732140566) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 891813892027105312) (lf 1409359877)) (node (lf 3691372583) (lf 1026930672914726936) (lf 3691372583) (lf 3691372583)) (node (lf 981896882577490058) (lf 1035947768177016922) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9076870068535266164902) (lf 936842186350477320) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385035) (lf 119855827861528) (lf 127555698212902) (lf 385035)) (node (lf 3154468903) (lf 9150503880653881835548) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1130493676490096662) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 6051252709085342334988) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 100064887128118) (lf 1071971072872398928) (lf 14295474325)) (node (lf 2039993) (lf 1035922479409578028) (lf 2039993) (lf 2039993)) (node (lf 52232909905995) (lf 1130511270018580522) (lf 52232909905995) (lf 52232909905995)) (node (lf 3219847) (lf 7305649324896429572116) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 1035947767908483083) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 126450951569466) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490641) (lf 693635708220506120) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359031) (lf 127555698081814) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3457393) (lf 6272640672762163413028) (lf 1105927)) (node (lf 162730942431240) (lf 1117015860944044056) (lf 162730942431240) (lf 162730942431240)) (node (lf 121509793849541) (lf 137998641561608) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355938164705535475786) (lf 15570763784) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433759) (lf 918820095219302428) (lf 891813892698193962) (lf 1433759)) (node (lf 401455) (lf 9150611967044938924060) (lf 401455) (lf 401455)) (node (lf 1745107) (lf 1130496975293464602) (lf 1745107) (lf 1745107)) (node (lf 958565) (lf 6494019602851450667020) (lf 958565) (lf 958565))) (node (node (lf 1261025489527685140) (lf 136348502523962) (lf 1071984267817238596) (lf 1261025489527685140)) (node (lf 17248542905) (lf 7822338321638029361206) (lf 17248542905) (lf 17248542905)) (node (lf 6241869909) (lf 1130534360165761072) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 127555698065428) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 1035953265466703883) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 981894677043822664) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504023779) (lf 792716001010696200) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 1044949472826228758) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 3375485) (lf 8191147092427720228900) (lf 106507)) (node (lf 26941055131685) (lf 9150359765465805717532) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 138002668584968) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 127556905418760) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 94567328596012) (lf 936849889374634032) (lf 11879456909)) (node (lf 12416606357) (lf 1026915279751823404) (lf 12416606357) (lf 12416606357)) (node (lf 12544308438262509764628) (lf 138001058627616) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716307161204) (lf 7674737324360576057356) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 711654513434574986) (lf 109960223342664) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033746499) (lf 9150611981338590085174) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 138004682752110) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 7231817313704694988822) (lf 3227927) (lf 3227927))) (node (node (lf 123705863938193) (lf 918820090991050776) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453641) (lf 9150539935839179931724) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474425509) (lf 792721498568917000) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490125) (lf 1044926383350136858) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 855775199403229216) (lf 1204359)) (node (lf 6778298403) (lf 109955995090968) (lf 6778298403) (lf 6778298403)) (node (lf 58829979639883) (lf 1008922871877861460) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407277777063) (lf 104464745021448) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 136348502523915) (lf 828755801064947750) (lf 95118293049477)) (node (lf 130304007577765) (lf 8043681221830785957916) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 1130488178797658132) (lf 16040845519) (lf 16040845519)) (node (lf 131407076245678) (lf 828744804203675660) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46731190509587) (lf 918834388602028086) (lf 936856486981271620) (lf 46731190509587)) (node (lf 135802102669479) (lf 954857686116761644) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843413) (lf 138001058676774) (lf 1843413) (lf 1843413)) (node (lf 140754267504860) (lf 6272613642368306118676) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 88521223397517) (lf 1008922873824018516) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 1117009263874179130) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332689952801) (lf 738667307118723080) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326241) (lf 8191102048734865047574) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 891817190561988640) (lf 2483134469)) (node (lf 127005875298467) (lf 954875276826345496) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140427) (lf 9150612004428334268512) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835915977) (lf 882802288551657480) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723245044590002182) (lf 7113736199) (lf 7305793449980110340134) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8486457122796149047324) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 138001058545686) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056439) (lf 7305631306099873546252) (lf 2056439) (lf 2056439))) (node (node (lf 30238247673875) (lf 112159514787898) (lf 999906882167226436) (lf 30238247673875)) (node (lf 1414163272303001626) (lf 918834384642457654) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 12765570287955625000986) (lf 1130525563669954602) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 1117012562409111563) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 8043699260418551283784) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709890896033) (lf 792714901499052040) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359035) (lf 999903580947988502) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3391859) (lf 7674593222366639472676) (lf 581639)) (node (lf 58827831894059) (lf 1117019159478976536) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323589) (lf 137999446966280) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 891820483057057800) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 1008892087766876188) (lf 1071957877793341482) (lf 1187857)) (node (lf 11879686289) (lf 819749694074175532) (lf 11879686289) (lf 11879686289)) (node (lf 1794259) (lf 1130511268944838682) (lf 1794259) (lf 1794259)) (node (lf 8121147495) (lf 7674638245168773726220) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437673631771) (lf 918844280247222283) (lf 1044949476047454278) (lf 32437673631771)) (node (lf 12416589985) (lf 918834386655871030) (lf 12416589985) (lf 12416589985)) (node (lf 6510321741) (lf 114361558278224) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 7674728321559367811092) (lf 3260685) (lf 3260685))) (node (node (lf 53328528793625) (lf 1117018061242564708) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736546106405347334) (lf 1008916274808094792) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007331) (lf 936831191234035720) (lf 15504007331) (lf 15504007331)) (node (lf 3408201) (lf 6272613645666841002010) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1155211) (lf 3473789) (lf 891813892295540772) (lf 1155211)) (node (lf 24741897609229) (lf 7822239228152575868956) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1130484879725854732) (lf 7449747535) (lf 7449747535)) (node (lf 7449960551) (lf 127558247759880) (lf 7449960551) (lf 7449960551))) (node (node (lf 14027202705) (lf 918828891312324652) (lf 127556100948016) (lf 14027202705)) (node (lf 12349489300) (lf 7822320301741961707564) (lf 12349489300) (lf 12349489300)) (node (lf 14832803989) (lf 1130514567882424352) (lf 14832803989) (lf 14832803989)) (node (lf 17249018089) (lf 5903633724897170210836) (lf 17249018089) (lf 17249018089))) (node (node (lf 981871590588432522) (lf 954875280248963148) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6644392003) (lf 954873077803057210) (lf 6644392003) (lf 6644392003)) (node (lf 1826911) (lf 1130517868967493702) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 6493974572352735019030) (lf 3424537) (lf 3424537))) (node (node (lf 1335331) (lf 1026906483658555416) (lf 1335331) (lf 1335331)) (node (lf 1477224663142137864) (lf 9150566957436944203852) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 130307766132901) (lf 891800691847462920) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342673) (lf 1044928582373425178) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p39153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x240e92392190596018c38b870706320d541a88241019603640db81d7039e00bc0ff820b036210e44818d0919e633646458d0b1a62354c6a781850a7609fc5364d0980b634246bd925704ee09ec6424d7b80b6496468a4d098e2e06c43838c891a12335c6788d3b1a7e0a1c0c2853b14d9240e0e980cb2432494465d40078596018c003820b12061c4c6bd81c906dd48ae43187769af70b2c9158007041601fc6bd80630f7a1c4c1a880dd06de0c14192924f24b6090c9308cdb1a8e359415a84770c4632fc02d810724ca03ac933c0bf0ece1cec3bb8148a4cb1b2435f926309221472931c6a118ed498665f81bf19b5339e92f8ce7038632ca92fc1bf0382332a92ec655198d496e03c807b19ad495666c81bf1979494e03f81a5241149264398772800f001c16580630d964924120522d80b648b2907d20f0e9d48f6165806312070c6412040078e2a0b2c03f8d7b054e1ef43838019005600bc90a9255018a03640db81d7039202ac05384390876060400381d31205001e015921503fe1c541658d7b054e01ec15c925300b6001c92c8cd91aa6353c083848b0a761954213923d02dd1e2e427878aa4b3094413b8c7324af0ae403d8707090a195459382650f561cdc3b280bf01de333c29d8d02800f342c6688ced1a2e345408380ef000d49561658351063234346a3825118d1494e38a82cb1af60a9c928835106320c9465f525180564854017870701b2075c0e98439197a32dc6598cc7199609dc32a853b164d240e4818cbaa4930c6417e522b8e2603d41b74d119a2231841fa8d12920733c46988cd71a7e34ec07782b500f2041c003c48b0a76001a3dec7151206492403f87bd18fa0b2c91582a71af7084c1394047840601ec23084551af6362c0238375002147c630783e098fb1ef468c8d2f049a31f23ded24912060a746ab87bd00c60b2c10591f10481493e0cf9232a49b093c6ab524b90ea1e1a924c9032456491e38a924585520ab404182c724870834139524190e61f5291fc47b00be07043f6c0bf0ece1cec3ec83da8e7f21d43b2400782de1e1c3c587370e7e1d943f680bf000e108a481c9031ad148f63c5884f0fd948ee3cb81e6a44b041c02d9224a473037423b923783ca02fc91ad20f0f2d48ce3839231810205ea905d20b030a01fc64d522f8d961afc0308063065a480a916c107244f02fc912c767242f1cec3bb8144a42b073c8fb4cb182160532481c331120648646a1871724020d541a98d051aae4854077827704f6346464d82fb00fe012c0538cb1030206bc63e81cf23ee055401b8101241b07948f7c1230f321dbe43a876e9207240c6b4833123de0d42481d2270e0e241448192172432350c36486bf018a075c0e981cf0392364c6668ceb020e4834912522b86a635a290cc083243148a622a8434a35302148d452278e0e1b2435f81d703a6073c6c98ceb0a7648966c59223a37a1472910c889243f21ec422521d8636053290dc2c101ee0b82908c70724214866163826ea42f485468283551ad148560db8707037206ec6758ccd24270204908c11302fd483e4398762a41b33ac682920b240e01e438b87070a762c9c579825f14da05bc0d881af0f0e1e2c02480ab0e6e1cfc21d87650fda108c05f837501e235ec2308d8ea41706040c181851962326c904c049014d481e3838487090648166c291bd1b15480e06880d306a1480606291ff818e0d428fec063059647ee105824090af018c165820b04851d1e3a38856a3f31b74392917b0ded47de38391f5810205fa8f9d17b0df147c618c8d68a3df0b2c1608d570f7b34bc1278c7c8e971d2c3de51ed842a085c369409b8af6026a8f5c23306191bee27888090df61d263a4886ea3d315840f085a4a3cf059c0cb51e590ca1d363a6888523c71b7439351e185d60bfa8efc20f00614776106804b0461476e37287268f6f221c3db51d98b46475e401887b104147562b6871e8f231e44402c86b10091e063a487809017221c40547458e8a1ee418751d38da64746015802d0bc1026e0fa809b0361473e363918ca39b0b1413651cb8aee19d41e0846aa3931c8c3528885110e21428e3c6f70b461336434886b1045130e26180c90999471600b802d0795470e041820d23830b1c13651bf8e3615cc0fe81c906d116fe1c485bea37b021424a8389087146ee06280c90b3146e606480d903f946de03286ef07dd46d63ed91b3909e1de2310c3ef0c2e188436951b1819e035401851af8dae17c48d6c711106221ac43e420f841e084436951ab810a31e48d4c4970871469e3818530a34b127c06e51a38ae611c240ac87310294686085813aa33f15cc23a519d8cf21c7a8cdc4910995171e161869c8b7f021424a84308b6f171c2df871e8b5b16dc2d6871ea333124426580c50b31465e639853b18f116be0e581fd0e5e16bc38f5193810a0e0c8c95195839616e42488598a327113c2468430a323138427186d105fa463e1178229006146362bd871ea3171c444059189910e21da8c3c6d50df217ac8c2c867105f21ec417518385121ece38887b310b221fa8c0c67922ff15cc38f44c18da21b0c0e681cf065512e625c84c101b945f636a86dd0c7219f437c872522f721948bcc887110945de36a91758dc21bea8b9c4db09ba00c2224c66b0abe112237bc6d50ded45c625484ad180d) (ReplayFast.packedGroup 6 0x162e1a98355199e47cc16582cf0b164a628f9d2c119664b6c50d4ce99ab24bac18d92f905f632a49768a1a91871b7437c431b86364b923dfc6cb2595162e9508cd886370c6c37287070e260bec19b858b25d6314466e8ca901024bb45308a4f0f7e0db40e2817b03f229542c191f323c51efe9758ca925da0b941af88c3067e1efc443886522ed230e38b83470692284c50188bf853a06d22c5c33706360bec372870706aa480c1a98ce90102073c97a817b06a2298445f88c3149e060415782cf0daa1ef42c58cf32422319c92c80e9246d4a663998d1c99d30bec172871725e206bc66c8a0306920cfc3e18c5d10d6093c3dc830c86371b2c17e8301023a4be41aa926324060d4c18d929919a23364125873719a633a4167861f048d4be636583010d7e1b249758cdd1a1e04f408691f701a2035c0e88c6b049a35d4690851d0c46091a406c87b10194bde20484c6a5eb351c38b870706aa0d4c0e7817b06a206d4167808725e6050463f873718cd4bce65a831b02aa316a978ccdd193e0d54667815518b94bbe08e92ef19ba0d5418d92db199d4bbe383810d24c605f4975819d19f2054c63552e58d964b946ac52ed82a231aa434c86b10d14bae66e8d4719810c6e97581d31a8e0c6c0a6810b193d4bae659926319394ba665f92e79a8e336a401c87b10054b9617f926319b54b8e21c8d6ea5c309cc69a52df86a6336a96ec1f906d94b6e0a98c5ca5b335bc2428d76a5ab020496a52d7839e0d4296ac27104de00ac06b91f6a5a732841b74d47839a351a967c0810e0e4b3a968c0810e0e00d401b8c8f19524b3e08681a302f9494e172833e994303d49294c7f82a60544650924f18fd4b36167874d89261a6a2c5c2d30df21cdc432858b0e994b2e93182fea587335c32a8ce2816b0b4c9618007016a4b2a961c0b525864b2e68f824f18d1465e8cb8c5ca59312ac20e8d86a5870b3c9618351064a1a5c31592c5258f1b2435f851ca58b127c34d52c3816a0b4c0e49270a577124c06e4d7b85620acc68d4d07893e1662651c05b1a7e35ec0e18148816b0b4c05a87332576328c961831918c6094417d8d06a58702d4169873324d70b3c935835099470b3c96083550d7e1b24651806306320d4412381d70c561472651c717035e32e46778cd31946053c0c189f2a583074c18d8350a5770b4c39982cf039e4aea95fc2511a0d4af6167869aa4c7043490a5209818a032c904521d80c2074c90e40b5816a0b3c931926b81b21a6a931c0b5059e4aea8d5ccff0376331a05ac73b016a06dc159805d24321c1c9318b2715f6093c95681690b16319463d8c5d040a47dc132802b002e00b4080810d0f5a08c48d58c5710c61804639873918da0dd40228010a4c71cec0db87bd24320d54942926b256e020493180db25770cc41a852b7a53232cc0dc8cb4a4d71cec1aa81b71a8e4a840dc926aa50b06dc67881b90376335c6a38cbaa4c7195412781b70e0e316c63981bf0872317401691f68e770b4c39bc7bd0e66093c39b848509121cea39bc7bd0e664adc12780ef00ba0ad400392bb18ca01ec05f87650e6e1eac93182b505b2081403d87070d8e1afc132865518e61cec8de86110c724a12931c20500f60ad413a924704ca1954639922924c54aee04182c704de491c14c92aca5731c1c69d91bd1a714ade399835524d54ad63838435253a10ec959c03501294ac6102861104794abe0839266a55b092c1278c60a5571e6c3a9c8630ea54a861278c5ca4d7093c62f473b8e0e31cc8de8c6e8e671ef415a8007254249ac39d806103a60c6c1aa8351019a036c1638d1b029a351c6698cef03724a9438b8707005a042c21c8ca3035e349c0c1865511d22b2405f853b0ec634ac39985990f2e166c0f4473b800e49ac95087bd0e0e32e439d81bb038633bc69591950d4234a2935c07500f201ec6698d1b039e49aa950c0eb18c51cee0038cb900b61ef495282b5017e1d9c39d877725420d5467752a9860a499a950d2a102a6318a950d2a1254f016c0a252a58e0e12142448d27237a3492933c05b24cd4a86080810725414a8e44387bea5434854669529f81b20d4294ec707010a46f421a8c9308aa35fa94dc0ef01d6317a94cc1bb037e333a94bc6cb0d7e07241aa832d06a14a5669386111af91d6e43a875aa5271c1c6698ce30c2246f467051898d7a1c448c4885ca5231c9c442c71123122212947d17910594a366bf851b1b194a2e02580a68f431e84944c8750f554a1e0fc836ea50b1a0459b52838372061405f809525031d8c4398758a4ff1a045db5229891a48a293ec485091235f23a1c7dd017e1d0c3b5527b8e7649e63b380bea4ef02fc1ee876724eb218c3ec52738c2249ba914c07f0e0e48a2938c71306dd49be1bb83e0a4db18441ee526ba3ee0b1c934c02b04e549961638272a4c3493c6795211837206ec66c92111979496638384850912495e6a791bd1a99494632a83770a7610a26a3c0812421240e8de8d80800f001c92392190f7a240c6a38d329af70404083921519ad351e3de800712061c4c1b78d470f7a001c4819247059607241a88305064a323465f80631af606fc083805b01ca09ec15c807b24a2495c06e847724cd495e07e86a11ac1494604289110caa35726bdc6cb19b648cc0ce82fe9a8f1ef400389031a8d3426042848d01b9)) (q (ReplayFast.packedGroup 6 0x4b7c3cd879d10c6213c39c87770ed24c441278237046a33646a98079020e02fc008848306e24c1a988c153036e01640018144a5bf4894346815301d206dc0f592df0ef2213c3b481d701d2051c0db8059049e08dc66c8d5300f2167c05f8d5124b24b346ab52df836e054c912814700b2093c66c8107028948960eb83531ac648941268d0ca44b051c66d807902a603a40db80d90196016414992fb1a66079491282b70f3a02fc427847d0906121c3af92b51ab91a360a3824f0d1a1e9696f8cd88d1b06dc127815301d2016403c810725e648dc3bc8181030a213c3b487a5049a1a341a98c8d251634323b9c7731a41485e06c80d70d35481e0838079240e05b23b9c14702a603a40db805919ba041c3b98181242e07923b9d2230ee600d401c8c8f1a1e4a2c970c24f1a911dce0a38cdd020e054c07481b700b201cc3a788730ee60512967c0d7019607fc10292e0a447076c09e814703b20fc49678d71244635ac1fa92b2a59f0fdc959c50d1ad9488e0a38cdd020e01e40a980e9036e03640628059028a1dcc43987590f2e488c0f3859b098a10ec23092b3191d488e06280cb030606146548c8f009211840545217a42e1e6a903d2170f11364601a8d90a3e3183c34f4d91830a024a346c1b701b2035c6858205056e02fc11e92590c1e1a7c6ab4147839e1a3469081d11a8e036406b92fd259e18ac90381468c571c1c35f86c900f601f49118d3a828f4bf40e78d35262207140e7814702a633e20a3c1cf25a247c46c89311039e06dc06c80d701a2032c02c8707028e05f4015802d020210e40a18779109e1da43ed80bf0572090c6b78d770c1e18ac9378d6ca3e303848f84ced856235220a3c1cf036e036406b805919da47c40a380bf05721a6c6bb41479b224c440db8059028e1d9a8f8c15d193e071406c80d701d203b46808c83245247c467f4ced8302057464f81c5039e06dc02c87170e26021c07081b5262a096c13f80bf0ec621cc3cb8ced05f60daa98ac0e11b224c440db805901261d740a3c8630eee051a967c1d1039e35ca6c9c0d901ae12042428d811b263656315869e9b2336540e883050d1a34ac97e8d3f02ba327c06c80d701a2032c38382411b2200bc98684391b2619546c44d958d1a073c69080d901ae3654903c48b0d36481a6cad2fd2622073c6ca87d50fb21f6c4398863109e1d643b387791a6a4b3c15c8d77261a35d28f8c6552629344606c80cb00b21c1c68a91bd0872344c1b883831a220f6a6cacd952639092606c80d701a2032c3838d6f237a10e46b6802f06e247c4124531d860a073c06c80d701a2032c3838241005e4b8a6cad2fd060a057464f80d701a201646ca8655048e3504307862324de34e28fdc0d701a247ea6cac30501ae034402c82470c1e49bc6c18d850c4636526c1c62b261a360a98bc3f507b94c4e3078242a61b036406b861f0d3d1a3698881c5261a1a34074929b19e51a36986931302ba327c0e281d1036e036406b8059049e09346798d0b0d1a213c98b531b8916481a98cccff237a33f298bc779036e01640a98146a61b093498653158d363412986d31302ba327c0e281d1039e06dc06c80d7019601643838cf91a1e03a40a982931a6a1a3442787790f3a050c0f2810126194c4e0ae8c9f038a07440e781b701b2035c06580590e0e33e46b9824f049a08dc11c80e91a92343c1498d3500f61a6c6bb848b0caa02fc6b78767237a10e44318d6d06e21f641f05235817e48d40f553119a8e073c660530f8e0e120c2438cc7237a3312986c18102f94b3e0e781c519f2054c0db8059259e32a40818144a59f073c0e28cf901d207446b981b701b2032c02c8707259e0434647817d00ee060405f848308fa121c95a8d6e99db06dc0f28cec8d1b0adc102807b0ed21e9405f823d0c1e1a3434f92071b254c2e16092d6a61348ac3c4473f802202fc39f8734a48701640a98cbf25d206e42888d630a2a356c24380bf0ece218c3ec83df0c1e184434b8d689a17342c698808324850a4e1068292a60f10e46a747d190c61f42982c41107951f763e487dca60701fc14a826ea6030b0c34d5281a50202fa97fc765017d4bf604192a0a5f706040c2928b19190a4e041829304e148f6105923ca5f3016407092f8994f054465352f9812601cc97ac7530eb94bce08381428b17018c2c552f19186094c3d4886c91871b5446152efa3ee04340da52ed857a09ca64fc31b0662327a965c8890f8321ec3e0523780b203a40dd81e5028631fe915879a82f70204383817b0e2e47dc08681b5010e351c63f4c9f993e351c18d86cb0d7e4b2c1954c7f98fe32740aa8cb4993f327c62e51f386620caa3b0c7ff0f921d8264fd237193e0c6c66e8cdb0632334c12691f2a51701fc07b829d25154b961ac8cd8a5b708741805237823a48dc18d52a184260b1413952378d960cc417f5211857e090237cc6f9241f1c44433887b10f11ea642c87a8a40702fc9078072a3e70bec6684ce985861d3250dc69b19991d261f3851c8df71b5426885570df51cde3a488088b170afc8fd431ba5ca0c6c4a889530b164bbc515458b8636162c9758ca925da28aa2c5c31b168a25444a98a2b25ea4bc218dc7170e0e0c6c49a893719d24b941aa83530b16351c93181cf06a205ec16781b5010e286c9798c7f18be06ec0a787371b7d) (q (ReplayFast.packedGroup 6 0x4c340b18cc3174e34dc0eb8d351aee4cd432a8d6e9a6f1c1c986816319862e9c9289217028e076434087bc99874c340b19251036e01649718cc303ae4b7c9038cc099874c349289317242e051c0c492fd24b606dc02c81d90f7a330c05f82b91a6e041c65d4cc3a5c64c3466152e3a61a494498b921702ca4b8c0eb8d37265d4c3692883d52655058e0b19251262e485c0a3818925fa496c0db8059266e4c3405f933b26614c369288249028e062497e925b036e1d9443a878702de041c9868cc0a66f058c9289317242e051c0c492fd24b606dc02c816b266e02fc69b933b83ae4ce669a82b91aed34de0c492fd028e06dc06c80cb00b21c1c0ec87bd057233c465d8d3f0a764c9c69d87790872213c1b883830fb60f6c1fa8d36a66f06dc3b388630eee330c2bf81d725be4ad699392b499871d8c439879724a209240a381b703b20d4c67b8cc32627054c0f24cc3a4a24c5c0c480d901ae03440658707199614ec663843926260e0c6615251a62e485c0a3818925fa496c0db8059027a074c95a8d351aee0ae405f876510ea1fa499a92511add4cd60a3818925fa496c98b81b700b2485c6bb8d35057202fc06c80d701a2032c383933388724c4c1c18d6a82c70f5435f86c902c64ccc0e381cb0a394cce97181d725c6074c998c3d5258d4cbe97181d3049206241a99317028e4bf492d81b700b202fc3b388630eee33dc996d327197d4b8e0c09317242e09240a3818925fa496c0db80591a6a35dc67c82b90306061405f8ca9191e1d94945920910ea343c13a87350f564b8a688c275028e062497e925b04c6099c1018d190caa3442995c1cb258d337e98b92170312051c06c80d701a2032c383931f08724c4c1c18cdea65314042984cb7887610d20a2c15102891dce65d8c81196e48241018772a64f01640a98144a64b0314991c0d705c14c863399188a63f062497e81472587327c9618ceaa63b195421453138ece218c3ec8371005e01641fa931307b94c661828240a62f485c24493158f7a35da903c153240d4c3e1a98d62a61b0d4c65f4d918ea61ff2124c18904923524003930d1aa9092606c80d70d36092213ec74307bd09266c8814703124bf492d81b700b2001c68b92df19f233746288d771a6a35cc0e38733198202fc0838765049221d432a853b0f0e1eac3f4817102de109c214833b0672159c390800f06fe0df413e82648e6712143838733091612240e5890299b346f46c4427d84fa4622124c1b719b202fc3b388630fb24aa412452e383124bf469a814724b6036406580590e0e00e4101801104ca0dc432a92e29b23062406c80d70d36001c97e8d17028e062497e925b036e016466e8d770d0e3642983c153246d364605f82510ece343c6c8886323f633043bb8305259f054c979527da4fa36142408d8aa56b4c546b952938ec602fa936d2291add36466878d59063a47ea68bcced1a69062606c80d70d36062267dcd550c3a353266cc7070906121c6b7868da37a35b20c4c68d03a60624668cd77057634820c4c68d03a635dc34681d3263206246b9490392063622627c20d049a345a0c4c68d03a6313c0c48d2101ae093c659c24d1a150626627814703123246669824f19b1313e2458c4f028e06dc06c80cb00b21c1c6488c9f19a632cc92d8cd7258602fc32a91bd08721d9c9498ce106e20e0c4318cdf0fb24c5a659c147052609346684c918d1a071c0e98cf90916313c0db805900f202fc0c4876310e61d6434681d300f2035c0658d3504de4c0c13a8d91191d06262458c4f036e016403c80bf0ece218c3ec876510ea1fa43d587870ec621cc3ac868d038e074c06c80cb0e0e06248de8435087210ec1b88cb3070612849148cfb24da32446498185256949b603c8d23190e00ec0c28094992301e402c861107ba01a41fa9283192133ee02c8cef19fa33ec65cc611262d32ce06580d90e0e1a340e981c7091606dc02c8079017e1d9443a87870f561fa40c4843906e246f43b388630fb232cc6778d0119fa0fdc9364cb38d1a071c065870701b2074c24581b700b201e405f876510ea1e1c3d587e9031210d421d91bd0ec621cc3fc8d711ada167c1fb84b2831301e424581b70e0e33e469092cf18a235bc29d8655174e0994213842906720cec3908188989f1a340e381d3143703a467c468d8d1a035c0658cb9143632ec139820d049a32da50dc68d01b2035c50d868d19720adc98c8ccb261e4c1c0a38cb300f2313c0db80d700b21c1c98e8cc70a7619545d3872106720cec6609297196a03a405f876510ea1e1c3d587e904ca109c21481898ce600341be837f231206240b7531da60e051c6598079036e036406580590e0e46f421a8439198a10ec016801b06e20e0c3088cc300760fd41ee87d50fae1f64439887510c61f3439a8767074e004405f84e9020a03a40708c9d196a32040d2813aa6331a340eb931583aa3302983c0d7019607fc102827319751cce383848509124c62346c7330d1a4c1c67c824f1ab20d7c6a453118caa34d2983c0d7027a1a343999297049e33dc1a98cf2a5bf072c0eb8cf8a4e304dc282485f90f6217c35e477384ea098a399c68d19de035c09e92971a411a363b9868d0e6648961a98d1e8e671dcc34681db01b2035c68e92710d361cca346c1d701d2051c0db80d901960164383868d244a) (ReplayFast.packedGroup 6 0x326e643824d1909051e29d81471ade0b2c1608caa83b303a40758c9b19fd051e0c4853b1b16051c69d82b92636070403c805903b202fc07480eb19fe353c1ac8d6e83b3062429d81c1001601643b388630eee35bc1a883050ed6349c0ec8006828f14ec0a341d9864a0d640ec92cf19fd1dae1278d5d06a6353a0c4c1890ed635043b9476b831235043a681890ed6350616182cd199b354c1278d2a8ed71dac34d477988f201641bb8778989f01643bcc3f707b91dae0c48d8d019e12746c08d730ed634fc3bc8c4f24bd1de6005835107ee06246c4837708f2016466683051b1211e4076807900b21f643ed8863109e1d9c3bc80bf05620adc6a98d2b06b20c9468192cf03b133361ee8a1b8c1e1a5a3b5d2a1143506260c4876b059a0b0c15780db019a14ec0e080790e0e33348de84352452113c21c83711a321a543078cc31a470164243927b1a21346607580e11915344602c87d907ba0fd4691824f1a953366698824f1a35333616682c3195506263b582cd05860abc06d80cd0a761c1c65591bd08720dc40c48d29049e35420c4c18919873494657c24f1a9932ae6a78c9d849e349a3b5c69b0a761afc364849d09321dac28e4c9b86b2353a399c08304e6008438a808304de09cc06e820d0e65051e04192a1028d326601180dc990309dc05a4c4fa582358a50dc273189e34aa3b9c4990d351dae6b782cf25823572399c0f9055909a604182c904e600bc38384990871062603c80ed07ee48fa0a3c2731a4e08341268d148017051c0e480d9001603b40c48d711ada031420382498b86132a0c4c1470396071c998416d9ae635c4647853b24d9058e69f8c891a7a14ec9148d3a828f002c07580e919e6051c1a98cf6828f286c005c189028e036406b870702c6002c67091bd1b2a4c7a005c163028e062497e925b036e036406b8059001605b40e381c90396011c65780bf0eca21d43c387ab0fd235b46ca87330e0e35b48de8d351aee3304083817106920cec6288d731ade195498e8427001e0df41bf85670e424c84132416d8016058c0a3818925fa496c0db80d901ae0164383824903ae0754023921704d205b48de87330f0e21d43b292d9017d1cce0b78107198109a690b824903ae058c06c870704d21ccc8de92d88e67361467e927d08fe061494e4269830209a490b80d701b206240b1824903ae011c0ea800b028e4bf492d81b700b21c1c05f87630eca21cc43a874f0fd235dc6b691bd198233e46b7922302a64c74002807284d3485c06b80d90312058c12481d7008e075497e8c81198509260c492fd04d2485c06b80d902c6011c3de82b90492107e1a98d3284d3485c0c4824902c632bc005814725fa496c0db8059017e09a41a981d30f7a051c0c492fd24b606dc02c80bf0eca21d43f4800b0e0e107c39991bd0ed60034083931d198d1dae67b814703124bf492d81b700b202fc3b388630eee4cb2399c1631ab5107e0c48419a5fa34ca134c76510ea1fa43c3925b036e1c1c134816f001a34d46b68d77237a4c746b74269818a032c38381811a6a35dc6b68cf9237a060c0c28d6f1952323c32a8049084e10ec05442638ed602fa005c163001607240e58cde83b3332c29d8cc68017058c0c480d901ae1c1c0ec81d7008e002c0b691bd1b2a4b620b6c1d702c635b2023c0bd057235b46ca8d768017011c0ec81d503ae058c0a3818925fa496c0db80d901ae016438380bf0eca21d43c387ab1ada46f46ca8263083205b4005810704d24974666441983b21d9c431877703ae15fc0db816b256a33e2131c1d7031202f697e8d34808f07640ea8773242e011c3998d04808f062497e8163190202f40b28167030209240a3925b036e0364062805903060614023847f090a4a746638cab192a4a2c9048d1504ea080c13187ad10c61ddc9934047830a02f40b281671a6e482c64d8479083e106413a829d1b1e2e441338d19008e1eb4431873899034ae42428d428ee707640eb818925fa326499c81d9028e062497e925b036e016405f87650ece21d443187ab0eee4b7c0b2816703020754124814703124bf492d81b7030606149938c9d19024a2c3b94cc3828e062497e925b036e016405f876710c61ddc0b180d701a234e46788cbb02a64bcc18282470c46350264cc1630312036406b8d830d3d07660b1814703124bf492d81b700b2330c6578cd903b2364c3de82b9017e1d8c43987971932344466593131a0534460c492fd02c6330c0a38cd903b2364c3de82b9195e496c0db87070a7648148de8cff1a22331a902c163028e062497e925b036e33f46628d1182a648b264cc14703124bf492d8163195e06dc02c8cc319b207646c987bd057202fc3b288750f561c1c0c081671a2232646c04d1182ce06040a3818925fa496c1248163195e06dc02c8cc319b207646c987bd057202fc3b388630eee1f643b288750f561c1c29d9205237a33fc0c18185195632549458d11241148160b281b719fa4c9c6624d93849206240a381d906a6058c06c80d71b2a356a66cc16303a6337a657c0d901ae1c1c34d931b1b02364c66c4c999a0646f40c181851b1232bc64c8655241209d41334d378e0e481266fc7071ada35cc8de853b1add330e95c853b1a7d058e0a3818925fa496c0db8059242e4c5c0b18ceb19ae337c15c80be82c7485c0c492fd0e0e)))) (q (q (ReplayFast.packedGroup 6 0x3fc691d22f01b9324e24487070016166402c83e10c22324a0b5c16326024c542448707028e002c2cc859b00f201641fb816b085e348c3088d251a420ae41ac80bf037233ba691c05902c6051c383800b0b32166c1ea9301262a0fdc0b5842f09121afc363863900f2348c93f4d2587aa1c1c94a8611010a10e468d802f25d910be24483d50e0e1d8c3b3887310c61fe43ec84b307b60f7c21d8371085e4a520b5c3f707aa058c980931509121afc363863900f201641bb83db0fb2218c3b3816b1a4705a405f82bb1b2505ae342927e82c7051c24d849f02c635b40b58d4d000e34561278d2482d7051c24d920702c7051c24f849102c635c40b58d51000e321e1278d2882d7051c2488d2302c7051c24f931502d6058c133c0070d4235220b1c147093e05ac98a81630572125c24d847700f2016436386bf0c7232ac32a816d017e05a4133416d8ece218c3ec83f700b2321a0b5c147092e34540b58147093e4c540b182b90192036c03c865502da099e3428bb682db183c3bc87d705c221d413a87ab04cd05ae0b68147092e036c005816702d6358c6b7835106b20c141928cff260e331a6b1c47700f2051c24f931502c60ae402c8169017e1d9c43187d907ee321e1bb83da82db051c0b1849702da321c68acd6f06a63572643c147093e1afc24d86c70c724c5432a8bb70c22364a0b6c147093e4c540b182b9092e11dc06d8079001601640b480bf0ece218c3ec87a31b2608143088779047a360c6b74163828e127c0b1816d25fa001c69a416d828e127c0b19315092e126c23b86c70d7e18e466c816d02d2320e93f86110d4234720b6c16d083f0ad415d8d1c82c7058c97e841e82c7051c24f9315092e126c248847700f2016436386bf0c72321c68a926d02c6062469a8d1b06b20aec6b192850e85058e647816306b206e4641526d8e2e1c54043844308e22e443458b8e990f11dc03c816902ce49b465781630312107e20f8d3482c7051c24f9315092e11dc6448163190d49b60a3849f262a125c23b8d3b1a4e058e15d8162995f00d41bb8443012a1d7443187d9195d497603182bf01b934163838c97232a320a65cc3d50e0e1b1c35f93010c7249748ca8cff1a0a33bc32a8cb8a4bb361c6c786551a2149463838cf3232a3542926c707249a465467881891905493664b81891a7934461ea86c70d7e3444694523f88fe34ac69b522d87f212ca912c0850e0e10e41c18023086a1c5415f8c9901ba03dc8cf4d95859a3652911c2bf0d3533ee34a824f19f5482e1fb92098b62361a6a1c0c901b60b8268ad29524fd344e24f8d2a908b211443d88890e4532be02c83f707b53216642850d1a4932162868cae82db32ac03c8059017e1d9c43187d900161c1c1bb816d1a3a321406d859907b60fdc649c5b11a5132160418273041a4afa0b6c37700b202fc3b388630fb2350a0b1c08300f2016405f8147057a0a4c0c4826f04e609d40ff81630a1a35f43b288750e6a1d8c439875900f201646898c93007205b20b1c07900b202fc3b288750e6a1d8c4398759190a00e41268d27190e0ddc0b14c858eca21d439a876310e61d6403c80591a2a32141bb803502c7058c0494d6380b249ca6a1c61107c134ae166869a99bf16c469e441b8836337a688c639197318445db4189857a4c0a0a3c189028e35cc65c8cdf9a564c3c0034cb9828e106e987824f1aa505b66a080930836058e0b28010828f062400581471972058c07480e101da05b41659205000d058e0b18189028e32e498a82b9010a4c6c0e0807900b21c1c05f87630ece21cc43187590ff21f646b180071a92337c6a18d711a2205b265bc27b196d358e0c4931b00f207040b1814719724c5415c8059017e1d9c43187d90ec621cc3fc800b057e32649048d239ae20d4c6b04d1184f6123465bccb71a8132e60a38d11197203ac07080ed02da0b046b14cb98312051c6889315010a1c1c06d843907060dc415791bd2636070403c8059017e1d9c43187d919720b046618d230c22360265cc189262a016466f8d21197235aa688c1470016344407480eb01c203b40b68d63240b32641ac8d009a23058c0c4931505721c1c0a391bd2636070403c8059017e1d8c3b3887310c61fe49028d111985360694c8d1e9a231e8c3ec80850e0e350c6c09193091a10e41b886851a2148160c4931b00f207040b193150572016405f876710c61e8c3ec876310e61fe43838147237a002c64c920524131c1c8de8d43240f35b41a98d5aa40b36046bf4d93a44a34826c1c30506a1326604287071931360615c800b00b234a46b882050c220d44182823c9933123407f8c990871350e02c83f7010a1c1c2c183db09660dc421d843682c71c1c0a391bd00161afc364816325fa34d41658ca386a20c9428e41639946058c16382bd19374b8469041639946062498a814702c6326c66882b50576489468e4c9b8e0e0214139802f086e10ec106826f04ea1afc8de86c70c724c6c0e0807900b202fc3b188730eb2350464d80a50d021a1493f816715b1328e0a381892636070403c80591a86346c69a82bb1b02058c93d8ca29b0334d41608cd899471ddc0058351060a328c65d92c11a6535de2f182309ac734649148d509a5f49346974163810a002c06f80eb01c203b40b18273004203742468d512606325a6a0c035012d) (q (ReplayFast.packedGroup 6 0x35b250dc1c11ae51a366ac8499093e1a341af8cf88d1b12840b492fd028e01e402c87170e26076c2e4868d017e286c2cf8d7294371c1c5d08c2f04be34d2346c169057e05b650d876710c61f643bc8d6e82d3002c36586bf02d20b041a88353065a1a3423b816d26020b043de931b091212149468c9924fa146c6c4416d88f605b4481468d82d20b040058353245e051c383868d191a343469480ff19324c0406e8d270f7a020c4dd86551a3534360b481470d1a323498087bd0582002c1a9922f0e0e34346ad8d61237a03fc6ae80dd010626ec32a8d329a1b323434681690582002c1a9922f028e1c1c36386bf07aa4c043de86390c2235844dc80ff01b932363468169001605b41608c8d19071a6c98a468d990605a41a9868d1ab6123c6b0468d82d20d4c68f86bf0d1a1b1c1ea863902d21ef40a387070869320e64181690d1a1ef41a98c8d0a1a356a646cd0509420d6438b87130b9232349874d0586a60d6467b4c8d828e1c1c2cf8681185d320e0b4835306b2320c0dc8cf699071a341fb81690f7a0d4c68f816905820d4c1ac807900b20aec05f8763049a21cc67b8d0d0f2e490c97d81e48d1b05a41a984931ac205a41ac849f190612741a9868d1ab5320e0e081b91a051a360b483531a3e05a424c82c106a601e434682b7143635741bb877906a6051c03c87d710ea1fa421184431a660624646468d80160b041a8830500b202fc3b388630fb21e8c3468c4f001e08f2346c2c1143505a60a3870702d211dc98092d91a1e1a320b4c1691ae2051c03c80591a0a35cc217849103724c046688d0f017e35b43b3851b10c633043bb8c829a0b05a46b880ff18a234840a380790016016438381c11a0a4c046689315017e1d9443a87870f561fa46878d6d00ca46f46b78d6b01ba0af469a82050caa4c745d38265084e00341be837f06760ce4390867302de159c8c44d6b8e0e020c98889ba9a1f4c546878d209a0b05a46b88d21028e1c1c36386bf091e124c6b68639086a4c52677c70708ee002c2cc85b11afd10d63088d0482d310d46908169028e33bc98093152566343e38386c70d7e0f5430886391a0b1a0461b4cef828e01e424d849f092e35b498a8d6f0c220ddc3bc8c8519bf1f5c649c8750fd110d623b847b08fe11e49808d3684fb020c15e80dc84df021421a41698942051c03c80590e0e05a413789031ae634846b681c1237a35bc9808cd1262a02fc3b288750f0e1fa413e8c8492071c1c23e8479120509be0b4814700f2016438380cf01b611dc6b98c511ada07048de849d1ade334498a80bf0ec61d9443988750eb21e1c3d587e9190a0014006800f06fa0dfc0b8816f069209bc69a833b0caa099421387210ce610fc8c4426f831209bc64782750886025a642d31d084634d42218189191d09f638391bd1ade051c03c87170e2a0dc4006837502de35ac12681811aea343c202860100a64a2c23883cc82d301e402c847b07ee05a49808cd11ae6070405f876710c61f641ea83db07be0dc41bb8d83252a362a0b4c3f708f601e402c8d731a4207040b4931519a2184413e416981b611ec0a3807900b212646b7837702d205ae50d877882d31f5c3ec887510c61fa43b38423017e110c15b8163991e062469a41478016051c0b180df01d203ac07080ed085e494468282c106b201fc68083530922348a0b1c16b02d21c1c0a3800b02c616642d8850d1afd320e08393268fab4af498a416b82c61f546958c83000e05aa641c163028e002c0b487d51a564c5423f92fd00f20afc0b5835106b20c141928d790a1a34e466282b9255d1f560b48147001605ac642816d8d961afc160835106a61444196416b82d24acc0a34169828e1c1c00581630b3205ac0b681691a56001c3ea416982da05ac0b1814700f201643838c83262a1224649841f0fb2218c3b380bf037205a49288cdf232a093c6774cdf8d7e0f5436386391a52184493f442f8e0e10ba641c16d028e1c1c00581630b324af43eac5b11ae110be6b8919519f105b60b5816302da34ac133c267262905b61fb847b02d61c1c0a3800b02c616642cd807900b21f5498a841f190605a405f816d085d320e35f83d50d8e18e464147d58d360b3c64d416b87aa1c1c0a3800b02c6166403c805902d6489415f87d51a22488c98a927d19720ae46bc80bf2412195466f4d7982ba06e495b8cf91a4b0c941a84cdf86ee0afc031800b00b21d943b3887510c61fa43ec842507b60f8421d83f107ea183c1218019004e00bc92e80ff1af2147c1e54cb9a5fa1c1c66f85988fab05ac15f800b0e0e051c0b18599244a4bf403c847b0d364c543ea8d6f1a760d641a882b919fe0c1419281b9255e331a3eac05902c6051c383800b0b32166c0b582bf07ee1a6c98a847b00f20ddc1ed87d50fb221cc43187f90ece12cc20e8689017e05a42928b8682d7058c0a38079001601649809315091205ac6928c930fb2218c3b380bf037232e46888cff19f2364e16092049a231c1c8ca83591ae132e60b19301262a122403c800b02d6349402c814719261f644318767017e05840b481b90faa21cc3ac815d0e2e1c1c20b8cb9249a021c01a8095083a344454b91950361324e24483d50e0e002c2cc805919260dc41bb8d83252a482c1ef4d838e0e358e04284389a4b0abc15c82bb19a2346c69483530106) (ReplayFast.packedGroup 6 0x106c3a6830500f234a41928cc9020e06fc93340bd82d6057c00792cd1a7a020c9508c86801f05ac0af8047028e01e402c870704ce05a497e8d17017e1d9443a87870f561fa420f80bd085e35c498a8d6d237a35bc6b58655263a109c006800f087605bc132818104ea09ec64780f9015910be05e841f02be099c03c805902d6011c0b492fd1a2e02fc3b288750fd21d8c4398759028e1c1c6b89315087e35bc0429229091a32dc64740bd817a05a220fc15f02d20b346b884930d3e187c6ba441b849e05aa133c1b9085e286a0b6c43b098d05ae0af8047028e002c3838d5102d6099c6ab837f1a9a05b424784191a6219546aa840917ae01c45274419858e1cca1bfc0071a3a355c38386c70d7e1c541ea86110c7230dc5d2824d06fe096432a825d1a9e2c9491482a886ff34c41638d0a84cf05ac0af80471aa219f424987d482bf011c383815f08ee11ec23f84791a6e48fc95e816d04ce46f46b7426788f634520b6c70724ad057e023826702da001c0af831d849e36020afc15f008e099c0b6800718fa330c19c807902ba016468e831d017e070492a851b1aa50c763b288750fd20c7469882c719650c7638391bd1a9e051c03c8655263a109c1ba84a91a9635542028bd682db05b4133c15f0016099c1678351063a34ac18c837e863b011c1be831d25790df66a6849d2579099e0af82671a5612746b6426782be099c18e804719f6348218ec49d1a29099e0238d4d093a365467d8d1c82bf011c0a387070d8e1afc1ea815f04ce001c63e86390d4210d468e416d808e05b2133c04702da057e0af92bd02be34ac0b4416b808e35220afc04702d6057c133416d9a921a8498a415f82d6036c005849f02be286c692925e82bf127c0b580db07aa002c35f86c91946126406d804700f201640af80bd02d70f5402381470e0e1b1c35f816b0c7205b40e093150d4234746a9831d0c22125c61b8655195505b6023816b0672036c03c800b00b202fc0b6876710c61e8c0b4835118fa0c149588d808673334420f8c7c82db011c06d816b02da1a84697416b808e127c0b581c1199905ae023833904b205ac19dcd7b056e34720b5c0db02d212640b5876b1a4d05ae03c8059017e1d9c43187d902d50ce606d80cf008e01e466c8273041a0ce419d82b3257d0cee06d804702d90ce606d849900b202fc3b388630fb20c7434b860f049e1de4693431d81b605b66598d1c82d3011c64d415f99da05b405f4047828e002c383816900c60afc023847702be1a6c98d9315090a0c7407f80dd0d2226ea18ec7071b1a361c912859882bf11dc383847b08fe11e44818d370b3236549128d7c808f05a415f800b008e057c6bc83591a22286a0afc04702d20afc97e8063028e01e40ae800b00b21c5c383815f06720d641a88305064a0c7434d87bd06760ae405f876710c61ddc1be80ff1932037403f89bb0362195446d8cff030a325219dc00b1a7a33c465d80ff02a6041c06e923700fe0614644431d80f2016419d831d057202fc3b388630eee0df4247844086fb016468092cf19910ce60af804702d20afc031814700160df434d8d71262a03fc64c833901b90df66b8848f1ad90c7618e8d8f091e361219dcd3d091e34e218ec493093a35fa0afc04702d20afc03c800b02be0d441828325063a4c043de837d020e323420d8cb90572499a18ec15f02d2002c15f8351064a011c97e814700f2016418e87bd191a106c24884971a7a361c15c833a86fb057c0b4800b057e0d44192804725fa051c03c8059199232ec64c82b9198e0cee05f843f19261d9218ec3d50d7e1b2419d415f808e05a415f92fd028e01e4005805902be1a6c18e415f808e05a415f92fd028e01e4005805902be0c7699c80bf0eca21d43f48d351ae24c5464c843f1add057e2498d70808f05a415f8063028e01e40058707063a011c0df8d7906b203ec50d8cc101ba146c03f8085128e35b46478d6f02be32ba023c04702d2002c15f8351064a0c141a98359063a4bf420c8c82808f126c02392b31ae50ce66b58d6e808f01e402c831d02d20afc24d8047017e1d9443a87e925fa051c383837d18a234d498a8d6d237a0ce46b7449b863a05a415f92fd00c6051c03c80590e0e0df499c80bf0eca21d43f48d35262a10fc6b7808526650df618e922302d10c760b482bf25fa002c18e835906a20d4c6bc8305064a0df41bf84190f79110666292cf19f9106603c80591a660ae405f876710c61ddc65f92f302a633da1bfc49d1ab50df618e816900160afc1a88325060a0d646bc807900b20fdc1be87bd191a106c24b837f057202fc3b388630fb21ddc20c443f86ee4c7220cc3db001a0ddc0a48cc686ff05a41a9841886fb1b2418e816900160afc1a883250d7e0f5419dc49f0a390c7618e833b1436126c6b6433b863a05a497e868d2672051c03c80590e0e02fc3b288750fd2314469a8d6d262a46f424d8d6f1ae60ce632a8c85174e109c1be837f06760ce4390843f0882462218ec68d02d2051c03c805907ee33e40df8a1b262a330424b8d6f06ee32143f588630fb20c7267cc16925fa1a3499c814700f2016405f8cf90eca21d43f48d73262a125c6b78377190933e61fb816900f2016405f876710c61f64646831d863a3562646c57f26610c7615f8063063a091c30783de8d1b127c24e8a1b0d1a))) (q (ReplayFast.packedGroup 6 0x11de03081c70299110633c82a6887310e40c281831d2910e6760818b1e5510d63979180885f19e42354427803e00b41f7441f8b8a1c7a20dc1cb0b6a07f220cc59909be153a1bfc71b06d10df63e487ee8677096c19cc35302890c763ac831990e61e12133c103029e050a05ec08103a202f212dc00718d1076607d82bf05c105fe105823082f7001c63d416b85921a7a0b4c00718bd058e0038c66817f1da405f415f800e31720a2c00718d502f607f80b789220372037d281012d003e0038c7280173194003c00b00de02dc00782cb06a20c141928145000e0d6495b80bd092e099a003c145001e001c037414580de003c00582cb06a20c643df806f001e002c1658351064a4bf405b8ce71a260c72007c06f00161c1c007808502be351c0bf802d0872036c24b8351252e0c1405e400f80de002c383815f010205fc015926502be002c6a3814500de003c64f81630f7a106c0b4924f248e02d40b5865504f632520b5c14519b105a605b800f193e4a1432a91aa82c701bc0058d47059e0d4494b8305258a02f63838081001605fc08092330302351c05b80bd260e070c68140bd996a06f466540b780de02dc0b180bd02d2001e20f800682d301bc05b8163017a002c1658351064a0c1497e80850e0e0d640b5923302fe10bc1338181020212640b482b90f7905ae00580b700de058c21a80bc82c701bc00580e901da109c6c98418817b02dc042800b0e0e05140af817f005a10e406d847709320ce41bf40b780de003c64f800b0e0e0cec97e82cb06a20c1419280b702d607642138081246605fc20c818102020d6467481690caa1ef205bc06f0676002c1658351064a0c6497e8713017a1104040923324c606040bd800706de493c0fa924702c6126c05b82d5016902de05b806f001e327c6528d3119160df46a8803702a2096c1fb92f8893732f41588cba82f71c1c2208081001605fc0809233030201bc9318351060a003c64f87170e260d64133817b02d206d415c825f04b61ef45128a0919d2127c05285c914424b245134441863a1a6c35f86c9093e127428e40bd80de0cec00582cb06a20c6403180590e0e1c4c2208081246605fc9318101085e0dbc0fa80dd08ee126c05f807b00fa02f224dc06f00160b2c1a88319060a01643b388630eee126c6538142893701bc00582cb06a20c6400792e8885f1c1c040800b02fe04040159233030201bc1658351064a0c1497e806300b20d64133817b02d2032423b807b247202fc2178cb4888301bc19d800b086b0b2c1a88319001e336a19dc06f0d961afc19d84271a8e106498583530659109e07580e900de003c9728cce867701bc00587070d961afc21382af06a20c1421a80811a8e48cc0bf9297065a0604015810106a609cc19d8168886b01bc0078cd305661e92213c42700de003c64f84350d221ef221ac42708ee4af40374427801e327c0a2806f02be0dfc16382cf08361ef466c865519390dfe3838081001605fc080802b246606046a3806f00b20d4494b8273060a05ec0b4807b017e1d8c3b3887310c61e5c3bb81e5028632d20afc37f028b01bc007800b0d961afc160835106a64b9c196406f801e002c02c870702be33746a492eb0102351c0bf8419005600b4080810d084e35bc21c80db08ee1264246849700de09cc99c93151ae601ec0e18145017d109e00792eb19ba1c1c040800b02fe043465481510202007c015815f0832327c03e84271a424bf469a8d170caa4c5416684350882070c6898d728883016421780be886b11dc2408d951ad910be02c876710c61ddc98c8142884f057c970414580b21d9c43187770d420514664441f893234aa20dcd4f1a6219546ab4419801603a407592611a310dfe0078c9082bf003c64f800b00b21c1c0af8cdd25d64c54040817f25a200b40868ca902a20dfc03d82b90caa35bc8de84391ada11dc246849702d635c46b983f70386480a1bfc06f057a34d2133c7170e0e099a18ec00f258505a665d930719e1057e007800b0e2e1c1c1618ce902d633746b88081246605fc00f810d02d2003c9758cdd0e0e0204005817f021a32a40a892d100b211dc24c849d1ade35b41bb815e84cf0204919817f003e04340b4c16901b905ae007800b01d203840768d01192e493c6724145828a32b20b4c0f701f606d20afc3f700e60f6c0a3d2410e9d01be007800b0e0e337469a808100dd02f6007800b0e0e338c69d806fa4d205fa023c05900fa1d0c3bc400f80161c1c0a3800f01be03a407580ed008e057c68c8cf31aa201fc91481d902c61ef41bf8d4d091e1064698865500de02f45eb4163859e124c1aa8d2282bf011c00780e91a09011e00780eb1a92051c007815f008e4c54076800b02c60afc6b88c991ade1954383806b149d058e0af8147001e038407680471ae2323c98a92291ade19540b1815f008e4c540a3800f01c203b46b88c8f245235bc32a870700de2f5c2048d7482c7348498a87070d8e1afc31c8d6d0c2230da0afc00f01d6352400780e102c502f62048d54808f011c2499301001e03ac6a44047801e03b46b8400f808e003c0af81690f7a001c05e824f254905a60af800f08ee4af20afc00f083e4c6c0af870725b24c546b991bd091233ba05ed2591aad003e023816b001e02f4003831c817b003c167815f00160d440b580bd0562) (q (ReplayFast.packedGroup 6 0x361e26c85049b0b08b41804d81868e253a6bfc3c10a09196e33387ef1072196a6bec6f30a3935ee379832a9aaf01f403d865f0cea263c4f18d1b1aae357232ec7e9108619726bcc8390f5d35d643388c29ae715fc8f14d718782182a6b7c349129d35b63ec8d5b90d2230a68ccd5b0dba01f403d89e31aba34644234d6b9a9613c26aec6810cb5356e33089e29ab31cbc0fc836a9aaf20e43f84d559042168a6a9c4cd0ded354625689749a9f176c0184d4d8b0615026a5c80910de1bda6a4c80509e1350643386f69a7b208441188031a7321a427886b30ded34de2558d358cd6112a699c1350a0934c62ed85d9006134be41c87ee9a5712842d14d2989e213bc08e8395036a11d40ed84a10b51344626c854883ef155c68841f183ee07c406e4d27826e0c02692c65f0e3d348e106826c9a4319d44f18d1713ad346e03e80771a35345e03e807b1a2d0a3e110828e9a3b21a44234d1b8956112a68cc8690ded345e2e7865c9a2b1cbc38f4d1189a2150a687c2c725ad343603f80f501b9026e2bd809b01ba01fc0d84d0b8ada153a35ec613107e1af2682c1e51922024a681c04d0151340668181bf1a01340e7ba81c3201d34060e08fbe99ff1d6c3eb4cfd81da03840758ede816f072c07e80b68293016c43991b5029133ee924875899f306340494cf78aea06d2679c14700e533c67608447208533be2b4857302f2005c05445958b2a137c2a44ced839a044c0bb4ce98cf211ca673c0c9018e1a6a672c11702ed33760e6814c99b7137c2b4858f0a91336608681c5033a05da668c23105da0bfa667c0e70082111c04b411982ee48c408c8548999b0b8406d84c69997170438f4cc9999211f424391589993459423d915a8c53189431486d2998f0d7c07d8ca1034a0124150829d015232642bb8cb8998b01fc0d94cc38af21c7a660c38d07161b4a0d5cca100920a840d58cb8997f170c2614cbd91060f2a65cc3650e3d32de24783ee98af0a8462b4cb586c21c7a659c4d10a793216642875c99630bac17e4caf880a0fba656c47d0fcd32ae03081d301b932a6300864c994f00d41fc844700e6329697a809499471bfc3264c9fa49248ea64ec2c305c10d6e1ad871e993715dc38f4c8b83ae322a64cc13b021e0bf264bc37307b532560f3809519231d6c3cc4c8f91060f3a646c49f18c5322e16791a499131dc43ae4c878ede0492642d22b254d320e223809498ff49249534c7da54e46cc39e4c7b891e131263cc60118ef1c0c3264c7385461c7a0d5c0f90356118c0544c6fa5461fba636c60f0c9531ae01783cc98d3083c1184c6798fe4a9a632c7e72475318e167869c98c347bc0f34c5fa54e4c240b74c5d893a0e041f74a27944e053262dc37307b9315e23280aa98a7074c3484c518cd220a2627c381080a0f3a5d2c7f90965289e08a82fe944b0ee433a91cf0c09288630083ce94371d743b88122920703e423080aa910f03f40fe4883870e0e14369488180960a8c23480aa90ff218441385a290fb03f4262487b820e052243cc7030c95146e02481a50a350cbe3798328864f0c9c362832e80df01dc037487781c64a0a310c0650c41011e240804690eb03b4916462b8afe18aa21fc07d087d21ce241926e90d701dc97c48638af646fa133c1bb04cd21760dd932690b311ec627484f80ee3502424c007232d01ce02c80728bdb1b5c2f645ef8dae17ba04bc077012d099603d826482df01e40b7417180f205c21eec05f07b9024e03b8092884b01f421243db80be0f6a1f0c05f07c10f7e02f83de847b017411e414980b605220a1c05b0285108e03e8422812b01dc04a444989561122279c6d909e513de36c84f689eb1b6427a44f18db213c2214c07d085113be36c84ee8be31b5c2f845e98dae17a22f5c6d70bd520f6435883c8fc321ac3f047b990d61ee23bfc86b0efd20c64358830905321ec42e47f390f61fca3d8c87b0f611e3e43d878e8e73218c39c477190c61dc23f3c87325251cc643987308f9721cc3f347c78f961f1a3dac7cb0f691e563e587948f071f2c3c148279052209a409c8291025202641488088fef20a43fb47e590521f923c9c8290f25210e42c8848907f216441f47f590b21fd23f1c8590fc520ce42c88328e83221c3a04839910e210a40ec88710711f263e4881c8fff1f243ff47d38f921f4a40dc84f10351e76427879c8e6b21d439a47cf90ea1f3a388c8830e212186440871090bb21e438847ef90ee1c423f4c87f0e211f6643e87108d7b218435e474190ba1af2008c74100211cf639e80108e731ce400847358e6a0042398c73100211f5603192108f7f020c8e647ab81064702218c085086102be03f80ae815701fc055424180c60902219c085086510de0428436848b018c122424380c6090a123c063048d09ce041827284db020c1364271810609c22a5c7070a951536383854c8a9f1c1c2a745498e0e15221f7c06507dd0536030814c815301fc05440a780fe029a056c07f015905e6040817882ef02040bb417d810205f22a8c7070aa11e9604192ec8f47001c63c4787800e31da3c2c00718dd1dde0038c6c8ed7001c6314769800e31823b3c00718b51d960038c568ec7001c62947338cea1c7a390c1c70d230184658468d88c2131a30fc3630e3e19d4118451b81ea01fc05480a7086a07f224dc72f22fd) (ReplayFast.packedGroup 6 0x23b44e681e11ede3c440a88de49147033413a80c100fe020c0408eab1ee6228c7f5828705c23fe2451c08301023f7c17d8e8b1e2e053c4514ead80fe020413f82771d593b26764827b20dd4ac63709256a41f1cbc13a80cd019603041708ebb86a20db2745c08325623a2c0c2818b1e3d3a2e958807f01063a2c0c18eba9d0b03340658351028937b613a9260937726ec47649a580fe02044d289c58aea07e40d849a5819a009c1208347019e032c00e807f01023a144c0857b013606cc7f0835f06aa0d8c08e8137028a1c7c32f8675134a34e46f689c4934b03340138241134a37b61108dec9a73157469c4e85868e1b543398e851ad934e636a88610fb2202469c50e18daa249482dd20f22e93a1603f80810aa6158c2af81b3026e26824c0c3470daa01fc0408921130e45d44348e110fb2154c2ae81b3026e2602708c667132137b682d8e11049e41ba6f3c41d0a79364e04280810ad637b2465c6b309e110e693280cb0182021403f895b1bce364c4798167138243842b4856b0ada274c4d8900d1332232c0fe812103c210e474284430a623cb42098f30a1c3256c9328de71b2623cc0b3926d1381403601280150275364e6c98fe100fe020c040871d201a2454154835f05f606b2806c56f138215ec4cc808500fe020c04082fb035a0d544f88fef84ba10748704d939eea24547f7871d0aa615e42bd856f136226644e086d909a2364c7fe811d060213bc36783950742182c4ef4ffd89a213c26c9c673068e364a7f7cf75122a0d1c03f8081036206cc1aa836303f204740a289d3026e1c7c4d8865f0db21574936925d13813f9603f808301023a9c7f5827b1fd937b626c854e9bcf37b447980cf019a030403f8083004e02041208de7122a3dd47f0871d0af615d4154899913a613241a984ab20193f8603f808105f606ca7bac07f0106020415282ab06be3dc638e81b09bcf01fc04180811bce0bec0d6835513e209747fe4ded810602046f68f7105f627c412e8ffd06aa4ac27b8cded019a009c1208de780fe020c04088cb1eea3a9c7f78f711fd6379c13d835306aa054c7f04f75810602044f8825d1bd209347f84ded869224f4172891500fe020c040833f0f8620c44658ded05520a9432f8677043a277c95289f09bdb0d4c1af8f751fca054c6f646158c2a1b4a66ac7e90e8e1a921a1c08301020d0c66a8c6ea5671fa441985e8a56301fc04180811d563f7c0c68f16a55f210c32c52a58b9e17aa950c22d055534be6978658a53b22143925243868e490a4ddc16713754a66042890519b6242294ac6cf06014a4e330866d12214956334866113b53c6603f80811d7b3af478c4f258dc24a0a75ed2551e4a062c75e47458e8a222a78ccf191fc94a3665c9285853e0b82941c30f0dee21c63a58870a5032024278527f82ce49f6637833ea4f7199c49b5273899611c2937c5830a7d49b6042808124d3137c2a747378e6e13c2932c02501960532930c0cd01820b8292fc7470fd149762688d499a921f6292ccd9309dd495e36a86f89e333c640c68eb0a4ab060c0c28e90a4a30b141098242a49f0afc91d524d809a02aa921c66704ba1fbc951833c8437086410d86d2a47f20842d2523b8416090a214c48106ee0f8466f8428a47301741008730995f0e046575237890a0ddc30883e0a46710cc6b1922f8ada239a916c07d09061f9a191c32302993bc621e84471de148a607b82950155489e0e78176a44b1b8c392522383920372908c57308b21c7a905c0fb2413072c06e5207857a0b826bbc48f098d1f363e68759088e333c1d482751aed481633489a8a40717c48f7d1850ded17be2e785ee9313473c4ae839f1311473e1d0839b12dd3a4e221843d1d2547363538cf38e8e21b235accf307b50c4610785e086170c2c35a8310a38300d42218094a37f14ec21151ab8ebe02528d2c82710c1465e076847922fd46561658240a313045c8fa517f80b6489a8bdc0530061456e2ee90e58de21b4a6c7c2df0cf202741544d89892a456a6c0c813111e204442186810cae35be35887229aaf147c29283ca9aa30a846a6c0f70155348612e868121c9346e1b581a70e3d34668bb89e9a2f61c9a4f1c57b014a06d24ebc2c106a1272624f85c6936f45e439149a98b9a17aa4bac5a5129f209c447490d8ae23452473c4df0a9514be0868176868314bc4738d6f06811f1634087248a5f14bc4db87c51392160c2aa807d00f2353440688210b4634644f485291aa11f1668c852713d10d064a7807900fa01ec1a087c513c6210c6ae452f9a3227a4486852f1392157429189a88a5f24342b787071a3227a429689a91b1e14bc4ba490d8ade1c1c68c89e9121a263e396871e921b197c6c4890d1392355c68d89d7131e1b5c690490d9b12197c68c89e900fa01dc03d89e31aba210c29689a90db234843f4898f1b02113448683a10cee275a6c4c07d00f636243f8515b87120fba6c4c8391b1145662f490439062211a1e9cd9309ed0f261e4801b07a53efe3a386ac9e5703e40554edf809a116c760c38307953656367860a9b2720244304d218cbe19e4690890d108636043f44d8f8e16158c4c78d8f1a4219d44f1884713ae173c418839f0bd1363e68c89e90e571cac38f4d8d8b0615542d24d178cc6345a6c5c803105e17a435b84ee9b13278c6aec6611ab9))))) (q (q (q (ReplayFast.packedGroup 6 0x20c34d8d20919b0b9492146f993560edc00e8187087215341a385650df122be8bc8724914f1adc181811d09e910e670d89c5010a020c21c857b0ade261c4d989cd04ba107486c4651901213ba21cc9c5134224b4370807f010206cc08e926d0df626ca00ec3b7030e229c21c801d1b260d1c36a8e1b11b615548ba88671052199c476401d830e10e42a6801d0aa615742aa926d1339007600e81db068e1b54042807f0ca2209c2d484a122ee219c414865f0ce6384404dc57b08e100762cd8347019e0334065801d00fe02040d6809b023a26043398d3921c1153606780cd0196020c1a8869b1a4223b221cc3470daa49ec4688e1b124a15744308809104e157403f80810872076c0d881ad0ade22ba21cc55d010a01fc2d485a50afe15342bd856f124224a4268843909dd15362ae808500fe02040d9854d115f04747fe8928914f0edc2b083470daa229c93d8d6c914f0d1c37cc6d522ee219c94988288ca30d1c36a886f10c245dc93d43b7830e23d41db86508ca7111c27b465192021be446686e105ca24041a485650daa021404186f710ce20a446f88ff114e217c48886510ca64362453c0850102133c2688d0b12091be637089c512121be4268894b0ade241237cc55d010a01fc04086f710ce21bc4018827126213c427781db023a16a40d9857b11fe10e6223843d1dd10ede0c38d93120a0edc2bc8571119a059c21c43b79b2624141db88cd02ce147c21cc8cd114e032c0608081121207f40f08fe2876f01fc0408de8830f3a1419b84390df2061c45788f511c623344a983490dc20edc484872f1a4a262c4808d93120a156c92b498b8692159494c81670daa260a4a5c0850102133c268854f12090ede37080cf0182021403f859b0ac24ac432f88df11fe11cc23883b7129624021dbc3b70995254e46683490dc21b542a989531202364c2bb890511fe059c46f89838e221f1c9294953919a154c4a5cd4b114e0214040812109e2133c2688905253215440f0857f1a7a1692471c8f50dc2271470d89091202157437b886710de200c413893103b60d542d285a90afe252c2ae808500fe02040d9854d11c5252e042807f0af615bc47f890509a23bc4277493180fe02040d881ad0ade238e08e8ffd1209237e3328910915f01fc04188af11be24c433489bb11a20d2446b85650ab624946c9892891af1b7492b48af915e0d7c1a982d3127e26ec370894b0cbe19e446b83491e3240346c992570ace156c4c148d78dc2021403f88e311ae23b437b85cf10ce21b441787470bd23bc4356494b8dc201fc04182ab043a0bec37b8867105e3c644718669254a23b249fc07f0106237e33b92a0915f01fc04182a9054a197c38e86790cee087436a8fe1115e1ac43708921126223442f583490ace46b2457c6f710ce20bc46f92a5131622bc47148df91da2644457c34911bd061e19b8439122e1b846a086f911ee061c4dd88d300fe020c417893f043a252c45782a89297197c33b8953254a252a49fc9bb11a601fc04182a5115f0d4c1af8f18830f0cdc21c89170df223dc4dd88d30dc23a14042807f010602048068d93128e156c45789490e5e15c438f865f0cf219dc49f895312960bec20e85cf054a1bdc92b82d306a60d7c433886d105e1d1c2f486ad072a33c422381871d6122be4dd88d3201a364c4a3855b00fe020c8bb886f104e0bec45782ab03c219e42d484ab127d26ee7ba82fb00fe020c04081ad03660d7c462c71d05511be619b84391d0a1be448b88c5138a25248bb8e1b10ce26ec4a14e1b80fe02046f6c5791bd304dc0d949c580fe02044e249bb90061b84042807f010245dc2ae886f104e26ec4a384d10df613bc08e81ad0366076c1aa857b0b523bc449f49bb8ade49b2462c9a50daa234c1a588c51292158482d49a58cce254a462c8d30dc202144d2900d1286231466d8946918b1cbc462871f0ae624fc048808500fe22bc4a98121083a3a524d2c72f0dc2364c2b889470e3e23162ad834b0cbe495a451cf1b030a3a1a37cc3370872269445188c50106033401382410196030403f89bb05f637b41af835503fa37a42b485730df23dbc70d80911dae368c1278ece9c3702140418fef11b537b674588d111da0b942a986d5248526ee4dd80cd004e090404190571d92020c1a9906693770334013824104ea030404189bb1c360944170909c9377020c1268edd06a638c2462c0cd04ea030417088a30e360cdc21c89a5019a032c4628eba8df3154c1a386d5126e26ec370856d132219cc37c48c584ba032c06088c5137615a40fe48c58196030403f80811d5a3f9417d88ed118a07f42b885731356264409080911d05228e19b84391d0a37b44514de9819a009c120808301023fc47fc824f1bd137b64d28dec9dbb09341258e2c9d93418c1278e0a9bdb37b41aa835f019a009c1208ec89daf01fc0418ed703163d2a764c08321a642841278e309bdb0d541af834704ea01fc12e8edd1d9224dc47686e11bd93b7613f82771db937b61b1871f0cbe0054013861f1322237e2b392569147499419b8439134a483c4518f17068e09d46f6929311be3a2c0b3900d1b2626cc49485612561237e1a3808311a2237c37082d90dee495c815886d0b423efa78bc25d1e2d3dbe46b816713053c5e93689ba91470204451825d1bda3ab47f282fb118a) (ReplayFast.packedGroup 6 0x3a7e1cf8e4c8f9b207c782886312561c0c01180130a520f3c7b7896b12c625bc48d889701da034c061806500c2015c0098021047208dc11a8067049e093425286691ee60e647ba8fb31f4e3e3c1ef82e124820a743e68e9e9eeb050409f873e9ee715747d88d8b02a648fa7b7c0651e970fdc1fc911a90c73c14381881f0a523d2c7b780630ed61cb40118013215a0f3c43183ca9edf03b406880c300ca018c03083f900763e54857815302a211ec1b9901d1e7e0f6c0fe81a50fae0604768875b19053d2e0318e1c99ff33fc04a4f238046004c2fe83ce9e3319a417343358dda0cd41414f1787ee39fa788c6eb0e093c2e33b871e9e0b1bac19b82829d0712b445c49d58dda0ccc741492b8c762754256892a9de301940318e2320ba09448524eab80c6389482f8251214d275631d86411d5524be497823913a93b264d3823912453aee0a98e30925724ac11c89c69c633b24454481f903e14a47188eba9dbb3b747788dc100c2053c6ec4ef180c237e476ecedd02a605547824edd9e4605447c04e319dba38c43818d251cf6414403081531fad3b7606a80d10b321c1c2998523018601940308023002607f40c0856f1a4a0cdc76e8f55034a067420c8ef1079e394c8948fb51dd6402488f803501c2041c0df83f502de258c3c591cf23553bc639680d50046218c2194edd80c2394c76bc1511f693aee29483371d7538c606a80c3099638c26aac0611bc238140a78dca903f355429188b9116a1b8c2ae85a3103e45e434287229d7734948994d559d7622f431f863b0a46355275dc3371dae3aea76dc6eb05053aee45488b923b6223c29188271d7622d276bc6ed05053b3e0a981551e153b2611c88bc9d8315e42bd83ca939b27347034ebb8aba168a758c56f0e3d3abe0318e7b219a093484c4ead849e09348364eab923608e44b94e8b8cee08b46ca82fc90c7034c061801f002619d4431871f05c215ec116813b0605218e38f886306dd3a0e031806105d60cb2718c0611f6a394c0a990389aab22c445c88bb1aaa22d2708c06500c637b62eb86349bd30194727824d20fd364e0328e4f049e43ca6aac55d1a7b24446aa4d2581aa030c26549b18eaa1f6c1fb83db000a01ca18ec0e70382062c29d8c83063a26c2678c56f03691fae23c843d08460e9c3e887ea98bf46c41f749d3893a0fba4e6d033049e40a24ddc0c9018e1a7a4d9c383086126c6082818b02dd269615a80e524f126868f6824082e314ec0b8487b837e21ea4cec4e107221b4a4ccc5470b7d262e15b823c930f068c29749818ada10ac2ca4953837e041c0c1814f18bd252e03e8655040a0b64132928905b64bfa4a4c1b119ee04348fa494789320e4421941f183e224924a1c7e91086195a408c843102124f620b865691c3268c09088e0926f135c498c6f30da524b61cf89298b9e17a2492c5750b91245e3308583122e1adc3598845908a195a490c7bd059e1a5a48bc5830cc2360447b49118cd21574484c39f1b151a0e2eb8682920b181c30280531d81240633486810b9e456432b48ff85de04c418048f78aaa160c29e48f58cfe175432b48f38cf2029415448ed875e0efc01848e3809a02ba46fc11d0605233649f801c8df3007449f86f9030e1bac46648d38c8e0a0a468ce1d215a0fd485748cd850614a432348ab8d16184a37cc01d0df224fc3224895a13e42c432a90b88df3061c06780cd010a020c37c90dd22621a644f2865522711be60668187019e1a6406680270482153437c913890ff20c442a46f98cfe24da2a6c239216d0d0e37482838e5a1c12044c5cb230d007600e828312b6061c48b86e10dee022436a88f7134a219c41488f7019a030403f808305c20b6476d828121a102261a18949138a234c2ad856501110d0e2ae85550113250c6c98946803b0224293801d019e03340658083122a0d4434d8d2113e1022600e8283030e0224172854d0686364c4e0891500fe020437c8ded11e51be64cc807f010202440b38eae8687274c4f88d931382155448a866704ba15dc6c989c1068e01fc040834302ce37a4479454d803a0a0c48a89d3011215344d846838c7a18122a6c9f10873157436c88cc8843181c36782fc876f08842f842838e5a061c06680cb01820d441708368811b12ac43f4089803a061c49e8089011a0a0c49442e98da20bfa141c72d030e033406580c124da15bc1a881fd06d5023603f8081011a23446f6828285cf46942d24283811a234447a8925125a033c0608029002a14a448e82830af6248426283cb094e0e6c88f42838db2155493d834700fe02040d9811d24b9023649680cb0182009400a80810302059c2918925115607f409d81e102423c42044c01d0a4e24f200ec18724ca02141db801d08720a0c468892d0a9a022466d8928811324942b2927b068e1b540b384d10fde202c41c81f70a7e120c0b389250aca49ec44a834700fe01d40418081126e09742108eab1ee60d0c044808d03861ae417482e70cb21cd434192fe8a9b364c4948167010602047fd825d126d0a0e7428187076e007421c86f91b26153446f8283121a26ca141c6d500fe020c040855b02ce0b941a38ffb1d5e0a0c93e48df876e00740c384390a9a0b941a386d50cbe237c2ad927e91bf007437c8d930a3e26ca46dc2e106dd1be61db80cd01961be41a880cf019a)) (q (ReplayFast.packedGroup 6 0x268e83f902a8eef034c0118013004241b484687770a020f2c81582fb06761da41398145054e268c640cc8100151dde3bb871ea11b030c009907f1cce1c0c32686750cee17fc0558e13007e36a2836c06120da41fc7338ddb1bfa06ec07887031c6711ec02b908d1c6601ec15b87e70eb2193406a80c30046004c33a86770bfe02ac2198e131b52398413f8443012d4236069802104da19dc326507f8a023f8a836c71f02f641b44d1833b0e3d41b638f87770a02288495649a382c61c7a2f9c98506f6226c72985f31cf51e1e73984451b5d17ce38187870b6616ac1f8871f05ee143c28385f292ff26244bf839d1345411e4c280651cda141c4c280651cde226c736837b07e2411a82ec5571ff9411e0328e4f0e0616cc2d587850a1e1c7c17b85f38da617cc326498591360dec4c2851f208d412e06a80c308a6131a823c3f507f20e5400383f101aa030c0328061208e16c42e185bb0b823f3c8258153116a1c7c1cf84c70cea22ea823c06500c63f8486282fb208b09348484fe587e2019403183f7225a42bc5108de8930b226c1bd89850b6616c400383f100ca008c0098fe51ec23d2c88f4fe586f6226c4c285b10b6616ac28f800707e2019403182fb0e3e3f8c7f283f7217e09348454fe580c64304126908c9fc7008c00983cf0cea0f2a7b2d04107ee41127b0c50118db0f3c63683ca9e7345442e1904698db19d4815498580ca018c4c2912b218e0bec1269092930b0fc41fb89850b76170428f8c6c9e6f44fc1a9910498db001c06a80c318da455489087030e3e3c8e2638dcf8cea1932636c0070e67008c00983cf0e660f2a4c2c06322a2432c8b585011442093484b489b9e7231b46e787cd06f60fc406a80c3113626143e68f0987e2192a4c2c7cd06f60fc49948f391b9e31b41f880d50186261472683f320b9261679c837b1b9e3c2463687cd07e23cdc6928e6309522614791864c9e6f1f341f8837b00ca1bbc79c8dcf1e1231b44e780d50186018c1f984cb1c4a230c43687471e76175c31c867d20da092c3554f0998da1f341f880d50186226e44d8e6707e6132c73d49b78dee26dc4324dcf9b9e0dec7848f390f9a3cdc0328e6f1e770fc43264f3780ca0fc47278e6f01aa030c2658e6b09522614791c67505f63fc2784c37b0f9a226e1f8932886f7226c1bd80651b8e373e79c8c6c91370dec0328dc711363d8c1fc80651b8e01847848f650b6a3ca40a98f671ea61c0c463851f116a163c45b88c30aae219c40184f69b8718041268f36913701941bd8f650b62417a1bdc3f101aa030c1bd83f711363dac7b68db58b62132a44dc37b1e72226c636c0711171226e1f8837b07ea0fdc44d4c5581aa030c263489b80c6147c44d8f471ec228841268f3a9137147c03185b11e8a3f947af437b86f6149c3e6437b9b963ce43b283f10a0e143c1bd851f0b5616c42d98f2286f737041f889cf20be37246e6847b18aa36d4636889b06f6271a6dac0f101e636e41af8dbe98ab01846da81bb1b860d546dc437b9b820dec0318dbd00c236d462a876500ae41bc1848dcf05c618521bdc0631b7a0acc104cdc306a636fa103c209040e1d02184d27924ea0f84006837b06f2499c1848fe2a0df184415d927924ea0f84006837b06f2499c18483071fc71bdc3a088649e4737244978dcd1e461c7a79cc59b095a3ce47f18dc920bf0fc46924fe38b36417c2568f391fc641b61f880d50186132c17d8e16a0cf173c33185eaa0bf035406183f11e7212b482ec4cb1ca5416e46188c69fc73ce41f880d50186132c7f150578bae181a815c01f0026463409d4ffb91860ffc3f2886e9ff3184434e8e7c9fc712b410e83f10f9a4ca473d8fe31c863fac7f8c64d0c96175c3054feb81a6030c326867705c13f8e031824b1c493ce625683f11e723f8c7f583f50f9a4ca406a80c300c6132c12690c09fd70354061806500c6132c12690c49fc73ce41f88fe3095a3fac1fa82fb01aa030c03284cb21213fae79c83f10f9a4ca42568feb1e720bec7f14feb81aa030c265908c9fcf17342f44f39895a0fc406a80c31e7218de2658f6a8c6718dc36086329e7312b41f880d50186019479c84cb1ec53ce625683f10f9a0fd46928f5f0c9a018c7a286011e713f965108f39849a3ce27f1c4ad07e203540618fe309963d527f1c4ad07e21f3403285310a0234947f0d1291fbf0fd488f4a218046004c5104ebf8c020a741184c89831a3222759ceb31fce062c75f4eb3831a060c7594fa78bfa1c7a6bfc4d70aee35fa7c0c6dd0e453dce2a385989edf0d5472d4f5b8cf2029423a4f0586ee108a76ec0d1003e46340bc4de58b321e8a6dbcd9b1b72365c0c28db69b37366c6ce818b1bc9366e0c681831b35322604a8c890249226603b807d1132369c22d8e509d3f224c8bf49d59e96393a4cfc0611bc50ede33883b6903f0fe47e147cd8f9a207c2948e8311611f364ea87cc925f019449783f707f23d6a497c0651b8e0fcc6e2492b80c23b72431c55525211f362918f050e06207c011801310c624ac3e68529079e24bc4b5899f1d3e270a497c529103e1c0c495892f0c1e3dbc256891a9edf008c00983cf00ca018402b82351bb23934727813f08f60dcc1f983df112e258c4b787d7074a1cd2497c02300260f3c0328ec9125e3dbc11c8e4d1c9e0fcc4b94f6f9236) (q (ReplayFast.packedGroup 6 0x18444e3489d80c6015c7128c751cfa18444e388bd13ce22740f1906e8d3b0354069869c9bfb01946fe8e0307e637fa719c0651cde376e73383f31cf5371e26a8209125e034427980c303fa0fc409b91a69b8b0fcc7124daf9b5e0fcc6d44c559c7e0fcc72144f389aa08241bd80d301a201940308057004213cc62a8fb11b8a1e1472f8dff1bba371c2e181c31cd6146c23e8dab0082039c223835f1c820acc037827504f609b471a4dc59e860fc406880611e0e3ecc6e28ddb1bfa070c2e1841f1cc6146c2938e671b52039c719803f1c2617fc3264fb39f66170c70387030b823c1c7a183f11ff31c7c2bf8e389f670dcc1f98f07090e035406980d100ae24bc79e8e030386146c6d7835f1c86098c3ee83e10c1e3fe2131c077056603941314fb198aa135410480651c9e39346fc83f30b86394a7c8d2271bd53d8e0328e4f090e035406987dd07c2183c308869d1cb13cce2e08f330e3d315628f8c549e6703540618465098d31561bd857f03b6082426a8f431e660fc462a8dcd0a4e38e27a9c06500c61bbc31a4c55841213541bd801f002604ec2bf81db1e863ccc38c85c901a2315423284530362336c8fa4c5587e231527a1c01f002616ec2b88575027624ba79ec0611bb60fcc6ef497f87e225fa799c37b1e0e3452497c92f1b913c1e2bf806500c24b1a71cc7190e3a3c1c2e44d4b87e201843b38ddb07e6377c6f185bb0b821c0c71c44f389aa08241f8806500c6388c70e8e2107e6389471485bb0b821c0c031876b1c7113561f8806500c6001c27984d507f2352c8578f43218a43243818d251e7a170471ccf070e3d352e6a58f331ea617042dd8e389ea7417c799cd4b09aa0fe4279820907e201948948f6322be0bec7994f3d803e004c27f813b0aea14c2799c7031fe13c8e377851c9a97352c26a803b07f213cc104837b07e2035406980c300ca018402b80211fc23ecc8258fe50386131c8939037087619e4232848301d209b477390d7056e01bc13d82e121e5352e2798d4b01a6030c032824f049a442c94290949a9713541fc84f307e21c0c7f58d4b1e0f03540618f229a9701948234877850e025a26ac4f3000e08241bd83f100ca446c43b914d0e06352c26a90410b7a171438f806500c642fc7f5824f22011356032914b08fa01847e1815309a9352e032914b00c23f0c6a58f650b3e054c45c4d4b80ca0d5489d487787e2035406184cb041213cc03280611f86170c82081530942446c8a683fb0e061f8c463886d118513ce03884f28eef0acc43b44f387ee0fd41bd820907e2035406180651e0e13cc7f084cb090e1352279c37b07e208241fa83f71e0e121c06a80c309aa132c7af820907ea0fdc06a80c307e20dec2438f0709aa132c8a9857f000e352c3bb44d58386166c293851f118e22d44618867100613cc26a84d11e134a9c6e1c58d0f921dea6a5d09700ca018c03086ef0a3a18d427d87031b86352c4634f0780c601847d88f071f320bec1268f909b8722d417b90970dde13cc26786d28eef1c0c784420987e2035406180230026370c10483cb0a021ddc79983f713463daa799c3f10046004c1e585011b99268e6ab84c48eef0dec2bf806500c20fc4011801304120f2c27c851d0d8a14041e68601060108261bd857f00ca018496383f113460824280801305f6008c1e7907f06f615fc84b86070e064ca439787768ecb01840de81c31ba118de127903084130fc43b28f530c6e15cc104908d1ed508264d1863707e23ccc104851f144236ea799c9a30c6e0fc42b98703213a0fc432686011e7a018c12782511e653cf60318f3d049a3cd284ec7651e9b3fac65a46379ea6268c1f8909d0c6e1d941f88d250e0642847a68feb196a13f48d350a180c6093c7a2463781aa030c31b509d81aa030c2658dc89ea7370c4d183f71b9a3d4c3008dbb0413018c6de824b04113d4e6e183f7134637343818f3a9b87268c7a980651b8e3d9c38180631e860fc46e1864c9ea701943c289a307e2008c009850107961ddc3978f52a12f019403086cd0d821472849c6852449352e36e8d4aa1231c7c38085309ea74ca4380877693473d4c1f889a304b6035406184cb211b17cc6654fe58b8634927a9c0651fca14046e08f5307ee3d527f2c3f100c63f9472990b3226a288412690829fcb0dec7f283f10afe019403083f7211a395a7f2c065225201947f28e4e9347096c1f880650e3613f4849909113463d4a849c25b09fa1c6c4d18dc0a1230fc4011801309fa0f2c22e837b0afe019403083f7226a423651082fd20db1b44362851ca08f093c884502b849e3eaa6c9cd93215d3d861aa81449ceb33cc46145f381aa030c2f94e4585a6093c7784e39800e1c7a6d8c24b1c8531b68f288c29347008c0098c6c930b15cc1e5489b849639023d1c33b02c517ce22f84c686f7226c1bd83f1130a17cc2d885c30b76170472a8e051cfe1e8c38189a31c8a3fac38f49a380c237840dd80ef01aa030c26387a30eee399438f843b00c6389c15980651cda034c02b8021209619e42328e7504da36c42408e39008209ec03747778a02268a2f9c98511360dec1f880230026411c2f987a31cf20fcc7328501079641fc397902a8be70dec44d8985208e0fc42da85ab0b6617cc1f98023002641b43bb825b1ec23932836c0630046004c3b58f611c41) (ReplayFast.packedGroup 6 0x23062d9871e9133158464387748d1b385c1af8db084cf04746cd81ad114108ee077917e824b19d48c6400184120474000892b06f60fc403081251bb20fdc7f28ed6824b08240008151024a082408e800112560dec1f88e4d07e63f9472941258412237c00983f10046000410481511cae18041e68a2109fa0084092867904610496000820902a20474495825b0e3e0d74725400186f6082403080130042328c6ec81030476394c1f9847b1cae393434681c31bde38f4000803d0086369c75f8e0e800322640008ca307e208240308dd9020608ec729837b08f60fcc726868d038637bc71e89a30eea1dbc1338e5700c6387412d8057024a3f8c5108e0f04021cd41bb8e5108ae32e2092c0611bb2040c06880c309d204940c0851f03f9226665183f1041201846ec81030476394c1bd847b07e6393434681c31bde38f41338e5704b6008c00983cb079a13f42fe8cb88003268c3ba876f19460dec11d8e5307e6393410480611bb2040c1f88077000222646d3843b118137be0308dd900c6387415980f31d3d1a361338ca304761a3472949a384ce328c11d8e53041201846ec810311361a3672a85b5095a1f3463689ce84cf328c11d8e5306f611ec10480611bb2015c6fc8893037603c4256868d2456099c4d19234990b1e740f549a380c608dc70e468d80c237640dd801f0f36079c0c081831f22392a11dcca300c638741bd823b1c9a0dcc346877b20be16c47b18e548d1b0fc47f28ca3041201846ec81031bf206ec953423b87e20354061868d0995050e01e8077020606ec63a80e30eba1d6491587390fce08ec0a1468d934610ec1048ca307e21a346d3803d00c2376408185c31bf206ec6428c7493470fc406a80c30046004c4d1468d81aa030c3464d938046004c2338e1499470dec1fb825b07e2019403180130042364c7f090b3226a0934127908321ee288430084fd04620a7c651871e9b270dec1fa825b07e2035406980c300c6364c856824d049e41f487882e1053e32542654d9384b60fc42f980d50186131c265845d1a2933be22784c6992b17042dd871e9137070c953437b86f633bc1bd889b06b2019488a48c18186008c00980a9079606046c944a3944213a4093437b87e20dec251889b06be230463c8c949bd30344061801303fa02a42de84691a29371e143809291830d7c0328063103f4324127910a86f7226c251806507e20dec7f28c6086f7226c104811d07e20344061881f234e07f42bc837a903f019444d87850b7a171438f84a30412226c6e38703103e0544463835f0026008428f88b51186325443385ff105e08c432f8677117624b4460481f80ca018440f8fcc9b8f0fc47f24c61a29a0fe48af45b78b6e132a44dc065113640dc630902f00ca0d4c81f4c618946226c0328063049e408a44dc4a300ca018c030889b1b8e31846f481bb20563e6a6f4c4a300ca018c6f784a304120554074803707e20194031806107f212b40f3879b0ee23254711824f1f3642fc6f490c89c470194030910122163eac6f4ca210206364e274812499df01940318d9298c3128c10480650f0a047406180631c4638d463090af19de3d2c2ba8cf71bd2220468a4c619c6a12b425183f91c46371c104815501d200dc1f88e39020606ec6304e3980ca1e14030802300263f0c7e887031d823d3271ac89b00ca44a41a991409c47371c251820902aa22826e3c89b094608240328063030206346e390c51dee388c94590449c4701940318defa08e43126e3c2090302128c1fc8def1b8d385627e83ca9bdf034400f81769b8f060c0c080650f0a030c03180131d663fd480290110152119c2348cb5049e40026d5c4ad11b933be44d84a3041205540328e832251332e3ad809291370fc406a80c31136132a64ace4500ca3bc412690709137226c032878507e232262dd8f329137128c1048155023a33dc45080d10302007c032820911363acc0bc8569031a3b9c1f88c891df216c43818e38991301943c28cca913706040618013015215cc44d4985845a22ea44dc0650f0a0fc479944a380ca1e1410483f100c2393c6ee8103130a37fc0a781bb254e48ac3cd84a3113639ac2dd8c9501c6322264ac5bb0b3601940308ddd0376053c3c281e7031a32267998daa9137166c03280611bba06ec081814f254e48ac3cd877b0f921e1406880c3003e004c07881e7030206340c18dab1bde02a4053817919de19e4299871f0b6639b423e858c894701940308ddd0412393c4c28dff0376040c0a792a724561e6c1f88d251cd603c425681e7030206346d580650946226c71a44a381e201940308ddd0376040c0a792a724561e6c0318e2301a2007c03d82b722fe128c0f38177030637ba44dc0c30026029c03180651c46322414a889b1c2931d60c68c749913030c0098299014d31d60718094930b01947b7492f8046004c2b88984863b011418e489d831a325234ec03d01c63222279c6cd0a0908261f880d5018613cc265820889f714c426ac57706f7135c282420989aa0824032837b1c9e39341f98e5286f7082426a8e33125e13cc1bd857f07e2019403087031b8e14c427d8dfd0a3a1bbc34e889d1ce239ac2cf8685138d227610484d5125e38cc38183f106f615fc032806109e614c427d851d0dde1a746e38dfd0eca018c2438f3d113a0fcc2cf8e211cd2)))) (q (q (ReplayFast.packedGroup 6 0xf5c37e841e89db067c054441f87e2373c20f44a39c0a3fe436d43d787e21c0c29b8dda84cf04741f880d501a2030c133853109ae14142bc857703fa13146fe4201808600041bd820907e208041eb82670a610f5e08e80d10186007c00984d70a0a15e42bb856b03fa22840bc80a91b35099e1f887031a4a376a100c2010a4e231a100c0430412040c1bd851f116a230c433880304020fcc23d87350b3622dc2c78e6503863c22100c8c310da1f8c43282090a3e22d436a889302060dec031805707fe0dcc022839b09da0e7c45988bb0cea1b74100876b192a3892100d179040e1cf48d9889b0e4d010e0008209072a010c133870307ae053c4638ffb0002099c381820907ae053c0dd810307e200dc100853109d24a9c3ba876f024d08062cd83d701d208240a7820087af0004133870300860e5410483f100ca018c01180130946190c1eb88c70d1a0f3c51085d70dde18e4461867d10da1f8c3a383ff0d56093c12890128d1b000413387030412010c32183d70e01190e00082670e06010c1f882091fca31e4321803702a21a3428f85a7099a416a346c39506be237c4958eaa8c870fc4000826718f23f9402180630d1a3892251c0010dfa099c38183f109461ccc298836309fa1c7c2fe86428e67147c2e283f1125e1cca251c00104ce1c0c021839506f608241f8802300260f5c46388bd0dbe1bdc433886d10de200c3f1882707fe00dc2d3892f0a3e355c25188b5089e336c45b87358aae134427745a7820622e429885a709d216a444c889a87af0fc406a80c302a2380c2f984cb0dfa3252133c04307e2082413383d702a21b6a37ecf6102d11b6e73d85379fca381a1ebc3d70a4600041eb86fd04ce010c1ca806500c222d429388b90f9a15742bf851d099e13bc40183d9904216a21ebc89304ce010c1f883950412040c1bd80230026231c36a89e9079e0f2c29886db0dee21b443287e31bd2384445e83d707b20ffc01b8537038631b229bc59b00c6015c95387750ef61f2439a8e151fca113c2d8902920a6413c10385370b193856032806300c2433482882070b6a3806267851c9bd30fc44f485311fc624bc13380430d7e325438f85c520a127a613380430e030824081806500c213e428f88b920b6219c43787c1104e169c2d4857f0386226c38785610aaa14743ba86f3249622a40b792531159099e02183950412040c1f8814f037627a42cd82670a62416c274886d254e1f8c3ba876f07fe00dc093426793d2166c104814f03b60fc4000806500c2008c00986fd0e021f342bf8f070a4614741e58fe309be3b7438f845d1b26268c13349e98412053c45c85270412053c45c83f103760e54081837b0046004c463851f079e22d4953877b0f921b6c4f486f7090e1634643c8670aae134464346db8db61b7c70888bc93d308240a788c713d21bda6d0d1790e4d319e33486a491fb00f444e40438412010c0a784ad18cd010e1bd83f707e20824000811d11fa010c6d081691c0e36743818d931e9a14c46fb8de91afe19326f4c0631bea008c0098e009b430344061802300263d840fe83631b420f2c1e684fd0e3e17f433b80ab1b6536861af8f6100c6004c010857b0e3e11a433c8da11b4a187c1258d9e808723f41bd83f707e20004104892f00863d842e28e151bd236ca70ac7031c2a38662fe864c9c2b3d8438f4de983f237a2021c3f1125e0fdc0318023002637d40b48e070e063d346fb80431c030f34300824b1be5010e1fb8d9d08b6018c6fa83f11c0e1c0c250864d2396010a47ec37b0002380470a851f09fa0fc40118013004223f47b0836306be1c7c70c83cd0cf2187c63b83f700c6385a70cc3f700c617f43018e179c52391c1258e1891fb13f41fb83f10046004c0b48e070e06385c1e685fd11f9385e25091cb1c4138561bd80011c0213f406a80231b06385c70a83c10e3e1c041b18e2187ee3cec7034e159c2e385401180d51b060dec0008e0109fa0fdc291871f06c623f600983f100460f340438e070c023d346f982ad1bee0a1c48384a711f9385e06a802308b210ca70ac37b0002147c700c08707ee0fc406a80630046004c1e58fe31c02360c22b8e151c421c0c5108e171bea37cc7a6824b1bed385e01180d51b06385a710c3f107ee3f8c01180d5010e38046c180130796115c70a8e071c2f17149084e1587e24242700c3f11fc6008c00983cb094203440618e01234615ec29881fd0e06381a704c75906ee48e2700c02300260f2c7f1847098cf03c4100c1bb0206319c0f5404387e211ec08180d501a6015c7008e0700fa0ddc5108df30086080400887dd246e0f848f88e089bdf46942d4423b837608ea682c0e31a09376673e83f31cd137160318dc51c4136c619d80d501861c0c7f584cb0b7632d231bc1bb020618dc9158ca38f3607aa31bc89b1e6d128e1f883f507ee040c03280631eca409482886371d86128c12690188947038401b80230026008430084a3079a08c43b8843b04ea1d74427463780c6409400380c3194640644408cb50c6d328e031824d2049268e1bd83f70412040c1f889a309fa364c42e802300260f2c21d803700c61dd43ad8c751da63bf41268a211d95321e40184ee934700041bd83f507ee018c860824f227a0d4c88149538a76254a495c24d20e9237e1698063049e43347558a212181) (q (ReplayFast.packedGroup 6 0x133626688c299d70ee43054ce380a611d2670cd5d0d02210c446872499bb071406e4cd78b9e3222669d0430bd5329e1cf920299131b748c348d580022352643cd1d1ab9320e000896298b31b5c62c4c79895a1ab263ac23925e1102620486390c8931c634091f898b3198c62c4c619072357262cc5cf0cb9315e3348c4a929315d44a44c558dca3462133c0ef04cd23f607188fc936303b44d847eb86ea1faa4d2c077134905260e18148808f03b402346fd8cc61bf234bc4a10d2d17061a485c090ef00fc43b426380ba098a48bc681122d05c60e08170925b198c4964be78cc23602556c0e71905288601e8cf893d3039c653462b827a18aa21fc481087d21ce02f887290d700d44354315842a0c521ebc1d107ad274e01e8c74936f15ec7ad45ef8cc617ba4d1c66111e9267e0898cdc909f03e462b47a381c2213a134c0790e0e01f467191bd19c201ec66b92fd19a609a467586c70d7e267a3c2c7072462073c0a2400f8042034c139801f01a247dc92d80610ece057c08380650f0a008c38380d51ac6003c24087a300c61dac15981bf028a4a5c94d92a906a1267e30886390681262e25585a2925f07e4492492b84160902483c7b30519237e42986a691bb088433889a891830afc1234315862a091245cc20b0489002600483da913b19a42f448998d9e18d23dfce750d591dde368832c8e7b03e4056416b893205aa399c49f03ae1662380c20513151a8e2ab86a28dff44c489c865521b91bf61d085ee8db71984335866918151aae3368b1e8d4715942b18aac8d2f0fdc63046958d0a1a045f3468d90fe1a9a31bc20d046117ce26c854a8b8b0744297406f81ce11fc03745c18ab6479a2d3c5df006114de36e89b6894718744e9441f84261efa14dc60100a608c4326829b0dfe325438f845d09850f5e24b8f7286f71bbc31743078d2a036c34b42098d0a1c9444587b9107a0c3435c861284030134053418f86e611ec667875d24ea0f6a0b6cd1503f9010e33785e8800f19bc8c3400180c2001c000837b07e2018c0b6818f040237546e88fe500860d7c4cf8dd718f20f5a100c0610ece0fc406a80c30046004c1fb8201098a010c7c28fd707960f341b184fd1f4d08061f883f507ee080406880c300c215ec10481fd1f0908260308fe508ba3e0a100c3f101aa030c26583f107ee01843b3806300863e747eb8c790e063d347c9824b1f59063e0b68061000e1d9c000837b04120fc4031818f006e0fd41fb8201083e128c6928f9d1fae1c0c7a68306894710ec1f880610ece018c02b871d0e3615b476e84a308ba11447cc8fcb1d423ddc7e28db100ee12043bb8fa8894715dc21d83f100c601840218f9d1fae3a8c7bc8457144201dc63a81051fa638247c9441f84020fc420f8d9308c6010a20fc3f101aa030c26583f700c21d9c03180431f3a11a465a8307849e3eb2100c3f107ee018406a80c300c6008c00984c500863e747eb83cd0c0208020c7c1db02da001c1bd8209023a0fc406a80c300c2008c009818f1b32063418384c50086377c1e58dab09fa06d2183c209000e01840c78d99031a076c0b6811d07e2035406181911b56132c6ef41918af606d20c7c00700c231640b6876700020dec10483f120be010c6ef8d93133e12b43818f4d139e375c20f830711ba063c0c888c310ce1a8c414441f933e01840318dd507e2008c00983cd0c020f5e1258dd2860f001c03083f100020dec0b6905f1bbe267c38180431b261d9c7a68dd7095a029416c890684cf06346e3416d800e0dec10483f104ce0c1c1fa80370b7616c42e085c30b3601843b380d501861c7c64485f31f063f2475080e902aa06f40b6889c860f099c03080070ece00041bd8c9507e217cc6a54267800e00041bd83f10086099c4cf87031c320dec003804300c20fc449787671a29099e1f8837b000e010c497806100020fdc7eb8703000e0dec03083f71fae0fc43b3800104ce3d347d64267800e01841bd83f700c6093c7ce4201849a3e4a021c0611e7a0fd41fb8fc6800f0dec032804304020fd41fb826707ae001c7b285b51e72070c183400787ae00041bd820107ea0fdc021826722a61c0c1f880632182001c0dd824f060e440c8a88feb0b5623021ebc00106f608041fa83f70086099c8a987030412054401b811d07e214c482d84d710de141441389a30b4d099e1f88fe507e20354061826709950c262bb850484cf0824100815106f60fd4021800107e2018c2cd85b104ce06ec07483072186093c31b43078b360824100815106f60fd408184871136147c3bd8527116a1f24463858d190e230a133c063204241246d8824f20590806021820900020dec1f88201029e1bf41eb8267060e12842e185c10b6216ec251430786f6010c10480010402053c1338dfd0b6a0c2406a8023083e10cc18343099cca0fcc73c430784120dec00080430402107c0a782671bfa16f42e28e33023a0f5c37e83f10e3e0c1c36286ef060217fc324430786f6121c0e182090402053c0218dfd1b8a0004133851f00ae0d7c62a82b30a6e36bc03b80e504c61f74321837b008637140e182090206121c0008201029e099c93383071bfa16d484b83d700ca018c02b8dd90c72184491b89e718e20c22321c0d501a61a6a29bc0c3002602ac33b82a312fe092c709441f829e099c6fe85bd1c66) (ReplayFast.packedGroup 6 0x48562ae8563180d479604291e499031c1c17889308ed3058c0a28c810ed148462ae85a8a41f15fc47350c982ea4322498c4df126102d638f92ef0361002e90c80b504f6002a556c0411559480e0e791f4a3e306c40da91e7a4c605128f2c3830061473e08192a69993120c66451b1858e09ca640d219190146b60159215028940668849151203146ae17d825a8a731f0442f8539067d469e1658242a34b47d40d751a38aba490a8cbc2eb065d44261758930a2070d1c92950d39c86440c1fa91089f8f15bc273817521a63f1c2a750d38ade434c2a5843302ea46c20b9c1730a9545d68c7913f22e9461637882f10da545d609682fea2d719cc1484ead9072196271ec381227d383e71e8e0f1d5a416278bd1611e2e45aa8acc5070a1e083a8a8c6f31a39453630386cf0bb2176c180914b825a00c289fc2ed05de00c289dc3b522750bc6178913e920701344814317862e1b4a8a0c5170a161b4a88dc4df21a538f688d8e3ca27f0bcc018513d8922131287fd0ff1cba093c85e494b8576252a89dc137224144ae2bf90d2a24f05d42a7512191fe0c041768030a23709441258e1ca22b04dc18150f99cae43e4882c24f216d43ce11682ac8137029404d4e3da1463ab471e50f18ade05cc2a750e58f72222a870c10f02221b4a86cc57b19d1434e2b78548a19702640d850c989ce152a862c66b24ad421e2ba8d148c631bbc3185081800223e2832d065210e195484050c38b9e195a860c5570ac62ff26bac3a11ae942fe36e8e78a14f1b5c6f444bf874212fa6c0c82f1b0135e633d871e851b35e414650a5866e0daa442c8852125428685085570ab22fda850cc190ac62ffa25fc39f179112de25f84b701b9427628e909587ce14c2848c6ef0da6169e2ee85a69df33be4018508d87621412841c053079a41fe01782309cf3173c3318e78a0b7198c82d46fd874238e437e42798d0209e283ec4e122b541be33886631675417e3b084b29c431f2c3ac47378e6e230a13cc6710dae09e441487ef1c42214c41c86a704ee411282dc6f7230a4a92457c8af10a1206e05f881b0b19412e0ae81ae9adf1f9441a427984424a9443f827892eb25d43934cd39ade1962142c4ab1bdd09e62e786a704f20a1466990449e67198479950478aba3b4a822c5cf0cb120ae2ae855518291e0e3c1882aa08321fc3564d3d895a34f281bc239219940be3f485cf255d40b62ea86e70cfe374e11c8612923312d46e9481183ee204432b431380ba0c4c48c4b1191060f32557caaf162140ae36b8e209b8b0e8439a8dc50be1408616689a0a03313848c743e389c20f8c1c95011892e09ba802c2d90d59400616c86a69ff713843694ff989560b643df4ff58d023d327f5c417072a11aa7f2c33323c13f8e099822f0601203e40788050e693f86413885a9fa71a046e34fd1877e18227e4c71906dd3f1e24b843286f7175c1bd4fc5859a0902609c5d70c110dee1f3837a8d53110c3544bf997f2304a7e1c1af036603d40554fb3803200bc1e54c139826157c2aa8bec98272fbc2ac8c129f63175c8724fad977a157c5e64fab89a249ba355c6610d5508263728208986315742ab8c309f5310ac2354fa780fe021406080cf24e522c600088b09f27155460c4f918baa19fc32c4f858af2135c938441580ca030c06a84c908293e0e0e481ae998b02046624f7980fa465a3b7c76f25fd382670484729eef0af4136408d8abe02327b9c38308653dbe20e8916962719845894f658cc219b45934f3d8cc23cf27b1cf630cca199c58a4f63967619cc6084f5b8bb6175c62f4f4da39a230a7a1c6850d491a0e33a86828a8705742a14f3d8cda2cea79dc55d0aaa305a79cc5610abe2ad2173c1e105cd3cde1c18436962719ac3368b129e6719b43348b329e13053428e4f078ac215545644ef98de2177c3694ef780923bc607b80a69dcf01c40ad4edd8dde1b4a76bc68b11ea48849124ed3962e155458c4abb9da615542ad8aba9da7304c2b08ab89d87198c8f789289d8323d49108e9e9d7f19c44144eb3873e24b4328c65110692b162b28ac4828701740a14eab87420e7c5e34ea38aae15746174ac58aae15745624ea180a60f3a74fc68b0dc61c8a741c3a11b1539e6110918697f3155c2b1855d17f139d607a80a69c7338e441a4e718ac61fa2734c55d1501207640e88649ccb173436f91869a9f183430383c51a9d397e378832c9c9f1b6492c419782ba065a722c04b015d2abe3318aae96232c44338866f16252c46599867318152abe333866516212aae5578e451556157c55d4e458ac2159c5f74aaf8ac615742b28aae9c83012c0544e3f9586159c5fb4e39901213da6bacd8b1ae938d61c885e09c6712342194e23871212542194e218b9e198c70cd1ad0bd5250e2e78663128538560b38c3a8dd31ba431c4e138dde18e2708c167154538266b1848d08e9354e6a985a49a6715dc1e18d3292f700044bd4977800225da6fec02b005a09cc06d8d629bd319a46b64ddba5961c9a6ecc15d0361374e25e80dc9b9f13840184dc78dca1c92694c57b10ce21bc40188271a51371640488349b63462c0fb468387721a0a6d7c68523f136ae07e84ca9b3312b46f74d93a43e360642986a49a974814353824b0c25309e3428c2691ef134447b4d1d89c61b4a68cc4e3029635f267cc1210df5))) (q (ReplayFast.packedGroup 6 0x3a5e2bd846a9d273a4c7af4e959d2a3da42228e969d2b111c21e8e9480df111c037534b801a0f6a842d085216e093472b4ed59dc23b546d94f4f8d9e0bdc17a82ed05de0e4c02a80309e933d3c6e6824f1e913f6e1fb83f31ccd3d4648283c89e83160c28e84df12cd3cd62b2856717e53b7626b8edc850b157c1424f1b895616a275cc6751d713c4e268812109e13ae62bb83c124f93ade13f827b1e693ab638385690e3d250e36b89429c5b19e48c64e0d8d8a1b3c31747af8512097475687ae9c1705447a848a391463c4a6d2ceb71fb6062c78d4da382a23d026cfc75d113349d495548738cea3e9c1dc927c84c3062c75c425f9b46097c6cf82771b49097e13d827f1c1905c63628898829306140f3408f8a020f3a045c1bf020e0ddc240853b029221cc21487d70fb6492c64991b302e205bc21192a704be0984045808f1e31368e6d18e0b050e38b26a7c6751a9d4d2634089c29baf1b1417e46058cea1812279c577078213cc43b4d0b805a13946858dd70a914d1e561855d15a54d162b0855d15794d0e23a8471072a105c4804a918abe159c548534185564cfe07b80a89e0f3c1c568855b185d4cf61a585611051295e33486a69223295c2558a4687b324442ae83d8908319a492b474b8e9621020a3c14725554cee22a80f9091a131a99cc4611a054cde07392ab088633fa35ac0ed0d6918c63188e1307ce193299ac6e506924a72999c7c5251e419a6e9c6e71ba5190e1698642842b0b2c8fe8241042a0bf2998c22120cd4cbe16589a08b8b17142a44289868e0a22996cd8b1a810c86369863923da0c82635c01918d50c86165832104814cae02480aea64f1f542c582ed05f9454633b822d20ad42a633b8606a0c345440185041a08217c2438c6e112d621c4461496b847225aa70bce1720c2093c1269078a0c3418412890a89bbb01646ee47698e2a0a9c3b44ddd80b6017c6ee41e98b3e07a2990c0ed01d240c298fc05901d60ac405f4f818b063e028f7c04b1e5524b68f7892ca63b0b9419e531b893e4af298cc6750c194c5e08681110a954c4e2bc8504a01f06e40de900e9d5306340c18ea89fff01ec03c8ffea6230b24139530f8db215944144f159d123c540c28f1c99e706340c58fe8992333cc35641ed81c606344e98c9103d93b561278ed4a61b0bec1b7530b807201ca7f7cfef154d0c7e1238243063e47b2984c02907994c1e01a8092a607041c9535301820e05ba97dc21b04d94be610d8272a5eb125c2a389b2a5e71e6c3b8812a9ecf3dac1fb8f66a5e306ec0a99152a5df031c26352ed8302489a975c37709020f72974c03500e54b9e336866916054b9606280d9098d4b8e0bb8f03802e4b8a6ebc1d102ed36fe7818dd71b7d4b8e01683cc807f061401f8094a5c32a842c18a9e858b175c31d86068427084c1628240a5bf05fc96cc2eb0662013c17f4723891611fc2d145858d0e161439152d78bba0fac31a52d18dae495c3588e18a59f04dc8f04431892e10c2966c6811b02419a965c4a9073a1a9443f8042a5930d3c1b352c7907e2232961d093251e4812960c33123c14afe1a488289adb1b541a485671ad947561988cb08c87173c41988430c8617aa6c9c70723a9195e6c98656a573014c8f2502f8dae40ba6f7c1e1069237ba95bc61122591d16372874523b54ad60fe857319714ac60e2817680231f7400852afa3da091292dc037020a060c074816f24b601ca956c1c3239d4aae240837707b54aa608281b902dd3e1e1ae871e9e5f03e424684550152006c2184f0382aa054c78145f38ad617ca786c8030fbd35560308d551f0e3cbc0a98f0c9f0f05440aa8f869317157c4c548d98aaa158446c41098212040c278526f8956247a8a9c0e903ca4aac03950d987ea454a864c06500c601847e08f970c223eea6a9c55d1aa533ce67986f6a18705440a78e069c57018c0308d4b8d9e1b0419649cf80c23c3a4b5c2e50619190e562821d04b20a9a319c6430c66273c000852912d5272e2e686691112222c446882f107a1d1c6a549c784961a9a319c6331b5e271a4e1c2d90cda3d32319c06500c6384c36e800112d6018c03286330c7a270c33485cb230e272c3408f4d04a2092c7154267807a099a4d8c47b13613afe0a78ebe999315fc6645045814a43626b8c66321852b163319044925f1cbc4974abb958a2aea494c663125121de33a8d7081cb039443b4a2181c628823b1c5690ec53dd62b790c8881f19dc937429b881e0a6a78cc05b1ee911be36b8f1888db11bc38e846c9d7f06ec8e746b587f200ec039400382a626c41fb91b310ba003400186b4929f1b5c75f47278b46253c39352a585be0b7406e52a18ab21f6294dc051238a04ea3c8c051079517062ad84d1024213c43c885c0a53319843358c10a52f0ab415582dd04e54a262c191daa4fb01fc0428472a4f70204042854ea2a30bc48a852738bb20ed43024dd782aa053c6eb52718d9e1b04195525ba4961d427d6c56f24b533de0fc8cf697833eb42ae8563178144ee1e3913aa4df176c1138606a4bb07148fa525ba4da3f1c0185259a156490e1268e4aa47f13841c94ffb8de63fea8bac22f22e9203e40788f6a4730bac8ad428984ba0a223b1c58f11cd002e0b1800b0ec548de1da84db0a0948963398667172134763778d1ca42b4854610855f17ed) (q (ReplayFast.packedGroup 6 0x17546e953d7a4923afa627c0530c02313a9eac0790a76120c40d5267890a499a9e9c11b0b4d2e2e5c5856115154f4679893cfa1863e228e9cce523a605da9e6c6690cc229629e5c7630b1e4ac42e453c98a2233b447353c78d8a1b2c36892f8822f045c0be414983720522741c66f1d053c4e2ab8f1291571b8c455525b8372496a9e2c48707bd342e2168d0a8513199c144531f80f64c7a01fc0e3007d3f1e0158fc69e0b120478253c1880e4f029afc43d26bd4d9e23d9366a78719e46c9537b8dde4dea8eec29923b942362bb908c8017491c005532181d64c82974c0e125d14b5e37792d6a553060c9544d118ad634429c7c1a5271d484e0e69212a67303e499c44098812193214dc20d0535063e1f9818e8627016c1894143829e050a7e3c0171f8d37163378dc48dfb158c37e4ff98cda3fe24a5c05d129524c638389309a6f157c69b50478b36411a7adc5d91eb53eae2ab8faa87170e041c58504a783123c43e4dc39b86473a9dfc0f51a054ef62008c7a89db03d427651df809e477a0a4c0e302914c0e0df9302a60f09ec9835129809a0e0c22d83cc99df123467742c98592348a3bbc6c30eed27564ea9128a7770b2c12352dba5b617c2996c55f07424cb2266c4cd23d114f62d1853d0942105c74b4f1b8abe3c6a7dfcfbf0b514ee63dc830c9f7f3efc412445d88ba32d29dbc40b09454e261069310a39b160c393504b827a14721a1c63f06851c0e8288703207137b633e85369a2719ac9c4462f8bae37b4689862e9a7b157469e4d498db235227fed1cd0ded14fe2688ffd0a7e04748254e838ac63a0a76cc6d91db14ed60908d6aa7671a142e68dd2a4ff0d2c33687d8a3db0b9493f4ff58cc23fd2777d0df1dde09ec87d503d8d021a146264fb9a07a3ee40a98e58865f0cbc0a648ab8baa22aa0b9c59702e51ece1a580910ace1ecc148468d85b21a327c5c6d70db22f3a74dc6732679360633486811b0224a2457c8af0d4921f62e1887c811f01440474e999f163a6474d432b86560cb416591ec91f71bac396833723aa0bf436886cb276623ec85293b185820b8406289d6a75f40747ca81531c3923ee375872d066e475417e86d10d960bb49d9852711f623e49d893aea7670da49978e0ea7630bb436787d501f60b8464e80d70dd207f41f58133227d4ebe5708b05048a08e470793ad86b242aa9d5c333196140661759018a7531a9c7f085a4a74f1584535485f85ca217a9d2c47b00054e8e0dd81e6a4b7055492d52b581f64ad2852c72d21494c661dc93189f470d2c1a48afc9c7b019471e43d38db20f4a731c17702fa07442a44e619cc6110c7304f8b810e3a647c582871f4533fe073803519fe1de29d0c019005604ea9cfc02b005e3ecc6a783cea73b04cc09685a6a7370144647539981ea02b2947d28f12514e5e23a856d1ac611b28dfc483237d4e56027804b03653e4612e8f909b9f04446e7474b92d61d2c6e94ef985d648e477c45c58b8a49a29c9cd31045a41aa9c8c22d224105e608681789d8b3b142229048a71f03d486ac0490151406e1168d958e3a43546ca8300a02b44fc0a286d2a0272ffc3398b28994f19a46534df39be6404c6fb824d2035404e128824b1be937ce80a8df3049e404a46ec02b002e08c2346c66d0d0a1a3446e538d8692495a9c5cd310c114e2625586a4a70f0e4421b502f8cc640ba9c2d0cf213609347404e259c4e167c7125383a27e0c0294ad2950c114e061d0804286130f0c1844fd18bae18f47e852d9a5b247529bfc22b02660c029bec2eb05fa35ec115814b00614dee2ee83eb0c5d4de61f38dec83b30bac198836906d607641944ed98aca3b62904c565153d3b660908d489d9b2cc42558b149d1b021424b920884ef3a347708ecd04ee3b629bbc71906d1467e25d919ea6e33ed47aa81511ca507160e281fca6c719e426347bda6361ef29a3c6690b9a1a9443f85e89d0f018c743523d81fe466a911c4d90dba14141ca8ec2a1ab0ed41e38503224141e6177812d1b093e463308f90a0d719dc3054f93872a105c822433d84ba0b941a3833c9d2308ac09c83009d1f4d1c2b28561184130c6018917307624c4a3d7cc311f2630823c6c71b0e3211ac23980f9014d026e33c809a884719b433f85d50f5d0df6167922281df03bc9b8400588fa039c221853b02de1e343c5837d0ebe108c00280949d1b3a3486a827f20f13a36143827b20d532b60788cac9d1303a40014e87841645ea6cbce8d1d123a346cb82511d0e3a3c91e8e909d1b4d8c7465375898e4d6426586791a294dce8ea88c0a3db47b41215371856a49e262dc47b07e6316a34cc61d0d310c5e0a6850b0a2e0c5a9b0c0fd09264d829a7c381269d4d662638573099548b60de922ca57703fc95d4e89a6b23a229b1d3631d1d18b6313862d0da54dbe2c791f4a6db12cc21d85bf26d714cc2c652bb85864aea9b4c7ff09650f76039800507b94d9e1f98c96a6cb1dec3ee83dea6c70d4c7485361882609229afc47906ea10924a5c48512954d760c08176a2f7220c8bd535b89120f7a9acc24f1b2d4d5e14e8902a6ab16d428e46158c3618529a9c63d26a319dc7f8534f880a128a04cc09903694d3617e91e11ed3013c09d4e9d8a261424369445788ae32d274cce9904fe09dc74e4e999d3209ec7c64f5f85e235ea0b9c56f02e5) (ReplayFast.packedGroup 6 0x15fc00185250c6610543a184cd115b315445447438ac2231c49c81e10e471b944ba441591de3154467402381aa008c33c84328007000c0ed85250c661c8c20a88b50e8615fc2c18801115222dc26f88ac8e871b746a944158e4631b43a185250c661c8c00181db118621bc4138d8d1336219c3e089410afe200449188e7082a0b940ae870f067d1d0e29286330e46000c0ed800f00ca018400980210aba1d0c36e88c31aa621bc2bf8583104e16a4400892709be239c28e8cd90d8a0bfc18083630e3e49bc33c861e900315fc3bbc33113111d0e29286330aba1c8c00181db0dc2354c20ac5250c66160c2bf80d301a20c141a887230006019403191f90cfa10544a288e7212e3364709894d047243246d18e1e882b149431987230b0645dc43287b70afe034c068830506a21b8400182e5061e10547058cd9212e239c44744158e4645dc43287b70dc225ac8fc867d000615fc00783630e3e197c46b83470a4a003c03280630046004c84b8e1312163c2c716864508291c8e00181db0a4a18cc0328061135a1574391833112721b944ba857f0b0626f426f851d0dde279c104c23904111c8e001800f00c60184391877712711c8e00780d301a2030c031830506a242ac725824d049e41ec94690ee8d27018c29f81531c4914fe03180611f3e167c7ce41e380ca018c0308e291f42054c9f440038a4a18cc4bf88bd0e861d1406980d100ca0184461886710da200c406883f0006248c0f1892709be14741a886ef126614fc45589348a7f47e4032867d0c22432481f81531cb5078e2ae85830a7d000e461886f104e21b441f886710061b7484b880112a2355429b8ded023a1a4c2aa8d8d238e1c8c0f1800320ba3b22001c06500c6018400146938a6e1b74032806300c2266c4da855d1aa608e434991c703c6000e7cf90c70006389a4a8c583128a223e032806310e226d4377917c9003019403084df0a3a1bbc400894d047222ac4a8480190e227848fc474581a60344032806300c224e44d687450b0626f426f851d06a21bbc4f38239203e3e5c0a98e1e8e8b24e43728d55023a1d144de905d1b4220023a2c93901a60344032806300c2137c28e83510dde279c11c90ba8e871494319897f117a0fc406980d100ca015c2bf835118da227c49c89ad12ae157417286e523b61c9c3a288891116223c0a088030f72209c79185a503c6054c72d847b0e860de29fac3570e3d3c8e172823706190de69b393ed06f213ba45ec8c7116a22a42ae917710ce200c791811d09e2133c456857f18a922b603280610a3a1bbc456887111793c8e8bb8867101a019403081af02ba3eac45b84df115a21c462a88bd0afe3c8a4bfc33112fd38ae09d92c08eef1ddc7159108a7e704ec18048e185f6385a3c9c793033522ee47088baa7e315fc8f44d878ad6361a4f0c68113c14f3e03093cea7df27340c68ed4a7db11ec1ed53eb8da214129e9c6df0cc219fc7fe532d814a19e4156441587a21052058c0b100e5457e337932c9afb06f40f3498980ca018c03087771af90ba609b82e9262525fe715806100c61ddc007910892c726244bf8962a1b3156c95f4ded80ca018c6f68e12a19707d48655021868e0d2453b46978d2e39ec86c915e9c1b1b3c36286cb0da218d48108e0c99a3014c66842c7858e4f1a7edc0db06a11a5e34b8fdb1cdd2b7e25684ab16f929e656f834b14f1438e8a491450caa438a7eac4430f453a266648e7722ce45748278e891fa943d64949043a08635c26d2d2fd0549228e6d288a29d4f195487a4cdd810233726d2cda5031a060c75342898f6a0a228b2cc350b0630fa23fc47f091612148b24eb580ee01f475a44c1810213047de8178a6cb4d949534ba58b3e2e92762cec5209d49de36b86d918491d8623c844309661d8404b5239a2e61412830cffb20c13f6602f848924ed3f062a8857c9f7b1c1c3698fbb89ce1394018438f871e48e27bdcfcb1fae3a947bd8f0f1fb20c747ea4fa58d9a4f4a21fcfc11f763e9421f8fbc9997332c3eb53e9a0aa413430890288f7b1ef40a253e788ce340a8abc205056e0992705ce0b1c95453e24c8432974b11e4078922d174941d60e78ce4a0d3031406c84ca9d9741a4765827b20e9439e8ab90e70caa453a7c4c1bd03863e229f2c05b00ba3e829f1c5670ac62a7271fce3f0aca158c55b521b86962bc287bd3250299358617f82ef1ac2478488b8f5583a605326b0cd6121ee47849f183029ac335841ac91169ac33d547da90391ac24784181921b1dd64a2c87b93e3a7c6394a90dc1bb029e040c01e818d01c648320d6d3e50359358688b93e705fe0bbc1818d611d2f06b40da856f240535866b0921b23c247f417f82ef0d9e1b14025807f27ce0dbc38c871b0e5a06bc90181cf06a2034c167913f1d2e08b489a864d0c8a0f9431c4e978096334405583b3085a3a5a90dc29d243535866b080c701ee43dc72991e105fe1b4436289a1049e42ca9f3ce530606478488b835921ee093c8fe90b2a7cb33c490953e3849e42cc8fe9116a0df01ec15892789c7303fc2654cdf9e0a337c9554d838ac60e8471c938083a3074424b91f7005a360a100c471040211aa58acb15181a19cc59a4b158ce219bc58a4667a0de2cd43338c4aa7c307842e053df8dae19a495f53dd89561ab2984c01526114f6e31e9056a7b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x393c3599256884319e44c740438ac60e848af86b10d66194402144159d0635021bcc0a5208a06cc20b8542863b155c90441df83be419a185c8310d6e17aa144c679014a0aaa12ac7470cd2190c35341e38aae37a20efc289106d063e20e90f481ab12ac5e640d381c606ec90640c38e7a1722054c4ab07424d1a032cbd3097e2f92031cfe11a25018692e81b480af0004099914a800739846d440018006149c00080030f9a15fc319805700ca01843758f4080af14a4001402386e60e9a010c22d0cee108200fc6750935004e2bf8e00801f1cbc9434003800625ec001800f003e0004054891b0dc2004c641917710ce21a440180210c661cbc01188d50aea1c7c06986790cee25dc4b18ec312dd008e39786d5001e3c4c2b2896719b615a493f871f004623e2010c0030026166c2984013800600040c7863300ae420406980d50186004c26580211ff225742bb83c108ea029c09b84fa80af007c00080030152246c0c7863322ee21bc413889701aa030c03184cb00ae25741e089b711aa47a42bf822d212e21da02bd17710de209c43687470002019402b898b1a2619ac2558f1b0afe122c3df81df0d2603bc127823924ea4f147354063800600044b7818f03c602a448d863322ee219c41786e101aa030c265864d0cd2018c10e9187240a172c7a9897280c7003c03190851c2e3abc1b084ab193625720f1c6330002000c054891b0dc2349433c867712ee25744b7864d20b612ac10e8eae831f000400180a912361b8400780d50186018c39785710e3e034c785867900464d8c4b7864d12ee257476185cf000e087470b8eaf054210f42238efa81a7197c00080030152246c370908105b23ff434089768043034c06182e10006018c0098021046203463268e1681532004636401f9162000e00185250c6603440618065003e004c0f188c704aa26f42b5856d0ade26b4054899503fa04ec47781e10242365c7948f310122104c2088f2d031e3c9a12ac97f03c624e437280030aa61494319858304aa076c4ba42558a4a078c463863301aa034429985990a4225fc3a241e392fe000c2a985250c66078c45688c310ce21bc40188270b4a47a412a856f082909560ed80d501a216646aa84ff023a095482e8c551245095662a892683c71b7436a80030a4a18cc00f80130afe160c12a81e3116e22f42b5856d0ade22d4459813b11421bdc18088671d362294741898484ab149431985830afe25fc00180d1018607f42b78927128a425c44741e38a4a18cc4bf8003118621bc4138867100615fc2a980c300ca018400f8013117a148418e856d09be15bc054851d02761bbc180821d0b02078c49188cf0a7e0de448f41e3918621b43d4823904aa230c43287b700c647e433e81e30616104c0a887368b03004c06180a9134e263447281e106f304842d486531b2d0c762bf90970b06254449342638cd61efa0eed3eb0601047e09b8d270da24c4a001c521000501ae6fc8e550b3e394a033cdc11bd6369c7268e51063a3952001c0030a4a18cc1f880d101860194030801f00261d0c84b81fd02761ddc45e830105fe0874033806b03ba098c29f8581118e228445a86e122ee047c43687a90b42104c12a8e6b1bbe0de42b091c686f306f424383788b43018c7a98e311c511606031806103c2053c6ea8ddf0472104c7a988e48a7f233c0f088a884c7380c2098e0683bb007c009813b00ca018c03081dd1c0a37fc6e88df508fa1d94081837904c6233c090892284c7018c6fa80651bfe003c0098021047237ec1ef835706a61f7438f89cd1bee098c2ff8d9d054608c21bcc8a904724d920eec06500c601842cf80f11aaa39b46f08e27112622a423d81bb020608dc8bf406b80ce000c3a1806500c21ddc00f8013027622f417f83010a4a18cc1f880370a7e03b4035859f02aa168446388a1116a22a403981dd22ee1d3c43392412492200c8e783791f9d01ae00187430eee007c009813b117a0c0417f80670a7e030c29280d103fa018c0358581204d01ae001874300c21ddc00f8013027622f418082ff00ce14fc076821d0186149406881fd212e003c069824f0c6a17b40a8806b1efd17b601b83f100ae231c44988a1116a22a471880731186047c11a863d0e9e219c39888bb105e0e642e885ec8b03019403180611efa408c0e1810302a24a9c8d989b08a7f030c29280d103fa425c29f8581001e034c061824f0c6a104c03590308c6b3d4c9e78e308b03018c8128413205114fe01b909700ca0184292863307e2018c0748155118e228445480730ac20774370874f0ea6471c9209249239e160429f8f9b081a121c64b8f988b0322a4449806500c2015c71882371ea649e420984871f99019e001874300c21ddc00f8013027622f417f83010186149406881fd0c66018c2c086350e6e019c12786ef1c62355444f859f1d9d227e00780d3018601ac79047379e8e3c742cf8f448c6b36e46e5859f1b91160600780d30186018c2098f4900d74a1465a40678a4a18cc03280610a3a137c46c84cf003e004c09d80c301a207f484b863508221cdc6aa806b00ce242c44f88ef127226f40f08237046a16047948eff1e4e0dcc78c490b89be236426788c310ce200c278858313351cde4638737116918d603280631e62273c31a8eba917b0194030906c8e87000c00f80131c56) (ReplayFast.packedGroup 6 0xc4e8bc92a323b615fc1899252840f01940f18b89040e2d5409b857917ca19a436b86e5068a2f6426c9313072a0f0c18e92688787105c4808bea868b1b9428f8be10b06218a18ec15d1a22494c2bf8dda862705742f942078af22d545f286e512fa0d1c584813709ba0e542f38889105e24a45f5420382ce156c4c141e38a72019410381e30dc2080c33486f724ae219c3e08c6d18e2494c2bf853502ba17cc5eb420396a2230c636886710ca15fc28f87c122f22f6c929928902ba17cc5ea41e3840616240f188c310ca45e4370899a84cb1cbc96e420380ca078c386831d07860d1c1728e1b026e1b8446191f918da31c443388650d1215fc41787c122f21edc189853f17ae13642f98d11262605741c18395068a17c42f492db00f6080c13285d10eee1eb401987391e4a0c3412681030c9a373229fd2890a3e2f7a1e1c065063a04dc2bc870f0e1a0f0c5c09223170d0f0e70d81371186219c437882f104e135c28f931317060e542c192db0b460bbc1768adf078622b20f1c06516a2247459e81e30dba0d1c2bc8ae1026e13741ca8ec316a512fe33e863080cb3e2c03284bf0a7e2f4c5f28b55171219a42a18aa90aca4cd43408bea8a872f4c37285ed0f8e15bc2a145ed9122179a2a1c6e524a605742a1855d0ec62f822a1c669241e4a4229fc53f097e1b74461886710ca45e42f68543118621948bc88670dba19a43e2930f154d17b65e78aa312de4c3a2f2cd5b0f8514fe1038065097e230c432917910ce1f042b7853924a6476c0ae920e8a7331c45a944bf897e14e45c48349155114e625f8589170a2dfc544853f0696230c5be8aed10da19e45c382558d02095225fc0650a722e241a38b0916aa1b945f28bd30a621c3c386872f278612fc5f58d8b0ae322243e2453980ca081c18e853918e22f4229ccc6d0afe1c3446188670e1e362c1a3870718e23aac5838e2d0cf21cbc2b88bde863b31c45f1420798e22e1a032c065040e2e2455483491319081e29c8065063a081c37085e524ae230c43387c124a619a44c245e590822e1229cc0650a7216261a491f90d022a9a29cc06503c61b8437b886710062dfc5448b811e26287a0f1cb3d069229ea032cf8b00ca078c5e98be516aa2e245ec86e50cd20b9426885570fde1d042e78bea83c701947c582070dc21bdc2f681e30dc21bdc43387c11f16494c29c8bcb18aa14d46f4453985ca1b8437b886522f23e2c62a85890dee219c40187350aae14e42f288d683c72dfc0f18b808bdb219c4068803179e2f542ab84d120ba1cd446b85ed023a0e541bc92e6840f3e2c5a886331bd101961038b5517122f641a38b0910be0194444485f8dca179e3e28bea80cb2f4c2688be50e1e1c34401880d1b1641741ca8065023a0de2103c8c310ca45e44ca886713121b844cd82070b131f145eb42078dc2230c4329179040e150e3e28bd0840f3e2c461886710ca1b843db82e5061a3c94189834710061c3c3868d8b1d060424268905d072a0e941cc885f040e04742e785e70a86219c4068379160d150e37088c310ca1edc43687a90a86257c0a8814118aa095c79187390b120b6c93c43798af60de24cdc7c5170d262640688030e1e1c345a58b3d169a26246c5834709a241742bd839515c204741bc49958dba1f145f149859c222f5218ec31d130a2a724c6cf8b17a62f945aa8b8917b22aa418e866923d918ce5a58557169917b643488671f1617b4414863317964a845de4989969614fc5a449858aca156c5e545438bda3e2c5188a37147a28bc319854292ff1b5c9594621998218824bdc82d10722b124bbc4d711a925ce08d83090061137628281dd09ba136c1158225006125be334866117c517b633585ed178525ae0da804d1aa1259e0a9824d202d258e4b187878f0e110c21e8ee48f0f44742238ee88007000c3c3843d088e36b24b1ceeb225e111488f406180c206ca4aecf2b240606c24abc1d30a39168617a8cd083e3032c06b80d9039e07242d081f108ca3dc24a8c1cf1f0525369d08300928b00d48a940ad81ee02b2000c001247125060008cdc89830004260493980023ef249ac0011f7524ce0008fa4924f000483049238002477a48fc0012721246e000901a923300049c5490b80024e0a47cc001272523be0008e8c91db00049cf48e580024df246cc0011b9d07c600081f08b4f00042d348d580024242467c0012739231e0008d94917b000480a48bb80023be245bc0011a1122d6000917a9167000495c48b180024aea1bec00106f922b60008c30915300047af48a580024612450c0011a61227e0008f4e913b0004952489780023eb2449c0012299223e00091e4906f00046404801800245d23e6c00120311dde000913e8ecb000489d44b7800212da3a2c00122410bc600082f08e87000448c473d8002353a39bc00111d909f6000827c8e63000490546b18002343205bc001016d1a4e0008c8a817b000405e46538002463a328c0012321037600080dc8973000425c4031800200c2321c00122e518d690f883a8a8714fc2a146338aae158c5df45ed8cde198c5e345a58aca158c54d45a18002036497281f08b0311f42594571814a15b44338d29105e362c26786b7072a15242f589b70856087471c82ac8a871f6492b88310d621b849c08b488a7f1c3c1d084150d621acc328889c89ff)) (q (ReplayFast.packedGroup 6 0x4ec41b5456b866e4b0417586ed19fe0cd49d081110216096c2b5832d0da638be30c91a69bdf0e6c09083ff1e1a13da60ac81d0ded2af655e85670ab229b255eca690ab62c32549cb8d0ace2a4a494c82f243e24a47f58d708bcf179c60a855b1579356e8ad85a711492b969968289057a4be247ac70b11ea3a7c20b912a95c72b8c2ae8ae49a83356c2ae856515a133766f785630aba30121bcd05d0e6a04741bc4c2d810601fc155482b8c7a33723a2cd411056155c61643c78cca2bba0eed23703ba0f1c3a24e2b985a156c5664e27818e09ca712ce511cb219547174b0f8ac62c3a70fc22d127e3a2c17e83af077e1dda708c2251169246e112890a8e7b246c49f822d1bda361491b83c70eed181630286530e791cde39b906a9c0b0c2417f4e03845a0eec6f64d4f9a9e0bfa700c5d71db90ba61748e1b076a20026ffc67d23d618e209acbd9044a2b7a097c135025e22826fdc9b7111e026a668d115026e33441744df7a78e0a9a6fac56111ad37be5fa855f183d349e6938ad49313262409d4415976610545c848938cfe344a43bc93f0cee181c3678fe3112513ce43b8eb909e526369128afa89e726342794ded91fe23e483586cf1d21247e49f867724e6103c30683c7123d0c2636883089bd31bd403247ad8d821eb26f3c0e1260d0066013801883d303c40f44ddb81d24e9239ec6050e791d963b286439c36190a1bdc63d06f52efe31e8bbe9a1715b46854dd5805a3f1a6e8c71723e118162ec86049b9f01e475a4dcb8daa49da26dc4db211914f62aa853c8e971b9c3a5489f8da2227a6e4c5611bdd33fe175934c811701f404546578cc2195a476c44319fd006600c88ec995b06f46564005838200126e0c66f259507a60de81e89b7319a4966491b927e246a47cc93f11f120064008bd89b5b19a43308b74872f0e5c2e885e89b53014464c492d8dea178c4968064951b2a341a4921a951b2a341a38a6a9b4336841a58347152d368e1a48a629b432bec1a48a74925b1c3c49686b31d65367641a86b325011d9670d87649a4f2ad420a8ac0991745548b083f51cfd2dbe37786cf1b3a1dda26cc6d105ee2dba24bccdb1c46322a1c9c6cf0d8a1b441c987730c71036626c843301b214bc24b4883910601441e84b57918609544364b119d222c421d6c39f16ad047e70d811f075a349a6cec3eb0c713656383926d09be23526adcc1f0ac22b026aace3d11a9354e2aa8561158d353e3688b6fa11a0c225b2cb650aba2dba58dcb2b0aba2c6a698cea31a6135362b4857317f90c2617685ed06121dda5cacb950aaa2e5a6a0c82b183534c679d8c1e9a5334a45648559156934a62ad856717f92f2e79c8bcb0ace3012692c1f90aea33dc08681b086f30e541bc4af7a1ca1f12538ca7115260d2c57b4a71868e0d245384d0da42e4b147844d098452253266ecbbf1f8a0dea321c137023e4c4c11786429917163c5f84c83853a353260ec1570afe133c09e8b818dde1d225a6c56d27912b3e1178fd087cb38341f28776957f2e042b38b4c952b2a542ae8565159d2a5660e8561157d260e54a8f35130532066408ac10ac62ad2640c5650ace2fd23a6c37b177e0b343a64a8396b6159c5414c318692080a601c1e10b512f36201851c84c33c5475482611fb9257e5e6895e97e713446f3491d8b4a2474600495f92be2af254acf35157d29ce54a8a7306922be254ac34b068e2a525b1c02f005a006c11893f2877b41d40e7852f05fd0eb61de83ad0eed2d665f98b590ac62d8a5f9c55f0aba2d5a5f8c17309be3dd47844bd985fa0c0c099877697ab015c1804adf80ae1ddc17f4a7d94fa15842b38b5894ff2b7c5b1856114fd2f362b2856315612a0617e82ff11ba3da24a6c2ed129929f653e855f15012f2e79c8ad097872f0c5ab856714fd2f0e2b2856314f92efe37793788a7f4d1429f8c1a967b024459e499b93360a9a321c2290c852ef61da82ed0bd92e8607c8e409713002c1b64b81958e15645584b4d8ab62fea5a5c6dd0e492cf60908d96964719843368b0695bf15947344ac58cee08b430649a78bf6269a559d0471da6155c59146058766181254ec2ab054e03dc86a4243a4a2090a521d0e10275279e025804f0369225e49885db112d278633b8d14939f19843368b3692fb25f46018563183926b682b871d0e3226b42e449bd8cee43ca4c6c5d9131926d60638d028487090c15f82a6935b1434317491f8bda247a431c8630289269e27c86d29337390415449958ca617643e6498d8bb617b24c4d1d121c126164ff8a43012228424c1c563156525f62ae855f17e525be017801b0461257e2b38bf0929f135c28e44978be6125c26c491d8ac6306a0b9c4df02e517166c392e30be515ae17591f289b313642b585c490c70cec005485f9b2e3adc78f45ed827217b2420c5570aba2e823e1c017013e3a5a3d9c05703691eb636686270a391d0636e85550b06471a39cc331259d18ce33987b28bdb04c401845e78aca155c56345a58abe15745f845a38cd60a122c4c9351175150e1a780dc8a7f4d142b28acc8a73138446a4535821a04ea26ec5a527c62ef206ac0d517790f0e3408d12868b07248ff81fc863b1c1c2b48d14840f0d2c4a741e3814a15ec0d8406580ca078c5f28b5517121b5c334820715520d241018bd906261fbc2b0851f17c1) (q (ReplayFast.packedGroup 6 0x430c6f14f1f828a491c720d2011c81228e51784ab14690986451824d04c13c561228e169e274a5409c89189e2308843194f0d9fae0fe47e54f09a11242f41268e5c9dff3a9c70b4a3b98e228ea771c1531be52fae5f58b0917922aa416c80910d023b8a77dcb5515c24d245a94ef998e2284a520c4ad0952290277ad327265e0da2653cca71c393bc618386971dcf1a5489c4ee590ae493c1b44ed3a5164b4a764cd931d513b0e02983cc858f4ddc1b7938f058e0a9275dce5106cd1dfe3bb877e9d6f193487c4eb58a060ec47d385ec9d672e0c0324eaf8aee11ca4fbcde91479098e50289f70952098a190c72d0dd20c843ea8368994f42bc1fb90b2875b0eb45ad49ff93fe28144fa89f90dc2329a755c69700c93aa619b872d06dd375e19b8dd705053a9e3ea919506d92d8e17b805116c60f3a51cd1b912824e5c2198fc0943f28e451e8a1f10e2285a751c10324193a6e027820f0da6248c2ec8230850b0a1481c4e918c0239aa746c0e3246909fe82c8ed104fe427a712ce8d049e3892746d0d11d4e43ea73ec23917890f4e73683d316f539ce5308a3b1496296436e8ca69cdb368446b4e559caa0d9a527ca4b14b2293c6e28a449cd741fc1e74e698b1647f41b44e618b1647f41bf4e5b805a006c09d4df7a0d619dc6fb8d14941327cc9c68a089bef4a5c026846727ce4cfc65e80c71bed39460638e509cab189c83491ff0995394606b81fc9c9f0b0497283509c77353487383f5178d29a607d932303f928365778b0d14d22c2c2e08a0c9c6f33342e1836e9c2b410c8334e0586b238c26f7c037006a365a6e4c00b06d136a602880530605366677e83f91de9364e1a283689abf39f473986551c6d353673b8e3b0caa3a026a4c2512115061e1988186999b03fc6664d098cf63bc42364cf5a2de43b432a9168903f207c866824f221d2f1e8b1915d0caa43a240fc3f7103d2e0e89a8e5707f2448a4f6c681115d275646d8e5907f244921f9c9d507e63f7c72949098a020ec470248dba26e44bc32a90da915319d464d482581b603248dc88da904712b488b47e19cae44d41fb912c8f071b3c2ee85df0eff17b417f477d84ba2c823a5c5650aae2b2a1f9cf4b07e63932313c0db253d134e5ee8b4f1706175433f874a872f4c6c190430ba0120614775428587f240d2009c013027d095e17e82ff009e4682101c6270659004e294801306622dec10182091899080e29480130662298456e8525188a14846158d4107e2183c1f382851896315c5dd830b16760cc45bd81e102421b644f783491b92095c101933508de12c4269835706c21a2435085871fb243f2009c52914c22b742928c4503c214846a089f100264b0496c82eb0de633fc9d088d9005a042c454832d17760d2412d91a70de631147d8909d189615fc23740138a52298456e8521185604845bd8013207a0c1c7ac93a107fe09141cb90b8802714842928d410a5231141f38013050b342441540138dde312c62b8a6115ba07846158121002604f44cf851102ae1df44018e831e2630449178c3a8027298456e81e1185604845dd834904ae004c23742038692080c1428c3b278630421ffc64522710e5e1198239177e313212bc565069235220adcfdb099505664b18bc6827f056c008c25706622b7400888251896147c5308beb00e231142b084ad03c216a4411877f0fc23b9c1ff811d072a0e7426a8c10802329845f5807116f627bc4f68c2b0f0604842b28c4b18ae0e7c48484f70efa1f7c403815907fa0ffc419813f08f60e5c2f88fe707c2087c1118010904b147c5f58a61188a158425681e10b52208c412877f0e8e3b9c08e8d7f0e7a3d8c8028b3a8f072fac5308c2b0a621cbc3c18c110cea126c6c98bbb1c2a0c6a3c1c565095237ba12bc7830a3e095a3c1c78317d62b745308c45095a078489a8aa72075095e3c18beb15ba298461585310db2159467a8d3d07a63cf459d8b7b1b42475410e87e900e20b643d4825699eb298456e8c2b02422fac625839f1eae448c591c051011e00b409d4783964633d428f878299eb15ac3264783988a2fac2568add0ac229840f085a910423cf459d834b267a1e0c67a4b2393e214c45918b7b23aa4b0496c82eb0de633fc9d0802d0296096c493832d0bee18642f04b2397d619341e9cadd1856159453081210db234f479e8da117760f4c101839b1876353460887070cea3452553d1b91b55056e291815a910f22e487c478383b646e46d584ad1abe36622b5ce8b0a021cf20adc527066e35042b5815b14962b0460f8bd103c212b403885a910461dfc773811d1ac241a44438df882b71b64293872d066e3c446a0815b0c7634f43c18b8716a62a9c34a8b23266934f6745822d17af36a418147838db235046d08e3103b61e0c32f866d1626364c5978a7514262bec9f08b268f071fbc8bc8d99212631020adc5270e5a35040ad8a3b17be2a9c5f1866906162c1c5c3812106924f841e98bd727863aaa185c6690db20d2c110927f06163b620adc5270e5a0cdc7288d3d187a296456a84ad03c201c409092110f06056a69ecd410cd20e7c72a93c31a7a393a72ac4c30792447c25684a9180934f672a834915a234f45644e55975e2e9c69ec5831a79394636c8d411e66368471881db1c9e366461e4e4f8db21fa4419839f0bd21adc7274e3186de) (ReplayFast.packedGroup 6 0x4e1c76a89cd00e2038c0de8e471c5237c473b82b300ba4f522e2c51f0b89217e63b800b05f6000428f83c906621cbc1b691fd0b36087419b88dd1c8a470c90e83110cf61d0468a8c950d2e15a42d58e23240649ac3c68a4f19ea3e247a48ed5139a33cc4c288fd13f237144fd478d9e92137479347698e663cec86183f91b991d064fb8de91e922f4c0908aa88e2f3d244e684dd018517164ff81e9a7de3d22000c337000214c2095c2290253175c29c400180160cc4094800106aa394449590fe8253135c000800b05ea061c198812b045e08b405783111c0222e409485fb076a1b4c3298101049e145c0f4424f860e1a548888e81049e433a094c00b025608b411780af06620bd41888e011172135c00082fb030e0cdc282871d24e6194c0808d87098613a42e286970a2a14347a48ed5139a04a40c684dd1482091a2e2c3070d2a47e45f543118e262e22095c4e90002002c17a83370662171445c817b0622089411587171e060f34588888f070213f42878d1121fe130c13a817b05f60cdc1988357243a31cc7a48ed5139a0634071803d01260194901875d1e2e1dc406184dd02551c5e0bd814f0a263a7466085e0862305ec45c84d7210625bc0a7851306223a722e2c00b05ea061c19886ef0b8a3c0c8418c6b1e3e22d22e2c00b05ea0bec26b8001043a0cdc1988d870a0a1c6c38b836d1dba47f42e593870e82005c019804b0456487455784c31e923b544e6818d01c6171434b850d24063dec86181bb1d451d0600582fb09ae141438b83310e360db4377820f0462390438d836d0e3a46c415445c198ee08bc11485f70b81000619b8531001631dc11786010bee08a417d82f5030e0cdc00087171dba192a2e2caa319122aa22e0c64b0a73347429c803083d30cc400588b909d20bec19b850f098604a47a48ed5139a01c40c6869d13e627f47fc8a0482533d2476a89cd031a00f4094876d0ee249243cd8ebf1bc207a46ef44ff9d2a3a4c7ae44dd89ba05440aa8f7d049e3dfa26ec4dd1e42093c78e44dd9b7e054c1278f00848f27f4502874113f5053e32484c30d2e37a45aa8be1206e2fa2061cdf11cee254c6f1400b801613fc061801f09e625340a291b10ed1030e27f800b0662030c0a7851f06024a544a686cb0d8a1b3c1778df704e2238c68081db25621d8c2e18277141a3d1c25485c0829f13fc061800b0662147c4a6929b18263c52061c4ff0016061c19b83310a3e253432586ef0bae137418086d10d960bbc6fb827101860d540fd81f308ee4d5430e862307da091a061c4dd001613fc19b864b06021b4436582ef0a3e253437785d71bee09c4171872f030e0cc41b68ea7243a41d42e2850d0c3a2dbc06188e310be3bec5f58df314763c940a9878d029d217e42f88c700e2053a463cef91429053e6f98dbf118e366c0a78a771e4a298a463cdbb049636f242fc25f1d32217c13082d904c5217e0a8815310bd030e30580550e3a030a2e2c6ef072e147226ec4ff066e002c32585d70dde147c4a68331023a0bdc94d860b26a6197c38a86d314863a7426784df09c2012421b8271118e076c2e1892d09ba3bec2e28a0715523e8c76c8bd2940f235c3708d6b151924b64968abd141a000c0388a07142a1b84504492d84be24b41fc83f71a924402496c25f21a6094476548c78e5e0db4753926b1c251e3612f8ee31d31171650b8a31147a1b846b545c196022bfc5768a0b0b82299a27fc00b0e5e0cdc198864d02f61e3424d91810cbe147c4a6806504e234041aa85c31cba231c2e2846904ee01c45078a13142a27cc5088565125a13fa463c3f9118d399e7a085c89a031cbc77f478d866e19340bd800b0e5e166c198851f129a0f243c683010da21b1417780651dfe0d542da84770b8616f495893551a024f2c2df8e17134217141578f4707f2391c6f88e771bc639fc079805b27a91e36005851f129a0cdc326817b0e5e0cc477f938f0b7a345433d8da51c2d1716733908f04a2441a123c2d101b9002e19b800b048e13cc29842478016061c19b824705970c0426c8530848f0cdc298833726520b2c38988ff02720bdc0c3897709ae0cdc326800b0662385c1098247255e091422080d701b6143c017878d0a5e48ca165c3370a620bdc0c38337066223fc09c82cb06aa39447a242cb827223fc26b82f7030e0cdc1b6864d02f6235416542418d2e189c1f7400b86620cdc00581870a620774032830105da1b4476787190e361414261864d1c2e0c5410982411c1a0a9c06b82cd0a1a238c2e291bd04ee2abc55e8f4714823b340388d4d1cd93d1e73d88c7a132094488741dd918e0772767c00b06020cc41768f29066e0342399ce7b1d9e414210bc6c516de0fac399894e8017061c19b833105ee085c00583551ca214c499488ff02723d1c789864b1fe21c544bb4f4791fe3d160688247028a25da7a0c50d0d2d0c7e37792d70b4e22f210bc2f7030e0cdc19887190e26130c298932909ae23fc09c8ff111aa246470b8245042e3a74755400b86620db418f83370a6204e447f84d706da0bdc0c3800a9e77412473381531f950c7e90090d48017002c46a864b0597385c165831e9e7347541a841f183ae07c279ac57b13c60d8c8ce4f31945e28f451a8ff914153cb624784ca97c32f242558be09e5715e42bd83c89e533a9c72882409e4f)))) (q (q (ReplayFast.packedGroup 6 0xafc4d041939bd22f945548bc916121b5c788405591fe0c7c09c8054800738a4001888e827f000407f84a100260b4c19b8331022e4dd4261848d091e124c64a865f052e019471d87bf027d046e6a183ee822f33340004013830e0cdc00982f50b81029e0538aa514f631d455440a7814e230c5e48bd3147a2cf458440a790ce21b43d887a904a6029c447834b012245aa053cb0504722b82009c187066e31dc05381dd0186061c63b80a703ba0c04000836106be0cdc298811b0bfa32d400980f727cd004e19b833100020d7c1a98c77014e061c0ee830105da0d847538531023617f464a8cb50b5615a494b864b072a0bb417786cf0d8a1b441698f77002632749a780c5062e1472009c1170d9e384c1ea8e23002609840ca8192802736dc0c983fd0fc621b44618013156e12a46af411b85de1b3c305906b02361c746a88ccd0b924f2c2869011113d0656038826283272a7c54d8a891fde299a093c2611b6d046e83580ad00a9029e63b833705ee029c061833700020d8463b82f7014e0d7c94d85310c963fc437793530bae1c7466686d30a0e172208ccb4916fa2f244388bc4814f3804325406d8c2e3a72005c6ef02762364521810b0c2e1472000c0a702f6000400582fb066e04640368363014e000400582f5030e0cc408d820b125622e41668f2901b61bbc9bd918111ba05fc74392b100961d8c6b185c308d9046e19b806d06c60d54053800100160bec17a821d030e0cc408d859b0a3e15cc24d81fb03e646042da85c31b96019432f88dd08ee4f9472e812700a6012c34b87171b3211b467e8e9d0a12125403b84171b1246f42e580dd0c5214cc15782d104b207a40a889ff1ce606540c9865c83d33db47b581c308fa206a093ce6b0c3e1a5c1088e9c82370d8c1aa91b9154e13ec29880530762326c33c88dd12ee0fbc032881f1cb901b6000800b05f60cdc03681199afe030e00f853080db029c000800b05f6061c19b833100da0db438c871b0e5e13ec2988053076213a40618119044a00c4080811b133e1454288922f00ca3c5c0f48471199247747ff8247125622e416682af0c1e07b402c93211ece090401b8155201e1dbc09341ed9be207b429d8e76848f397402c93211ece00dc1208155201e049c906876d03061f9c80182b31fed090682883f7209907a622d8dfd0551046e0c3800b066e01b41b6872f00020bec27d80530a620ec408c82250062040406184d709d21c6405382f50662046c0f491fb1256084c45c82cd0c5a48c4154860f00ca14cc89481ed01a601a47b381270eda090481990510d424152120c7cb2492217421f41ed9cde35342148e7683d3029c87f411980da0db439783370016000417d84fb00a6029c0bf90fe818701b41b6872f066e000400582fb09f6014c38d8719014e0cc42509339089e046415481e9133e144491780651cba084c03880c283d3061c005833700da0db4397800105f613ec029853107620cc405387190e364ce42278119044a00c408082a9042613a421d8e5d01a63d2476a869d1399034e06993d0823341a4250853111ba05fc118814d22b2344408c80af09ba030e0f4824680db029c000800b05f60bd410e8187066e0cc41ab91fd018615cc24d918100ca237490e806d0b9214342879159116a1a5a036d3e50b3611942d884530b8a336c0be80af00da034c82990292066413c7f48f8905664f52069c15502a63c3a057c0af1cfd030e198800b23fa0d5c053800108760bec17a833709f614c427e805309ae326c8ce823108d2117c22c88dd22b208442a4921d1d3a01940be8f17015e3d2476a89cd03d201c40f6859f048d02be6e680c31c0d029e005833118ee08bc11680d31ec21c4c1b683112402029a000c0af06aa05140058655045208bc1208001015e0bd40c38331025222e42e185bd1a2a180c2fc824f1d3a1a5a32ac24102f6002c17d80010a3e0f2412080af03e60bd40c383370662195403286970a2616f42848d15041e19ec6608515045600c4711811b19b648c232ac0010b8602ba120c0af06aa0514069c00b18ee08a411782f5030e21e2057c00b0002147c39782f5030e0cc41b691fd0e8208bc114822d015e0c4409488c710be034c90e802d238a090412740d380161d0411682f505f60004397836d066247f411780af0622061c1148129118e217c28f824f0caa144c74e8f5b197a040438b87691e923b544e681e9007a034a38bcf0d1bc5195600582f500021d04116822f015e0c440c382290252231c42f833705f61cbc1b6833123fa093c8e1851f0b361a5c30185fb238a3d4465e8d1519b6143c2a9817d049e0c1c5898f1719923a2438b903d1cda35345e3865507ee43aa42fc0010e5e0db419892e506a2189c97747178e2e07a442f47179b9e377478b8f890e2e3b544e681e91d1a27cc16a826291fb365c8618ea4918f061c00582f50e8208bc114822d015e0c4443cc12910f1223e73e8b4890bf47e455447418662002c000872f06da47f417d851f05ea08740c38337079231dc42f822504561d040bd888f0d2e144c28a85091d3a388c2868cc10f1a178473986291266343c8738d4d19ea0fe47c490cd22da459c875894b221d223e63b833700021cbc1b6800b02f60cc417d851f23fa1d041e4859b05ea08745d085b10b8a1e3428585150a2e267c64586d30ec6) (q (ReplayFast.packedGroup 6 0x4c847b38241006e4bcc0f240559f0a14c2001c001030e000c1af836100aa027c05791c5013215d47858ccd125e141c28785930b1e04648d240998002000c1b08055013e0264057c7650c06330a04fc337030e0004001805506be0cc40688ccd013e24bc2ba90870a0e143c2c9811919ee06bc6a889e7015d0466096813305ee228436940d1845a4d4443b409f866e000402a80698c8614c202ac00306be000402a8f2b079232d409b896a80ab000c1af8001002615d4843805519ee06bc15080f71aa23334170892f01ae005c9b74055866e000400180130c9a0d7c84383310266354402a82df00ca01a47a0892e80d315d4263848d25ca16544a440558cf6421a009c0011f0a0262001c0010662015400180130a3e09948438fb3232a17f43018e168027000c02a80010302061c19b801305ea0bec1178229045a180430185fb0a623a748a08579134e49cc66193f50a1e00c41b18101036a493406f806902ee3cc2034c4c31e2e39747c480d31ece01a490682408027015400083370eca14c2001c05500020cc4009809f03f215d43978265210e06bc7858951015e0bd400185f9125e141c28786d2815f0c0436284972311027e00080550c86026619b85308027000402a8643030e0cdc096813305f60bdc48c88a111f2182c325871d11aa14c40098507125d004e000826503f20bdc0968133066e192c6ca801280ab00040c383370662015479583c91e0631ac09b8099015e0d8c38f809f05ea22d445982a30a1e030e6888060813f19341e481370602034418a8da51c1a027c71e40af81320cc419b80650c9a000402a8f2b07923c0c28f84c3026e31ac0c08187036a06bc04f899f079a0e0405782f5116a0a8c28793f51e2e39747c4824101a63d9c0349321241a29040818fd6815f0cc419b864d000204dc1808e0d1e29026619883370c9a000402a8f2b07923c0c09b84d7030e420c33d830119860d8c06881b5062a01346aa8e0c80ab000419b83311f0a14c40fc85750e5e099402a85c90a221434283850f265e193434b89f711c21e3202ac001066e3e1429882650aea07e40c38c950cf6015467b80990f860a8c99d937512160c04367848f247d015619b80011f0a14c464a82650cf64b94326872f03f20cc417d8eff005e38cc66d894901f2189c9ba4013825a04cc4ae400385f647bc67b400180020d4c0a28002802319340bd400380020cdc0018011023204fc00991cb0185004e001800106c20cdc02a80010006004409f811900260d4c1af82d3030e0cdc198812705ea0bec945805311ba08c473589770422456474e91411a2201940be80af01a6046c5008a0527a6280a093c0010006004408c801306a60d841af8187066e0cc40a185730936147c2e4846916c60064288850d0a0e143c2c983011d4e05c48e98177060e049c9c28a010d16280a0a1d329059504fe22c845682530c1c9c2411988be1172008c00300020d8419b8011003e22a42984011800600041b08337002201568c08679193614c2008c00300020d841af83370022015417d928b12de13ec23685730b92163c8d440558022000c009800106c20d7c19b833100aa13ec03285731ccd0156000836106a6004c008800306be061c19b83311dee3aac23685130a1214542868d89032a015484e85730b91004600180130002128407f800505c20af41618f3300020b4c3df800106a60cdc8718010814f11942318cb4800b114c2288cb48007004c0028003015a029c08bcd85045a1b3c85440a7800602b4002801300020d4c1af82d3030e0cdc19888e3022e087417a858b045e08a430185fb025232d474e914109fa14c41e58905192a16ac1b880a71e2e33247448119023628045028c7513e9046e08d8f6704820634779411b9b9a381c0c68db282331ccc47e80d3088637347148e070286378a08bc00311c602b4002801300020d4c1b0835f05a6061c19b8331199a0774180894d238a14c436286cf1d4e26b4303871d0b924f2c288817d02ee07b450f40ad8a024a6a001c00500262b140028001030e045c17a822f045204a400185131982046a001c0010026001408b8229030e0bd411781290662162c17d80ad06be0cdc6668d430d2e04648a085d9143e10cc0014119866e061c17a8229045e04a417d801300020d7c19883070d2a287c0698e808007046400184ff02aa3b1208bc013000a00041b0835f030e0cdc19892950c12304c30681170bb617646a188c10e3a17b41f785310d2e172434a89c927090016000813f0792147c27e84c306c21c7c198835f0a02004c1a982d3066e01940f482a1032605dc4cf85110a2a4f2478b8f37000a3d9c0aa824083d304fc1e4800109fa0d846bc419384c6290477e9051031a3daa002cdcd1cf636cc6f88db71cee0414002417781a6397209fc01300020d4c1af82d3030e0cdc198813f03d20bd417d928b02ee089411580650d2e144c28a8e9d1982397438b803101a6366408082630bc209d41f6889d1c4606dc95387750eb61e8c27f818d1d8905de00081e925160bec1a98013027e0d7c169833711ba064c34b85150e2e1da41318ebd264a05da0c9c00106620b4c19b819283d30cc400081e9027e004c19b80650d2e0d4c19882dd0a12144c4d08f0883db049c13141e9827e004c198833700020b4c1a981930d2e144c2848f09032b) (ReplayFast.packedGroup 6 0x8401986f90c9604c43028001004200cc06888b9029e192c0b889090c9615dc87c928b1c72350c2468ce882e3242434b414f8c9637a45f4854d16a905361078e9b116a1b4c4918679072211aa068c64b00020c0c17e84f311fe1be403281390d8a0bb401889091a161a5c834814d2332253a019c57709ae1bbc019820f01a2193470682ff1dba04e43c1823101b319e47d340d19afe0be4700403385fa13cc3268e0c8043000401091d525824b6417586f300661cb429183351486095c19686191dc900ce01092d925824754000803301a214c206bc2eb1486095c10140d185d61bcc66084d70262083c62f862d0a2a397a019c4c3004200cc960864b01a2000432583071dcd01be194924f06cd00ce01092c1000214c4175907d098624dc70087830c9a0364068896912f225847b7896c8043000401086eb0a460a0c06b85090a1a00cc03786471b1217dc2ff86d3131e0bbc2be855120ea4ac4852406f8e5a143428486eb0506148c261863b00da0fac1e4806b1ca20d141b4928b023603ec14f8a39131d01ae3968ea9214a38c44eb822b01961dda019c72d0002143428a86eb0506148c1818c990036128c04f83ef0c76188c764800100660d6492c907a80bb130c88b8a4100e2392a019c001013e1cb429183031932005408d889d036e09d4024803317ae130c85281cf00ba01bc451814f1bd601ac6d38df9030a2a820a7d3af049a259c7c7406f8e063ed4729830b25e10176261814f02e201c49d78fb91c9a369c729805d046e01ba0b8ca410e063bac1858d04829f053c038828514820c2c4fa414f9c9a369c72984470759046e5348e3081af0084396800102363b243968e690dd60a0c29180d71a7a0b7416f829f04560f24323898f0afa137c0a7851d0b5e165c0afc9d72149053e932825707261dda06bc6eb0506148c93080d70c8e08bc32885f70bfe1804369898f05de1ddc2be923f0a8a43dc28e40d78e5a39a437582830a4618ec54086cf01ae18e208dc00100421cb4291894d1e52046c70780010e5a148c5eb86eb0506191c7458825060625341388f29098604642918c99003610cc02483f302b2236c44a81438f0e223a08dc2fd0d9e1b443968523129a1bac1908ec905fa0bbc36886eb0586343208cc72d01af327407d8e3081a71a4428e40d1815a1a5a057c3c91d5500860108530814f0bf484282ed0fa90086261800101a2192c010830305fe1be4177811900ca029c0348b82814f000401080d10df20c0c32582ff05de046406980648043034432580a7000204e409880d70042498445080af05f22ef478940af8c96008493080af05f9035e068864b0002029c99384c302360bb417c86f900ca17b406b83811705046e05381390262034400082fd023604fc1128c5f0a26330209fcd4312de0fba08dc0d10002029c99380ad029d034600080a7264e046c18182ff05de0344706813f0e7a498408c413f85fe130c0328b831b524c2471e40d185fe0c0c26b864d0e7a08bc30092610a0a361c5b7871b01a2327407d836a8237000405384c3027204c408d82f912ee3804984864d1d65046e00093270236049e326908482370bf4176811b07d623342f6411b85fa1b3c37793270c7215ac1618d430d35034e26187e0814f029c29840d18eee0bbc7aa8216814f000405391b90c4e0d9a061c64b21f1029e00080c306060bfc17680a7045a08ac068864d0efe221c1f58e0c814f000417f82ef06060074069864b023225bc1f780a68233194c939871d246d034e00082ff05de0c0c26180d31c1a0fac03486531d65034e17f82ef0606135c3268601045e194c2828d870e360dfc730821708ee0dba061c0010186034400e40c381860be41768131098600042f680d30c96091406b83811e263aca06bc64b02621404789814e81a71b3c36284d707d638342808ff1247e4ddc137839720ea17ca061c1310272000417e80c3045a19340688977110d034604180c10196266c0fe8fc88187000417e81310272135c00e89771d361b04057ce9d0c96130c0538653076a3bc2053c8b92106053a04fc6272372429204cc6ef0b4e18e2034cda91c79019e0338d60800b1c8451340039466160c51a4001866200040018005067207e40b4801304ca058c935873a802706e40dd815f1a8e1d9a002c0050006000419b8531026e35fc63b817a800b000c0008331028a0d541a992010c4e05a40b1800524d6131c39d892f037614443b340058e0e05141a9816306aa05a4313926b0e7606dc0de8de48007000419b83310006004c0fc872f0a3e126c00f91810c9a01940348005125e1434287869708d202640c840698006004c00f849b0002147c0fc806908be11a449781910a1e026617b939a800b07e407f8005014e0b8466d8d251ee2035c8fa4069866e000c0008013003e193424d833100d233dc232892f0a1a3aaa034c0010006004c24d82650e5e07c419b801f0c9a0cc409682fb00d224bc283850f265e385a034c1f90b621194229911b23ea3dc2009c00300020cdc0098069078214c2009c003000215ec19b801306be32d402a846926520642009c001000615ec0c38337002614c4994814309d2135c69984d91e6a2374456821122b2450474e809908d2116406140998002000c19b857b0c9a0604198918d27ea0d8c0c8806508c23c5c72e8f8901a6))) (q (ReplayFast.packedGroup 6 0x486410a815b0c4e0df45b78321003604cc6d483d517b208740258f3300663e2c06a807117b62f8c5e78b8523462c0a038c21d018601c206ac433029e0562061c04b043a15ec2369395082e05740a18b0717a215740be407197be2d3c3729332806700cc09884ad26e20f646dc8a4a806700cc5298b2b187a01c416c86811c9100ce799803308da105c061839f027d030e0a18c1e806700cc2f88d6f0235027e00d86cf0d8a1b4491f851d07ae16642b7842d1f8501ae4b1812a80d3007404f80a70b16002c000806905fe04b40998231042214c43968edb1d3a191c04c8c9d03ea38c2034c09f014e162c00086c50d9e0bbc17682f9046225bc09c85a10096030c093846d155e01a4032806b0a2a0d6406a4069814e04e417c85a105da08c4025846d0b161b1436782ef01860f544b7821d05a60004298851500d6076c06c811b0fbe1f94417885b0be231e40344127813e1b1417c85a100160004093828300a9049e04f858b0d8a1b3c17782f9014e04e42d082ed0462012c061841707aa25bc149821d05a6002c000864d094646f428685150ade33c44c788e706b2197c0ae812702bd035606a911282bf057c5a88bdb17c62f3c5c284391605057e0af817702862c1a0bbcf8b02ee15740a1817d970e2d4c1a38c6f220505de5e88d2116fd057e5ef81438d02385206ac0d502560e845ed8a3709564dc2095ca2f1c163eba06ac0d526e228c2093c65f024e04fc09584ad1ac104fe2f888350fca0fec1fe84ad120201c452a4127824e04ac098c4ad26e229645088a49143210e4514412b975630f46908b2a824f0e7c09384ad26e2292c50781df1445049e5cb8b1903be307a08dc3fb07fa04660388a4081b3036408c85a5095a3efa08ccc1b0736300206cc033073a0e7c2569371147d030e00580010186193432386e9193a07d406bce972149030e1418eaa814f002c0008cd0813f000400582fd0d8a1b441818133003a44542988283032a191c08c8b6e80d311b44b18c0080670e741cf8bee80234294629851d03ae01ba005c0010016149c01986cb05fa004400080330d960bf417f800b0e5e3b4c19d8dc8802308b4008403380161cbc000803325824b64034836f0de60bac28f8cff04ae138c9aa80d7065501a6019800b0002027c0f98068813f00cc005872f00020dac1a780698a3e1bcc17592d92582475467f8a4304ae0094196924f0bae1eb40be8591113900ce005872f0002149c0198069045a39a432690f90002002c293803300d208b4326872f23020a7c48683c9014e027c1b540a78b7a3452034c03300161cbc0008527003a01a41b4836f03f607cc00280a705fe1b4436286cf26aa39a4313837d01b208bc5b780c281b31cbc3138e6912de0fbc0fd85270c4e0df431840a78002002c034872f06d2007401982f9009e39a4053801f0256147c94d8e37009e189c06c40a78a4e3ada034c00100161cbc702801d014e000417f82ef0d9e1b14368803300164a2c2c5872f0a4e0dac07d81f325620b84002876305864d5403491bd0236007c1178ccd16de192c6b08b83028642aa08dc631027d029e6a18033009e0be400e800b0002029c00f812b199a0364301890d25350366293864b0a3e3bc4213813a814f147c540409f80ca393c5c1403380161cbc000830305fa00cc8c0809f06de4e3c16382ac813f00cc000830300161cbc04f8f0b1a7a140c6f6409f80160004293864d014d00ce00082fd05da1b3c36286d10606002c3978527003a027c1b4836f1dea0ef43d58721194207ec3b1935500d2049c00f86090b7e192c30e8627098e002c28f8001029e00ca04fc00100161cbc702800106063bdc17e82ed1eee1b1436881951a861b3c005872f0a4e0dac39080fb26aa0b84161851f1486006c1f78631003e333400082fd00160c0c397836b19b21d8c36286d10e424d548de801d00d2147c019907b24862252019c46d16260004005852719020f4c0ac400b8002096c00080330dd6148c141800b25824b6417593a11486095c9388e2f065901be0af8ea880170004019872d0016148c69e811a80170004019800b00431bac469400b800200cc37582830e5a148c010863b026219e49e1809f05fe0bf49cd93a1045601bc29c800b0bba46a406c8ea9154e05dc20d409f804200cc00081310cf20bb404f814d8456028c94b409f8dd61cb43688ef5026219e4141863b0a46027c01483cf00dd027e17786d10dd61cb43bb8b6f07d6027c95e8d0d05ba0da2098c72d0237046c6c98e30806700cc298406f80fe061c7d34033806647540c8822d0c9a089401086790de60bac960800109ae15dc49b81311d6a49f43c1814d1c6a2a9c757806f2516469c87c419180664b6496091d500421bcc175853109ae04c41078e9b1d7208c20c3c0850182033c9ac846c82fb0bac540417781ea11b20b8d0211f462a620a7ce25112904e66a18e3881b34a2c91e846c806714c401080010aee00cc06c814f0c9636240bb813905fe01a426a4139829e36242bb8139026218140b883ef18be32dc064822504021c6441241718aee0ec44b783e902e233a404e937482ef15dc06c830305fa13cc09c806906120fa40b88aa71c7239520b8c46b08da1c6433c8d0925a5053e1f5814e81b3036400e414f8f060c2476e40d185f23302019c021000200cc37c8d4f0002) (q (ReplayFast.packedGroup 6 0x21b441f886703ba09c436a826504de20a40db8da1205a29ca138c0010dde175c9ed8195159e1c54521830084df00042928aaa84cb263491283c684c7070c6e1426195222e2a126c677274209343d28a9c849b4e844de824d049f389c86a424d854e0a9433b80491311085e33a82170c0d091e3308ad4848b1e848ab4241981a30d420e8c4a842f33ac325421585b20a2a101c66d02ed08064bd906683f70eac8cd41e9923600c20d7c55f0aba2c2a0bec1af03f608040be81e884032bec7fc8b9083f707ec5d640c3a43e20a436c86af1856030c32c41fb82fa2eba0f8c04b190507b6295800083d32be47fc8b8e83bb148400041d98dc20b9494141cf8956300a0dbca79068e368a0d7cb4516822cfc4498b42834f08b4701864b123d068631e9150832b2b3c31e83e483270974817404396ea2d9c5b8804316bd064620a8b9c830f268c31a902c82fb45dc40e902c82af055c3c087ba82ef0b647fe415f9aa638aa0adc2d90845018e0318f1a82b31bbc84a8bf082a72b742b08c44829f198462b41439856159456e413f95ae158461f40d781ae312a09cc3ab07c504d605a91f882631284494412b825615942ad8b16825729ac2ab8a6c824f15745d5411b8a022c8a08cc0ff04f903663408a6081af2ed412e8b3481ab1a1452f40d39cba45148a1914711da3bca065cc2b0d1630a202ac0b50aba1a0402a40c398561df45cf40b58d02309a057c7071d61029e00d802f010a24e4137409f8dca1c949dc888a80e34d04153406f8e9630642ad8ac280d3245412e895a80cf45c45f040658cd619a4606405d8dae386202ac685188100ce5d983471665005638d83650361004672b903b02a63eda005c6c50da21d22002c40b0a390006000800b000a475496c801503f227142ba872f001e35641a7834d00221c5405a80f71906037425b8591125d00466ac834f001e4754843829f00210056002800b00024b3c00a853125820cec3898dc9034a3aa200ac005258204748ea821d0de6002c00092cf05d64b6400a822d191e00cc04280c1019e41149ba8055066a191c02e896112e2259437e897880bb0bac0324033800a0bac0058001259e475400a822d00d641f432383350a6100560058005258204b43798001259e475400a899524c214c439683351d5207642ff81a71f0d005600292d923aa00540138230802b001496c82eb0de6002c00092c1025a475474d817f0d9a4504196400580160004002800f0676002c002851f00023564007872f0a4e15d44e2908703e200448c0806b1e16227432683e91c9e02ba008c9c5001e356416082e101fe03dc4978cf71a4a141c2878f3905f23a6a002c001000a1b2c17e8015045a004200ac0010016001436582ff026e14c476d82fd1d0a1c4c008806b1cd2191c38386c70d7e1b241f58e13242e341c06940118002002c00286cb05fe1c4c71881a510c500160058001000a0054174822d0cee3a2c49f865106060bf45ec83810d8a14c44c781a700210056002800b00020054291872d1db638b426183c90066020c03f86f900d2017446282a507e6331417c806c80bb000400a800b000a1cb471684c30a460f24019806900ce0d6402e4069810a01fc4b1896080cf00cc00a80cb00dd019603683f28067002c00a8523000a1cb471683c900023b6c375806b005e00b400d84e10c8e169c1f58321247e126401981ef03ea0df444e836880671bac75490a500de0b7c3498956802b002c01980150052386c1e7805480670194000800b000a01ac019864d00d2019a035cbd9044a08ac56f40698002002c0fa8065000a00bc016801b00d223cc6fd937501b609ca034c64d098614c42bc813707161f82033c00b0002395402a8da9026a0e043f04033800a002c000806706ca00ca033c531222a0a7c66140338a6215e409b88bf22290016019801d0016000440085d9003600bc32880a70e5a1bac76d863b024a1b4c95784c300ce0dbc1b481db03de07d400287ab015601c418185ff0c02263c2a9856f0c4e027c63185991b1201ac0a7806902b101c600e800b000200cc400801b014e1cb4092806706de07d4055802f06d21eac0ed84c31db618ec32886eb255e176436982e905f2069c0ce898f0bfa189c63180c301aa0fcc2868e2311ce2fe40a7806980d2160c03840d58d2a3bbc47d40c38986030c1f98e2300d7053c08d4067801600cc053872d024a130c0008edb003a200400d802d1a86035418185ff0c02320c4c7856f01ae07bc002835903421664137806b1ac2046403340d58066029c6a1801d00160004400802f1eee1cb409284c31db618ec32886eb255e176436982e905f2171c06a81db03de001466383591a3617f406c8e23024e1a540ac889520ca093472c41278986208c08d868113a9046e4b18c0481b32c4c16984c3247e147420b857f07e62f0434a93a917be3b045ee40d580021cb471840c389a62f7a053c03300160004174853080e344cc4ba84a70dca1b8c5ae406992c62ff2019c00b000200cc17f813700e2002c000803305fe04cc09b812d05fa01a400e864d0e5a1bac7548369191e07bc0fa81a7034a056c4c780a71246191c734850924d60262053c99d08da19ea019c001014e00cc038cedb0a6100ce05382ed0d9e1b1417186d100d2007400580010c9a191c3968ea906d2076c0f781f5000a) (ReplayFast.packedGroup 6 0x14842f18159032208744618867105e419c02186dd0db6322435c85cb10ca1edc000813523f20f9c3778dfe82b3001c0ac800103b205ec1b1836511e6084c10390f882f738b4103817a83b302942bd800107e206044f181b1133e07643898233040e0a4216dc0a50e5e46040fc8dd083b3479c716415980021494000852105b6178c79986f5118621b43d486dd02b208840bb82d903b1056637a800718e22cbc5748c550afe160c0ac8b2685b70b8c85382db23f10b8e02a91f885b71a1434082a5976e0d1c59b41318d021f144f6813111110a4681d8e5700223edc77681bb12890a0e215846c84e3485c4588773013508ce33c857b196a0bec99642078822104c4db420581ba1d0c7d441c182ce3eaa003c00703820814461886d0cf20952102c007038208cc13882050002148400088c310ce3504141829105de081a148c8c310ce4f7c461886f0f0221b441f86dd14564ecc26681e1054a048460e8bb685074f7c5d742058bc609c41028349168909c600086791186219c36e872f23020c7418d852b04e2059c5158cf9173909c65d38c170aca4f7a119c1c1000e2a14461886d107e178c1198ad127662b6400086ef07ce2a5c461886522f20a0c94484df159108ce46188650f6e1b7437a872f23021b1c54b91f905ca21c4186867d04662b62103c6d71a823142102cb711b5a37d20e0cc71040e07042f18f331186219443386d715f6368486c930f0409081e36e8e790382230c43382070bc63ccc1a5930f0dae4cf4000886504e20a147838c1f06262dc2138cb9d0a562eba102cafb164e2ba41898b1e83b3461c0e7c2530cfa172c11941c18bc63ccc46188650f6e21b43a388670f821ec441786dd039e09c41a390bf150a23a447591f905ca440c98e8f23076e088434382d918da076418681c1020e08148c382910d5a174407380410e7d09c66388a74839f2a5c73c8a64800f064410e81cf0e1a178c00382e30dae1b74461918710ce173c13841cf8bc6064410e82e305b6073c96842db8bc61b6a0e7c191043a335c5e540078322087433782e30dba230c003886710de1ae42e785d10ba620bc41385f107462f2c16d8d6d175e073c51542db918621943db917910da1d1c36e8a8515a223ac50185851a264f7434482db1e320c3a171c0010a560b8c0c8821d0db61b748c386b70b9e2fd455a82a514890b8e17186e1000219bc0c8821d000e1bdc2e78867105e17c41d082e925a2147c56082ef86922e72174c52b19010b8e0008191043a19bc36e88c3000e219c2e7882f0be214ac1d08b6680e301c494b42df874213d2168c82127e10b2e1168876858f1b44260408d8cd6023215ec4db12e50ace31e874c854b15949da4297a5aa4bea0dac71d054206c40da810d240506466388190850731540ec857f2095064614b82a5050a000408f91d501a604d48ea8001023e034c02188c310ca1edc36e83e70dde06448fc82e5050504d666e80430db61b7409a819110e2303a05ac0b51f010a960698001050a148436d88c310ca45e436e87c515561b740c8938d1a4d04d66ba8134852f475414282a50002148400080d318022d6c461886522f20a5c5c6887118aa3024944857f0dde0f9c5f88bfa852f034c48e88c310ce1b5414b42a583ba0a14461886f104e21948bc886d0e8e034c37a82a50db60af4255898b07863d0c2bf82b302b2311a15fc57f02b10af66388c3c856730f45ba928918650a96461886d0e8e034c36d82b31ada0a9456642b397560f0c5d942a587862b5214bcab1171a1b6c95f429385b24f72119c2330c610a2e1d085f0850b1494000427d82960caa139c0e70ec109c65e58ab5257e2e42038c04900e104be366812f262509be6388cdc84c341ac20890a8849f14e401886d107d61472126c3bb036f18f460941958ace1132069c01d127e034c43b826520d605f6208800080e3093c03840d38dea00740698ded0cee183483586cd0d82175c7f886cf0602176c3639297009223e4126801f0dba1bdc4378827021600141308536800b15fc00240d3803a0004701894d0cee0efc1dc8071252e26d4139401da3aa05f400e8c130c7a000200ec01d02fa06dc0c0800127b6065438e8301025a00740ca8acf0d0618f4307874d1b2a0dec1f38f3719ce49ac92680d282fb47540be42179262176444b417d836e1bd400e8265042e05f2132c6cf0bb2176c5ea417d836e00043b281350a4a05f42ae826482fb2c4c46b86dd0dee21b43a3817d068e31c46d78b36836f47540db42618d021a1452e8c4123d22b620dbc01d0dea098427980010d06085c2e586c70d9e007c180811d04de06dc53f88d70cc219b4574426f8dba1bdc436883f026a09941378a73139e34e2137c6851ba509966d78c711881098613286dd0002230c43287b704e209840db827d04de47e417286ef07ce0a0e63681d9061a19f42bf813d04661474366863884fb230c433882f03ba2a3413e8e8315dd09f61a583b707422a2a130c2710dba2abc92b826104fa2f0c28f8a7c84fb1b7492b8553118621943db88670f82494c8fc887105ca31b4186815d0cfa15fc11988e7157a08848c385cb0a4218c44c142618a4a0982138c8c310ca1b745388271155e495a138cabf1526257c1898a8284cb07741388265162609bc46b8bc310e2260a137c1b710e229ca132c6dd0dee))))) (q (q (q (ReplayFast.packedGroup 6 0x2de70e90b3194e0fe465790ac815f407470e93af02aa1a4479f409b8dae19a43f7405588f603b425987fd24ea1d4c1ee40218b9e02949a184a10551007600e826f015d007602a80210aa60074936823f06620bac8f088cf126100860578043013602dc0108b64816f02dc02a409b815e010c02a809b016f1a0c000409b8d02026a010c021024e02bc5a5888901361f0419e405580aa02bc4e18020815f0efc90a8001015e008405b81a70d060f1c05082ee816f0084342839710a6487c7c882ee815f0efc1c5409b987a1574611401d804209d42a9809b23aa02bc05b87af008600743a240b7866e263c36582fc815f2fe401086751a621d141af80a185b208840ef409b97f2008410e809b0cea34c43a2835f05b2077a04dc00117f2008411f870b01361d1434180a10f5e1b7402a817681431cb43208a248137154c04d87af066e096c4c7409b80421b7473c8d30804308fc0ac8021024a0ee433c809b0f5e0f3c3a2409b8aa649b411f80b70e0e056409280a50cf20ee4057833101361b3436786c115ca083c0bd88f305ba005465c80bd02ea279c6ad8e34813705644c08553047e04940ac8679016e1c1c198926d04e20ee4010809b085a137c3798173106e2b9444e80a111e64bf4318840900aa44e204dc55324da02dc0928159047e026c36186d109ce47540ac8125047e41143838e108137411404d926d0e0e1524878889d0de624c4479932d04364f1c02980c703f60b8a05bc0b7047e056409283b900421ebc0218744816f0084387816900860d9c37282ef071602dc0ae92530f8e22443e240b78aa649b4383823f02b2049405281e3219606cc0f781af016e036c16e841911e609ac2168056816f23bc05b809a82d308fc0ac8125077200842a9870f078e2d9436e86f710ce1f040b48127824e2e620d7c55311cd05a63838679263a494c12c815d11e632e40f14125858600860d78343066a0564396823f15661c1c0928b1b0a660c6c199833700420fc4111816915c5088e33f85cf0e161c2417281870dce08e481686bd107620f4417885520ce17a4352822309d61faa0d7c1af06870cdc1a18000835f05642a98421028a01544904159835e05645ac855317f21c1c11f83d50e5a3c2c48e8cdd24da1b943408337000201ac2b8834309ca487c4be89cb11e905662a98bf90e0e0f543968f0b02b224721ead21507aa2fe411f85530e1649b41c991d525b24b0448e821d044a04b4732820712f90f56021839312390f3e5ab8d30878f30942ae8c3e87172e7c2ae8bb085c724d4893803085870b0c8fc868106650b0e590855d166105662a9926d047e4eac161821d02b10b0e37693ab1fca0bac02782e284e30e2c161827087174cb49c488f286bf21045ca4335965a157458e4333965e157458f431b95e2157457a423f866a0c6c199853f000e3a3c55d87071556154c6a08421047e0d7c1c543c185a61102199caab0cea154c1998e8f15761c1c4c743358d02350218dc31b1d1e0cce6388d4086370cd418d853f066618fc000433395761c1c55585530666108411f43338d1a2a5218dc55315761c1c5558675131d05a637683330635004e0098168817b15ec04d80bd0a910ee61dc83c0878b190400043b9810a030406789c5013641141dc84ca878319dc11682650c160c461dc8000834f069c5dc426183c20c420d3c3c707aa069c33b826115b60f141a483c116f20f3c3308c4c834f1b640d38c2884c30f1c1ea89eb000208b413043d98aaa47321eac3c1189231343318b790c8a40f418386e50f8a4524999888d27761d1c4e390ce87a7218409081e10f250f3e372903d25390f1e1428c4316720f045bc8001189a2ee421c852118510f162b0855b18860c7461c43c1a07a4754198820d189a2ee41e08b3904ba0c1c86f43c1845a0c1c1ff420d85d60cc48ea820d0de605ea130c26504c10efe2948000877b113c261852d07910eee0748c64876f18041e443b58a8e10c21d9c375088a46fc7108094876313e41e743ad83c215842d443a38d1e10921cfcc9707be449430890ac873b0614776439b97f22c845948ecd06262cc21cbc66d20010e4e11680d2871719c4800430d8dca2bdc186436f9bde01ca1b5c05f00fa120493c436796d215745b94365834200021afc87f26610d5e1d08d80868b1b64738433b8cea33aa19cca1504ba28b2151d1ef054616b2196c479087a21d2195d2492482121c9a5889a865300ec03986b501d24092190c0c519c90c7e8578487216901a603489f085e34784027822905e21f3218dc5290c8e1c1218bc30726290c561138677252d0bc636686c70bb209f637982f104fa00c2113c6770bb6089c30543138b06476482e43119b1a475c82e430b8baa34ba184c3950a790c0e029803085ef19b434282f685ff19b417bd25f20010bd61d983c505e10bbe615855d18890ba64db809b072a105c40742e3919e089449c42a99b023e4c32b423f847e2c642b28a6e853f0954446424fa51e1f120d7c1af161e2c6211fc55d274d08ce37985a7047e093a103c7070b1106d6041807f0551003e2ba800f1ab207e409a81b51a2a0a7493181b083b31bcc17582fd044a478472d825711ca215c196417ba3624bf41944159a58625f2050c57b0142338a021c285008504d60fc85750e5e1c1c18e8c73053e4c3467840438002) (q (ReplayFast.packedGroup 6 0x428c05390af220a102c28985090c41029e06280c70192026485990b50b3e40743588ed11c3a03ec85180a7216203f421d844701ff42b41c191051c1e18042088ec281fb031406380c9013242cc2cf901d0d623b4407d90a301fa09d4143827b20b2427c16480fe81fb031406380c9013242cc2cf901d0d623b4470e80fb214611f403687a30eba49d48828e0f26ce0f7c856860f0c02104432340a7813242cc2cf901d01f6428c06280c701921ac47688e1d00da029c6cf8fd4814f031c13a828704f605ec82c4009a16a03f485780091da2029c80e80fb008e036c85840479c3a03ec8518047013242cc23e806d01be049425987fb1c1e1d6c3d1827504f6049a092c0992166032421d84470375029e70e81bd013242cc23e806d01be032405387fd103212cc21d8443088e42c4856936b1365029e0ed806d013242cc06280c11a3e49d43a992e9275e05540578f3f02161bcc28593ed06e2248c658404780be0264859847d00da037c85c8047214603ec80e80a721620ddc22184b3174a1ff43fd812519260e8a053d0b9008e428c07d805f0d12029a092c06d24ea4d6a053ce1d203a06f403b8099216611f403680df195a49e43a787f924ea42dc97484b302aa10ec79f815900a214041c19304808f026435090b2801303f485790b5013242cc07b90a3001203fc858837701ea407407b90a31c3a017c04c90b3216a01b433e80a7008e42b2053c03b065a10f43fe87fb174a09443e88c9305620ea4100935e808f42c407a901d037a03dc8518e1d013242cc053909f0562049402340a7809a03dc70782990c6e180487c400981ea40740de80f72146017c04c90b308fa01b406f80c9001212cc350843b216e42e4053909f20de077c93a8168814f251c8a7816b0c36029a0efc0c906e606ee7b990ac82d3026485980f721461a8485c8e1d10b2049630789ba801303d480e805f013242cc23e806d0ffa1fe493a8125001232b2092c0f72146032415a82b12172427c0928433005e4c42092c0f721460ac484f82b502d242e207ed0b5037603f48588389024a3b4407b90a3056a0ac485c909f229e05a604e82c91c1d04960ef875d0ea6049485180fb02d238720efd0b50376387407e90b103de428c07d81de83df0e2415a90b9229e10ec16a87a283bf03f485880b9013242cc23e806d01be05a43a78757102a1ffc9b6416980da05a207ec099216611f403680fd0ffa1fec3a987d11926077c85180f701f63b4470e816982d24ba20efc2b505620b4c70e90f9217201b404c90b3269e42b401d843d06ea4d7c1d48251040103f603680992166037c2598443087a3b4485680f721460ad407e41bb816e3b4407b90a3024b026485986a1217206ec85b40b7813242cc85a847d00da037c03b85151f2a016c0e180b681fb42e49a790b681b7387401a90a3013242cc03680c704e609d413d817b1c1d02de3f3881b0ff214cc259843b088602da068c0591c3901b603690b6816f16fc858406d81a20264064806d0c3a02da036c0d1013242cc06f80c90182347c06d90b501fa42b4657806d0a2a3e540e18125214603dc07d8ed1203a4ebc2cf81751e7e01445b74175831a327c75f4125813242cc07fc6a1217103f604c90b301f30fe470e40db8a1a0346653809981be347c07f80f901fa428c768901d1c3a01dc01a805901a205d4128807320b20fc40929105013242bc46880db0c020a6c3ad864d213e0ef415890b109024bfa04cc099217203fc8518e1d220a06ee06480c70d3106be31b909e82f7348c84f417581fa407404c90b9024a037c07f90a301f23b4470e80d102ea3cfc3aa879d018a07940c081850a5e3fca0bac7510eb606341338a211bce416413a81278592427a068ce1d01f23b4403b80fd203a03fc8518d1f275e055479f810b0a2a14442858517215e0c7c85a81bd01a2387407e901d275e03140aa8f3f0a2a142c08580af013242e406480c11a3e234402891971176318a068c05901fe037c0608e0f12460dc416b87ec8133387407c8ed1006a03f406f809901a242d40ba88d1024e01cc0bbc511275d049e0ba90af0912034485a80ff21460ad470e805901f23b4403b80fd203a037c3a781270fce06e47f9417581a2040628690b481a3026407f90a3056a19f470e805901f23b4403b80fd203a037c24581bd134a1f9c93a87530f2e0564468817501a23cfc0c681e481a303f480e81bd01f23b4403b8e1d091603fc85182b5013201644d287530cfa49d40ac88d102ea383c0608d1f009e14547ca85090a2608ec107810101a200c20bac0fd02d314549d741599c3a4ba49d78515073e42ba093c7510eb61d3c04c90ad01fe428c15a8e1d00b203e4768803500ee03f480e80df024e1f9c85581bb1f2a044c0ac84452162151c9094159a5da0252093c0c5018e03042448485215e42c44cc8547096e46ea06dc053006a441430080db12de09d404b8a2108763cfc28083b6813303f480e8099024b06f40dd90b5017b14447ca4099817a42bc24480ff21460ad433e8e1d00b203e4768807701be4bfc3ad840d1c3a03e476880fd203a03fc85180c1220a383c300805301b600b404c864681b70f34047843b13a63cfa05ec0ff21460ad407c8ed100ee03f480e80c90182347c2008381236e143428a8509216a3e549d7848b0476383c080820f0605) (ReplayFast.packedGroup 6 0x24c004848d0991024e21d84e90052347c2808e1d215a00ec04980a7215e234401187d30eae4ba40398ed101d606ac85140a7880e123c6d54093a15a3874004901d01d2024c0538f2d11a1029e074803b005201cc3a7875124921f3c01183a7215e003428a885d1f29024e01d802907e2101c03990af0ea21f3c0114029805242cc025c04b0001013e859804b882642da014ce1d0126012c014901d0012013c2de81fc809f024c0278029203a347c0e481c71f2a05441bf8cc71e7d024e053859b009602bc857847b009e1284014901d1c3a329c07680b7273239d421d804d096642b404987fc816f347c0048029203a013c02580a703e61cbc639816d0542383a053c029203a002402580a703f9012e0278029203a347c0d28f3f1c3a05447ca90ab03523e1c1ac835d0a2e142c87c8e0f009617fc6398c68815f00040278029203a02bc79f81a5081643e49459084815f38740a880b8814f072485540999a3e0e141c39108812f1454653404f809e42b40be90b6809f013c014806da75a4072027ce1d21463b4402784470eba1e8c07286a104ea09ec82c81272171013e8518e1d24ea4414707804f1e7e4d9c8578d1f0d4242e49db838d05f23a72027c151008f3e549b38515215d00a670e81db275e14540ed93af008e013c0ed8177063e01b485a81bd02aa3cfc9d7810b01d2016468f80af0de6142c8a080291da201fc02488a100fe42bc68f82fd041e4774634829d116a427c85190ad11a2024c83740299a3e042c8a0850b0de63fcc85a80e903b600d40c28097010e3fcc17e8133259e02640d88029010a15ec85890b7076617dc1e890ac8133347c1078923116a0e4485683b32161025e04b8257216a140428f852111a24b8204bc5f304ad013e0ed8177063e01b40aa8f3f275e042c07481cd130e3b449ae850b133e042c01a86f3010242bc68f82fd041e013c4ca88b518d242b446882751996325a036c2eb00d9024e93a8c9680db076c0aa8f3f275e314c855404783a642aa004c0c50012011c049806d1da2387407b90a3021e42d4023901d013242cc06f80a7213e025c14c8e0e814f06f42cf847d190a4c7a04bc009018e025a049c2eb015d01b608790b5008e407404c90b30b3e11f403680df014e12cc3fd875b0126025401a8e1c812702dc79f8047203a024c0628181030a0302053c0992166111c05390ac816f0264859810f216a011c80e859f08fa01b406f803d031a05e485680a720be0252053c093013242cc064843b088626cc85840478012032406280c70d6203ec76890a3008e09d413d909f012f08641364047808e1d7406280c701921ac47688e1d006a024c04c90b301be333c7ea8097215a42c421d89b2808f02dc79f80c5018e03243588ed11c3a043c85a806d24ea1d4c97481511f2a145485780a72556011a05bc00905f203ec70740938a66024c05b8ff301b63b440c2818b203a3cfc07d80f5009e383a07ac0090a66024c05b8ff301b63b440c58f3f021e17cc0c086cf0d8a347c52140db821e00243688533016e152c2b6871d1fe6024c0c080f5203a060c79f932b05f20bb403840b78012024c0c0832081270264859810f216a11f406f81251da2045480e80fb1c3a428c05b80a7215e036c28a8f9501264c047f981592155024e01a805900ee1e2c3af80bf05aa024a0acc0fb21463874004806d20ea05640ce886b02a23cfa06dc10f014e42bc85a81c3017314547ca40b7822a407407d81251da2043c85a817b017202dc06d90af008f011c858417b81be0264859810f216a11f40928ed1022a407470e80fb2146163401a88170eb60b640494115813242cc08790b508fa002406f80c503b6167c0de90ab022a16343e4879f275e079a0bcc44720be2ab2092c009018a04948558115822a0c8a092c0992166043c85a80f5203a167c07b90a31c3a01b406f80c91f2a4ebc9d1879b0f2e1d4c1958329024a42bc35090ad195e187485c415980121b1436880c704ea09ec0ac410f813242cc08790ad02f2387435a874f24824d9c28690ae82f3144408790ad013242cc70e850d215e4d9c3eb875b0192031406393af0d623b4422381fa82b30a5c84f41259c3a01b497481251da1043e0048099216642ac2868511215e3e540878e1d01fe26c480e91b326063fcc0fa9074821f002470e817702a23cfc08780510a0207d409d40ff8a1a05ec85740fd88f242c2060c1791fe500260ac8ed101fa42bc004806d0192031406380c11a3e38740dd901d0b6a1cc485180ff220a383c0f790ad03be42c42cc853319bd07be80e8099216607ec0f7875c83f7030406480c70e62428c16c87a283df49d49b341df870610442da80530c023a8404783b1079a0f5c2889159057903fe06080c90012031c07e90af02b206ec80e8731214638747688099216610ec221844701fe42c20ddce1d013205ec85941699fe64bd4858415981fa002403680df01ee03d470e817702b242b402681691c1e01cc01b90b71e7e104428083b7013a3a420b4c1690e9d05ee288816b9bb63e520b4d241001203f407a817702b242b407b90a31c3a026485990af1a3e1a8485c90b7082242ac646860f0c2a1de427c8edf2161056670e90af00da037c01d80730e9e0264859924126cd049607b90f881fb1434004c0992166032468f90b50012167c80e80fb1c3a))) (q (ReplayFast.packedGroup 6 0x1260018f3f005214549568f94807f002422d8d03010a0e0c035924c801b024c0018f3f0052003401f850d0a2a42d47ca81c3239e46cc3aa80ae801b0034859848d089e00d443e901c801b38740738049215e11ec0018f3f007a00a4039874f24820f6c00680511f2a144485a8055009e407202ac0031e7e06342cf80c4809f0214004804f09320df4855404fa17242ac1ac804e80a300a44d891b3010a00246ed889b203a42ac85a88ef0d260b0485c804f8d42428a024c4a1194d00fe28690b5007e0fc424a8009009e16fc299804919de42ca024c0031e7e00a400484a108fa025c7ca8263095e167c2538049203a3b440cf8d02809f125421d844f08b642cc76880e708fa012404b8f94809301dc0018f3f0052002408181c322fe473c157877512821d6c4e9901c807f387428683f100063cfc01b80291fe6012421d844f08b642cc04b8ed101ce3e540c5803f012901266c48383001216fc3b185f311ce4ef41e583c90e3a42cc02982c501a6019a01dc5c3099100d670e8035215e000c79f80e900761d3c3aa92410f3a01240c0818d1da23cbc99c8547215a234418f8c968093123400484c90052166c2d881e7037a42d201dc0e900063cfc01b848d0052002403983f1098d00d60018f3f00523fcc08281830372387401b80e900761e6c3cc8753249601cc0b7803511a100ee8578e1d01d2000c79f80371fe606e40c1848d005200240f3859b098a0fc42068073215a1d3c3a99241249200ec9818c971f2a075418f404180063cfc21d845513a63b4201dc009116e00ec85182c1215500ee0018f3f020a06e43c4816f0a66002445b803b217201048de90ae808306e403c805f091203ba01dc2cf215500d6299919280471ad46c8832c800700040018019881642da001c0031c3a166c0148d1f215e00d401d90b3194e11ec0768023215a140400c843b00aa12cc30787fd0ea642dc974930b1da2416423485730c021cac3244019804642b407680190006166c01480091a061e44768838325d242c43ab844326d100ee01a803b215a006499c8ed10a02014400185b1216a170c80e85bb005202b429a813b089e3fcc98b90b1030a14ec4fd403b8006170c80e85b11c3a03a418f90af00520fd401d80730e9e490464b4035a15e013c70e847b014e008e00c80030b3600a405c86b51b2221d200cc0030b3600a40c080351da206940d1901d1fe606e400c90ad004642cc07881e70f361d4c05b4023803242b401a8ed1034a40740d18ff30372000c0c0859b0052002468f8e1d007603a40f3879b0ea601cc1f888d1091e131c2328c94803300d476881a5203a068c7f981b9009206040018009003211840648e1d0b3600a468f80e903ce1e74011905904a2428c4278c948047240c2308d1f26ae0a6415190a3213e0c7c98f4019806a3b440d2901d03463fcc0dc80790302000c2cd8029216603c40f3879b0f3e1d4c3ff8019215e017c23d8c651c3a329c985802305ae41640f890a28033387401a8ed1034a40740d18ff30372000c2cd8029030242cc07881e70f3e1ffc3cd87530aea002468f801926164164440872b004607c487c84051951008e21d845b01fa12ca00cc381006a3b440d2901d03463fcc0dc80030b3600a40c090b301e2079c3ce804900fe0fc404c90b70a0216cc0478791189e008c0f18019006100d600181810b3601048568e1d006a40740638ff30102036c85980c507e2329c1c08801011d0316070802925d203143aa90b50f3a35f206dc041215a000c68f8501081a325422f83c90bfa180c84240c9880235da063c035010e000c2ba8dd8813324942868ca6806b387401a8041215a01440c08003005206747f980c71f2a1c843b185c32166026404b804b0876110c21b90b0818f00a40df80c70b7242d4981877524964c04299853b232642c2063c107037e00a463f90b31c3a00d4070875923820254858843b0706355a020c04101c23872020c00301923e5402083950302166c01480091c3a27a485985c3203a031c9d140c980820e5400181810b3600a40048511216a38744f490b30b8640740de81e7018f1e6c3cc87530eb64ba404a88d1216e10ec24792f680974ba40708ca48007012c00140c581e200a401a92e90ea21d543ad879d012a47040a4843b02d103068578405216d02de35a8e1c807f33ec9814003a16600fc70e8003215a4074078800107e200a435a87570ffe02dc05c80ff216a167c2c040b9801210ec22390d51da102de0148003215a1ad43aa879d203a03c40c089e91da2068c7f981b903ce167c07f90b48007407407880010052100c70e90af0006060405b8f950a2242d40de859f03ce1e744d840b78002100c8578ddb1c39000e0008403215e3874028901d000604ec085816a807f42cc000803f014f42b4049c411216d00fe70e802900121ad43a7924124924d9c85785151f2a4c0c7f9819d0389008e68f85f50a26438200cc75f01d2016403c843b0012416400c803f04a24d3c76890a32172118476f82e108fe0abc05f40038a42000c85980230876024a011c0032166140485680f909d200a451a8e1d00761ad43a7875124921f3c01183a7215e00342868515216a161c9538f94812714048568009088e3b4409b90d4800700a400480930a02029c2908c7b227a42d468888d1000502be9748e1c814f) (q (ReplayFast.packedGroup 6 0x3cdc29480d300321bbc7e885d7177e0dec16683af27b61c5401a84e30da2008c20f824d07ce183c1f882b30c5e1a6c90b8ce70a4a350c055850b04660d448fa871906da07f41808181023a00dc16c839a806f00dc01d80391dc244348879337221500ee721825f1d9900de83b8f8d1fda3b1c8319071011641ca01ac8a5134100a60148529007500a601a8307005100d60118d430b8e4dcc9c24029a2223a04128909a804714a433b840f2152175c12180d3207a04a200cc08300fe006433b82aa803301fc041926104ee2452006d2b72271002636c82fe8007000c00c80348007003485a8003215a387401a8023203a00a4004804923661d5435a90b3091e0922006c50d0069000e0018f3f1c3a00d4011901d001a42c401490b7269e42e401b90b30a1a145485a8f950206070c7bc82b521560d64851403b81a640f201bc0350012123c2638d1f001200d42478023203a117c2db4035806a00dc011901d038e000c513403780064b0201acf95215e003485880031e7e00a470e8037006a00ec955403580063cfc70e8037006a3e54081800d216242bc1bb848100be008c80e807d00520fc465390b726c242e402090b50386226c63e87750ef607fc64987dd084a0f8444a868f22fe03ac07090a31da20a547bb403580063cfc7ca800d216242bc2408029006a42b470e88d1008a325c01dc7db0fba46cc3ab80b1239d00d67ca8035216610ec011901d081a32fa01ac43b001a42c4011901d0012110c21e8ed1215a01349df924d09da06047f9803501da387201ac1bf00063cfc08190af0046407400690b1006a1dd4915924b06d605bc157853b216a072c358849f21720ad415c90a3052a427a01ac1bf00063cfc01491ce8047034401a803b2166167c078800d2162120c0de807d00063cfc014802318ca06040c18ff3007642cc078800d216200d424181bd00fa000c79f802919da012c7ca4023807600f47688023215a013401f807f00120abc0238f9500a2015402990b9056a013c8514055807642bc653800d21620ddc93a803b27da42ca029c38118ba127437786251956146445e4051807600d4859859f01e206f40148ca2809f00ec01e8ed1004642b40268d1f057242ac84f922908d2119c1ad404780063cfc0818035007642cc2cf80f1037a00a40f5879b2456226a011c03b006a42cc2cf800d216200a4011403f806a00ec859859f001a42c4014803f215a008e0118e1c807f03041f880a7001a42c41bb8035007642cc2cf80f1090610f425987fd24ea4fb201dc03b007e42bc468804e807f011c00690b1006a120c0de807d0a2a01247ca91b300b600fc05f404f808e00d40de800d216200fc44c836a8097040c8bf40478166000c79f803b215a011400690b10052012c7ca8e1d0a2a42bc46880468097000c79f8ebf1c3a46cc3aa922b0f3602cc0018f3f007642b40228035037a00a4004807311a20fc424784cb0b3607aa01dc035037a000c79f80290076012c7ca8ebf24561e6c02780b303c9013e01a804b1f2a000c79f8103001a42c424181bd00fa00a401f917e8097013c7f9804b0a66484a025c515215e013c7f981db00a20034858804b1c3a03a402c83f1007600d424181bd00fa00a41dd92ff0b36324c782843b0985014608981cd0102000c00482af01ba124c85c82b50572428c855909f244e06240d6404f9c3a03a40018f3f007600348588035037a00a429d92a906321e5c0f2404b80963fcc040804f039a387400690b1006a000c79f80290012016401b80e900e61d3c920922d055e037424792ab215d013e0018f3f00523e5470e803701d201cc9eb874e809700d400690b100063cfc29d925b1c3900ee0018f3f0302063499c8ed0806b42d42868035194e42d401d8041801212446da4035806a42d201ec0031e7e063401e403f81d2387201ac50d215e00348588003006a3cfa01dc50d215e003485880031e7e0fc401ac511255601447ca400d801a0104080400d807e3b4401d901d00063cfc0c6803d001a42b40228029006a10ec70e88d10095010601d901d037a00fc76880031e7e063401e848d01c600a400484070a2a01247ca877502ea1d6c2cd8041098900fe01f8455009d01468da8ebe807f013c01d901d006a101c99d403b801200fc768804f091a115401d404fa16600348568029009e1d3c05b404f801a42b4920924926ce42bc2868049216900fe043807700063cfc01480091c3a038401f818b1fe6013c24a83890a1a14544a090b51f2a0abc08181c322fe122c85c93b7216d013e70e800d215a000c79f8029215e23441b7874f2482492464b80bb063e473c05e403f9c3a03840018f3f001a42b40228029001200f424685c3007e2344025843b099100fe01e80031e7e003485680452782143421d90b5012a33ec024400d807e00347684047828e01ca01ec03d21f200f48518e1d008e014402980031e7e013c0818f950052180404b886b04ea09ec0d7403d80063cfc02781031f2a025c70e804700063cfc02781051fe642cc01e8029009610ec22190b107060ed485a805500d901460288e1d00063cfc02781031f2a00a404b886a80a309d404380091c1e481c13f404fa166039c0018f3f007a00a470e804f2162286c8e0404f801a011e85990ad155a1d743b892750052000c79f803d0246000c79f8103008d) (ReplayFast.packedGroup 6 0x1e6000807914b61a0c0d380af142a08b48ea8209143902be000807914b61a0c0d380d500e202ae1cb8853243e3e44530407980e202bc33486d700f228140388679015608748ea8a1d0dca30c4528856d02622982055c07100f228141a480b1015a02aa058c67900e201e45028349000214ac18e806f015740ac530407983ba293436c800100e202ac528870700f2007c34183b9015a0354058407980e2296c03c80af942a028453040ab83ba29342ab80aa815b077400e403b80760ba44108d2a8157023c06c8a610db202bc52380970156296c1d08357031e24445288135015902ae11680aa815f01c40578a5b077202c650a834705fd02be13c8021142902b604780d914c2291c0558a5b0b9e370451e811f149a0d5c292891081571d9452680970153000470f81a1034e08241988a1c812f158c36c8071142a0ce416c8347120e0d1432d87470d5101f650a807106720d1c8c1407b800214940008a150a42291c52683a10442291c339891105b2410203cc02114c101de1b187b280eb1984414407380e601d437b86dd00e501d603a886700f201cc02189d900e60e4c03b4079a43e01f403d8d5c80ef219c90f807d00f63574039804310ce1ec44ec890f0cda01cc069821d015501d643387b100ea475410e80ae80eb219c41780a90cd2487c68b890f012e01d403c807d00ee4b6419882eb23aa4b04112821d135217ac1a085cb0de21b4c05690071dd2068c16340ad8de243841c780308153219c3d88073015a0e4c8ea821d015e02a448740af8cda02aa056c0a913b102ae03b807b042902a6039807d00f6321c46140a78afe446a04cc2fb00d5025e13491ad012e46c40a2409784d2351c03e807b197634ec31581d11a7d01ce04b852700fa01ec4f78073014e26bc04c884b1ab9029e0f6809680e71c7438a865f13de01cc478809700fa01dc03d80a713ba2784489834b1aba0b6414640a78002197c4f7807311e2025c03e80771a2e213442587b50fee029c4898679132e06541d0852b135d029e03b807b06960a3a04cc0970e5e01e403e881303ee3ab44df407380e6026404b857503f21cbc03e807703da0b6c4d7899713de029c2b186650fe2112c22684a1074224944ee81d713c241e48fb826880e7244c4f780a710a201ca053c07d00f6318204cc0971ab20cc449d89ef0dca01f403d8ce0812f0efc4e88099012e23c403e807b03ba26bc00e86d913de023c6ae88430fd2029c4ee83b912260d1c4ac40a784f20084489409793a2158404b891313de029c4ee807d00f631641a48958814f000403e8e1f03420cc41a0893b030e27ba04cc07d00ee01ec4cb8d370fe220e46ae89ee812f19b41a5856100f201dc0ee89af0db21c443ca819902422322049c1dd003a19c413a85e300861bcc8ea800125824b6410e92df023a08c410880931cca0d1c4618c8910ce1adc40184f1173602561f3917c8127007433888d680a30d3475d4041869a150a015c685015100963728050802f4b048ea80250a42103417982fb04b6052c00b84e3082204341f88d7b001a1bcc5e681d718d2220c01586790806491428d91351cae3edc81d8ddb225900ae33c825b25164ad40208290804b005c012802b23aa046c05691ab05ea17ec493408f829e4a641dc8f3c8117084c46082a680b34e0435b8058810b0874644404d868e0132038c3bf00e1020e36b8c5080e71a041cb4071945631c4516406d844a0ab2033c2f10bae1f3202fc55917e5016e090826080b3158c16f40558aae32ca029c66b0525014633089ec8077200c406803a809f250c66a843d12fd0136336886080970efc5d8804b1756010c8ea88c3043a219c4179067175d012e1df8bb100962bd433686dd00020b6410180470cfa0dec5d6404b800219dc1c9822d17621904165840f022e4c64038404991ae148400e40478d0a3d32022c21323fa0a9a020d00b073a40ea01fce9f258e22aa010c6810af619e4010400b87ce1bbc28e800b0d921b3429c403d8dae46bc430897f043a202445340399e6619843358669181619843348c2300721c2c46188671006203401d86610cd230cc43388030af61c2c01e811d09e213dc267839524f626dc822848d085a01ac0b982fb265a0464144403d814a15ec0d9815d10ce1f0433086690e1a2ecc92992c11b5900ee2688378807300e401d93cd0cd2198436e8ad519f230ca01dc6690cc2308a01cc6690cc24f34611870b0076230c433880309e21acc01c403b8cd200ea01cc6f710ce200c334870b00720e5401d84f6807319a401c803b8242091a01cc6f70ada1c1c32f89811a2a19843348ad510de209c433878f0e16197c3868c3d075a0784250819b1a16021c9cb40378dbe30543094023877e008a01ac3c51bad008e6108c71183d00360118bbf0032096c178802300060c14040808300ea01fc0428eed1cae4374898900b01c20adc00680371f6e44e40df810724cd00360118bbf006a000c01b8515001900de06780cd00462efc34f4035810a033c04189e521f2171c37f402380320fc410580230c1e0f9c4158305006a02040429131225a402c97587db236621ec7db8325223100d601185d70032082c415802984b61f32011c019117248ec066825b05e1006629480d3003200a4377837b036e3f449ed85d7177e0b341d78715006a137c01481b72632)))) (q (q (ReplayFast.packedGroup 6 0x149461f804d00760162005c02515ae1c1c0008bb513be137c0328b770de6442417592c10662475496c82110a4231a401e8535184a372c12b81d900221d8c2b2800b257e0b4461f406580ca01be10481a680cb2ed417286e509be009456b80010dde0f9c292803d187e04fc0f087230afe148428e8c25027a04840ab830e804b000401285210a4a30fc0268a5a804b0a1461f806f181a019425581dd184a312c04492c1004a2dda044c55f0d020474689885310b6200c90f882709e2262c35b893d014d01d61048727057e069a037c56f0e0e277c0528e2d0cf2000402f80af00de0d8403687b280df1c1c71689df06c6017e00080af00d501666128007189630341208be700bd013659a804d00de2b5c3338c25024207841a5855d1b96016c02c8711000e15fc3ca8197245d01be5da8667184a15746e58b35068e1fa43f7884322f2199c2cd8c4b01ae1a046ae8cd3082e15fc88d9164809b2c546068c250aba372c59a804d15ae02441a583d2809b01bc6e58b15176a30942ae8b350afe166c8b2856f11ce05741a387d9100a1fbc951911b082e303402685a3010e076c678811d09e21aec19f406f966a372c6068bb5068e023202cc34b05cd013e112894c80930ad415d8252808f12d4141400f8ada001e0008529008e001c01b8048800f000402480470086178c027800725b2475400785df0461003e37892d923aa05fc04a4007808e19a402480431186219c401882f0dba001c39c92c10662475408e800f043a419c8c386b7003a13c460b404f8092011c2f186dd000e26e4322804f0cd2010c17592c10662475404c8d65043a02247fd404f8092011c36e8b251cf230da023c04f00de0124461886900b21b547b2804718e22c9c4e183470d0a1f6461b800103da1a0c8608c16808f0124461886d0e8e016403a8b27185e014c00080470d062ff203acc71009101be027805900922e9c9a48af280b30e4c024404f809231c46194049809e01bc5b686e500922ffc02c8c350742093c61d406fa3aa30ec037804903ba30645ff8059186a173c960811d1b0501be02c8c3500922ffc0ee8c19074208745b686e500de20b48bc87c5187501be0248bff00b230d433785f080b30164116836523aa069c1048b6c80b301645948ba91876097434083470092404c5ff82d903ba4284061865b120e214c35440598db2013e0ee8c188093012461a831118761a040038049186a0ee4594866d0cea270402785cb0d8e04bc60c8ba90db20d1c12e8d2f210e0072027cba90002012461a86750c16087461d800707722ca4341815b034d0126003804916522ea40508c3a8093008461d4007877e001a01ac0590079001e0038001009200d4290806e8093001c0248669186900d60038075006a0b645944035806a001c0248c350dae1fa40458bff18761a04027405982420162045c67904aa30ea03ac007009230d401a808310a61a9c3408c3a8093022c0248e0300010126045822d000e00d4024800103424c64320806f1832069c81e8c3b0db201d4330830b10a609641e086a680930004024808b000e00d40d080b30a5230640d386d9110902ce330866b17f9022e003803500020efc5948acb0a420b640378c190db20bdc0d386830c7a2ffc319821d003101263518bed0ace2ae2003c007006a01247b288d680930124003808b016600043418046816707742f3408b8e16001c36e88c30002219c0598e790a4202e2024c0070092022c55e4049809200d446b4049800e00d438586dd218a19b45864007800e00d446b80b71186219c4178049032208748338d28809302dc4618867009219e40f68b57017300d4564930f182d02de0008393006a001c46b85210bcd001e0088049072600d40038b6b174600048fc85e5263a02dc46b852b0bcd02de3278c3280930e4c36e8049000e2e8c563815f0002148401c938c80930e4c36a88c310ce01245d18ac702be004495f4049800200d433480488167148409540479eca02cc16c9349008e30da01ac0bb069200d41df8ba8806b02ec1a48035174602e400391d5016e2e9a05dc035158e0efc565800711864754433821d105e419c564403581760e4c11680bd069200d456540bd806a2ea205dc0b914da0d2457940b9868e0d2c54740b79186219c417821d20ce2e8c1c98af2810b198c2e7808523a902ce6388b2680234754116925525824b6400880010a4204ea008d1d5045a089419892c125b2197c175810b0db608346c7825b09364f3449391d124e2352c1a7861903fa0042058c681185502be2b78679014a10b41d584728077160c01d40ab853e3f4a027c5cf009d02a6268858306121cd204bc2450e0100de34285cd0cd200dc023824b1cc9022e9a48d2880e701cc39f400d8c7a003203ec25b124d01ee45c808a80f342a439b864a80e31a0456e404d809a1fdc69b403d80f201f452d807b00f2291c03e8a5b0cde00040388097143a0cc48ea92c1015214ac0078a4d140a38fc1d08349007902a604b8a1d23aa087403e8a5b00f224446dc8a60812f0364372807d14b601e4523866f0002371c45788891222025c2e78a60812f20bc9c0852b149901f603880a9142a01f40d380d5015501f603c8a4701522854339800100fa09345268a6101b2025a03ec0010152285416c8079148e19cc10e8521149a1b642b1807d14c1) (q (ReplayFast.packedGroup 6 0xee4010800a813724a446f40998d02004204bc6610021022e731808a812b043404540938cf2003c238401380aa15040b38012812312ac011405b80b6012a047c04b11ee00ca035c5571b61005603580150d4d023634087c5244235c2003c54b000d022e2a7800681131394003408589ce001a040c56f000d01f626f800680f31c1c003407786ca01a203ac365001501c614280ac80df4ccc008405b80b600f2001c0030161002e001800a80db000c038403d800600f2035c003011d01a600181a680cb000c03440618006032a02fc00302e10176001903c80af000c5fb405380062d82028c003180d01260018992808f000c569404380062da2020c003164100ee0018b728073000c5c9403780062bf201ac003168d00ce0018b9e805f000c4ad40298006255200dc00315d5005e0018a868027000c5614011800600441428c448023000c008800700262b742ad80011776166c2908c2b0db2005a009c003000200440038285002631142aa803d00363044255802925821ce408e8313185500a60018285188a004c000803d003630442558011000e2dec37283d88037000c0088007005210d42908c45003a30ac01d805b15b900460018bbb00362b741a481dd028630ac36c8707005200443f488611066202400b872f086a15a46088f0b006a002a00bc003002200040148017005e068481e401180060004014814f002206840378b7a805f000c0008add0052005c99a822d23aa2dea00dc003005227c4017801b000100be0018029050a311460884ab1baa077400e8c2b13e20004017803309de13dc359811d258201d45bd40338006311440388030fea2084224898b082e029a017c003072a0e84005822d0342089c1328078803318f400c402980060a1400080290a4200740198f63005d00ce00180010a4230ac36c8b3b17760d1c34182f7034d00be00180010a4230ac36c8285188a2cec5dd8347003a1fa43a38053182100a614280031676002c11086d70cce00045dd834705b21a340d38521003a1fa402e82ff0f52073a013c2391a59005e00180170a4230aa00bc00302a62b741a4800b0136202c36b8c450382001c01386ef07ce005c0f0803c804f000c0a98add0692002c04188892126069a00bc00309be11bc2d1857f18222d3428e401580061a0459d400383ba005c00a80030002034c012c2291055005e00a8285003a36bc00b89cf1186235c43282a522f24d243408dc715cd00561428003002a0bac19892c1023a00940138029042e001a014c001001a230c432917910ce200c82e80b50045009e9608025025a000c198801501a60a142bd8873114200a2012c00100060cc400692c1023a034c114801507260a1446188671006007436a802510522c4c94986ab20ba13c400384cf0e0e342c13e402598e2368200bc3930007005c00186d51186219c6388ad503ba308c2b28039257e2eca00dc56f002619e40528e2d00be02bc65a806d00ed005e0018017118621b43a386dd004a0a14000800318e2276c61e802723aa4b0496c8739044a04740968057184600e437d801b000e302c10384ab1e86311a013c8c310ca45e40018b7523b621c4944857f188e001c1f386ef17e100960018285004a0b646388b32804b230c43291791e66478c36e80031fea324461e80330b3a235a00bcc711765005611780d2800707740218015002e230c433882f010a475410e804d25820474001822525b20bac2f186db1186219c417821d0bd6172c4018991006e303c378893920ba001a00bc01705d6000c9bf86691186219c417801323aa087411290670bd6172c4d58926802f005433488c310ce20bc36a8191043a419c00b8c811051005e00a81911186219c417821d20ce1c3c02440158086005c000852100060054013801b1cb64b0200dc3ab005a15ec05280af208a00941c8801b005e0bac03e4027805e148417586790602396c0529296802f010c4618867105e009c0018679008e0c740008047097615cc001852100860054032804f0082028c0188679002e11ac8de91a91a31005e00b8002808f000c00085210086005403280410146005c00180010a42010c00a8065009e010405180310006027400085210cf2011c383856d23aa4b04198928b262e01442d792c90409010600180010a42010c00a8065009e19e494b806b233e01042b68047800e0074461886700c24b02020c6791c1211d402384bd06620104472406b800608ac00b4065866201aa00ac0010a42000c33c808100fe06d443192c1201a00548c64061823a200c82e8049973a4f7c5604017802e04ec0f440038086230c433882f0006009e0309066800719a401380431186219c41783050bc61bd48ea92d90662087496f82310c6e48142f8800303fe084404b90dd0c8a01243d387dd097e4374461886d0e8e319c86f8c5b0c3a435a024c8c310ce20bc902886d0e8e1ea4182823d05ae012452b4061843a475202cc549000d009e0498043118621948bc85e30002475496c805911ba08c41a7834d004e12e46b98331125e14ac67f40598e5e475419882eb06d24b7c46e8327264a0cba026c66f0515004e12d80130289009617d806080270d541a9801302c61cec198926a8017000401e85250016001c0128ad7000230fc02d8521184900960058025050a4592012c00b000e00042908c250aae) (ReplayFast.packedGroup 5 0x1a0c33a806901524f6403c803523aa0cc40334007800600dc16c80970d4d0016142801c80070044002800323aa08b400592c1023a0874833883510120a1400e88cb2665001600191d5045a002c10e800500ae00446dc82850121000e001821d045a002c003800f0085001e0038003045a002c10e800f8dca01ba003c003045a002c10e800500a601344178853001e0f0c0084003800a001c1b2800b0006014c008804306ae12ac007c2850075000e14286e5000a003c02b80910006025c457400f800e0d940058005001e02640248051003a1b9404b803900260b946e38803013e22bc4458237046a129425887b9007a0c3c6c5814102120e641d28072801f001c00780178132004e4448dc6801f0d94741800a800f00140348285000e002c104803b008600ac0294007850a00740348005012e00f402e82090076014c255806303c2021c00b40058cf2001436c8dcb045a0d948ea806900c201ec18380270085001600384170042013c002800f0026007c03f8023005200b4044808a805300c448580850129008e00f807f0042013c0098005001e00443408007082e000410e822d0016008c2178395075617bc018882d010a45e402c857f0e51008e116800b043a00442508db8803f00140088007082e00840278679252e024c10e822d094236e400540138cf20532002c0110d02001c20b8021000a10d43c287bd109100160088005043a08b40058681004201c433c82552056223400985830e51004e0258349008d00160088007082e00840278679000230b494b80a3000a1b3c09c8776800b47540108679060200f409d81110216004c00280ab00150016000836506764c6403486c1000a08e401f4013802e00d401d93e10085001e0388097003e0044340800706921fa44a188430016268c03b40078022004c00780210002025c03e80230afe001c6768b811dae01a2011c681012e3b0403483650016173c70a8845043a1b948ea8034803f0084008806d003e005c8ea821d045a3854005401f84121b94034808d00e9004e01086790002025c0098023003e10d425d8573001600440368e1501360874169824b028a4754022876a8047011c48b80108027008403880970026007c00580110b9e1a044a18d710692211c425921f006600a4418881310a6240483386570d4e204402a8399074a087c23e80f305ae05840b28072802701c404b805b004600cc2c183492316004a02dc06b0692016a035c0970fde01ac4058167011d00860108010810f1a1437191c91a2615fc2c18853010201f43f98059082e112c2248087072a0c5204ec04b095600e200fc001003e1a0c02e83168043))) (q (ReplayFast.packedGroup 3 0x4c8ea92c1043a047400c800b001e01049998d9d20cd0066106833123aa0004001800d060e437c6b4806500cd004e0088681000200240348013001600560128018802700443408007000a000c007801b0dca0b941868dc72666223412587470029002600380050006082400d8043068e0022007c3470325001e00382850095001e008868100661b640028003012e001c429882900be0044340859b000e216c413800500661b6404b88531052487c3f98003006e003c01c809d1ede262c040807d0afe016420b8d3505023572007c033000600dc002801104f2002c340800710b6209c42a883d10a62034401802f0002) (q (ReplayFast.packedGroup 2 0x1a434280050db2359c02089bb193a0b646a24005800e00041988009001a01a434286e30006003c02f8005012e4a72004c00705d60cc4001800f1501001e00380030012002c009801b01420042009c003001e017c00280090016020c00b4009801201a400a800080131a14004400f800e001400180110d02) (ReplayFast.packedGroup 0 0xefc0ee80010006001c1988009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39153 : (runProg 6 (evenMask 217) (s39153,get4 s39153 0) p39153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h93 h94 h96 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39153 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,Z7346,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z4746 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z5732,Z1845,Z1845⟩,⟨Z2602,(R Z6787 u68 68),Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,(R Z7525 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1084,Z4959,Z1084,Z1084⟩,⟨(R u7 Z1990 7),Z6036,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6883 u52 52) u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z387,Z4216,Z7705,Z387⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5250,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 Z2177 108),Z6332,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3116 108),Z7040,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z652,Z4516,Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5524 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2403,Z6644,Z2403,Z2403⟩,⟨Z3437,(R Z7192 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,Z7415,(R u65 Z26 65)⟩,⟨(R u20 Z877 20),(R (R Z4815 u76 76) u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1888,Z5772,Z1888,Z1888⟩,⟨Z2647,(R Z6810 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z291,(R Z3974 u76 76),(R Z7569 u31 31),Z291⟩,⟨Z1118,Z4995,Z1118,Z1118⟩,⟨Z2030,Z6112,Z2030,Z2030⟩,⟨(R u56 Z2888 56),Z6909,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z453,Z4328,(R Z7745 u28 28),Z453⟩,⟨Z1378,Z5275,Z1378,Z1378⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6416 u31 31),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u63 Z3228 63),Z7071,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z682,Z4564,Z682,Z682⟩,⟨Z1729,(R Z5559 u93 93),Z1729,Z1729⟩,⟨Z2469,(R Z6718 u68 68),Z2469,Z2469⟩,⟨Z3500,(R Z7225 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3792,Z7461,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z4852 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1927,(R Z5843 u117 117),Z1927,Z1927⟩,⟨Z2706,(R Z6832 u68 68),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4034 u76 76) u117 117),Z7607,(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5017 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,(R Z6200 u31 31),Z2074,Z2074⟩,⟨(R u121 Z2955 121),Z6940,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z499,(R Z4382 u93 93),(R Z7777 u31 31),Z499⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5424 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R Z2319 u61 61),(R Z6488 u52 52),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3327,(R Z7098 u31 31),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z720 7),Z4644,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,Z5656,Z1755,Z1755⟩,⟨(R u108 Z2497 108),(R (R Z6738 u28 28) u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3591,(R Z7264 u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,(R Z7499 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R (R Z4899 u76 76) u117 117),Z1041,Z1041⟩,⟨Z1963,(R Z5976 u68 68),Z1963,Z1963⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6857 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4098,(R Z7654 u31 31),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5210,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6268,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3022 57),(R Z6990 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z603,Z4472,(R Z7830 u52 52),Z603⟩,⟨(R u96 Z1650 96),Z5462,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u62 Z2364 62),(R Z6552 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3380,Z7149,Z3380,Z3380⟩⟩,⟨⟨Z771,(R Z4694 u117 117),Z771,Z771⟩,⟨(R Z1791 u43 43),Z5691,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2556 u117 117),(R Z6761 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3654,Z7296,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R Z7357 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R (R Z4770 u76 76) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1850,Z5738,Z1850,Z1850⟩,⟨(R Z2610 u122 122),(R Z6792 u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z261,Z3882,(R (R Z7537 u31 31) u52 52),Z261⟩,⟨Z1098,(R Z4967 u93 93),Z1098,Z1098⟩,⟨(R u7 Z1996 7),Z6056,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6888,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u1 Z402 1),Z4228,Z7713,(R u1 Z402 1)⟩,⟨Z1361,Z5256,Z1361,Z1361⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6356,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 Z3189 62),Z7046,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z656,Z4530,Z656,Z656⟩,⟨(R u65 Z1698 65),(R Z5530 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2415 63),Z6664,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3445,(R Z7200 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7421 u52 52),(R u65 Z30 65)⟩,⟨(R u90 Z899 90),(R (R Z4820 u76 76) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1897,Z5781,Z1897,Z1897⟩,⟨Z2656,(R (R Z6816 u52 52) u68 68),Z2656,Z2656⟩⟩,⟨⟨Z295,(R Z3990 u76 76),(R Z7586 u52 52),Z295⟩,⟨(R Z1126 u94 94),Z5000,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u56 Z2042 56),(R Z6136 u31 31),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6919,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R Z465 u26 26),Z4340,(R Z7749 u28 28),(R Z465 u26 26)⟩,⟨Z1389,Z5290,Z1389,Z1389⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6432,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7075,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z693,Z4571,Z693,Z693⟩,⟨Z1735,(R Z5564 u93 93),Z1735,Z1735⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6723 u68 68),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3512,Z7240,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R Z7466 u52 52),(R u65 Z66 65)⟩,⟨Z969,(R Z4862 u76 76),Z969,Z969⟩,⟨Z1945,Z5855,Z1945,Z1945⟩,⟨(R Z2716 u84 84),(R Z6838 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4043 u76 76),(R Z7616 u52 52),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5032 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),Z6216,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2959 121),(R Z6950 u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4396 u93 93),(R (R Z7796 u31 31) u52 52),(R Z519 u43 43)⟩,⟨(R u62 Z1510 62),Z5443,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2342,(R Z6500 u31 31),Z2342,Z2342⟩,⟨Z3337,(R Z7105 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z739 71),Z4655,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1759,Z5661,Z1759,Z1759⟩,⟨Z2504,(R Z6743 u68 68),Z2504,Z2504⟩,⟨Z3613,Z7269,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3860,Z7507,(R u20 Z157 20)⟩,⟨Z1049,Z4926,Z1049,Z1049⟩,⟨Z1969,(R (R Z5992 u28 28) u68 68),Z1969,Z1969⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6862 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4105 u117 117),(R Z7671 u52 52),(R u7 Z339 7)⟩,⟨(R u57 Z1254 57),(R Z5218 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2136,(R Z6288 u52 52),Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R Z6995 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z615,Z4484,(R Z7840 u52 52),Z615⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5471,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u126 Z2377 126),(R Z6568 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,Z7158,Z3386,Z3386⟩⟩,⟨⟨(R Z782 u32 32),Z4703,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u107 Z1802 107),Z5700,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2581 u52 52),(R Z6767 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3663,(R Z7305 u52 52),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,Z7370,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z4778 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1858 108),(R Z5748 u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2632,(R (R Z6797 u31 31) u68 68),Z2632,Z2632⟩⟩,⟨⟨Z267,Z3886,Z7547,Z267⟩,⟨Z1102,(R Z4972 u93 93),Z1102,Z1102⟩,⟨(R u71 Z2012 71),Z6072,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2839 63),(R Z6892 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4240 u117 117),(R Z7732 u52 52),(R u65 Z422 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5262,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6372,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7053,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z665,(R Z4540 u117 117),Z665,Z665⟩,⟨(R u65 Z1704 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2432 107),(R Z6704 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3454,Z7207,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,Z7439,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R Z4839 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,Z5821,Z1919,Z1919⟩,⟨Z2661,(R (R Z6820 u31 31) u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z304 7),(R Z4002 u76 76),(R Z7591 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5006,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2050 56),Z6168,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z2939 57),(R Z6923 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4348,(R (R Z7757 u28 28) u52 52),(R u90 Z476 90)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5296,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6452,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3317,(R Z7080 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R Z702 u94 94),Z4584,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1743,(R Z5570 u93 93),Z1743,Z1743⟩,⟨(R u108 Z2485 108),(R Z6728 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3528,(R Z7249 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R Z7481 u52 52),(R u65 Z70 65)⟩,⟨(R u20 Z982 20),(R Z4881 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1952,(R Z5918 u31 31),Z1952,Z1952⟩,⟨Z2725,(R (R Z6842 u28 28) u68 68),Z2725,Z2725⟩⟩,⟨⟨(R u71 Z327 71),Z4064,(R Z7633 u28 28),(R u71 Z327 71)⟩,⟨Z1177,(R Z5038 u117 117),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6240,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),(R Z6961 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,(R (R Z4406 u93 93) u117 117),Z7809,Z548⟩,⟨(R (R Z1605 u93 93) u127 127),Z5448,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2347,Z6516,Z2347,Z2347⟩,⟨Z3352,(R (R Z7128 u28 28) u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),Z4667,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,(R Z5668 u117 117),Z1763,Z1763⟩,⟨(R u57 Z2515 57),(R Z6749 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3635,(R Z7276 u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3864,Z7515,(R u20 Z161 20)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4931,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1974,(R Z6005 u68 68),Z1974,Z1974⟩,⟨(R u62 Z2790 62),(R Z6868 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4115,(R Z7689 u28 28),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R Z5225 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u44 44),Z6304,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3059 121),(R Z7003 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z625,Z4492,Z625,Z625⟩,⟨Z1659,(R Z5490 u117 117),Z1659,Z1659⟩,⟨(R u126 Z2386 126),(R Z6584 u31 31),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,Z7174,Z3415,Z3415⟩⟩,⟨⟨Z788,(R Z4716 u117 117),Z788,Z788⟩,⟨Z1818,Z5711,Z1818,Z1818⟩,⟨(R Z2586 u52 52),(R (R Z6777 u52 52) u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3671,Z7320,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,Z7406,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4807 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,Z5766,Z1873,Z1873⟩,⟨Z2643,(R (R Z6804 u52 52) u68 68),Z2643,Z2643⟩⟩,⟨⟨Z287,Z3931,(R Z7559 u52 52),Z287⟩,⟨Z1108,(R Z4977 u93 93),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6092,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6903,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4321,(R (R (R Z7739 u28 28) u31 31) u52 52),(R u65 Z431 65)⟩,⟨Z1372,Z5270,Z1372,Z1372⟩,⟨(R u107 Z2230 107),Z6400,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3201 126),(R Z7059 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z677,Z4548,Z677,Z677⟩,⟨Z1720,(R Z5545 u93 93),Z1720,Z1720⟩,⟨(R Z2451 u127 127),(R Z6714 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3470,Z7219,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,(R Z7448 u28 28),(R u1 Z38 1)⟩,⟨(R u20 Z926 20),(R Z4844 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1923 u117 117),Z5830,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2665,(R Z6826 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),(R Z4022 u76 76),(R Z7596 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z5013,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,Z6184,Z2061,Z2061⟩,⟨(R u57 Z2946 57),Z6933,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4362,(R (R Z7768 u28 28) u52 52),(R u90 Z486 90)⟩,⟨Z1455,Z5305,Z1455,Z1455⟩,⟨Z2308,Z6468,Z2308,Z2308⟩,⟨Z3321,Z7090,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),Z4632,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,(R Z5579 u93 93),Z1750,Z1750⟩,⟨Z2489,(R Z6733 u68 68),Z2489,Z2489⟩,⟨Z3575,(R Z7256 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R Z7491 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z4890 u76 76) u117 117),Z1023,Z1023⟩,⟨Z1956,(R Z5961 u68 68),Z1956,Z1956⟩,⟨(R Z2741 u61 61),(R (R Z6847 u28 28) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4090,(R Z7646 u28 28),(R u71 Z331 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5047 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u121 Z2115 121),Z6252,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6980 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4415 u93 93),Z7818,(R (R Z570 u28 28) u44 44)⟩,⟨(R u96 Z1640 96),Z5457,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2356 62),(R (R Z6536 u28 28) u31 31),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,(R Z7136 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z754,(R Z4679 u117 117),Z754,Z754⟩,⟨Z1771,Z5685,Z1771,Z1771⟩,⟨(R u121 Z2541 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R Z7290 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,(R Z7520 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1078,(R Z4952 u93 93),Z1078,Z1078⟩,⟨(R u7 Z1981 7),(R Z6020 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),(R Z6875 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4206,(R (R Z7695 u28 28) u52 52),(R u71 Z364 71)⟩,⟨(R u90 Z1322 90),(R Z5230 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2164 108),(R Z6316 u31 31),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7020 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z647,(R Z4500 u117 117),Z647,Z647⟩,⟨(R u1 Z1674 1),Z5501,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2393 126),Z6612,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,Z7183,Z3427,Z3427⟩⟩,⟨⟨(R u96 Z800 96),(R Z4741 u76 76),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1831,Z5725,Z1831,Z1831⟩,⟨Z2593,(R (R Z6783 u28 28) u68 68),Z2593,Z2593⟩,⟨Z3689,Z7332,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R Z7351 u52 52),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z4747 u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1846 108),Z5733,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2605,(R Z6788 u68 68),Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,(R Z7526 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1086,Z4960,Z1086,Z1086⟩,⟨(R u7 Z1992 7),Z6044,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2829 56),Z6885,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4221,Z7707,(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5252,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2180,Z6340,Z2180,Z2180⟩,⟨(R u108 Z3117 108),Z7042,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z653,Z4524,Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z5525 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2404 63),(R Z6648 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3439,Z7194,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,Z7416,(R u65 Z27 65)⟩,⟨(R u20 Z880 20),(R (R Z4816 u76 76) u93 93),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1893,(R Z5775 u117 117),Z1893,Z1893⟩,⟨Z2649,(R Z6811 u68 68),Z2649,Z2649⟩⟩,⟨⟨Z292,(R Z3976 u76 76),(R Z7578 u28 28),Z292⟩,⟨Z1121,Z4996,Z1121,Z1121⟩,⟨Z2035,Z6120,Z2035,Z2035⟩,⟨(R u56 Z2894 56),Z6912,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R Z461 u26 26),Z4330,(R (R Z7746 u28 28) u52 52),(R Z461 u26 26)⟩,⟨Z1379,Z5285,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6420,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7072 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z683,Z4566,Z683,Z683⟩,⟨Z1731,(R Z5560 u93 93),Z1731,Z1731⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6719 u68 68),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3501,Z7227,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3801,Z7462,(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R Z4853 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,Z5845,Z1928,Z1928⟩,⟨(R Z2713 u120 120),(R Z6834 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4035 u76 76) u117 117),Z7609,(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5019,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u120 120),Z6204,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2956 121),Z6941,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,(R Z4384 u93 93),(R (R Z7780 u31 31) u52 52),Z514⟩,⟨(R Z1472 u61 61),(R Z5426 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2320 u61 61),Z6492,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3328,Z7100,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),Z4650,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z5657,Z1756,Z1756⟩,⟨(R u108 Z2498 108),(R (R Z6739 u31 31) u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3593,Z7265,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,Z7501,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z4922,Z1044,Z1044⟩,⟨Z1965,(R Z5980 u68 68),Z1965,Z1965⟩,⟨(R u62 Z2777 62),(R Z6858 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4100,(R (R Z7658 u31 31) u52 52),(R u7 Z336 7)⟩,⟨Z1235,Z5212,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6272,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6991,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z605,Z4474,(R Z7832 u52 52),Z605⟩,⟨(R u96 Z1651 96),Z5466,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u62 Z2365 62),(R Z6560 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,Z7153,Z3382,Z3382⟩⟩,⟨⟨Z776,(R Z4695 u117 117),Z776,Z776⟩,⟨(R u107 Z1793 107),(R Z5694 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2560,(R (R Z6762 u52 52) u68 68),Z2560,Z2560⟩,⟨Z3656,(R Z7297 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R (R Z7360 u28 28) u52 52),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4772 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1852 108),(R Z5739 u117 117),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2611 u122 122),(R Z6794 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z262,Z3883,Z7539,Z262⟩,⟨Z1099,(R Z4968 u93 93),Z1099,Z1099⟩,⟨(R u7 Z1997 7),Z6060,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2836 63),Z6889,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4234,(R Z7716 u52 52),(R u65 Z415 65)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5258,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6360,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 Z3191 62),Z7048,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z657,Z4532,Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z5535 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2417 63),Z6672,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3446,Z7203,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,Z7423,(R u65 Z31 65)⟩,⟨(R u90 Z907 90),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1899,(R Z5784 u117 117),Z1899,Z1899⟩,⟨Z2658,(R Z6817 u68 68),Z2658,Z2658⟩⟩,⟨⟨Z296,(R Z3992 u76 76),(R (R Z7588 u28 28) u31 31),Z296⟩,⟨(R Z1127 u94 94),Z5002,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u56 Z2044 56),Z6148,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6920,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z466 u26 26),Z4342,(R Z7751 u28 28),(R Z466 u26 26)⟩,⟨Z1390,Z5292,Z1390,Z1390⟩,⟨(R u108 Z2279 108),Z6440,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3302 126),Z7076,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z696,(R Z4576 u117 117),Z696,Z696⟩,⟨Z1739,(R Z5566 u93 93),Z1739,Z1739⟩,⟨(R u108 Z2481 108),(R Z6724 u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3519,Z7241,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3808,Z7471,(R u65 Z67 65)⟩,⟨(R u20 Z971 20),(R (R Z4864 u76 76) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1948,(R Z5858 u117 117),Z1948,Z1948⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z6839 u28 28) u31 31) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4044 u76 76),Z7624,(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5034,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u120 120),Z6224,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2960 121),Z6954,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4400 u93 93),Z7798,(R u107 Z535 107)⟩,⟨(R u62 Z1520 62),Z5444,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2344,Z6504,Z2344,Z2344⟩,⟨Z3339,Z7107,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z740 71),(R Z4658 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1760,Z5664,Z1760,Z1760⟩,⟨Z2507,(R Z6745 u68 68),Z2507,Z2507⟩,⟨Z3620,(R Z7270 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3861,(R Z7510 u52 52),(R u20 Z158 20)⟩,⟨Z1050,Z4927,Z1050,Z1050⟩,⟨Z1971,(R (R Z5996 u31 31) u68 68),Z1971,Z1971⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6864 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4107 u117 117),(R Z7680 u52 52),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5220,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2141,Z6292,Z2141,Z2141⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6996 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z618,Z4486,(R Z7846 u52 52),Z618⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5482,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u126 Z2380 126),(R Z6572 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R Z7165 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z783 u32 32),Z4704,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u107 Z1805 107),(R Z5703 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2582 u52 52),(R (R Z6769 u28 28) u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3665,Z7308,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,Z7398,(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R Z4780 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1861 108),Z5761,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2635 u52 52),(R Z6798 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z268,(R Z3895 u76 76),Z7549,Z268⟩,⟨Z1103,(R Z4973 u93 93),Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z6076,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2842 63),Z6893,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4247,(R (R Z7733 u28 28) u31 31),(R u65 Z424 65)⟩,⟨(R Z1367 u31 31),(R Z5264 u117 117),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6376,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3195 126),Z7054,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z669,Z4545,Z669,Z669⟩,⟨Z1706,(R Z5540 u93 93),Z1706,Z1706⟩,⟨(R u107 Z2434 107),Z6708,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3456,Z7210,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3780,(R Z7442 u52 52),Z35⟩,⟨Z917,(R Z4841 u76 76),Z917,Z917⟩,⟨(R Z1920 u117 117),(R Z5824 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2662,(R Z6821 u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z305 7),(R Z4006 u76 76),(R Z7592 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5007,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,Z6172,Z2052,Z2052⟩,⟨(R u57 Z2940 57),Z6925,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4350,(R Z7760 u28 28),(R u90 Z483 90)⟩,⟨(R u90 Z1424 90),(R Z5299 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2295,(R Z6456 u28 28),Z2295,Z2295⟩,⟨Z3318,Z7082,Z3318,Z3318⟩⟩,⟨⟨(R Z703 u94 94),Z4624,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1744,(R (R Z5573 u93 93) u117 117),Z1744,Z1744⟩,⟨(R u108 Z2486 108),(R (R Z6729 u52 52) u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3531,(R Z7250 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R Z7486 u52 52),(R u65 Z71 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4883 u76 76),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1953,(R Z5956 u68 68),Z1953,Z1953⟩,⟨Z2726,(R (R Z6843 u28 28) u68 68),Z2726,Z2726⟩⟩,⟨⟨(R u71 Z328 71),(R Z4068 u93 93),(R Z7634 u31 31),(R u71 Z328 71)⟩,⟨Z1182,Z5040,Z1182,Z1182⟩,⟨(R u57 Z2091 57),Z6244,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6966,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z551,(R (R Z4408 u93 93) u117 117),(R Z7810 u52 52),Z551⟩,⟨(R u96 Z1637 96),(R Z5450 u117 117),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2348,Z6524,Z2348,Z2348⟩,⟨Z3353,(R Z7130 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),Z4668,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1764,Z5670,Z1764,Z1764⟩,⟨(R u57 Z2516 57),(R Z6750 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3641,Z7278,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z163,Z3866,Z7516,Z163⟩,⟨(R (R Z1075 u93 93) u117 117),Z4932,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1975,(R Z6008 u68 68),Z1975,Z1975⟩,⟨(R u62 Z2792 62),(R Z6869 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4116,(R Z7690 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z5227 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2160 u44 44),Z6308,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7007 u31 31) u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z629,Z4494,Z629,Z629⟩,⟨(R u1 Z1663 1),Z5492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),(R Z6592 u31 31),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,Z7176,Z3422,Z3422⟩⟩,⟨⟨(R u96 Z794 96),(R Z4734 u76 76),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1819,Z5712,Z1819,Z1819⟩,⟨Z2587,(R Z6779 u68 68),Z2587,Z2587⟩,⟨Z3672,(R Z7322 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,Z7412,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z4809 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z5768,Z1876,Z1876⟩,⟨Z2644,(R Z6806 u68 68),Z2644,Z2644⟩⟩,⟨⟨Z288,Z3947,(R Z7566 u52 52),Z288⟩,⟨Z1109,Z4991,Z1109,Z1109⟩,⟨(R u71 Z2021 71),Z6100,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6905,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z436,Z4322,(R Z7741 u28 28),Z436⟩,⟨Z1373,Z5271,Z1373,Z1373⟩,⟨(R u107 Z2233 107),Z6404,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3202 126),Z7068,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z678,Z4558,Z678,Z678⟩,⟨Z1723,(R Z5546 u93 93),Z1723,Z1723⟩,⟨Z2454,(R Z6715 u68 68),Z2454,Z2454⟩,⟨Z3471,Z7220,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R (R Z7451 u28 28) u52 52),(R u1 Z39 1)⟩,⟨Z928,(R (R Z4845 u76 76) u117 117),Z928,Z928⟩,⟨Z1924,(R Z5833 u117 117),Z1924,Z1924⟩,⟨Z2694,(R (R Z6827 u52 52) u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z315 7),(R Z4026 u76 76),(R Z7602 u31 31),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5014,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2067,Z6188,Z2067,Z2067⟩,⟨(R u57 Z2947 57),Z6934,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4363,(R Z7769 u31 31),(R Z488 u76 76)⟩,⟨Z1464,(R Z5308 u117 117),Z1464,Z1464⟩,⟨Z2310,Z6472,Z2310,Z2310⟩,⟨Z3322,Z7092,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),(R Z4636 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,(R (R Z5582 u93 93) u117 117),Z1752,Z1752⟩,⟨(R u108 Z2491 108),(R Z6734 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3578,(R Z7258 u31 31),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3831,(R Z7492 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,(R Z4892 u76 76),Z1027,Z1027⟩,⟨Z1957,(R Z5964 u68 68),Z1957,Z1957⟩,⟨(R Z2743 u61 61),(R (R Z6849 u31 31) u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4092,(R Z7647 u28 28),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5049,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u121 Z2117 121),(R Z6256 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,(R Z6982 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4416 u93 93),Z7820,(R (R Z572 u28 28) u44 44)⟩,⟨(R u96 Z1641 96),Z5458,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u62 Z2358 62),(R Z6544 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,Z7145,Z3373,Z3373⟩⟩,⟨⟨Z758,(R Z4680 u117 117),Z758,Z758⟩,⟨(R Z1787 u43 43),Z5687,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2542 121),(R Z6756 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,Z7293,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R (R Z7522 u28 28) u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z4954,Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R (R Z6024 u52 52) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6876 u52 52) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4208,(R Z7696 u28 28),(R u71 Z368 71)⟩,⟨(R u90 Z1328 90),(R (R Z5231 u93 93) u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2166 108),Z6320,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7025 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),Z4506,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1675 1),(R Z5504 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2394 126),Z6628,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z7186 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z804 96),(R Z4743 u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5726,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2596,(R (R Z6784 u31 31) u68 68),Z2596,Z2596⟩,⟨Z3690,(R Z7333 u28 28),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R Z7355 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z4749 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,(R Z5734 u117 117),Z1847,Z1847⟩,⟨(R Z2607 u122 122),(R Z6790 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,(R (R Z7529 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1087,(R Z4962 u117 117),Z1087,Z1087⟩,⟨(R u7 Z1993 7),Z6048,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6886,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4224,Z7709,(R u1 Z392 1)⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,⟨(R Z2187 u122 122),Z6348,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3119 u122 122),(R Z7043 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z654,Z4526,Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z5526 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2409 63),Z6652,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3441,Z7197,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,Z7418,(R u65 Z28 65)⟩,⟨(R u90 Z895 90),(R (R Z4818 u76 76) u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1894,Z5777,Z1894,Z1894⟩,⟨Z2651,(R Z6813 u68 68),Z2651,Z2651⟩⟩,⟨⟨Z293,(R Z3982 u76 76),Z7581,Z293⟩,⟨(R Z1123 u94 94),Z4997,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u56 Z2038 56),Z6128,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6915 u52 52),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z462,Z4332,(R Z7747 u28 28),Z462⟩,⟨Z1384,Z5287,Z1384,Z1384⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6424,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7073 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z689,Z4568,Z689,Z689⟩,⟨Z1732,(R Z5561 u93 93),Z1732,Z1732⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6720 u68 68),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3503,(R Z7229 u31 31),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,Z7463,(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R Z4855 u76 76) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R Z5848 u117 117),Z1931,Z1931⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6836 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4036 u76 76) u117 117),Z7613,(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5029,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,Z6208,Z2078,Z2078⟩,⟨(R u121 Z2957 121),(R Z6944 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4390 u93 93),(R (R Z7785 u31 31) u52 52),(R Z515 u43 43)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5427 u93 93) u117 117),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2323,(R Z6493 u28 28),Z2323,Z2323⟩,⟨Z3333,Z7102,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z733 71),Z4652,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,Z5658,Z1757,Z1757⟩,⟨(R u108 Z2499 108),(R Z6740 u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3594,Z7266,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R Z7502 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z4923 u93 93),Z1046,Z1046⟩,⟨Z1966,(R Z5984 u68 68),Z1966,Z1966⟩,⟨(R u62 Z2780 62),(R Z6860 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4102,(R Z7659 u31 31),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z5215,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6276,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6993 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z606,Z4476,Z7834,Z606⟩,⟨(R u96 Z1652 96),Z5467,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u62 Z2367 62),(R (R Z6564 u28 28) u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3384,Z7155,Z3384,Z3384⟩⟩,⟨⟨(R Z779 u32 32),(R Z4696 u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1794,Z5696,Z1794,Z1794⟩,⟨Z2566,(R Z6764 u68 68),Z2566,Z2566⟩,⟨Z3658,(R Z7298 u31 31),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R Z7365 u31 31),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z4773 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1855 108),Z5741,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2612 u122 122),(R Z6795 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z264,Z3884,Z7541,Z264⟩,⟨Z1100,(R Z4969 u93 93),Z1100,Z1100⟩,⟨(R u71 Z2007 71),(R Z6064 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2837,Z6890,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z418 65),Z4235,(R Z7721 u52 52),(R u65 Z418 65)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5260,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6364 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 Z3192 62),Z7050,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z663,Z4534,Z663,Z663⟩,⟨(R u65 Z1701 65),(R Z5536 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2423 u43 43),Z6680,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,Z7204,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,Z7436,(R u65 Z32 65)⟩,⟨(R u90 Z908 90),(R (R Z4824 u76 76) u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1902,Z5817,Z1902,Z1902⟩,⟨Z2659,(R Z6818 u68 68),Z2659,Z2659⟩⟩,⟨⟨Z297,(R (R Z3994 u76 76) u93 93),(R Z7589 u28 28),Z297⟩,⟨(R Z1128 u94 94),Z5004,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u56 Z2047 56),Z6152,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6921,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),Z4344,(R (R Z7752 u28 28) u52 52),(R u90 Z472 90)⟩,⟨Z1391,Z5293,Z1391,Z1391⟩,⟨(R u108 Z2280 108),Z6445,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7077,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4582,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1740,(R Z5567 u93 93),Z1740,Z1740⟩,⟨Z2482,(R Z6725 u68 68),Z2482,Z2482⟩,⟨Z3521,Z7243,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3809,(R Z7472 u52 52),(R u65 Z68 65)⟩,⟨(R u20 Z973 20),(R Z4866 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1949,(R Z5864 u117 117),Z1949,Z1949⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6840 u28 28) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4056,(R Z7625 u52 52),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5036,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u120 120),Z6232,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2961 121),(R Z6957 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4402 u93 93),(R Z7801 u52 52),(R Z540 u76 76)⟩,⟨(R u96 Z1584 96),Z5446,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2345,Z6508,Z2345,Z2345⟩,⟨Z3341,Z7123,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),(R Z4660 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1761,Z5665,Z1761,Z1761⟩,⟨(R u57 Z2509 57),(R (R Z6746 u52 52) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,Z7273,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z159,Z3862,(R Z7512 u28 28),Z159⟩,⟨(R Z1072 u117 117),Z4929,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1972,(R Z6000 u68 68),Z1972,Z1972⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6866 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4108 u117 117),(R Z7685 u52 52),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5223 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2145,Z6296,Z2145,Z2145⟩,⟨(R u121 Z3048 121),(R (R Z6999 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z620,Z4488,(R Z7848 u52 52),Z620⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5486,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u126 Z2382 126),(R Z6576 u31 31),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3412,(R Z7170 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R Z784 u32 32),(R Z4713 u117 117),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u107 Z1808 107),Z5709,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2584 u52 52),(R (R Z6770 u31 31) u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3666,Z7309,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3750,Z7400,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z4782 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1867 u68 68),Z5762,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2640,(R Z6799 u68 68),Z2640,Z2640⟩⟩,⟨⟨Z269,Z3914,(R Z7550 u52 52),Z269⟩,⟨Z1105,(R Z4974 u93 93),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6080,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6895,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R (R Z7734 u28 28) u31 31),(R u65 Z427 65)⟩,⟨Z1369,Z5266,Z1369,Z1369⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6380,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3197 126),Z7055,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z670,Z4546,Z670,Z670⟩,⟨Z1712,(R Z5543 u93 93),Z1712,Z1712⟩,⟨(R u107 Z2438 107),(R Z6712 u52 52),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3458,(R Z7217 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,(R Z7445 u28 28),(R u1 Z36 1)⟩,⟨(R u20 Z919 20),(R Z4842 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1921 u117 117),Z5826,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2663,(R Z6822 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z308 7),(R Z4010 u76 76),(R Z7594 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R Z5008 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,Z6176,Z2057,Z2057⟩,⟨(R u57 Z2941 57),Z6926,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z484,(R Z4354 u117 117),(R (R Z7761 u28 28) u52 52),Z484⟩,⟨(R u96 Z1427 96),Z5301,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2299,(R Z6460 u31 31),Z2299,Z2299⟩,⟨Z3319,Z7084,Z3319,Z3319⟩⟩,⟨⟨(R Z704 u94 94),Z4630,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1746,(R Z5575 u93 93),Z1746,Z1746⟩,⟨(R u108 Z2487 108),(R Z6731 u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3534,(R Z7252 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3828,(R Z7488 u52 52),(R Z87 u68 68)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z4885 u76 76) u117 117),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1954,(R Z5957 u68 68),Z1954,Z1954⟩,⟨Z2735,(R (R Z6845 u28 28) u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),Z4074,(R Z7641 u52 52),(R u71 Z329 71)⟩,⟨(R u20 Z1183 20),(R Z5043 u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2093 57),Z6245,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6969 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z557,(R Z4413 u93 93),(R Z7815 u52 52),Z557⟩,⟨(R u96 Z1638 96),Z5452,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u62 Z2351 62),(R Z6528 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3355,(R Z7132 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),Z4674,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z5681,Z1765,Z1765⟩,⟨(R u57 Z2518 57),(R Z6751 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7281 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,Z3868,Z7517,Z194⟩,⟨Z1076,(R Z4933 u117 117),Z1076,Z1076⟩,⟨Z1976,(R Z6009 u68 68),Z1976,Z1976⟩,⟨(R u126 Z2815 126),(R Z6871 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4196,(R Z7691 u28 28),(R u71 Z362 71)⟩,⟨(R u90 Z1316 90),(R Z5228 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2161,(R Z6309 u28 28),Z2161,Z2161⟩,⟨Z3071,(R Z7014 u52 52),Z3071,Z3071⟩⟩,⟨⟨Z632,Z4495,Z632,Z632⟩,⟨(R u1 Z1666 1),(R Z5495 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2390 126),(R (R Z6596 u31 31) u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R Z7179 u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u96 Z798 96),(R Z4736 u76 76),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1822,(R Z5713 u117 117),Z1822,Z1822⟩,⟨Z2589,(R Z6780 u68 68),Z2589,Z2589⟩,⟨Z3675,Z7325,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3757,(R Z7413 u28 28),(R u65 Z24 65)⟩,⟨Z864,(R Z4811 u76 76),Z864,Z864⟩,⟨Z1879,Z5769,Z1879,Z1879⟩,⟨Z2645,(R (R Z6808 u28 28) u68 68),Z2645,Z2645⟩⟩,⟨⟨Z289,Z3955,Z7567,Z289⟩,⟨Z1114,Z4992,Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6104,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6906,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z440,Z4324,(R Z7742 u28 28),Z440⟩,⟨Z1375,Z5272,Z1375,Z1375⟩,⟨(R u107 Z2241 107),Z6408,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3207 126),Z7069,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z679,Z4560,Z679,Z679⟩,⟨Z1724,(R (R Z5547 u93 93) u117 117),Z1724,Z1724⟩,⟨Z2456,(R Z6716 u68 68),Z2456,Z2456⟩,⟨Z3472,Z7222,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R Z7452 u28 28),(R u1 Z40 1)⟩,⟨Z943,(R Z4847 u76 76),Z943,Z943⟩,⟨Z1925,(R Z5839 u117 117),Z1925,Z1925⟩,⟨Z2695,(R (R Z6829 u28 28) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z316 7),(R Z4030 u76 76),(R (R Z7603 u31 31) u52 52),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5015,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,Z6192,Z2069,Z2069⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6937 u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z493,Z4364,(R Z7771 u31 31),Z493⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5419 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2316 u61 61),Z6476,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3323,Z7096,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),Z4642,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,Z5653,Z1753,Z1753⟩,⟨(R u108 Z2493 108),(R Z6735 u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3579,(R Z7259 u31 31),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,Z7494,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R Z4894 u76 76) u117 117),Z1032,Z1032⟩,⟨Z1961,(R Z5968 u68 68),Z1961,Z1961⟩,⟨(R Z2744 u61 61),(R (R (R Z6854 u31 31) u52 52) u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4094,(R (R Z7650 u28 28) u52 52),(R u71 Z333 71)⟩,⟨(R u96 Z1210 96),(R Z5052 u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2119 121),(R Z6260 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6983 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z599,Z4470,(R Z7821 u52 52),Z599⟩,⟨(R u96 Z1642 96),Z5459,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u62 Z2360 62),(R Z6548 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,Z7146,Z3375,Z3375⟩⟩,⟨⟨Z762,Z4687,Z762,Z762⟩,⟨Z1788,Z5688,Z1788,Z1788⟩,⟨(R u121 Z2547 121),(R Z6757 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z7294,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,(R Z7523 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1080,Z4955,Z1080,Z1080⟩,⟨(R u7 Z1986 7),(R Z6028 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,(R Z6877 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),Z4210,(R Z7698 u31 31),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5233 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 Z2173 108),Z6324,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3107 108),(R Z7029 u52 52),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z650 u93 93),Z4508,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1677 1),(R Z5521 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2396,Z6632,Z2396,Z2396⟩,⟨Z3433,Z7189,Z3433,Z3433⟩⟩,⟨⟨(R Z806 u76 76),(R Z4744 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5728 u117 117),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2598,(R Z6785 u68 68),Z2598,Z2598⟩,⟨Z3691,(R Z7334 u31 31),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3712,(R Z7356 u28 28),(R u1 Z11 1)⟩,⟨(R u1 Z825 1),(R Z4769 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 Z1849 108),Z5736,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2608 u122 122),(R (R Z6791 u52 52) u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z247,Z3881,(R Z7530 u28 28),Z247⟩,⟨Z1088,Z4964,Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6052,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6887,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4226,(R Z7710 u52 52),(R u1 Z398 1)⟩,⟨Z1355,(R Z5254 u117 117),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6352,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7045,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z655,Z4528,Z655,Z655⟩,⟨(R u65 Z1695 65),(R (R Z5528 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2411 63),Z6656,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3443,Z7199,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,Z7420,(R u65 Z29 65)⟩,⟨Z897,(R (R Z4819 u76 76) u93 93),Z897,Z897⟩,⟨Z1895,(R Z5779 u117 117),Z1895,Z1895⟩,⟨Z2655,(R Z6815 u68 68),Z2655,Z2655⟩⟩,⟨⟨Z294,(R Z3984 u76 76),Z7583,Z294⟩,⟨(R Z1124 u94 94),(R Z4998 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2041,(R Z6132 u28 28),Z2041,Z2041⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6918,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z464 u26 26),Z4338,(R Z7748 u28 28),(R Z464 u26 26)⟩,⟨Z1388,(R Z5288 u117 117),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6428,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7074,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z691,Z4570,Z691,Z691⟩,⟨Z1734,(R (R Z5562 u93 93) u117 117),Z1734,Z1734⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6721 u28 28) u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3506,(R Z7238 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3805,Z7465,(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R Z4857 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,(R Z5853 u117 117),Z1937,Z1937⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6837 u52 52) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4042 u76 76),Z7615,(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5030,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u120 120),Z6212,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2958 121),Z6948,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4392 u93 93),(R (R Z7789 u31 31) u52 52),(R Z518 u43 43)⟩,⟨(R u62 Z1509 62),(R Z5429 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2336,(R Z6496 u28 28),Z2336,Z2336⟩,⟨Z3335,Z7104,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z736 71),Z4654,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1758,(R Z5659 u117 117),Z1758,Z1758⟩,⟨Z2500,(R Z6741 u68 68),Z2500,Z2500⟩,⟨Z3596,Z7267,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3859,(R Z7503 u31 31),(R u20 Z155 20)⟩,⟨Z1047,Z4925,Z1047,Z1047⟩,⟨Z1968,(R Z5988 u68 68),Z1968,Z1968⟩,⟨(R u62 Z2781 62),(R (R Z6861 u52 52) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4103,(R Z7665 u52 52),(R u7 Z338 7)⟩,⟨(R u57 Z1253 57),Z5217,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),Z6284,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z6994 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,Z4482,(R Z7835 u52 52),Z609⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5469 u117 117),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u62 Z2368 62),(R Z6565 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3385,(R Z7156 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z780,Z4702,Z780,Z780⟩,⟨(R u107 Z1799 107),(R Z5698 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2570,(R Z6765 u68 68),Z2570,Z2570⟩,⟨Z3661,Z7300,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R Z7367 u31 31),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4774 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,(R Z5743 u117 117),Z1856,Z1856⟩,⟨Z2613,(R (R Z6796 u28 28) u68 68),Z2613,Z2613⟩⟩,⟨⟨Z265,Z3885,(R Z7544 u52 52),Z265⟩,⟨Z1101,(R Z4971 u93 93),Z1101,Z1101⟩,⟨(R u71 Z2010 71),(R Z6068 u31 31),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2838,(R Z6891 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z421 65),(R Z4239 u117 117),(R Z7725 u52 52),(R u65 Z421 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5261,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6368 u31 31),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u62 Z3193 62),(R Z7051 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z664,Z4535,Z664,Z664⟩,⟨(R u65 Z1703 65),(R Z5537 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2428 107),Z6688,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3452,(R Z7205 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,Z7437,(R u65 Z33 65)⟩,⟨(R u90 Z910 90),(R Z4838 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1918 u117 117),(R Z5819 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2660,(R (R Z6819 u28 28) u68 68),Z2660,Z2660⟩⟩,⟨⟨Z298,(R (R Z3996 u76 76) u93 93),(R Z7590 u28 28),Z298⟩,⟨Z1129,Z5005,Z1129,Z1129⟩,⟨Z2048,Z6160,Z2048,Z2048⟩,⟨(R u57 Z2935 57),(R Z6922 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z473,Z4346,(R Z7754 u28 28),Z473⟩,⟨Z1392,(R Z5294 u117 117),Z1392,Z1392⟩,⟨(R u108 Z2285 108),Z6448,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7079,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4583,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1741,(R (R Z5568 u93 93) u117 117),Z1741,Z1741⟩,⟨Z2484,(R Z6726 u68 68),Z2484,Z2484⟩,⟨Z3527,(R (R Z7248 u28 28) u31 31),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R Z7477 u52 52),(R u65 Z69 65)⟩,⟨(R u20 Z976 20),(R (R Z4879 u76 76) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1951,Z5886,Z1951,Z1951⟩,⟨Z2723,(R (R Z6841 u28 28) u68 68),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z326 71),Z4062,(R Z7632 u52 52),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5037,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6959,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,(R Z4403 u93 93),(R Z7806 u52 52),Z547⟩,⟨(R u96 Z1585 96),Z5447,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2346,Z6512,Z2346,Z2346⟩,⟨Z3351,(R Z7126 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),Z4666,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,Z5666,Z1762,Z1762⟩,⟨(R u57 Z2512 57),(R Z6747 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,Z7275,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3863,(R Z7513 u31 31),(R u20 Z160 20)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4930,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1973,(R Z6004 u68 68),Z1973,Z1973⟩,⟨(R u62 Z2789 62),(R (R Z6867 u52 52) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4114,(R (R Z7688 u28 28) u31 31),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5224 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2157 u44 44),Z6300,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7000 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z621,Z4490,(R Z7852 u52 52),Z621⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5488,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u126 Z2384 126),(R Z6580 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,Z7173,Z3413,Z3413⟩⟩,⟨⟨(R u96 Z787 96),(R Z4715 u117 117),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1814,Z5710,Z1814,Z1814⟩,⟨Z2585,(R Z6772 u68 68),Z2585,Z2585⟩,⟨Z3670,(R Z7311 u31 31),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R Z7401 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z4801 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5764 u117 117),Z1871,Z1871⟩,⟨Z2642,(R Z6801 u68 68),Z2642,Z2642⟩⟩,⟨⟨Z270,Z3927,Z7558,Z270⟩,⟨Z1106,(R (R Z4975 u93 93) u117 117),Z1106,Z1106⟩,⟨(R u71 Z2018 71),Z6084,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6896,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4316 u93 93),(R (R Z7736 u28 28) u31 31),(R u65 Z430 65)⟩,⟨Z1370,Z5269,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6392,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3198 126),Z7056,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z675,Z4547,Z675,Z675⟩,⟨Z1715,(R Z5544 u93 93),Z1715,Z1715⟩,⟨(R u107 Z2440 107),(R Z6713 u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3469,(R Z7218 u31 31),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,(R Z7446 u28 28),(R u1 Z37 1)⟩,⟨(R u20 Z922 20),(R Z4843 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1922 u117 117),(R Z5828 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2664,(R Z6824 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z309 7),(R Z4018 u76 76),(R (R Z7595 u28 28) u52 52),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z5010,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6180,Z2058,Z2058⟩,⟨(R u57 Z2945 57),Z6932,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4356 u117 117),(R Z7762 u28 28),(R u90 Z485 90)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5303 u117 117),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2306,Z6464,Z2306,Z2306⟩,⟨Z3320,Z7088,Z3320,Z3320⟩⟩,⟨⟨Z705,Z4631,Z705,Z705⟩,⟨Z1749,(R (R Z5577 u93 93) u117 117),Z1749,Z1749⟩,⟨Z2488,(R Z6732 u68 68),Z2488,Z2488⟩,⟨Z3572,(R (R Z7255 u28 28) u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z7489,Z88⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z4887 u76 76),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1955,(R Z5960 u68 68),Z1955,Z1955⟩,⟨(R Z2740 u61 61),(R (R (R Z6846 u28 28) u52 52) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4080,(R Z7645 u28 28),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5045,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6248,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6971,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4414 u93 93),(R Z7817 u52 52),(R (R Z569 u28 28) u44 44)⟩,⟨(R u96 Z1639 96),Z5454,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u62 Z2354 62),Z6532,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,(R (R Z7135 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z751 71),Z4675,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,(R Z5683 u117 117),Z1768,Z1768⟩,⟨(R u121 Z2535 121),(R Z6753 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z7285 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,Z7519,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z4935,Z1077,Z1077⟩,⟨Z1977,(R Z6012 u68 68),Z1977,Z1977⟩,⟨(R u126 Z2816 126),(R (R Z6872 u52 52) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4200 u93 93),(R Z7692 u28 28),(R u71 Z363 71)⟩,⟨(R u90 Z1317 90),(R Z5229 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2162 u44 44),(R Z6312 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7017,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4498 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1672 1),Z5497,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),(R Z6600 u31 31),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,Z7180,Z3425,Z3425⟩⟩,⟨⟨Z799,(R Z4740 u76 76),Z799,Z799⟩,⟨Z1825,Z5715,Z1825,Z1825⟩,⟨Z2590,(R Z6782 u68 68),Z2590,Z2590⟩,⟨Z3677,(R Z7330 u52 52),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7414 u31 31),(R u65 Z25 65)⟩,⟨(R u20 Z868 20),(R (R Z4814 u76 76) u93 93),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1885,(R Z5770 u117 117),Z1885,Z1885⟩,⟨Z2646,(R (R Z6809 u31 31) u68 68),Z2646,Z2646⟩⟩,⟨⟨Z290,Z3967,(R Z7568 u28 28),Z290⟩,⟨Z1115,Z4994,Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z6108,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6907 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z447,Z4326,(R Z7743 u28 28),Z447⟩,⟨Z1376,(R Z5273 u117 117),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6412 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7070,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z680,Z4562,Z680,Z680⟩,⟨Z1726,(R Z5549 u93 93),Z1726,Z1726⟩,⟨Z2463,(R Z6717 u68 68),Z2463,Z2463⟩,⟨Z3475,Z7224,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R Z7454 u31 31),(R u1 Z41 1)⟩,⟨Z958,(R Z4849 u76 76),Z958,Z958⟩,⟨Z1926,Z5841,Z1926,Z1926⟩,⟨Z2700,(R Z6831 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4033 u76 76) u117 117),Z7605,(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5016,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R Z6196 u28 28),Z2071,Z2071⟩,⟨(R u121 Z2954 121),Z6939,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z496,(R Z4380 u93 93),(R Z7773 u31 31),Z496⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5420 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2318 u61 61),Z6484,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3324,(R Z7097 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z716 7),Z4643,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,Z5655,Z1754,Z1754⟩,⟨Z2495,(R Z6737 u68 68),Z2495,Z2495⟩,⟨Z3589,(R Z7262 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,Z7496,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R Z4896 u76 76),Z1038,Z1038⟩,⟨Z1962,(R Z5972 u68 68),Z1962,Z1962⟩,⟨Z2772,(R Z6856 u68 68),Z2772,Z2772⟩⟩,⟨⟨Z334,Z4096,(R Z7651 u28 28),Z334⟩,⟨(R u96 Z1222 96),(R Z5208 u93 93),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6264,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3020 57),Z6987,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z602,Z4471,(R Z7825 u52 52),Z602⟩,⟨(R u96 Z1649 96),(R Z5460 u117 117),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u62 Z2362 62),(R Z6549 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3376,Z7147,Z3376,Z3376⟩⟩,⟨⟨Z765,Z4688,Z765,Z765⟩,⟨(R Z1790 u43 43),(R Z5689 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2548 121),(R Z6759 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3653,Z7295,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,(R Z7524 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,Z4956,Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6032,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2826 56),(R (R Z6881 u52 52) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4212,(R (R Z7703 u31 31) u52 52),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5248,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2175 108),Z6328,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3114 108),Z7038,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z651 u93 93),Z4514,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1678 1),(R Z5522 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2401,Z6636,Z2401,Z2401⟩,⟨Z3434,Z7191,Z3434,Z3434⟩⟩,⟨⟨Z811,(R Z4745 u76 76),Z811,Z811⟩,⟨(R (R Z1844 u44 44) u52 52),Z5730,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2599,(R Z6786 u68 68),Z2599,Z2599⟩,⟨Z3696,(R Z7341 u52 52),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39153 ok39153)
