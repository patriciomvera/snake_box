import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s26062 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136355146424426) (lf 286725) (lf 286725)) (node (lf 128104447402149) (lf 1117015867118059604) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040845519) (lf 7010429357724455305228) (lf 16040845519) (lf 16040845519)) (lf 3187075)) (node (node (lf 1155085) (lf 123158188589152) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1130494775062216712) (lf 12819226795) (lf 12819226795)) (node (lf 135804116066455) (lf 7305793441184017317910) (lf 135804116066455) (lf 135804116066455)) (lf 3490121)) (node (node (lf 12013707411) (lf 954857685714108460) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078634) (lf 1130496975964553252) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15101272273) (lf 3187075)) (node (node (lf 2080595991) (lf 112163071672396) (lf 2080595991) (lf 2080595991)) (node (lf 5436383241) (lf 1130525566220091472) (lf 5436383241) (lf 5436383241)) (lf 131407344681134) (lf 1053944574500093959))) (node (node (node (lf 1204363) (lf 7822257242551085383708) (lf 1204363) (lf 1204363)) (node (lf 58827831861283) (lf 1008923970986836054) (lf 58827831861283) (lf 58827831861283)) (node (lf 1008921229322190992) (lf 6272586616372495335436) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326223)) (node (node (lf 139275) (lf 136353670299732) (lf 139275) (lf 139275)) (node (lf 106114751783081) (lf 1130500272888872972) (lf 106114751783081) (lf 106114751783081)) (node (lf 136903762043093) (lf 7231889378995314442276) (lf 136903762043093) (lf 136903762043093)) (lf 3490133)) (node (node (lf 116558702747794) (lf 1008900881242652716) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953575583) (lf 1130525563401519142) (lf 12953575583) (lf 12953575583)) (lf 65428391780391) (lf 954848888546885643)) (node (node (lf 15100797085) (lf 1053959973434638422) (lf 15100797085) (lf 15100797085)) (node (lf 129206509461699) (lf 8190984947447971807240) (lf 129206509461699) (lf 129206509461699)) (lf 974947) (lf 112159515000908))) (node (node (node (lf 10000343173) (lf 1117010365801742364) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350187) (lf 6845923418) (lf 33538393350187) (lf 33538393350187)) (node (lf 1531272257522515988) (lf 6493992585651732906004) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3211559)) (node (node (lf 1695883) (lf 11275124836) (lf 1695883) (lf 1695883)) (node (lf 3959840803) (lf 1130507970007253012) (lf 3959840803) (lf 3959840803)) (node (lf 15101305037) (lf 1071984267414585406) (lf 15101305037) (lf 15101305037)) (lf 3375461)) (node (node (lf 729109) (lf 1053947878404079674) (lf 729109) (lf 729109)) (node (lf 13624729795) (lf 1130514568956166192) (lf 13624729795) (lf 13624729795)) (lf 131407546245347) (lf 11275124747)) (node (node (lf 6644129827) (lf 16644571236) (lf 6644129827) (lf 6644129827)) (node (lf 114912724082829) (lf 8191047997842755108872) (lf 114912724082829) (lf 114912724082829)) (lf 2056403) (lf 136353804247126))) (node (node (node (lf 1368199) (lf 94569275097132) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 128649974825060) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 7969876226739257507860) (lf 48934106488855) (lf 48934106488855)) (lf 3309873)) (node (node (lf 1187981) (lf 8633913990591875072044) (lf 1187981) (lf 1187981)) (node (lf 104465551376534) (lf 1130525562327777302) (lf 104465551376534) (lf 104465551376534)) (lf 123160269340878) (lf 3244399)) (node (node (lf 837756402579759242) (lf 1008908577824047162) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 116561924366468) (lf 1130522266879852612) (lf 116561924366468) (lf 116561924366468)) (lf 1080994218401956012) (lf 94567328858156)) (node (node (lf 95119098552453) (lf 1008918473428697164) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449747535) (lf 7969885227341442498568) (lf 7449747535) (lf 7449747535)) (lf 136905708437720) (lf 9328967780)))) (node (node (node (node (lf 286739) (lf 136355549110384) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 136353669742676) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965261) (lf 7674512144379207122956) (lf 7583965261) (lf 7583965261)) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 16644571304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 1130514566271811592) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 7674737329858134196246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342667)) (node (node (lf 14161207443) (lf 1117009267363840044) (lf 14161207443) (lf 14161207443)) (node (lf 499771) (lf 1130514568150859812) (lf 499771) (lf 499771)) (lf 7181475939) (lf 3416479)) (node (node (lf 6375596055) (lf 963886881375436884) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061658411016) (lf 138004280311896) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 202317723713584) (lf 136351925231674))) (node (node (node (lf 1597587) (lf 8855274910680699322396) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 117654590095446) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 7969732107153134878732) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 253963) (lf 117659019296854) (lf 253963) (lf 253963)) (node (lf 132503030833321) (lf 1130517865075179532) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867454570708) (lf 8191246171619522560036) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3359067)) (node (node (lf 5838725143) (lf 136350985388076) (lf 5838725143) (lf 5838725143)) (node (lf 12953575601) (lf 1130507971483648042) (lf 12953575601) (lf 12953575601)) (lf 136905372803241) (lf 1053928081825431563)) (node (node (lf 15101075613) (lf 12885721178) (lf 15101075613) (lf 15101075613)) (node (lf 1053954476615417994) (lf 7305577260705321746440) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 811059) (lf 136353132675083))) (node (node (node (lf 11074117765) (lf 1053928081826037788) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 128649974825050) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510599237843) (lf 7674584206371291693076) (lf 121510599237843) (lf 121510599237843)) (lf 3326247)) (node (node (lf 1433759) (lf 131952670539878) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 1103500665894404116) (lf 12550824099) (lf 12550824099)) (node (lf 14832738461) (lf 8191327254005001420868) (lf 14832738461) (lf 14832738461)) (lf 3506533)) (node (node (lf 32437673631771) (lf 918836585276473402) (lf 32437673631771) (lf 32437673631771)) (node (lf 8338874188302428700867) (lf 1130534360165761072) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407411765419) (lf 16644374663)) (node (node (lf 15235063971) (lf 1080992566315188330) (lf 15235063971) (lf 15235063971)) (node (lf 130305886871693) (lf 7305649318299359805448) (lf 130305886871693) (lf 130305886871693)) (lf 1728691) (lf 128649974726667))) (node (node (node (lf 79174032212100) (lf 136350985945132) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 136355146186852) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 8191246162823429537812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473717)) (node (node (lf 11879456905) (lf 954868685662224428) (lf 11879456905) (lf 11879456905)) (node (lf 135252682260630) (lf 1130496975293464602) (lf 135252682260630) (lf 135252682260630)) (lf 122609909481630) (lf 3375473)) (node (node (lf 15944730714125) (lf 102261427306554) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583311200390) (lf 1130514570432561222) (lf 963883583311200390) (lf 963883583311200390)) (lf 7584211047) (lf 94564845453323)) (node (node (lf 94569074278532) (lf 1080976068271964236) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 7969930263337716285448) (lf 6375989319) (lf 6375989319)) (lf 2056429) (lf 131950724382820)))) (node (node (node (node (lf 1106053) (lf 6862963500321660567580) (lf 1106053) (lf 1106053)) (node (lf 792726454291169416) (lf 8855491114249139077204) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709085573325) (lf 8781316788803793485836) (lf 123709085573325) (lf 123709085573325)) (lf 3383707)) (node (node (lf 95118293049477) (lf 112161461141580) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369121227842879504) (lf 1130534357481406472) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6510288983) (lf 8191291199919214952470) (lf 6510288983) (lf 6510288983)) (lf 3490125)) (node (node (lf 237589) (lf 8634040091381441675308) (lf 237589) (lf 237589)) (node (lf 499741) (lf 1130496976098770982) (lf 499741) (lf 499741)) (lf 128658095751330) (lf 3539325)) (node (node (lf 1564831) (lf 116561118281812) (lf 1564831) (lf 1564831)) (node (lf 58829979639883) (lf 138004683096174) (lf 58829979639883) (lf 58829979639883)) (lf 132507191877809) (lf 12885721099))) (node (node (node (lf 872488965) (lf 105563586084892) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 136353803976790) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430150867) (lf 7231799298206673846292) (lf 14430150867) (lf 14430150867)) (lf 3277083)) (node (node (lf 81605370723245044590002182) (lf 11275124826) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607913) (lf 1130488178797658132) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232909905995) (lf 1044949473765752868) (lf 52232909905995) (lf 52232909905995)) (lf 3490139)) (node (node (lf 963857191810515078) (lf 8855491092258906521644) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5033730115) (lf 1130517867088445482) (lf 5033730115) (lf 5033730115)) (lf 136355549880488) (lf 94569275416620)) (node (node (lf 123158188507292) (lf 123158188032096) (lf 123158188507292) (lf 123158188507292)) (node (lf 44535388921869) (lf 8781316786604770230280) (lf 44535388921869) (lf 44535388921869)) (lf 2056437) (lf 1053958868151468043))) (node (node (node (lf 13221798021) (lf 1117024659453116444) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 136355146186842) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237781) (lf 7231871355800711905300) (lf 121510599237781) (lf 121510599237781)) (lf 3375405)) (node (node (lf 1187857) (lf 864793394579718188) (lf 1187857) (lf 1187857)) (node (lf 499733) (lf 1130493676490096662) (lf 499733) (lf 499733)) (node (lf 6510338139) (lf 1044957172628963398) (lf 6510338139) (lf 6510338139)) (lf 3424615)) (node (node (lf 85231410240267290920763402) (lf 1117009268303364154) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6778691653) (lf 1130517868430622782) (lf 6778691653) (lf 6778691653)) (lf 9224435015574619766954) (lf 105564660097068)) (node (node (lf 12013887651) (lf 954875278034370636) (lf 12013887651) (lf 12013887651)) (node (lf 8707800064226900869260) (lf 6494019600652427411464) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543) (lf 123154362843232))) (node (node (node (lf 106507) (lf 102265856491578) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 136355548889190) (lf 4228243495) (lf 4228243495)) (node (lf 119311441748119) (lf 8191327227616722354196) (lf 119311441748119) (lf 119311441748119)) (lf 3211583)) (node (node (lf 14027202705) (lf 105564659826732) (lf 14027202705) (lf 14027202705)) (node (lf 33539064422427) (lf 1130512368456482842) (lf 33539064422427) (lf 33539064422427)) (lf 193520556818520) (lf 3482023)) (node (node (lf 1279055281468375052) (lf 1053944574500454458) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 963883583311200390) (lf 138004280164422) (lf 963883583311200390) (lf 963883583311200390)) (lf 110620845065368920025317422) (lf 1080958476085461003)) (node (node (lf 10847144907794593103878) (lf 1117024662674341964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448519) (lf 1044953869933281288) (lf 14027448519) (lf 14027448519)) (lf 7986864223) (lf 128649974824971)))) (node (node (node (node (lf 1597573) (lf 8633850931400998748188) (lf 1597573) (lf 1597573)) (node (lf 1044931881915941000) (lf 117654590013526) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 123709085556881) (lf 7231799293808627335180) (lf 123709085556881) (lf 123709085556881)) (lf 3211535)) (node (node (lf 6346382602072256233604) (lf 1008922876038611028) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1369155862660497424) (lf 1130488178260787212) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6510288981) (lf 7969732114849716273178) (lf 6510288981) (lf 6510288981)) (lf 3375445)) (node (node (lf 117108525670547) (lf 94564845830188) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341791) (lf 1130512369261789222) (lf 4228341791) (lf 4228341791)) (lf 1603336999258325028) (lf 3473791)) (node (node (lf 12819095703) (lf 117660629811286) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385855918090) (lf 6493884492663606050824) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1085498367919587536) (lf 16644571275))) (node (node (node (lf 1409392645) (lf 954848889755303964) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 123152148201562) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430134419) (lf 8781325800401094754324) (lf 14430134419) (lf 14430134419)) (lf 3473693)) (node (node (lf 1433745) (lf 123156577419360) (lf 1433745) (lf 1433745)) (node (lf 8855301943827497320592) (lf 1103475377126588436) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1558297154224275482) (lf 1071984266072408106) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375457)) (node (node (lf 188425) (lf 105565599252538) (lf 188425) (lf 188425)) (node (lf 13356277955) (lf 1130534359763107882) (lf 13356277955) (lf 13356277955)) (lf 1630363545429098570) (lf 117659019599958)) (node (node (lf 2617548835) (lf 136354475802720) (lf 2617548835) (lf 2617548835)) (node (lf 12248998395249496195084) (lf 7674521149379438624776) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2023651) (lf 117656804606038))) (node (node (node (lf 319495) (lf 954857690277511212) (lf 319495) (lf 319495)) (node (lf 1062946280693907620) (lf 136354475065440) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406036) (lf 8781505944386189901844) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522861)) (node (node (lf 3288473609) (lf 837764094731173932) (lf 3288473609) (lf 3288473609)) (node (lf 12819259543) (lf 1130507970141470742) (lf 12819259543) (lf 12819259543)) (node (lf 6376087639) (lf 1044957173836922968) (lf 6376087639) (lf 6376087639)) (lf 3441003)) (node (node (lf 102815008792731) (lf 102261427224634) (lf 102815008792731) (lf 102815008792731)) (node (lf 116561924366530) (lf 1130534361105285182) (lf 116561924366530) (lf 116561924366530)) (lf 15906726061) (lf 954857684640038923)) (node (node (lf 6778298403) (lf 963882477154910284) (lf 6778298403) (lf 6778298403)) (node (lf 1695823) (lf 7674728314962298044424) (lf 1695823) (lf 1695823)) (lf 16712130775) (lf 1080987064931844192))) (node (node (node (lf 1155211) (lf 136351925469242) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 1130484879457419272) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 7969732112650693017622) (lf 119311441649815) (lf 119311441649815)) (lf 3227975)) (node (node (lf 3422773267) (lf 8265060173910305767468) (lf 3422773267) (lf 3422773267)) (node (lf 11584834534455804051482) (lf 1130525562596212762) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15101321433) (lf 3473779)) (node (node (lf 14832345237) (lf 1117021362931449914) (lf 14832345237) (lf 14832345237)) (node (lf 5973352519) (lf 1130525565817438282) (lf 5973352519) (lf 5973352519)) (lf 131957436268718) (lf 136350985707564)) (node (node (lf 11745435815) (lf 1053958868151517268) (lf 11745435815) (lf 11745435815)) (node (lf 14966972619) (lf 6051198665889813790732) (lf 14966972619) (lf 14966972619)) (lf 210014640652382) (lf 16644104294))))) (node (node (node (node (node (lf 286727) (lf 136355146186763) (lf 286727) (lf 286727)) (node (lf 97318121824393) (lf 116555078467668) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297862) (lf 7231790286609372577804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3195139)) (node (node (lf 42334217805837) (lf 12886278244) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 1130496974085505032) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571270) (lf 7453367393773962166294) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195211)) (node (node (lf 14161191059) (lf 954857685848326188) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078618) (lf 1130507971080994852) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1013431976714764496) (lf 3219847)) (node (node (lf 4228112411) (lf 112163071754316) (lf 4228112411) (lf 4228112411)) (node (lf 5973254153) (lf 138004280246352) (lf 5973254153) (lf 5973254153)) (lf 1974385) (lf 1053944574500093963))) (node (node (node (lf 1335435) (lf 837755299309240348) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1008923971121053782) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080978823360118928) (lf 7305604284502109274124) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3162391)) (node (node (lf 253969) (lf 117659019198550) (lf 253969) (lf 253969)) (node (lf 132504104607919) (lf 1130507969470382092) (lf 132504104607919) (lf 132504104607919)) (node (lf 136904298930391) (lf 7231916400593078714404) (lf 136904298930391) (lf 136904298930391)) (lf 3539285)) (node (node (lf 116558232961156) (lf 1117015864433705004) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325103) (lf 138004279902246) (lf 12819325103) (lf 12819325103)) (lf 61029808136231) (lf 954848892238331932)) (node (node (lf 15101075615) (lf 1080981571198910550) (lf 15101075615) (lf 15101075615)) (node (lf 927853687049044106) (lf 5534689829625983565832) (lf 927853687049044106) (lf 927853687049044106)) (lf 974931) (lf 1053954470104891403))) (node (node (node (lf 11074084997) (lf 1008892085149630492) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 128649974808666) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544182333624451366932) (lf 7010501419716539875348) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3227943)) (node (node (lf 1302663) (lf 128654135607396) (lf 1302663) (lf 1302663)) (node (lf 1532083) (lf 1130512368053829652) (lf 1532083) (lf 1532083)) (node (lf 15101304989) (lf 7674737355146901635140) (lf 15101304989) (lf 15101304989)) (lf 3391845)) (node (node (lf 729097) (lf 1080969476168351802) (lf 729097) (lf 729097)) (node (lf 14161600707) (lf 1130517867491098672) (lf 14161600707) (lf 14161600707)) (lf 130307900137643) (lf 128654135844970)) (node (node (lf 11208532131) (lf 128655746220134) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849541) (lf 6272631650169745866760) (lf 121509793849541) (lf 121509793849541)) (lf 2056371) (lf 6845841419))) (node (node (node (lf 1630343) (lf 94569275113516) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 131948912361572) (lf 3288719403) (lf 3288719403)) (node (lf 52232641470487) (lf 8191237155624174780436) (lf 52232641470487) (lf 52232641470487)) (lf 3375413)) (node (node (lf 11879456909) (lf 8855274919476792344620) (lf 11879456909) (lf 11879456909)) (node (lf 135252682358950) (lf 1130534358420930582) (lf 135252682358950) (lf 135252682358950)) (lf 123160269340830) (lf 3285391)) (node (node (lf 837755303000948874) (lf 1008908577958264890) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1630279) (lf 1130525565414785092) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 1008900880973791243)) (node (node (lf 774711505958748292) (lf 1008918473562914892) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5302214727) (lf 8191246156226359771144) (lf 5302214727) (lf 5302214727)) (lf 2056427) (lf 128649974808587)))) (node (node (node (node (lf 548883) (lf 774711505353801756) (lf 548883) (lf 548883)) (node (lf 128104984289445) (lf 1053958868151615572) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192781) (lf 7969660049559096819724) (lf 62128917192781) (lf 62128917192781)) (lf 3318163)) (node (node (lf 95117487743109) (lf 954875282463555660) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715651750) (lf 1130517864806744072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 7969885235038023893014) (lf 1777753) (lf 1777753)) (lf 3375437)) (node (node (lf 14161240211) (lf 963864884297777196) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 1130517866685792292) (lf 4094124077) (lf 4094124077)) (lf 7181492323) (lf 3441021)) (node (node (lf 6375858207) (lf 116561118183508) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 1130534362850115672) (lf 1663051) (lf 1663051)) (lf 202317723467824) (lf 116561118134279))) (node (node (node (lf 1597603) (lf 1116994972638724124) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 1053959967663226966) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 8191327223218675843084) (lf 5839167571) (lf 5839167571)) (lf 3293463)) (node (node (lf 253959) (lf 136353804517462) (lf 253959) (lf 253959)) (node (lf 106114751766673) (lf 1130525561656688652) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354006221012) (lf 7969903257133114802212) (lf 136354006221012) (lf 136354006221012)) (lf 3391835)) (node (node (lf 10256777031044682629126) (lf 1053936877919060012) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953567408) (lf 1130511270018580522) (lf 12953567408) (lf 12953567408)) (lf 16644964585) (lf 136349911965724)) (node (node (lf 15101075601) (lf 128655746220122) (lf 15101075601) (lf 15101075601)) (node (lf 1053955576127045770) (lf 7674512142180183867400) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 679987) (lf 116554944118795))) (node (node (node (lf 13221601413) (lf 1080949679992913948) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 131948912361562) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 7969732111551181389844) (lf 119311307530437) (lf 119311307530437)) (lf 3162411)) (node (node (lf 1695903) (lf 1080992564704575594) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 134705744871444) (lf 12550824083) (lf 12550824083)) (node (lf 1008927826794610844) (lf 7969930297422576746566) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3539301)) (node (node (lf 50029725442067) (lf 918836585410691130) (lf 50029725442067) (lf 50029725442067)) (node (lf 1613893) (lf 1130511271360757822) (lf 1613893) (lf 1613893)) (lf 9224444023324234498250) (lf 16644374667)) (node (node (lf 11476983971) (lf 136355146891370) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 7674584199774221926408) (lf 114912724033677) (lf 114912724033677)) (lf 9224480056518695862450) (lf 128652189450330))) (node (node (node (lf 756683911430455428) (lf 105565599891514) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154468903) (lf 136355548889188) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215052822) (lf 7674755343157132083220) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3506485)) (node (node (lf 14026940553) (lf 105564659728428) (lf 14026940553) (lf 14026940553)) (node (lf 1107989973884518550) (lf 1130500273828397082) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1843297) (lf 3408241)) (node (node (lf 1279038238836817932) (lf 1053944574500438074) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 113263053914246) (lf 1130517868967493702) (lf 113263053914246) (lf 113263053914246)) (lf 7584211023) (lf 94567328956460)) (node (node (lf 94569275629700) (lf 136353132871756) (lf 94569275629700) (lf 94569275629700)) (node (lf 7449731143) (lf 8191291192222633558024) (lf 7449731143) (lf 7449731143)) (lf 2056413) (lf 16643817483)))) (node (node (node (node (lf 1138821) (lf 7822194192156302082076) (lf 1138821) (lf 1138821)) (node (lf 1044931881915957412) (lf 1117021364676280404) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 132505178595533) (lf 6051207673089068548108) (lf 132505178595533) (lf 132505178595533)) (lf 3178765)) (node (node (lf 112710479093893) (lf 136353133428812) (lf 112710479093893) (lf 112710479093893)) (node (lf 1369155862660497452) (lf 1103463281961631756) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 6510288983) (lf 8191327228716233981974) (lf 6510288983) (lf 6510288983)) (lf 3539277)) (node (node (lf 5704491029) (lf 8855401020266358947884) (lf 5704491029) (lf 5704491029)) (node (lf 4094009373) (lf 1130500274633703462) (lf 4094009373) (lf 4094009373)) (lf 55531981545509) (lf 3359103)) (node (node (lf 1826975) (lf 1053958873923010644) (lf 1826975) (lf 1826975)) (node (lf 58829979607107) (lf 5460866824533992112136) (lf 58829979607107) (lf 58829979607107)) (lf 132507057856721) (lf 12885737483))) (node (node (node (lf 1409359877) (lf 1080969474155085852) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810658) (lf 8855491115348650704982) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14295916739) (lf 7305586274501646270484) (lf 14295916739) (lf 14295916739)) (lf 3326235)) (node (node (lf 1187979) (lf 128654135607386) (lf 1187979) (lf 1187979)) (node (lf 132503030800529) (lf 1130493676355878932) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232909840411) (lf 1044953871812329508) (lf 52232909840411) (lf 52232909840411)) (lf 3539291)) (node (node (lf 1543675913) (lf 1117021361991925804) (lf 1543675913) (lf 1543675913)) (node (lf 5033746499) (lf 1130522265135022122) (lf 5033746499) (lf 5033746499)) (lf 1925227) (lf 102265856811066)) (node (node (lf 123158188507280) (lf 123158188048480) (lf 123158188507280) (lf 123158188507280)) (node (lf 42336231399437) (lf 6051207670890045292552) (lf 42336231399437) (lf 42336231399437)) (lf 2007267) (lf 136353669611527))) (node (node (node (lf 7231862348606289805445) (lf 837764099965665324) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 123152148234336) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 6494019607249497178132) (lf 119311307415701) (lf 119311307415701)) (lf 3440941)) (node (node (lf 1140957193) (lf 7527109346167288709164) (lf 1140957193) (lf 1140957193)) (node (lf 303125) (lf 1130494776001740822) (lf 303125) (lf 303125)) (node (lf 53332690034719) (lf 8781650087062056714310) (lf 53332690034719) (lf 53332690034719)) (lf 3457383)) (node (node (lf 85232590831888008332066826) (lf 963872581550260282) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 1130522266477199422) (lf 55531042086981) (lf 55531042086981)) (lf 9224444022773874507946) (lf 105564659351563)) (node (node (lf 15235113123) (lf 8634031101774372962380) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898132620) (lf 8191147077034557440008) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974951) (lf 123152148201483))) (node (node (node (lf 221195) (lf 102265856507962) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 1117024664687607914) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881991) (lf 1044953870738587668) (lf 122610110881991) (lf 122610110881991)) (lf 3244351)) (node (node (lf 1204243) (lf 1053947877464555564) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 1130514567479771162) (lf 34638576050203) (lf 34638576050203)) (lf 193520556818512) (lf 3506545)) (node (node (lf 10537361557) (lf 1080966172667330618) (lf 10537361557) (lf 10537361557)) (node (lf 5436399685) (lf 1130534361642156102) (lf 5436399685) (lf 5436399685)) (lf 132507192090831) (lf 1080958477897957420)) (node (node (lf 1324114368627269638) (lf 963886875201421396) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14966989007) (lf 8781650052977196253192) (lf 14966989007) (lf 14966989007)) (lf 7986864191) (lf 128652189450342)))) (node (node (node (node (lf 1204359) (lf 8855211860285916020764) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1053959967663145046) (lf 1400875) (lf 1400875)) (node (lf 132505178579089) (lf 7453160222693544607756) (lf 132505178579089) (lf 132505178579089)) (lf 3244303)) (node (node (lf 7526974222789667537028) (lf 116559507652692) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369155862660481040) (lf 1130493675819008012) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 729173) (lf 8191237158922709663770) (lf 729173) (lf 729173)) (lf 3391829)) (node (node (lf 117108525670533) (lf 1053936877918961708) (lf 117108525670533) (lf 117108525670533)) (node (lf 1432179320012783646) (lf 1130514568285077542) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 1603336999258325028) (lf 3506559)) (node (node (lf 14966579351) (lf 1008923977160851542) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 7231754255613330292744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1085498367919587504) (lf 112156897542155))) (node (node (node (lf 2483134469) (lf 8634031075386093895708) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 1053965465221333082) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 963886882651390098) (lf 6051225691885624573972) (lf 963886882651390098) (lf 963886882651390098)) (lf 3490077)) (node (node (lf 1695889) (lf 123156577435744) (lf 1695889) (lf 1695889)) (node (lf 8855301943827497287824) (lf 1130496974890811412) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1558297154224209946) (lf 8191291214212866113584) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408225)) (node (node (lf 5972877321) (lf 1008911882130292794) (lf 5972877321) (lf 5972877321)) (node (lf 13624713411) (lf 1130507971886301232) (lf 13624713411) (lf 13624713411)) (lf 1630363545429098538) (lf 123156577706080)) (node (node (lf 2885984291) (lf 12885737572) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920104460) (lf 7969669054559328321544) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023635) (lf 1008923973335646294))) (node (node (node (lf 581639) (lf 963864889532268588) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 8855491120846208843872) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 7305793440084505690132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178801)) (node (node (lf 5435957257) (lf 8264979109117012951084) (lf 5435957257) (lf 5435957257)) (node (lf 12013854871) (lf 1130512368188047382) (lf 12013854871) (lf 12013854871)) (node (lf 6376087583) (lf 8781650096957661364312) (lf 6376087583) (lf 6376087583)) (lf 3457387)) (node (node (lf 102814874558611) (lf 1053944574500356154) (lf 102814874558611) (lf 102814874558611)) (node (lf 954875284410613892) (lf 1130512371275055172) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175177933) (lf 94564040146951)) (node (node (lf 6778363941) (lf 1053954470105006156) (lf 6778363941) (lf 6778363941)) (node (lf 5436465227) (lf 7969876220142187741192) (lf 5436465227) (lf 5436465227)) (lf 2040055) (lf 136354475335776))) (node (node (node (lf 1269899) (lf 116561118822484) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 1130485978969063432) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 8191102048734865047574) (lf 122609976631495) (lf 122609976631495)) (lf 3293511)) (node (node (lf 5570256915) (lf 1117004869317263404) (lf 5570256915) (lf 5570256915)) (node (lf 11584834534455803985946) (lf 138004279803930) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 15101321425) (lf 3506547)) (node (node (lf 14832345229) (lf 1117024661466382394) (lf 14832345229) (lf 14832345229)) (node (lf 5436399625) (lf 138004280197194) (lf 5436399625) (lf 5436399625)) (lf 1080995317913600174) (lf 105565598990343)) (node (node (lf 783718705347707014) (lf 136353669660756) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 16040714443) (lf 6124985642184786214924) (lf 16040714443) (lf 16040714443)) (lf 210014640652350) (lf 16643833867))))) (node (node (node (node (node (lf 286731) (lf 136355146457194) (lf 286731) (lf 286731)) (node (lf 128104984289447) (lf 1053958868151599188) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 7305577262904345001996) (lf 1712209) (lf 1712209)) (lf 3219847)) (node (node (lf 80999653353768227677749252) (lf 12886278246) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 1130500272620437512) (lf 12819226791) (lf 12819226791)) (node (lf 9076798002144061571222) (lf 7674728322658879438870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244363)) (node (node (lf 10403111059) (lf 8634031084182186917932) (lf 10403111059) (lf 10403111059)) (node (lf 1126004372998013082) (lf 1130511269615927332) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1859683) (lf 3375485)) (node (node (lf 6375596059) (lf 1053954475876499532) (lf 6375596059) (lf 6375596059)) (node (lf 5973352457) (lf 1130534362313244752) (lf 5973352457) (lf 5973352457)) (lf 62129856716849) (lf 1053944576715079738))) (node (node (node (lf 1597579) (lf 837755299443458076) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 8855446079352376918102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670224) (lf 7453178237092054122508) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3211543)) (node (node (lf 385041) (lf 1008923975550238806) (lf 385041) (lf 385041)) (node (lf 106114751766697) (lf 1130512367516958732) (lf 106114751766697) (lf 106114751766697)) (node (lf 136904298930389) (lf 8191147092427720228900) (lf 136904298930389) (lf 136904298930389)) (lf 3359063)) (node (node (lf 116558702747780) (lf 94564845912108) (lf 116558702747780) (lf 116558702747780)) (node (lf 12819325087) (lf 1130534359494672422) (lf 12819325087) (lf 12819325087)) (lf 13208400242012121219142) (lf 85768618082315)) (node (node (lf 12953297041) (lf 136353804714070) (lf 12953297041) (lf 12953297041)) (node (lf 8634004080183119200394) (lf 6051198663690790535176) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 974899) (lf 136353132675079))) (node (node (node (lf 13221568645) (lf 1080949679992897564) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898341) (lf 131948912345178) (lf 33538124898341) (lf 33538124898341)) (node (lf 1531270608053633044) (lf 7231862348601457147924) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260711)) (node (node (lf 1433735) (lf 16644374628) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 1130514567077117972) (lf 1466531) (lf 1466531)) (node (lf 14832804045) (lf 7969885260326791331908) (lf 14832804045) (lf 14832804045)) (lf 3424613)) (node (node (lf 1261056275651919880) (lf 136352328269882) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 15235342531) (lf 1130522265537675312) (lf 15235342531) (lf 15235342531)) (lf 131407411962059) (lf 128654135877738)) (node (node (lf 11476967587) (lf 131954281152614) (lf 11476967587) (lf 11476967587)) (node (lf 130305886871749) (lf 6493992579054663139336) (lf 130305886871749) (lf 130305886871749)) (lf 1859795) (lf 9328967770))) (node (node (node (lf 139273) (lf 1053936882079842348) (lf 139273) (lf 139273)) (node (lf 3288719399) (lf 16643833956) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 8781532965983954173972) (lf 52232641372183) (lf 52232641372183)) (lf 3391797)) (node (node (lf 14026940557) (lf 1116994973712465964) (lf 14026940557) (lf 14026940557)) (node (lf 135252682358934) (lf 1130493676758532122) (lf 135252682358934) (lf 135252682358934)) (lf 123160269275294) (lf 3309935)) (node (node (lf 837756402512576650) (lf 8855446063959214129210) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 6912925767) (lf 138004280148036) (lf 6912925767) (lf 6912925767)) (lf 62129856929895) (lf 94564711235595)) (node (node (lf 94569275629730) (lf 1117015866581188684) (lf 94569275629730) (lf 94569275629730)) (node (lf 6375989323) (lf 1044943974328483848) (lf 6375989323) (lf 6375989323)) (lf 2056379) (lf 128652189450340)))) (node (node (node (node (lf 548899) (lf 92369446535196) (lf 548899) (lf 548899)) (node (lf 128104447385737) (lf 1080980466318491732) (lf 128104447385737) (lf 128104447385737)) (node (lf 7584096337) (lf 8191020978444014092300) (lf 7584096337) (lf 7584096337)) (lf 3416479)) (node (node (lf 95118293082253) (lf 963882481718313036) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 1130525561388253192) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 8191246163922941165590) (lf 5973401685) (lf 5973401685)) (lf 3440973)) (node (node (lf 7748434236364146507923) (lf 8265105209906579554348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 1130525563267301412) (lf 4094124061) (lf 4094124061)) (lf 15772442819) (lf 3473789)) (node (node (lf 1302683) (lf 1008922877649223764) (lf 1302683) (lf 1302683)) (node (lf 50032947060803) (lf 138004280361054) (lf 50032947060803) (lf 50032947060803)) (lf 132507192074449) (lf 116561118134283))) (node (node (node (lf 7158066364012550996100) (lf 918839887569453084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 1080981565830103126) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107603027) (lf 1071984264059142156) (lf 6107603027) (lf 6107603027)) (lf 3408153)) (node (node (lf 385055) (lf 123156577386586) (lf 385055) (lf 385055)) (node (lf 132504104607917) (lf 1130534357749841932) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354476007638) (lf 7969930278730879074340) (lf 136354476007638) (lf 136354476007638)) (lf 3440987)) (node (node (lf 14429642899) (lf 1080958476085936172) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 1130512369530224682) (lf 1597507) (lf 1597507)) (lf 16108036264) (lf 94569274638343)) (node (node (lf 105563720745104) (lf 131954281152602) (lf 105563720745104) (lf 105563720745104)) (node (lf 1679437) (lf 7969660047360073564168) (lf 1679437) (lf 1679437)) (lf 1666396739890462770) (lf 116557561495636))) (node (node (node (lf 11074183301) (lf 136349911662620) (lf 11074183301) (lf 11074183301)) (node (lf 11068316684945203691532) (lf 16643833946) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311307530389) (lf 8191093040436098662420) (lf 119311307530389) (lf 119311307530389)) (lf 3195179)) (node (node (lf 1695919) (lf 136355146694762) (lf 1695919) (lf 1695919)) (node (lf 417829) (lf 1130534358286712852) (lf 417829) (lf 417829)) (node (lf 1826911) (lf 1044949476047454278) (lf 1826911) (lf 1826911)) (lf 3359079)) (node (node (lf 50031738724379) (lf 8855355991966666555450) (lf 50031738724379) (lf 50031738724379)) (node (lf 5704884293) (lf 1130512370872401982) (lf 5704884293) (lf 5704884293)) (lf 9224444023324234498218) (lf 837764098019508268)) (node (node (lf 12013854883) (lf 136355549544560) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132676) (lf 8191093033839028895752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2040053) (lf 123154362826848))) (node (node (node (lf 92368171745412) (lf 954865386858905658) (lf 92368171745412) (lf 92368171745412)) (node (lf 4228243499) (lf 1080992560946430054) (lf 4228243499) (lf 4228243499)) (node (lf 122610110882003) (lf 7969930269934786052116) (lf 122610110882003) (lf 122610110882003)) (lf 3522869)) (node (node (lf 1450129) (lf 1008911881190768684) (lf 1450129) (lf 1450129)) (node (lf 1531963) (lf 1130507970409906202) (lf 1531963) (lf 1531963)) (lf 53332690018385) (lf 3441009)) (node (node (lf 1279055281468424212) (lf 1080966172667314234) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 117661100425350) (lf 1130522267014070342) (lf 117661100425350) (lf 117661100425350)) (lf 7449960551) (lf 1053936877918584843)) (node (node (lf 1368103) (lf 1053954470105104460) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 1044949471886704648) (lf 7449862223) (lf 7449862223)) (lf 1941725) (lf 16644137060)))) (node (node (node (node (lf 1204357) (lf 774704904525938716) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 1117024663211212884) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353743) (lf 6272568601973985820684) (lf 132506252353743) (lf 132506252353743)) (lf 3195149)) (node (node (lf 112711552835717) (lf 963886879764824148) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914795126800) (lf 1130484879725854732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 729175) (lf 1044953870872805398) (lf 729175) (lf 729175)) (lf 3178833)) (node (node (lf 696341) (lf 1117010366875484204) (lf 696341) (lf 696341)) (node (lf 1564735) (lf 1130507971215212582) (lf 1564735) (lf 1564735)) (lf 195719848542276) (lf 3383707)) (node (node (lf 10671579287) (lf 1080980471687282772) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 6051162634893771505672) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507057856689) (lf 128655746220043))) (node (node (node (lf 2483101701) (lf 136352328024092) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 1117021364810498134) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 7674521155976508391444) (lf 14295916691) (lf 14295916691)) (lf 3375389)) (node (node (lf 1187975) (lf 131952670539866) (lf 1187975) (lf 1187975)) (node (lf 132504104607889) (lf 1103473178103300116) (lf 132504104607889) (lf 132504104607889)) (node (lf 50033349713947) (lf 1071984265669754916) (lf 50033349713947) (lf 50033349713947)) (lf 3211615)) (node (node (lf 188437) (lf 1117024660526858284) (lf 188437) (lf 188437)) (node (lf 5570650179) (lf 1130525563669954602) (lf 5570650179) (lf 5570650179)) (lf 61030076604459) (lf 12886278283)) (node (node (lf 123158188490896) (lf 1053965470992777312) (lf 123158188490896) (lf 123158188490896)) (node (lf 44535388872717) (lf 7231799291609604079624) (lf 44535388872717) (lf 44535388872717)) (lf 2007251) (lf 136353669611531))) (node (node (node (lf 73735) (lf 105564660367404) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 1080987063388242016) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330671253) (lf 7231916391796985692180) (lf 121510330671253) (lf 121510330671253)) (lf 3457325)) (node (node (lf 3288473613) (lf 7822257251347178405932) (lf 3288473613) (lf 3288473613)) (node (lf 1387141673934684180) (lf 1130496975025029142) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 6510338135) (lf 1044953874765119568) (lf 6510338135) (lf 6510338135)) (lf 3359083)) (node (node (lf 85232590957989897477251082) (lf 1117010367815008314) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289283) (lf 1130525565012131902) (lf 117111747289283) (lf 117111747289283)) (lf 16175177963) (lf 105564660129836)) (node (node (lf 8338730055520019054755) (lf 8855392030659290234956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854107422429315212) (lf 7305793433487435923464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974935) (lf 123154631278688))) (node (node (node (lf 352267) (lf 1053944578661236794) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1130480481410842632) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881943) (lf 6272631657866327261206) (lf 122610110881943) (lf 122610110881943)) (lf 3350935)) (node (node (lf 1812111379) (lf 1080969475228827692) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 1130517866014703642) (lf 32439015923739) (lf 32439015923739)) (lf 193520556769360) (lf 3359091)) (node (node (lf 10537361549) (lf 136351924928570) (lf 10537361549) (lf 10537361549)) (node (lf 5973270597) (lf 1130517869235929162) (lf 5973270597) (lf 5973270597)) (lf 132507192090799) (lf 136350985674796)) (node (node (lf 10847144907794593103878) (lf 963886875335639124) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 5534689831825006821388) (lf 16040730831) (lf 16040730831)) (lf 7986733119) (lf 131948912361483)))) (node (node (node (node (lf 1335431) (lf 1116987276057215004) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 1080981565830021206) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353681) (lf 7674521151578461880332) (lf 132506252353681) (lf 132506252353681)) (lf 3260687)) (node (node (lf 7527046280383705464964) (lf 116559507669076) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524526761) (lf 1130494775330652172) (lf 97318524526761) (lf 97318524526761)) (node (lf 794713) (lf 8191246166121964421146) (lf 794713) (lf 794713)) (lf 3424597)) (node (node (lf 85771907383428) (lf 1080958476085837868) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575611) (lf 1130517866820010022) (lf 12953575611) (lf 12953575611)) (lf 195719848296484) (lf 774704900767711243)) (node (node (lf 14966841503) (lf 117660629893206) (lf 14966841503) (lf 14966841503)) (node (lf 129206509478091) (lf 7453115184498247565320) (lf 129206509478091) (lf 129206509478091)) (lf 1085498367919390896) (lf 112159514984524))) (node (node (node (lf 4630618117) (lf 8855392004271011168284) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1080987063388209242) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 7231817312605183361044) (lf 1744981) (lf 1744981)) (lf 3522845)) (node (node (lf 1302667) (lf 1053965469382164576) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 1103478675661520916) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 8191327243009885143088) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490145)) (node (node (lf 729111) (lf 105565599334458) (lf 729111) (lf 729111)) (node (lf 14161584323) (lf 1130511270421233712) (lf 14161584323) (lf 14161584323)) (lf 1630363545428901930) (lf 123156577738848)) (node (node (lf 2886000675) (lf 128655746220132) (lf 2886000675) (lf 2886000675)) (node (lf 1495237412451287052) (lf 8191029983444245594120) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023603) (lf 117657073123414))) (node (node (node (lf 1122439) (lf 94569275015212) (lf 1122439) (lf 1122439)) (node (lf 1062944631225090188) (lf 1117021365481586784) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 7453367392674450538516) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211569)) (node (node (lf 5436219409) (lf 837764095402262572) (lf 5436219409) (lf 5436219409)) (node (lf 12819161239) (lf 1130514567211335702) (lf 12819161239) (lf 12819161239)) (node (lf 6376054815) (lf 1071984269159415896) (lf 6376054815) (lf 6376054815)) (lf 3506539)) (node (node (lf 6862900449933387776138) (lf 1080966172667232314) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 112163408068740) (lf 1130514570298343492) (lf 112163408068740) (lf 112163408068740)) (lf 16175177901) (lf 94567060422700)) (node (node (lf 6778298373) (lf 1080976068271882316) (lf 6778298373) (lf 6778298373)) (node (lf 5436465223) (lf 8191237149027105013768) (lf 5436465223) (lf 5436465223)) (lf 2023639) (lf 136354475368544))) (node (node (node (lf 1400971) (lf 117660630450262) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 1130488177992351752) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 6494019608349008805910) (lf 122609976533143) (lf 122609976533143)) (lf 3342663)) (node (node (lf 10134659219) (lf 7896161321232462676012) (lf 10134659219) (lf 10134659219)) (node (lf 11584825526706189451290) (lf 1130534358689366042) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15101305049) (lf 3252619)) (node (node (lf 990878240020267148) (lf 954875284074168396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973270537) (lf 1130534361910591562) (lf 5973270537) (lf 5973270537)) (lf 1080995317913600174) (lf 105565598990347)) (node (node (lf 97318121824421) (lf 1008922871475208276) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 6272559594774731063308) (lf 14966972615) (lf 14966972615)) (lf 210014640521278) (lf 1080992560946429963))))) (node (node (node (node (node (lf 548875) (lf 136355549077616) (lf 548875) (lf 548875)) (node (lf 128104447402121) (lf 1080980466318475348) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223437) (lf 7453151215494289850380) (lf 6510223437) (lf 6510223437)) (lf 3227907)) (node (node (lf 81000833945388945089052676) (lf 128655746728042) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 1130507969201946632) (lf 16040452263) (lf 16040452263)) (node (lf 9076770979996205891734) (lf 8191237156723686408214) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293515)) (node (node (lf 12013723795) (lf 8855392013067104190508) (lf 12013723795) (lf 12013723795)) (node (lf 1126002723126591642) (lf 1130512369127571492) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 6913040483) (lf 3391869)) (node (node (lf 4228112407) (lf 136353133625420) (lf 4228112407) (lf 4228112407)) (node (lf 1477229061658427460) (lf 1103503968992739416) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 202317723713616) (lf 136351925198906))) (node (node (node (lf 1335443) (lf 8633913981795782049820) (lf 1335443) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 1117015867252277334) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1080987069898653840) (lf 7231862344203410636812) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3227927)) (node (node (lf 647185) (lf 117659019280470) (lf 647185) (lf 647185)) (node (lf 97318390276241) (lf 1130514566540247052) (lf 97318390276241) (lf 97318390276241)) (node (lf 123159866687700) (lf 8191237164420267802660) (lf 123159866687700) (lf 123159866687700)) (lf 3490135)) (node (node (lf 1237015) (lf 1080958476085919788) (lf 1237015) (lf 1237015)) (node (lf 864796144299262110) (lf 1130500274902138922) (lf 864796144299262110) (lf 864796144299262110)) (lf 13208400242012121219110) (lf 85768752300043)) (node (node (lf 15100780689) (lf 123158187999322) (lf 15100780689) (lf 15100780689)) (node (lf 1053955576194228362) (lf 7231790284410349322248) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 811091) (lf 136353133158476))) (node (node (node (lf 10000375941) (lf 136349911646236) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 16643817562) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522401300) (lf 7305649324896429572116) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3309863)) (node (node (lf 1695879) (lf 128654135607398) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 1130517865612050452) (lf 1466515) (lf 1466515)) (node (lf 14832803997) (lf 7969930296323065118788) (lf 14832803997) (lf 14832803997)) (lf 3457381)) (node (node (lf 1269787) (lf 7822338323837052616762) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1130525564072607792) (lf 15235375299) (lf 15235375299)) (lf 131407411962027) (lf 131952670761072)) (node (node (lf 12013838499) (lf 16644571238) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 7231862342004387381256) (lf 112713566560397) (lf 112713566560397)) (lf 1859763) (lf 128649974726663))) (node (node (node (lf 756683911430455428) (lf 1080958479844114476) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228259887) (lf 1080992560946430052) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 7674737328758622568468) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424565)) (node (node (lf 1187977) (lf 918839888643194924) (lf 1187977) (lf 1187977)) (node (lf 135251876954262) (lf 1130494776270176282) (lf 135251876954262) (lf 135251876954262)) (lf 1008928926440472734) (lf 3342703)) (node (node (lf 1286173) (lf 1117015865373229114) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 1130534361507938372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584211051) (lf 94567328940076)) (node (node (lf 92370051022980) (lf 112157031956556) (lf 92370051022980) (lf 92370051022980)) (node (lf 7449731147) (lf 7674755336560062316552) (lf 7449731147) (lf 7449731147)) (lf 3113020) (lf 131948912345099)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136350717411356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289417) (lf 136353669759060) (lf 128104984289417) (lf 128104984289417)) (node (lf 101553901350691461298487312) (lf 1044916486805815308) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3482023)) (node (node (lf 112711552868493) (lf 1008918477992099916) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695672337) (lf 138004279656456) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973401685) (lf 7674755344256643710998) (lf 5973401685) (lf 5973401685)) (lf 3457357)) (node (node (lf 1220629) (lf 963864884968865836) (lf 1220629) (lf 1220629)) (node (lf 499757) (lf 1130534359360454692) (lf 499757) (lf 499757)) (lf 15772442787) (lf 3506557)) (node (node (lf 1302679) (lf 116561118265428) (lf 1302679) (lf 1302679)) (node (lf 58829979623499) (lf 1130534363252768862) (lf 58829979623499) (lf 58829979623499)) (lf 132507192074417) (lf 12885639179))) (node (node (node (lf 1089541) (lf 105563586068508) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 136353803960406) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107619411) (lf 6051207677487115059220) (lf 6107619411) (lf 6107619411)) (lf 3195163)) (node (node (lf 647199) (lf 11275108442) (lf 647199) (lf 647199)) (node (lf 106114751733905) (lf 1130485979774369812) (lf 106114751733905) (lf 106114751733905)) (node (lf 136354476007636) (lf 8191291207615796346916) (lf 136354476007636) (lf 136354476007636)) (lf 3473755)) (node (node (lf 14429708439) (lf 136350985404460) (lf 14429708439) (lf 14429708439)) (node (lf 4765294659) (lf 1130514568553513002) (lf 4765294659) (lf 4765294659)) (lf 16644907176) (lf 94569274638347)) (node (node (lf 123155906789520) (lf 16644571226) (lf 123155906789520) (lf 123155906789520)) (node (lf 44535388921925) (lf 8191020976244990836744) (lf 44535388921925) (lf 44535388921925)) (lf 2023669) (lf 116555078336523))) (node (node (node (lf 13221666949) (lf 1117021360918183964) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 1080992560946430042) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 8781388850795878055956) (lf 121510599237829) (lf 121510599237829)) (lf 3244331)) (node (node (lf 7600842271574581133446) (lf 136355549347952) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 499749) (lf 1130488178931875862) (lf 499749) (lf 499749)) (node (lf 53332690034775) (lf 1044953874094030918) (lf 53332690034775) (lf 53332690034775)) (lf 3408231)) (node (node (lf 50031738740763) (lf 1117004870256787514) (lf 50031738740763) (lf 50031738740763)) (node (lf 6778626117) (lf 1130514569895690302) (lf 6778626117) (lf 6778626117)) (lf 9224444023324234301610) (lf 105564659351559)) (node (node (lf 15235080355) (lf 954875277900152908) (lf 15235080355) (lf 15235080355)) (node (lf 8117504253868195217548) (lf 1044925282630533128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007253) (lf 123152013983755))) (node (node (node (lf 92368641532038) (lf 1008908582387449914) (lf 92368641532038) (lf 92368641532038)) (node (lf 7449468971) (lf 136355146186854) (lf 7449468971) (lf 7449468971)) (node (lf 119311441748167) (lf 8191291198819703324692) (lf 119311441748167) (lf 119311441748167)) (lf 3359035)) (node (node (lf 1712273) (lf 105564659810348) (lf 1712273) (lf 1712273)) (node (lf 34638710399019) (lf 1130511268944838682) (lf 34638710399019) (lf 34638710399019)) (lf 1585320401457315920) (lf 3457393)) (node (node (lf 1279055281468424204) (lf 136351924912186) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 117661570228358) (lf 1130525565549002822) (lf 117661570228358) (lf 117661570228358)) (lf 7449960527) (lf 1053936880133685292)) (node (node (lf 1324083581831888902) (lf 136353132888140) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14027448523) (lf 8191327221019652587528) (lf 14027448523) (lf 14027448523)) (lf 137455329968348) (lf 128649974824967)))) (node (node (node (node (lf 1335429) (lf 774704904660156444) (lf 1335429) (lf 1335429)) (node (lf 1044931881915957384) (lf 117654455795798) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132506252353741) (lf 6493929530858903093260) (lf 132506252353741) (lf 132506252353741)) (lf 3162383)) (node (node (lf 112711552966797) (lf 116559507570772) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 1130485979237498892) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510288981) (lf 8781650060673777647638) (lf 6510288981) (lf 6510288981)) (lf 3342673)) (node (node (lf 5704491029) (lf 94564711612460) (lf 5704491029) (lf 5704491029)) (node (lf 4228341807) (lf 1130511269750145062) (lf 4228341807) (lf 4228341807)) (lf 195719848542244) (lf 3408255)) (node (node (lf 12819095707) (lf 136353670496340) (lf 12819095707) (lf 12819095707)) (node (lf 99740291179273090748661770) (lf 6272523563778688778248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132506789224625) (lf 16644571271))) (node (node (node (lf 4630585349) (lf 954848889621086236) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 123152013983834) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14430134467) (lf 7969669061156398088212) (lf 14430134467) (lf 14430134467)) (lf 3440925)) (node (node (lf 1302673) (lf 16644374618) (lf 1302673) (lf 1302673)) (node (lf 7084346957107568115856) (lf 1130494775867523092) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1558297154224275530) (lf 8191291210914331230250) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3318163)) (node (node (lf 5972877333) (lf 954868686601748538) (lf 5972877333) (lf 5972877333)) (node (lf 6644392003) (lf 138004279935018) (lf 6644392003) (lf 6644392003)) (lf 58830516477995) (lf 116559507972180)) (node (node (lf 1335331) (lf 1080987068757049440) (lf 1335331) (lf 1335331)) (node (lf 1495239061920104516) (lf 7305586267904576503816) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2056439) (lf 136353670062164))) (node (node (node (lf 188423) (lf 918828893258481708) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 136354475049056) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406084) (lf 8781442893991406600212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3506477)) (node (node (lf 5435957261) (lf 7896044227642150830124) (lf 5435957261) (lf 5435957261)) (node (lf 12819259559) (lf 1130500273559961622) (lf 12819259559) (lf 12819259559)) (node (lf 6510338079) (lf 1071984268622544976) (lf 6510338079) (lf 6510338079)) (lf 3391851)) (node (node (lf 85232590957989897410068490) (lf 102261293006906) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289221) (lf 138004280098878) (lf 117111747289221) (lf 117111747289221)) (lf 15906726093) (lf 918828887084204043)) (node (node (lf 1351717) (lf 1117009269511323724) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898083468) (lf 7453367386077380771848) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986798679) (lf 1053965465221333003))) (node (node (node (lf 614411) (lf 1080966176425508922) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 1103463281693196296) (lf 11879702699) (lf 11879702699)) (node (lf 135804250415303) (lf 6493992586751244533782) (lf 135804250415303) (lf 135804250415303)) (lf 3547567)) (node (node (lf 1812127763) (lf 136352328155180) (lf 1812127763) (lf 1812127763)) (node (lf 11584834534455804051498) (lf 1130522264061280282) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123710025179345) (lf 3391859)) (node (node (lf 10537312397) (lf 8855491099955487916090) (lf 10537312397) (lf 10537312397)) (node (lf 4765294601) (lf 1130522267282505802) (lf 4765294601) (lf 4765294601)) (lf 131957436268750) (lf 136350984929291)) (node (node (lf 11342766243) (lf 1117010369559838804) (lf 11342766243) (lf 11342766243)) (node (lf 13893198023) (lf 5682263784414951669772) (lf 13893198023) (lf 13893198023)) (lf 7449862207) (lf 131950724382822)))) (node (node (node (node (lf 1597575) (lf 864793393505976348) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 136353803878486) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080987069898670284) (lf 8191029985643268849676) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3293455)) (node (node (lf 7527046286980976582794) (lf 1053958872312397908) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 1130496974353940492) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622509781) (lf 1071984264998666266) (lf 123709622509781) (lf 123709622509781)) (lf 3473749)) (node (node (lf 954848892909928580) (lf 136350985306156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575599) (lf 1130522264866586662) (lf 12953575599) (lf 12953575599)) (lf 65428391780423) (lf 954848891969896476)) (node (node (lf 12953313437) (lf 117660629909590) (lf 12953313437) (lf 12953313437)) (node (lf 129206375243971) (lf 7674476113383164837896) (lf 129206375243971) (lf 129206375243971)) (lf 1085497268139327664) (lf 112157031759883))) (node (node (node (lf 9463472261) (lf 1117009266290098204) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 136354475016282) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522516036) (lf 6272631656766815633428) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162407)) (node (node (lf 1433739) (lf 136354475606112) (lf 1433739) (lf 1433739)) (node (lf 483379) (lf 1130500273425743892) (lf 483379) (lf 483379)) (node (lf 15101305045) (lf 1044953872617635888) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 172041) (lf 105565599350842) (lf 172041) (lf 172041)) (node (lf 15235326147) (lf 1130512369932877872) (lf 15235326147) (lf 15235326147)) (lf 1630361895557480490) (lf 11275427940)) (node (node (lf 3422904355) (lf 131954281152612) (lf 3422904355) (lf 3422904355)) (node (lf 114912724082885) (lf 1044917586049024008) (lf 114912724082885) (lf 114912724082885)) (lf 2056419) (lf 117654589980683))) (node (node (node (lf 1237127) (lf 1008900885806055468) (lf 1237127) (lf 1237127)) (node (lf 1062946280693858444) (lf 1117024664016519264) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 7674728321559367811092) (lf 1761367) (lf 1761367)) (lf 3244337)) (node (node (lf 9731940489) (lf 837764095536480300) (lf 9731940489) (lf 9731940489)) (node (lf 16577454231) (lf 1130517865746268182) (lf 16577454231) (lf 16577454231)) (lf 105784551419033653416149022) (lf 3211631)) (node (node (lf 711654513434574986) (lf 136351924830266) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 116561454579844) (lf 1130517868833275972) (lf 116561454579844) (lf 116561454579844)) (lf 15906480301) (lf 94564040146955)) (node (node (lf 95119098552483) (lf 136353132789836) (lf 95119098552483) (lf 95119098552483)) (node (lf 6376005711) (lf 7674737322161552801800) (lf 6376005711) (lf 6376005711)) (lf 136905708437736) (lf 6845923339))) (node (node (node (lf 1663115) (lf 12886278234) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 1130493675550572552) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068439) (lf 8191147084731138834454) (lf 135804653068439) (lf 135804653068439)) (lf 3408201)) (node (node (lf 10403094675) (lf 8265096202707324796972) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 1130494776941264932) (lf 105015911211163) (lf 105015911211163)) (lf 15101305041) (lf 3449251)) (node (node (lf 1302559) (lf 963882483328925772) (lf 1302559) (lf 1302559)) (node (lf 5973352517) (lf 1130522267685158992) (lf 5973352517) (lf 5973352517)) (lf 131957436039342) (lf 102263910252602)) (node (node (lf 92919941079177) (lf 8855446078252865290324) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714439) (lf 6493920523659648335884) (lf 16040714439) (lf 16040714439)) (lf 210014103650366) (lf 1080992562758418538))))))
set_option maxRecDepth 524288 in
private def p26062 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2066058862f0ec31c0c30c475d8322179413d875b86520c9a397c90d0c3d18ae2f2862380f6058210fc5c30b6e017c03082e68153065c6b6402f805e064447580a90c4a188c59c40a995c60c7c3128b390bca00bc46c85e31236087c3ae87610eb602a403a85c10b6e0ca45a48d79170a33ec0778b8f019e0fc45b9848908ca242a017c625005e2ce2312c5e50bc6077603e8d82805f0774017862385ba2c9402c81bd04d607bc31f86010cb60ca45a4829101a2017c5a480d501b22ab45488611807e01a2119c3c1074d077601781910152245c2f285e3062a0c9c16e80bf019a098413d8281164a35fc5a48b3900b206f40f78afd00ea190432186050c12193430d82250a1207745c78d75096602c45be80dd01aa0e9c5c283c11559077659280591b2602c467d80dd170900be0c880a90bca2b8c3088b8f005e0c9c066828109d22ce422f862b01e603dc6b8402f8c222e3c5718057015200bc130827b05022d2459c80751af2076667d8b84805f18445c78ae303221cbc05489170bca178c2e185b705ce01840fb82331672360457e80f703ba00bc19681d916fa01fc68b41d98bc60e4c3b78818805f189430286030c46180430980f700ea015c0ec802f001e06ec587804d009207fc5668aad1522034c0b4808483bb015c095845f027a361427041d980ae1894302860303d2077458781d9001d07760f481dd161d206657e85e50bc60e4c19988e116e605341fe8819034a033a6c0c5e500f6059407f8135159918460c885e50c2212cc57e807b02ca005401380ff159a07a41698b0e8c57015c2f2832704c20a140958b250c5606f4486c1ef11af182c323461189a213642668191122e17942f185c10b6e2df403f8d271b1a122459c890d11ae244428485390daa18443828d8115fa05840b28029075603340d483269b030bc42f3472f8bc617042db885d1b021cbc0ce8197171e2bf426c84b310b62df469384888e5f36042f285c30b6e1cbc6cac327050a0b9a6c9cd75072217fc29c89258e2e1b5e38486d68e5f24942f188650bca214c3988d8d1672087c39749258e621794429885d101605844924d818e6206646bf8d8115f9364632380b10c16187a6bfc5e51afd36063988d8d1b022ce26c6c5e50bc6360e14082369b0321742f28853029a202c2f18865043e2154397c72d0e5e2174054832903522d2442f8d7909a22e140f5ccfb171d02a62f2817f1b1a0c9c19480a9169107960f2801703d502ae03d8d7e815317940bf8d8d064e02b405480a30bc60a4432d865d0c02181431f86151b06030411b8d8116722e3c1f983f9170a2df40558b2505ba2b8c0c08afd02c205cc0ba8acd155a0ec401c8088815702b40558d8f837a07ba6c1c17f1b062bf40c0818515c62e3c2748cfb08ea11f45c28b8b06f22dca6c1c17f00f6360c6c084e5171d363605680ab01460a1413d8281164a2d2459c81bd1b1707bc31f8d898c02361e32d82909b0b13e45c54d838bca06a40b04d818bca06240c28ae315fa35fe08281649afb0a446bdc0b10cb61c0430b4d798bc60374148865b0c02185c05883db07ba35ca6bbc047013135d62f183e907ca35ce5b98d2716f901b602e806c8ddf114c091460f8c1e1bba6b8cd6d15f935be07380669adb17946b5c07b02c924960a68afc922f245c49449218b8616dc17349179242245c5c784f90b6e16c42f04917922e16dc2d884d9121e128c2f04921922e24842688925171d35a62f285e30512160406583269acf17a42f1831f0562166c2cf8d6587ea16026b1c5cf094217826b0c1cd039e172a6afc5cf0bdd35760a6816c8ccb1c243324d5b8c22356638285e69aaf10346aac70709dd354e2eb836508cd35462ed8d489a9f13c4383c6bb0c1b183438385e6924b0c542668d4f0c221c4c2fe85d31249353e49084cd0d7213c44908d4f092e24026a7c4e10bba173c24585e11251353634d87090d75352e21684409a9317342f04d478836167231bc6370d3b1bfc34e4d4587e6350e07780ce9a831a6469fc7150d5134f607682b68d4b1c5435246678dfe199a69dc2b50546033a69cc0270052144269bc5bf0b6633ca69ac2810461109e13f8234883f107c05d84269a671234215843e86b70054014835a9a63013c1b04d2f86060c1c03e81c5050208d223dc47d08f604320d8c4bf036134b602e820d00d934ae26081b1836206bc0c8832a9a53040408e4d2780fe0fdc1a083aa9a4b0a54691c63f0e02196a183c5e5060d348605d80cb035d2f961bc8be49a3f018c1b546298dc618a268ec0c1018e00b268dc51d0393179c36286ff0e15071e0e381c90b95346603183f706d1345e1fc83aa9a2b039c0c781ac9a2710040674d1187b6103a279c4d109e5343e073818f035d34360738d0b80ba01a2684ccfb1a0106d626083d6836306d405b81b09a0f157c2f74d0587e61092681c05d041a01aa27fc4ff0bdd340654484b3151933de03f833b19ed33fe1f884e380c60ce41b544e189c6032c2704cfd80ba03ac0354cfb832613ec1f984e499f30174075806899ef0efc1f783a299eb0fc41b44cf3899217ba678c5e70d5233be38a870499db072c11846c38e121b0a675c5e70caa1bc43864ce98abe339e26085ee99cb1c54389410b8216057a671c433086a00b266fc491080e337a670c409081a279266fc365070d) (q (ReplayFast.packedGroup 6 0x2d0c58988e10c4a2c9c0de827300b207bc32186090c36190430286830b8616dc30a876b05cd24c62f183e707d6219e5a08d27167d1dae3058aeb00be23843128b27154201c467d80ef168e0fb405880d3150a19843b5831f019e004c67c476b8c1617ac68a8d9b02f919861f683ef07e22d0459f865d8a6a0ccc259839a8c2b24843058aeb030a33ec5a3403b962623843128b27037a09cc02c81ef0c86182430d8aa100e2035c1f080b102fe24843058aeb030a00ec5a3460b80f635fa01dc05900e20f8413986430c12186c06b80b102fe1904302868300060fe41fe8b41167e14d41d88333072d000e27284e909f211f45a28379167d000601782850cc223844338cfd000605fc16e800115ae364c6ce400182fe028c137807500c2182c121876b0522196c32e86010c0a192c30a803b19f603bc6d480cf0c5605cc1f78167010a000401c82250a6a2b1201dc17f0bd21674496858515be2e0c0c0820115ea2c2c3158167007524b62f1892d0ada24c2305c17f15662a5a001c02f19fa219c33088e10c4a0a1403085e503220c9c16e8dbb00062a5c305823f153607fc09c8a748c172a5c02b826f00ea178c2e085b70ed6182c5548cfb01de2aac06783ef07e22a9c55284890a6a119448840038486000c1ec83e107da1dac06780ef035613945c0476b8bc61dbc2b6876a9b772b5c09c8a851b32366e0208d0c800701d412180d50005361e6938b6e99fb219c33088e10c4a00bc5938a9f19fa03540388dbb05ba2b54001813904962a0c0ff8b0099fb1984470862502fe0b7456a8d9b0c5605cc6c348678cc22384312806110ce0b7456a81391506039c67e4dbb87c20fb45988cfb166936ce07980f701522ba267ec13500ce010455d487795e2349c57948679b6600bc33088e10c4a0a1403085e90bca178c0c882dd10ce2a5c6dd823f153633f42ce8aa90b0a232c10e88769b7b039c6de4cfd827229d40218cfc9b77015c13780751566182c55480ef0bc61cc443280cf0a6a0fbc5534d038086340a305c0dd07c2182a14bc29701612ace0c08a990c5605cc09a8a9490cf09bc03a80610bd2178c12180d515661cc4432885d1b76159c26d886715c235142ce4dbd808601aa6ddc5e310ca1cb42b78d7c9567090c137807501aa018455985e90bc61cc443285670ade219c001859d1a8a36a2559cd6d0c5605cc00a802702ce078c559803b81aa00ec6dcc085052236de30a8db58e0619726d9c2dd1b662b5a6c9c62b02e6364a6d9c13502722afc5428db1808201b26d7c07f1b5b0fbc0674661832219826d2c06103f53636030806a95a3189c37e861a8cc30a140708ad1009201e412a8061005e033c16e8d811b1a08f46d2460b8162161414bc61f052e182c3304da58bd217942f18da51b3636746d48cfb07f216746d6818115be2b742c2853512ee053c5274dad8bc62bd457985850a6a232c6d5c20115f536a66d48af903122b3a6d4c181030a2b826d2cda515ae36a40ff8da69b5301840358da782722a126d2cda107b2070c030800301b2369454181ff03f5369606c8da503fe08045474da581b201842f1806b14fa367c1f78d091512368e29a88b2800709a42f182911afa196c001805700b6180456a8adb0c96349c112853515b93686039807515d1367e06e80d9151536360e18b05809207a2568c28500f20954030802f0bd20964582819105ba03840678d811aee363456882d30b8617040868abf155e2ac4134818100e60f6402b8d7d01ba036409a80790b8216fc53c8ac7007e0fbc1f8809d1a3a0f2c1a44d9d95d6060456b4d9b95d2060456a4d8d8bd209646bb8d991b1a2b426cccad71b2704d455f4d7780f205dc6bb4d8d80f208fc56a8d8d0132011c6c34ad18bd2096403c8ad11b2602640bb8ab29b2f1a0c1cb4d93808e2ace09a8ab28dc7119409546318dc618c2582c1f7002e17a4142807904aa0964030802f05ba245c582887315aa038404c8d8d82ee361e09a8aba9b0b06440674b05922e00ac00b80790bd2178c463856911961674072809d08260f2c035836b160a076c4614b05960a29fc1bb8b0690e7179410e856d10e5245e2f188650ada218a12ac5e50bc63612017c5e90bca178c017891700f2095448682850eba09646c2c1cb0475243612a8b0f164a06e402c802f047a243405180ad0eba362c5a4490d921a1d745a4490d84aa2c3c59281b9122e01e401785e90bca178c1468259050208ec00b802701522bf4039890d1af2037406c8b8519f22a426c1c483026124362f282810bc6245c03c823b003a24341ec8d75019e06745c74d7984ca0164397c72f016135c632181ee84ab064448b802f04aa2d246b88a9100aa094c59c8263047a17946c18327050a2c946c7863f0c0235e26c1c9171b022bf40178255169235c454880d900aa094c59c826300ea01e4486823d063e087c6bc80cf0c020f6431f8d7d1b1e060459282dd15c536060ba862a9af303646c34d71922e012402e890d00d1345e02e8066922f00bc3ae88e18bd217942f1825b04be01f414088e0921b00bc2f485e50bc602cc05b80b9064e0aac070825b04be23860e2823a805f189459c802f0eba2d241218aad01c2189459c875d169200bc1218aad00f208fc5878049043e02640bb8acd009204fc0348a9091b3178c69383c707822dcc5b383731709) (ReplayFast.packedGroup 6 0x17c5798b1b16f206140de83ed1af2034406c80d515121844553414980ea08842f18d270c1609a411e823f048605242c18585051e15ac5798b1b16f2061402c803b07da36422b5c5e307ce14d436f86e100b215ac3e346e187ce14d436f80750bc636fc03c87ef0c12190c01d8b1d15ce2bfc07283f10966012421286e113551fbe03c85e30c3602c40c284d709b62b9457a8a3b1356012407286e18352026236fc07515562c345908b8100f2012402c80e5013a00ec1d683cb0c822d8c30283311b2d0526110860b04d205241f385350ae21b8430486430dbe2c8402c803a8dbf178c3f78a49007615ae2598ae68293090c11f823d00ea08842f18d270c1609a45538af316362c245bc8059007601241f681850c82190c30286090c5e186c37080b10ae2037410e814916e908861fe8614829301e42f18d270c162bcc07283f1013218540b38b79030a054407a8d77158902860cc860b005e000c13480010bd205246c18079014208f411f82410ad608842cd859d01ca08cc36f853516d22c24024820d013a2a241e5837716b91b7e6e380750cc2178c2b88a610dbe1b8430286090d06190c01d8b1916360ccc1cb834f1a3515ae11f823d00ea198413485e30b0a373c147821d149224642b580e5046624ac058814f09b633ec57c492b80f201d433086190c36181430486830c8600ec58c8b1b15fe0ccc1cb80491afd246603a8661163a2dac57a803b07d6371432142218bca178c54b8a6c8143360c0a48075000219840cc860b005e000c13485e901422b9c0de803b0c7e190430086050cb61934112853515e608cc2ce8af501ba161449840a18bd205241108d8300ea0004330802f000609a448c859d0142161458e81bd00761904302864d0ace0892050c1990c1609a42f285e3109629b45258973011a37342b78d9f014124662f481490436088412c81d71b0601d400086610332182c017800304d20394119892b125a2c6c0de803b0c82181432682250ace212c6e68918925b17942f1853512e2292453082f1029a346c424834f012e27b2495c5e90436096413485e30b06166c294820d123214d4537491996362a2401d80d91a4908866c1814900ea00040cc860b000600bc2f485e50bc6246446f892b125a088429a856f0b3a03941198b1b15e6053c0a68d79102e03646e68d089b070664001802f1b06370c1f083ed07d62dac67d8b6e9b07182c02f85c10b6e034406e80d901aa2aa453a8cfb1b9a01a468780150a02360a6e1c8e1029201d400086610332182c017800304d217946ea80b901760c9c6e181ab048613946df4dd591c2052400081990c16000c01785e91baa16744968243154a2a64554858506f6212c6e68a74925b178c49585671259375603a86610332182c1348cfb1b7e090c6e14dbf80ea2a7454c8aab1b7e00ea6e1c2690bca178c48c88df1256159c0504149800219840cc860b005e000c13481491b362c445748b2d15060fac06c837b06fa0ddc5988b33165633dc59780ef19f637546e18b3509661f126eac1990a020c7c0d94dd38c2e1c043094d9b8bca178c03e8281046e366c470414980be17942f1814900fa0a0411b823b11c2005c6e4c0df00d1052600086610332182c017800304d217a46d08b1115d22cb41f58dc901d637340a4884b0b36083412c8b01037207c431f86010cb6374454f80d504960a526e8c079007e02620a4c2690bd2178c59b820d04b22c040dc81f10c86182430d8dcf0292159c424414982920534058828f1231373e2f285e30ace25c2425c5e5149625cc0a6884a9b9b017c0348dcb8bd600fc020817c9b9300bc59683eb0332182c6d080010cc2000c13485e90bca167459880dd0b0a292c050897284670fbc1194dc787ce0fac5b44dc58c12053c6d34dc38332182c5748da100be033c1f98dc183e62cd46dfc643030a36ee3048da78c3602c26cdc0790bca178c140823704a6084267ec6fd0cf102860cc860b0532196c30086170c7e02c40f980a09567191c35b867a926317942f18a6d12e6087414a466180b2016c58c40a1829e2b9a01dc1bd03e1000e000802f0076000c0688cfd00be184458981991b762c9c0de860b15d60344050807904e62a1406d8b4319f608445a380490cc218143208ab28cc301e4498864d0d0619841198b410a6a12cc1128399047a35fe1d6809c846701e42f1823299fb2b5c6d3803b0006034402e8610952f08744b9476b866611941b34003807601e4017893100022c4c1398059000605fc0cb8aeb00e633f2001c03b00f20004589802f1b3636ec5938dbf018a03340018a971afd000e0de893104e601642f1860b15d6000c0f88523167e349c3b58b41016214d430c86050d0618545a384b307360cb41b540038c162bac498827300b2190c304861b016206145a38cfb00062d0a6dfc001162600bc01d8dbb164e06f403c8d9b126209cc02c85e50bc6170c2db821f01c20b9c0f780cf0c16190c57586090c3602c40c28b4707fa0fe459f8b410a4614d44b8814f149136ee03c85e50bc60a0411b82530476005c00e80e100d208426cdc5e50bc601cc03a8aeb164e35b41408d93804e08ea6bfc93104e6016467ec0b10c3618243218ab380b217942f181ef1b1e06dc593828104752a5e6c08d9c8ed7182c5758185168e185623e84e88077000401781910076))) (q (ReplayFast.packedGroup 6 0x5c01581c5039602e4066826104ee0a0c1d58ae515ce2bac57e8af3049601640f7807707ce2a64323809d0d6e0eb430f8687072e0cc457783cb15ea037418c80b09aef0c546bb8d970b8616dc6d582e29b3707f41714d978b8616dc572823f15d6360e171820515f535de18a8d678c16356e2e185b705c90bee18582fb0436359c6bb8d5b14fa35fc54c824704862b941048aea9aff00fc06f8d0a9af3134457c4d77847a2bb45438d771546037c0ba8dd09aef091c1218b0304122cea6b3c5e51ace2bb403d860b15b235a60c68ac182ca03fc0998ac08c1706543054d67843617946968d5b1ace06441934d67865208f457582431532342409f8ab09ab7065c591860b1a1e1d746cc4d2d851209ec0014d258ad200ba687c1970c16170c2db85e30bca0a340018289064e0b9c2bc8d811ace08040a44d0981c235da48bcd5b0cdd181e0538607122e00ba680cae90a6a2bca396c04300d9189e6808a7c8c0f189430385b70b860a242f28d0905ce182c6d08627014e178c429885d0e5a16041ec83fb07ea100426d8d7d01ba2e045ba84b315e9136e0a784db15f1342614480a70b6e178c2e082dd0b020ffc200848910ba216c43184d906ca2dba677c91f09b22452586c5e90bc633ec200859f0af9181e14485e301961602053c62505360a340018289043e170c2db85e305ce066405383ff0b01029e3058da10c4e198430380d1014e035406e8b0d166e03041fd83f50802367c58e8aa915ea2e045ba8b6b1b1e00fc04e83330966191c1d686b70d0e0e5259bc5e30b012c3654f8b3100f224661fa80ce8c4f098c1328b108c0f19843058da10522197c37e86430c0e2c346c78ae70bc6160448c84010c4d2c363308b1103de06e459b820d1601181e148865f0dfa190c3308da1051a178c10b86071b1e2a0c59685790b1a1b8e1bd8b308c0f19842f18ae716322a0430385830afa0f642008d7d0c4f0614590460786f62c74077858d07ea1dcc067429b851a000c14485e31ad20b742bc85810b06359c2c683ff080208041038d9f19de0a6c32f86fd0c0e189c371826316191b8e02b8b35165a36cc0c486e2961b015c14485e30b0210041ff83fb00ea24646d4818901522dbc5468b0d16f203cc0dd80350666003a677cadf15b60dec53d4b2381fe02a248cc5e30af216042c183d9052d1d8605887610c99052648c8149153d2b460218d2c94b7178c5978d27165928ee02c82690c1128ce03e82810bca178c11d81b71af1021e2f183a707820eb4018808693db06f429181f4925b01646c781f30a462cb2495c6fd0c852466125824316011f1e02b80b115a204aa35ac5670531184638a866e8ad703bc28081b28783178c03f8d27074e2a941e08b6a89bf06f402c8918851f19346da8294829308fc54d4003800600044904003800217942f1856b0005028658d852316d1000e05081990c1600bc0008da10292137c28f828f163615b400146019b6e0222001c001000618440178b230ad21802308c0dd01aa2c741198a9c8c0300bc00085e31a4e2c641f58661000609a42f48611052a196c300892d1236293c47082330b3918462f18d27163208fc1218aff153a08341198a8106f62c72147c02f0002066430580a109be147c0a48da100060a3c0178523037a0164001826916d2184448c856d005d1846017852316e2000c13485e9047e090c5838aa5041a08cc2ce8b6b1b3e0f842c2856d00b217942f18a4f12ee053c304c0b10c0b186c290c6090c86363a28fc5e315ce2bcc2918d2715e1137e0a481990c1636840508003000200bc2f585e90bc614d426f8ae70a462bec578822115f2147c11f8ae5041a29f42b485210b3a293c26c84d11466296c23c85028a43017c1f88cff06de2bbc23c838315ed147e0de805913d9137e0178149033202840018001062a14843058da10a6a137c59082211632147c3308b230a6a0f9c134892b152e090449686010ad2196c14944df87ce017c13485eb0bd2178c2e085b1030a12cc2b48a4f0b3a290c26f8b1907e233fc1b78b1708f20d4430844df8bc61f1c199836507361a0c30286190d6a02c426f80d101b213ac5408dcd1a1d24b630b864b044a089c0dd814f15fe02c410680d91501148601781490332182c6d080a100060c54290892d1476090454b4b5d8b5a179c67786f4952f17f4389c5e719de1c4a495c5e90bc624aa536cce50d8129265b58221170128ee0de80590a6a27b613489189263193430286411b1d24b6050802f029214d42f485e3096624ae2b48a4f0b3614a45284919844a1934302864103dd1c2e0e485168dc31c2c2f3461188ae27e20a4c1990c163684050802f000609a400085e316222ba402c8523165a349c1108611165e2cd41f38185096602c430c861b0c0a1824341864303de178c2918b2d1a4e2cbc1f3800d0ada0e6a050c1990c1600bc00182690002178c0508d27044205243708b11166a2ba459783ed00ee184402c8199044237023f7c7ef0161184602f80d101b203545418611153d1fbe30d86090c8607ca370c5e50bc615ae03e8281046e366c470805f007e37220a4c19901420884305802f000609a40008149051e14d43708ae70ad62c82370c07500b206f401d82250c821b7e381864c8ad700bc000800301420a3c29a85e309662922147c075033208842f18d270c16) (q (ReplayFast.packedGroup 6 0x7c0674e0387ea2cda700c23f0c0d37fe3ae8b469bfb0fd46fdc5e31bf30a242c04df781c2033a6fac75d168137ce072825e9bdf179403e85e3050608ec01583fb0755377e259817f0bd617a42f18aaf00fe0fec1d383ab06760f5c070837b019e0a0c5984dab87ea365e2f18d5b85061602557c37b16e905fe032817e92832e3c2328ae28cbb2ab41198b84866b2d545a88aa3096636aa17acb35153e2cc42598233165d05fe0c680cb0192178c32e817f15e2349c59b8dde82ff19740c68d970e8636840bf80cb019201544a0818f0322064c6f68aaf01621864381862f0c9a1a0c59b82f502a637cc6ad42f58bc637dc6938def1bea37c407b8157061a0bcc17a8b55169e0cd46ec4df595c637d45ac4df795b62cb45a68df581ee0bcc0ab4df382a6055407b82f315b137c656c8add0726376253dc5f714f537be6ea8b288c43188405849418cba06346cb87431b4205fc06580c900aa178c0c78191032637a46f68dcd155e0bcc05886190e0618bc32689411bde349c6f88df31bea03dc0a84df59bc217dc5bc4de185e614d425a8227045217cc1898de09be72b842598adc9be32e3c2598d729bdf2dcc2fb8b6e9b871d0c59b8dc29bdb37b4136826f166e2d626f6c74316522cdc4b54dc394b60f9c59c4db592d636d2557c0cb0192178c59b893116de2abc6e14d738bc635ca6f4c5e3169a2d5469384b3169d373652d84b31669197632e8de89b9315b44ac4d5b81ee2b5232ec65d1ab625041b18d970e8616dc2f185c10322064c6e48b2916b237b456c848908ca2d3c29a84b3143536d6594826f16b119766ad8dcd128206346cb87431b4205fc02a8127033236d45948b5904de02c430c87030d0637b432e8b4e9bdb356c06580bd0bc60eac6f5c37706762d2a6adc315031e356a6eacdd5167137a64a0818d019602f42f18ddf1b220eaa6f3c3ad074d37963a186e29bc70ddc5b34de1838206fc5ae4ddf9b2e1d0c0c68ddd80ce340457e4ddb954e2ab42598dd98a6a0e6a6ebc5f716f937562fb8b3492d709b44b54dd186ee2caa6e6c94107d60fa40c98b8e9b93064c0c88b549b8f0c4c5ae439384da0bcc005800d02ae0e4c1144dc58bee2d1a6e1cd2716f1370623287c69b7f371c5b983e316f936d65aa819b15b136ce30b80b09b5708cc5a74d9f9562099c5944d9b9b422ba40de833690ef178c1f283e910ed36666cc827304ea2c526cccb2504e22d626cbc18f1241361e6c38b789b2b0eac5b7833b06ee2d8a6c8c33b1b130ddc5774d838bee2ca26bccb2b06ee296a2f8c37b16990bc617882f5066b17c419a4d778a6a256a19bcd9103e10cd619a833716b935d629a8b289ae31c2437bc6f70b5934b62cb82ba9a4b0bcc18d4b239672093c5874ab184da098c59d4aaf819603242f183e70b022e3a53dc53516f125ae13a8b389283032c0648b3692630fb46ba48bd8b1e15e244fc27d0b01221e4438afc849f0714127488785e62ce23c1c1c504b519f633a867c84a301e42f185e504a208da3c0cb2705e62cea3a1c07d0b21093e2f185e500fa093c11c4705885e133c25c46ab80ea088a337c309128116462f185e50b2117863ae8aea8b23072c13f823a83c7044408a883a82c316442be40a983221d740548d81004e005447081e2826f1c5c053c7090d55019e2f081270b8616dc17285e5014e063403385e1024e170c2db8d9480cf019c053c5e10bc6029c3a18139026a19ba033c7050bc2178c05388b30e861d142f2818d02ca058400a80ff0352069445e806709a21e04278813b026e29e23c0c4d10d761af438486bf0d561c6c25c85a30bf91c162f081270b8616dc18a82e48d53187c058468795da182c56c45e18bc6179405387450bc22b3c0c68165002a03fc557813f1a1a29ea2f0c5e3014e22cc2d885b70c161c1444388cd0d32178438a86870d52227c08a842d156212e407e812109a206a445e47058bc6029c45985b10b6e23342f0848b0d0e227c34dc1151a951a1e2f180a71166129425088bd09c235e2337cab114fa01046b7464b959e2c8c55744df8d4e1afc38d41fd8e121a6a053c0a71ace07f2185cd890c9507f60fe80a70b8616dc0fc82e2858316144bb42558bc623ca0fec0a7058207f412a830b15cd095626f85e304aa19bc19588f28cdf17a46d58258861707b418544df8bd2178c03e807904b61dba185c0a70537170c2db82e2814f0b040fe830b15d60a6c573826500b2029c4708079000634b42f185e5043e03840c880cf07f60fd45798af500ee037426f829115d2197c11d86fd036e35c214dc0a711c201e4696825505350c2e69685c30b6e178c2f2807b0c162c8c054802705ce08ec14d8d9885831d746b385c30b6e360a0fec5e30bca0b0418586871a5a07f40cb8327056225dc4b885791a4907f6343823d0c4a0c2c2f285e305821e0c3c08ae903fa2b9c13581bd126208a20fec5e30bca07f43378ae48d0f0c2c1608d670bc608f42f2878512820a8411b8ae90b8616dc6cd8d968cdf076c4b5430b85820c2c2f185e506562502185c23d0c4a19bc5748aeb047e090c5728a9900920c2a337c23d0c4a182c5918d0f1b310c2e6848ab1027e343453e42c1858219bc38a87050616179a1e5c5d509aa17f217dcb4f07ce2d62160c30b05f60c546bb82fd0582359c11e85e30bca2ba403e8239046e) (ReplayFast.packedGroup 6 0x1004207c5e3113d0bd607b87c680770bd401d80a58bc6349c5b7837706f62d8c67b8b8080772d9417a8b8f00e62de420780d901a62d1c555875d16aa094459a853505e600ec5c685e30bca081443a403b8bc6179406c8b4701a62aac1288b3501b62e040528b8f164206f4114864f0dfa190c01d856912ee165c5c6403b814a015401d44db8a4625c2128c27704a1103e5b282f5171e2de41f3840f16aa2d2c59a853509b6377c59044db96ca0bd45c78b4b166a01cc0a385e30bca1d745a380031476136c43a4b4b80aa178c2f2807d0b220a043128b21047608f413981b703de18fc380865b052237fa207cb6505ea2e3c1f3807300aa060c13a80b10c321c0c317864d081e1d0c59a853505e63784114800902a1103e5b282f5171e0f9c039818300aa09d405886190e061934590840f166a14d417981bd0451103e17a8b2116ca2e3c1f380730306015413a80b1081e2d1c5a585830b0a2e045b880b9019a108c1d683e70162186438186830ace15a41cb800d066d2dc603e817f00aa178c2f2823b1be606dc1f883370a462dba5a5c07d04ea02c430d86fd0c86178c2f28297154f08f411c865d836e07ba207c07d0c321c0c30186170e02184c17a807300aa178c2f2827704a208dc11d8aab047a06dc018838d9b2a02141c683358296003a17acb65154e0bd4207865d1696034c06d8ddf06692d2e17a8b65154e103c32e8b5904de01fc498818500e601542f180b10c2e1c043098b4b00022cec6f4837b16a22dc419a48d9848623625a5cb6505ea2a9c207865d02fe09e44248dbb10971d745a8465d830a01cc42582791bea212c13c865c90972d2c425865d8bee24c413680550162185c38086130bc6349c5b98b4906f601fc2f1865d170a2dc612183ef11b3379c6ca484b8bee212a207caa716ca23645b8840f01b2034c06d833504f63792207cb65154e0bd446c8b7116b201fc2f180cd07560cec1308d2712620614039840f04f6378c7078d438a460ddc58b440f881e37a25b8c07f0bc603341d5833b1a4e37425a5c0d301b617dc32e48d9954e23645a580d901a6036c19a875d1bc92d2e17a8b6511b22d6413785e3154e349c03f8931030a01cc0bf80550162186c37e864316e2378c1bd8b4b07de0eac00f8d429bc72d6458c8a3b167d2dc65b2893100e6061417a88d916b209bc02a80b10c361bf432185e3154e349c0bf884916e236ee2f18d2706f635e63ae8b4c96e32d2c5b5484980fe178c4244b4b84de01544f68b1c91b32d9455382f5030a01cc17985f711b124b619d80e307ad236646c80d301b6197246ccb25037a09b42f18d2700fe24c402a80b10c321c0c326822310962d246e6824306762ab41e383a89097178c6938b7300fe05fc1bd8b8510930fbc0788e0507550bd65b288d905ea1d0c6ef8b2885eb2364553807f0bc624b417a80cd05020eac6f58de8881f0ddc5a542f5925a2d9446c8b59154e0bd42078d9904d209cc3ae8b12881f178c03f85e5047600ac1d483ad07560fbc11b823d1a4e24c40c2807300aa17a405886170e02184c34a8d9516e2094404b859d09a22124425840f163a148c5b548498bc6159c2b48dcf029a21225acc02f16b124b62f18aa71a4e2d94498818500e6015459c8b1104e635e417a8dbb125935e6553807f0bc603341d5833b1af124b632182731259236646c80cd1bc537d606c80db1bcb2a841198b429bc72d942f18aa71a4e01fc1d5833b1ba317dc6e6cde316e5236655382f511b21d0c6e68de519ee374217ac07f02fe178c2f280d101b2034c06d82f50476007406783ef1686094455448d996ca0c546cc8aa71262061403980550162185c38086130bee23626cac03101112dc6554837b1549236603f80730bc6179459c8237047608f401581c507522c3c1d688d9006a02245564aa789662d94498818500e62df45538d95165e37d45a7828504f62dc47084df589662d946eb4d95954e2d942598e0896e303646fa4aa796ca12cc5be8aa7165e09bc498818500e601545b880b101b22d043ae8e0696e32d942598b7d154e2cbc137861b0dfa190c6eb8b4f1a46377c58d4aa796ca12cc5be8931030a01cc5538b711b292a9e06c80d3168209445534e11963628ec5a04e0996fa0a04703c5f7169d377e3ae80009b2b01542f185e500fa164411d8b1b003a00ac0db8273066e0dac0504d2380aa363a5b8c0c116ca12cc5be8931030a01cc02a85e30bca164411d8b1b036e09cc3974b658bc62d945b8807f1a4e0fec6ca4b7196ca2dc41fa85e30aee16345c64b7196ca2de403980551702036c1ed8b7104c20a1c144828316422d5459a81830c112dc65b88b3696f70a646918d8e96e32d945c083ff06f62dba5b2cddf1c0e033405f84b30bc62dec69383a7077e38242c68b7106ee2d92707c05507d236ec7074aa181b2034c5504e0f80aa190c1bb803b162d35e62598d7896f70334704858d16f5382e1208b5c9c13178c2bb4ddf9c0e0a1c13080cd017e12cc0c280730bc6377c7058d2707560cec704837b1c1b0e045ad4e099c122daa705c05516ea2c6c06d83df0c11377e7038283018a12cc6ef4e0986ee2d7a703ce031c0d37ce2f185e500fa08ec00e85e90bc6179403e82370476033c0e28df29c0f178c70383fb0b01381e2f1858109662dd41ff837b16d1377e6ef8a5a9c0b)))) (q (q (ReplayFast.packedGroup 6 0x1fc1d5469587d605fc274845f09ca01541b3837d0a462a9226dc00f007617a42f183f307fa10045ac84db169a06fc34a8b3f0b3a000c377c585119215b44654695801e00ec1fe8d7909b7003c01d840116b20fcc2f485e306f62d4426d859d0002000c58e8523118e159c46444db801e00ec1f9837b10950f1e2f28dcf12e5038e13482731625003e01d817f001e034406c80d301b6076426d807901c606fc3018cfb062a13342e185b70383292417541bf87e60ff45b540e38076003c06980db09b601e406c81d903820bcc068817f0bc606fc272860301c60e9c1e3889e8c07018413c80ce837f00ec1fc81be89b733ec55440e3881e33ec5ba8b850a6a038a0ecccfb1685070667d8aa904a22cc20dfc00f01b6034c06c803b07e618045ba8b431552094459882f30a6a038c06c80db1686178c2f28875040a2e0a0dac62f0c9a06fa071c5e30bca136c58e400f8382003c071414b8bc60f844bb8d7281c701fc2f1803b07f20eac19d8d2716b60e04377400f801e00ec0e083dd006f01fc2f183f907560cec0bf869509c9003e01d817f03820fe4272807f0bc60eac19d83a7075a349c0ec826d030601cc02a80b10c2e1c04309889f16b600dc0078b1f010e2cfc1c083c104860222043c07f0bc60eac19d801f074e17a413c8849019e038c0da400f838201fc2f1803b07f20eac19d8d2702fe139419684e908be076413680730306015405886170e02227c5ad80370c321c0c3018613037a0bd40078adb029611d4043838516d9227e1bd869586fa0ddc5b084f716bd070601d817f03820f642748695113e2da41108473155e2b7244fc03b03821a541ed817f07b213a4266817f0dde11cc67d85f302762dfa34ac3e307ba227a0e0c1d904da060c01d807302fe015405886190e0618bc32681c10d2a06fc5b4822107fa2b742748473155f04ec5bb469583820764136803b02fe0a2c274845f096a1b8c34a82f516d2088456e46e38bc625da25ac17f051613a45b984b508e604ec5c54695807605fc14584e509d613a422f81d904da01cc0c1805501621864381864d0c2e1c0434a82f3099a178c58f81bd04520e3c17a84b50aee160c6888cfb0be7292456f44b596e6088457142f5830601cc17a428b87fa10045b941c183b209b4039818300aa02c430c87030c9a18bc01d817f051606fc0e084e5044f0df41bd8b7709ee2dd20e0c1d904da01cc0c1805501621864381862f0c9a0a2c0df803b07e62aba0dfc2f304da060c03984b50a6a08a41138009038206fc2f98dc702a10a2e145803b02fe2c44066828709ca0df41bd86e285172bfc0ec821b062a00ec0bf85e306f6180455384e505160df42bb8b1b09ee16345c44b1b89f22dfa588c03b06f62a9a57fc03b02fe0dec3008aa709ca09f45c284f706fa2e2a553c17f0bc61804272837d0b021b8e5c284f7171518061f98401170907660c1803b00e6178c2f281d9071601fc69383f9074e0eac1d6802b06761b8c19a8def047608e413b823d154e35cc59f8b5b07c200dc1e0860115fd2a9e2f18d2707d63732371c17f07f213a422f807f0bc60eac19d832d0056349c18a80550bca0cd42c88def0476366413b80b10c361bf433c8dcd0dc62a9c58c46e380aa350c1b3433587f20e2c3718a5a83b300ec0ec833507c20f9c44fccfb16e90cd601d817f066a1d0c1c68b2d04420ff456a84e908e604ec599438d8e860e34371c17f09ca0df41bd889e871b0fcc371433583b209d40c1803b16220cd41c6803b030601cc58d8b1f82fe2c6411083fd15a613a4239813b163d2c6e13a805501620c540bf85c30b6e2a9c58bc22105d52c1e5a2813b15ad2a9e03e861b0dfa190c30b87010cb609d402a85e30bca2cfc5538aff84ea0a542c286ef99f62daa1c6c27500e6060c02a80b10c361bf43218363071a2c6c05081f2871b01cc02a80b102fe0ccc1c686ef019a13941be837b154b2c7c27b8b1c8ddf01f430c87030c0601cc02a85e30bca08ec00b8027036e071457f8035001e03d41be8377156e2c7c3778b16871b0ccc03e80550162186c37e867902fe178c2f2852306ce117c27480cd047606dc19b433580fa01cc02a80b1007605fc2f185e504ee093c1288237047608f400e81b7066a2a741c68b68953b0ff454dc0ed019d0e3630c87030c06185c380861300e601545838aa5006a0e3219ac07300aa02c430c87030c06185c3808613153600d45848b1b153a0ccc19a4b0980aa148c19b4a9b8c321c0c30186170e02184c039805516122a6c1998031066b0cd40424b1184ea01cc0c180550162186c37e867902fe2cbc5888b71165a08841fe8b8d15a92dc60bf80550666148c1b3837b08be2cc41f984e883b300ec3278b7d16e20f6c0ec4b71967201f42c883151b32060c039817f16e22dcc11083fd15c62e3627480f708be1f1a5b8c17f06fa0dec5c58b8516c70fcc27b84e49647186c37e8643167201f42c88b25062a366402a8b23037207ba327c5e30802193c4bbc2870b01193e0bf840109d2193c555897716c608842398d9716cb2ccc09d8ad496c72d2c5b48b2d07b636ac5b54b4b87c60f745978dab16e92aae1338271162525de0bf84010bc625dc5558d5b16592aae20084e908be060c03982211b2e0bd456a497782fe100427285e306fa0dec2c08283113f2cc427b8b328c9f) (q (ReplayFast.packedGroup 6 0x11cc58340fb80760ff46e240f986f603e407d86e305ba2c7a07dc03b01f637ec039805508020ffc58c8b6f04ca061451980b10c0a2cb207dcb3f07fe37ea07cc37b0076003c03980550bc6179436785190e861b8c6cf840107f60ffc5888b6916de2d3459680b105e618644ad87030a6e17d4317864d02ae002407d80f91c16088a28cc37b0d9e05fc37b8519030606045888b4d0c2b185456c451986f61b3c37b800f00e601542f18519169a2c546938d9704ca2d3c59480b10c321c0c2c085770c5e1a0c05f80b90b060a5c11e8243047e2a8c5818049013a02641d68167073208740aa451986f61b3c2b1800f00e601542f185e504ce02c430c87030c5e193438482f312b6055c1c08009044608fc4ac850b0ba6149436687150d8214644ab470986f61b3c37b8d97165a018c1c0836b06722caa37bc07300aa178c2f280c1019a10041ff8b1116322d3413880b10c361bf432185790b060a5c11e82371b1e2cb2367c5630076003c03980550bc6179459d8b3f0306349c1ff8d9716821b8c59387811556256c058853712b218642e987030a4a18bc36781570e1203ec07c86f68be316142f848b5967637145a4484b969e14d452747cb8ace25722f8c5e3149e15b452544b58b0a22d21c6cb3b0bee2d22071cd9901c624320ecc0cd0182178c2f2823b046e021e0db823d1b1500ee007817f0bc62bfc030874304f200ec1ec81d9071a370c59b8931096a2d641f3808701e2033c2b787ca896b24c4007817f0bca103c1798a490efe2a721c6c1d907b209e41b183e307d2021c42481611b7d021e5c08b75010e13920ecc3d907ba0f841ed86e31ae500ee01d81d903061d744258b1083b31d740ec803b15fe09e43a18061001e05fc0df8b37154e12d42f8838c954f2d445ac80f110922ccc06745f18bca2d4a1c6cd83167106fe0df8227071a17c42fb840e8be32d441f88b4c871b089c5c283f116e5089e1fa83ff16d507663ae803b15fe09e43a1800f00e605fc02a81d9164236d405886190e061a0c59185f1014a1394043838d044e0bc455345f180e6015457f874304f200ec0ec8b211b6a02c4030800f02fe17942f88b5385e61dfc2fb80cf01e22e12590c5e30afa05842c78b8283b300ec57f874300e601540ec8b1b1b6a02c430c87030d0600ec58d8aff0e86003c0398b21014a0fcc1fc860105e22dd258dc40107ea2e020ecc03b15fe09e43a1800f00e605fc02a81d91b6a02c430c87030d062c6c591cb2916a22d6442482f1169d2c6e039805501621864381864d0c5e00ec00785e30bca17c4179895b06ee055c0aa85f70bea2d9c00480fb01f22e1467b82231bae0c4c29b8b5c8be317dc59141d980e6178c2f283fb07ea2dd45a88b1b166100ee0bf803b03b2060c0c0875d16222b64274847d0be107663ae803b15fe09e4030800f02fe178c1bd81d90dc612d45ac8b55169a349c54e8b33954a2d3a25ac2790e860184007817f0bc6179420784e909ca12d40438b2505e6256c3bf8535153a2da2592cb2d08fa11cc5b2440f8bc617945b78b35171e349c1798d7716f10766039805500762bfc13c837b1bda02c430c87030d061d0c00785e30bca103c5928b2916b22d3469381d9169d103e01d840e814b003c0398b8f166a02941788b78964b00ec57f82790e860184007814702fe179407680cf0efe17dc443403b8eba00ea58fc3ff02722b6a178c3331bb100ee1bd803b03062c441fe8b4c80770dec57f8743163e36d4007807300aa178c2f280b10c321c0c341803b16522d345ac8d2707fa2d3c5aa81d98a6a0764178895a80772bfc3a18b1f1b6a01cc02a80b106f6003c2f185e5007617dc59282f31b92256a592cb3507fa2cb2590c743071a2cd258fcaff0e86003c03980550bc6179420083fb07fe2c441bd8b4d165a2dbc5b48b1b85e609b44ad80b10a6e17d430c87030c5e19340aa8157001203ec07c8dc704452c460c1818516a92bfe3ae829a955f09ac6c74aa58bc601f46ba87ca82c3178c13e816094930f640bf84e51b7e2dac67b84f716b60e0c5b648cb81e2232a51dcb810bee2e124bbc1bd12b605540ab82230a6e17d407d80f91b8d25ce3818682919701f413b80ce918f01fc1d345f38bc60f7c1ed8d8689b703b40d741d99bb20e5459483b104a22a8a01dc6190e061934317818300e635cc59183930075053e59085f7164900ee30c87030d0618bc0c183d90176030400780731ae62c8c1ca82f3075a0ebc1d8815516ce2ab40b3804b0135003e01d800f029e036406d88c90eba07620a7c5e309b6053c4bb88c7050a1604000414f92e6053c01d84cd1196231c4bb8cfb00e605fc2f18b1d16862dac2f98d2703022dd41f38a3b14662cc2465c4db001e232c5ac497389b625cc37189770002231a4bbc75d118d25ce0a7803b02fe003c4b98b59118e1d7400186ef04422482377c4050bd216742f186ef167d25ce26d88cb9bf6231e0a7803b02fe136c274800f169a08842398ad902762d4a0a7c03b09b6003c463837b029e1b8c00088c8829f0dec46384db001e00ec039805511962d641f5869501c619e437e861b0162053c67d85e9163a167429183c691970dec01d817f09b6139400785e306fa37e45a884f716a5232667d8b50918f003c01d837b109733ec425469582fe139434a832d0666089c44fc5e310eb) (ReplayFast.packedGroup 6 0x2bb42f2807b1ad103ee03d816500362a6a01dc5e304fa160400483ff018200ec0bf85e501f60dec57a860b02ca2b7c07f815382662b1a07dc00902fe179407ccaf10c16059456d80ff01eb04cc56140e582662b12071c60b15aa179403d817f02ca03fc032c133157500ee1fa8160801f00240bf85e30bca2bc45968d9302c9002e0c3818b15c2182c57c400980ca003c01d800b01ca002c00483d91bf500de02a8b7a8017002400785e30bca002c01b893101ea038c179895b0ade07aa071c009006e24c407185e305f62d645aa8d2707d6292201bc03705360a1c701403780120f64071817f0b8616dc2f186e3006e2dac6938b7507ca070201bc00901c60f8c1f48b75006e2e02005c009001624c407a81eb07d60f9c67d85e31b0d03d6004893101c6178c5c28b8107d60f9c5248d2716e9002e004800b165203d452d838b07ca193c59a40f587d22d2c19a8b3480170f646cb40098076003c004800b01cb00bc00185e3116615b445840a580aa0762005c00901f2038c2f182890016098c0528d6500e62c7416e86e315be089c58d80f703023702052c0f90016098c004828901c601cc02a85e31b1e191c31f86b70e02187c32d80b1053206142c18b1b0af9002e07c80e300120a2470185e500aa178c598807d0b22189411d8b1d047a06dc1328d8a801303e4071803b001e01cc0bf80550bc603ec14d87431b3e02c430c87030c5e1934341829705ea02940048b5116b22d346938b4f154a14d46ec8399001600341d68153044a059c11e82431546039404f4009837e367c07d80730bc61794179895b0efe055c0aa8393001203d407b8167044608f4121823f078209d46f885f70a6a103c1108b68814b0bd414b80e301f601cc02a80f900760a6c3a18d9f0162186438186830c2e1c04309800f0bc602945a88b5905e22d3c03f823307de236455140a585ea0a5c07180fb00e6015407c803b05361d0c6cf80b10c361bf433c86190e061a0c326862f001e05fc2f185e505e6256c3bf815702aa002c00480f502ce088c11e8243047e0e4c25a82750bee15b4052836708be13a213acacd155a2c3c0268274896b179400782f30efe01cc05d83f307de02946ed85f701322b340268b0e872717942f1895b0bd216743e58b8485eb0a5c07180fb00e6015407c803b05361d0c6cf80b10c2e1c0432d800f05ea2ce21c6c06106dd0bd66cf85e306561ad44d5429781c603ec039805501f200ec14d87431b3e02c430c87030c9a18bc2f18287052e0bd46b28b5085eb0a1c071800f00e6178c2f282f30efe055c0aa800901ea059c111823d048608fc6b28ac715522c2c371804d0176026214bc2870e86178c6b28b3084eb039404c414f847208f414b414b80aa182207dc18311922c4207cc0e30076003c0bf85e3168603ec0a58b490006053c59f80f907e209d46d18b2684eb0a046f9414f80022c4c0018b490a4622c20a5c0fb01c600ec6fe8b4281f7038c01d8b4301f6052c59f83f1167618145a4414b80762cec0c1807300aa03ec5a482750162186c37e86790c321c0c34180e3168605fc0a58743071a0df40528b631689052e5a48b43116a0fcc34a40fb8076038c5a183f50dc6038c01d8b4307ea2cec0c1800f00e601542f185e515562c4c05886190e0618bc32680fb167e03e46cb8519164e1e044bb8b4681f700ec59d818301c62d0c00780731b561e040ab815506fa0ddc07980f502ce2d1459e8abf009e114c08f40e382fe170c2db80e307b20f741f083db0be635cc0a58dfb162e0f741ed83d90bc62da403f83ab0676383207cc5e310cd038e202803b001e17a407c859d01f600044868003096a0dec01d80f901f6000448680030dde038c20285e90b3a01cc0a3817f00aa2c4c0a780b1030a36741108b46829f01542f185e50c32186c38186fd0d06190c0a78b2700fa0a0432e823a829f178c6938b41001e01cc29a83990812293a07dc405007617a407c859d06f6003c0bf85e501f6053c17a87430e120e4c2c285f712ba103c1798b2509d10e4e07c82f50e8636d40398055001e0dec202803b0bd2167407d8709030602c430c87030d06193431781470bca0e4a17ac14f01f6101401d85e901f216741bd800f02fe1b3c17a81830302185458842f581f203ec202803b0bd2167400782f50be22d6217ac0f91b3201cc02a80b10c2e1c0432d80fb05ea0da62c2829885eb03e46cc800f06f6101401d85e90b3a03ec3678063029e0e141c08b8b16ce0ce41b4845f08f20bd4571414f81f6101401d85e901f216741bd800f029e1d0c6da870903061bda384c5e316b22d3459485851a4e212a37bc07300aa02c430c87030d0619343178743080a00ec2f480f90b3a0dec00781470bca1c241fe86f68e1317945b98b2d0b0a0bcc4ae414f81f6101401d85e901f216741bd800f0d9e0ff458885e3001e0dec07c8405007617a42ce80fb0d9e349c6cc80cd018201cc02a85e5029e2d645a78585149e0a5c29a823d046e2ca20a7c00f06f603e4202803b0bd2167436783fd019a03042f185e50e1208ec0db814f00e60154397470980e6015405886190e061a0c326862f080a00ec2f480f90b3a0dec00781470bca1bde20785f7072735cc59c88870726257420483948d9f17c45b940fb807603e41bd8b3b167e2d2407d86059b8a14660bf84e908fa))) (q (q (ReplayFast.packedGroup 6 0x1a602c81f480cb1874058403b802e01aa01ac0f107e6033a017c5f71519003e107800b8b2e14b2004c0cf002601a2000c00b0eba0004004806500150006005800902fe1d0c01780a11b02238400086071a1e02a40a440018012002c050800102fe00bc03d828500c218ac2f28327034a033c20082dd001e2b5c0c48b46805f002c00482dd0e86003c6d4808900690026071803b00fe028400780a3015a002c00485e30bca2b9c575802f15d20a0411d802b014a0eaa017c0a100122bac57385e30076349c578838b0016019c043802f0006147c439886311c208cc07d4087801e028c056800b0bc60a241fd857d0b0600da01dc0e30142003c05180ad0016002402a85e30bca2b9c575803b00fa18941408087047500ee004800f014602b400585e3006a2ba414480370b0600ec2be400f8016034c072800f01420196032800081cb002c072875d03e1003e07180d30142178c693800b001201545738af115d60994007802f00060fac2918d9b0e8228ca069c0d30272002c16e8009027e192a069c5c30b6e034c07a80e581b2002c00485e081a7170c2db80d301ca03d630582e681cb002c0048ae704ca1782069c0d301c7182c49040d3814200245758af315ce034c1f283db15f233ec57a40d380122bcc03b800b00aa02c4519861b0a422ba2050c75d00170024005815481131004371406587f61b8a005c5e30016349c03f800902fe179407c800b001e178c03f817f0bca01940b2802907560dec1f783f91475019600480651b22227a032c00907de03ea007c5e31a4e00240bf83fb113e00a419d8d6d15de0ddc578400b8112002c3a180350bca01ec0bf816501fe182c072808900161d0c01a85e500f605fc0b280ff0c160024033874300c9002e0448d99001e0284005860b0b8616dc175400b801205fc57e803515d62bcc5788ae700ee0f9c06981870016088456740d381b201f4004806700aa178c2f280b10c361bf432187ef03de15940db814e81430224050874302c200d2032c0d300ca14d40e040d383d62b8a050c3630112003c0048d9901ea182c050800b01c60942050c00f0112366407a85e500f605fc0b280ff004e16dc30583630b82052c12780891b32003c07a807b0c1617940bf816501fe0764044800f1b3203d430580a103e20d8c6df80d2814317042db8363091201dc5be8add16f2028423287be81a7015406985230fdd052e2f185e5019a088a07ac3631b7e00242f48afd15e62b9c29180f5001633ec2ce8319078d03d6291807700122bac06c80550fdd038e1bd822681130224371808902fe003c071814b00f6182c2f28165003603fc014836b01e9052e555800902fe2bcc5788ae7029613a423e8473159e04ec57b414b8012365c574807715d603640058af910ee052a071c0890dc602241b181bf0c16094400781f10bca01ec0bf816501fe2cdc14180e301c90946004817f0b6e1704005824f89d2093c27241f182fe360455040e387c601dc55585e500f605fc0b280ff0c160154058861b0dfa190c0718d2303b32b4c0998ab6837f022400485e315f615dc2c680fb86f62bd2044c17f0bca03041ff80890c16059407f80fb01e9054e5588d9f164d03ee2f280c102fe02240b280ff0c160fd41bd815315bd0226004803b87ea0ffc57a837b15e1003e004817f0bca003c576868700f62b02007c03b02fe17ac2f485e3001e06fc3a1827901f6022401a840500fe0e9c1d5892d0c0506fe007800902fe178c2f281bf03b201fc69383ab15e200a40b241d9837e00ec007817f03e203ec13b81618bca01ec0bf816501fe182c0ec80e50bca01ec0bf816501fe182c00480670a6a05820ecc5e500f605fc0b280ff0c1607620f8c00902fe2bc457e803500c601f413b8a9d04a106fe007800902fe178c13a800f02fe06fc274845f09ca0d8c01d8d990b6e17040f8860b049f13e424341f186c636fc004805515fa2b9c57980350a460ccc127836715ca19ec0dc86b70c8e07c20dfc00f001205fc2f181bf04eb01fc1d58029067635b46c441bf80760d8c6cc800f0012019c0bf8dbf04ea03ec13b8dd500ea29ec069c5e500f605fc0b280f30c1600240058ae312821f1c06981be84eb002457e82518bee2be207dc5e501f500d60048ddc801f003c01a80cd00761d0c6b380898012019c0bf8af515fa212468040358012003c11380cd018200ec0bf85e30bca00d4128860b02ca009c07f823b0112349c4248b6a84a32bd41f88af0844f0334060800900ce05fc2f185e507e618041fc8af516ea059429a802704762cc201ac03b001e03340bf8035109228ea01ac009001600ec6cc80cd018205fc2f185e5006a182c0b2802701fe088e11d8088806b0f6406680c10012019c2f185e515fa2b9c5798d0100ee094411d8a99036e034c584400f807600241bd800f0016088c3a1896b1ace00d2111c00906f6003c005803b1b32088a007c0cd018e0304004806702fe0a2c54e83f9001e14d45b44223819a03040bf85e30bca00d43058165004e03fc11d80891a4e03d607a8ada81130024033816103b214d4072403581b60f6406680c10012019c02a85e30bca2bc457e8d271a022bcc1278251046e01dc5728a99047a02c401a83b11ba602220f5c53515a9076657181c182662b32072c0e515b906fe6c08aac82c3019456a41558d0e) (ReplayFast.packedGroup 6 0xe4c307858a87730ee436386888d431bbc3d7807300ee1be435046ff896a0e8a37cc6ef0f5e1bde37b86ad0d3a1bfc3fd46a78ff61be43e986a709821ab43cf869d069a1bfa37cc07300ee1be435046ff9a661bf63df86fb8bb2352237cc7c30d5a1a7424b842d087e1bde1a887de8ddf01cc03b80710f861bbc26284bf0f3e1f4c37ac4070d8a1abc378c42707751bbe14d85bb1a921fea373c4d109e11b960fe86c30dc714542d3843e8db7178c2f744898bba122236ac5dd05c91b4e675824c8da30e4c22c853e8d9f10c414d46cd845e0c1a29ec5670a791b1e1e3868a8d8b134425d469180e601dc34846bf8d3a110235ec53707491ade08d82548d6b0f1c6ac469188521a42358c1a70342033a353c07300ee12fc3e186750f5d18d630886348d4319d43e14697845e088234ac2ad0b391a4625e87c28d1f0afc17e468380ee01c4341468980ee01d43404687854a0caa341c40b07751a06284853e8cf31da433bc5590bdd19d621684bc8c7301cc03b807102d60eec2138638800b016433d8cfd11ae369c00280688ce701dc1f3854e8ce301e46fb466d88ae0e3232ec1931a8900fe01f809a8cb3157c1ea428f847e06ec14740f98a1e03e232ac4c51abd0d0e26385ee84db0d141a185ca814301d413682f30141193e26083cc8c9b0fc468f464b886209d2323c3ff1a3d190e0788d2c8c7f05ec2f7463d8aae0a5a31dc5830ae1034e02f80d28c5f13142f7461d833a1872315c573019d189e22f81308293066402f81488c3f04c401480a285ef245c17b42df8672028a16cc2df05b2172a30ec2891a25186e2aa82968c330ff40514617857e0bda30ac47d0145184e1f884208c17164c2f746098b9a17ba302c2890afd180e0e381e8851f098c14782248a3314641c846018ab2096a07dc075047e06ec07d45f581de06ba19ec33f067a172a2f9c7130bf117c607784208bd712c41d145e78086342a2dec92b06dd038e02380e285d304c42ee82e285c30b842de82e881f7098c07d45e180e236e2035c07100d50cde02c83368bbf01643f7403784ca00da2dbc05b13d916c61f2876a8b5b132469541b1898e06c22c8c5e51a5d15be1c28be482a301cc0a841ef80b207ba112c0750449055e0398156810b01c4042439780ee0e5a1b3c05b06cd07ce02c81f28257015c095439580ee0e521ccc077073108a603a8228873701dc1cd45538dfe1b422a8c6ff0d89153e3808db28a9b19dc336454b8cee196229bc6770c79148635f86bc8a3f1afc35845198d7e1a9a25ac6bf0d4112c635f869088bb1afc340445b8d7e18ea22cc6f10db5115e37886d2884f1bc4347440f8de21b1a1b8c71506e10f1e38a86d487831c5436643ab8cea1b9a1d4c6750d2d0e9e35b86e4874b1c442f343a38e1e179a1c9c70d0bcd0e4637d85ac871b1be42d643718dea16b21b7c059155d0db61f8838c86d717646b1433580fa109a18dc07d1a690c2e0268d28860b018c67a430380fe0e8a04ec07901390c0603f83a485f701fc1d442f58bc6153211dc07d047508c603e8230846b01f411a423780fa08da178c07d19d908e603e823885831794181429b8b9e116214bc5e30aa101be02e806e813701e404d409980f2026204fc079013d04c602f81308517173c22e42758b9e115a12ac5cf08b509462f1854e849f178c2a942338bc6152a113c5cd0bbd088e2f2830484431794180410b80f6042a0afc07b02bd057603d815c82c701ec0b1420380c60db20fdc06306dd07d61a08d1883e303ac68141eb808a34320ecc001152107060008a8c837f000454541b780022a220dac001150905fe0008a8282cb00045404161800229fa0aac00114f1054e0008a74829f000453e414b80022a3a071c17701c50526144891881f70c2c11240f98a1a00b207ac5570bdd0396378865481c7038403c809b013233a40d740b180863432056c01b00520daa054c501084902960c984f9035d028e0318370811309c402c81831a4a363c32186fd0ce5021e26a890a80cf19d4344402f9ace00042d885b70bd2179414d8743005e019c5768af314fa2ba46ee8537050e021c5758089040e07fc58685df06562b9412c8af9047e247c2fa84b111a20afc1848b5c811300040448a7c810f00bc14d87431bba02a457d402f853600bc051802f0536021c0008a87011301842e185b706560222043c00101c62a1a017c29b014a02b41798087005e081c19585b10b6e177c2f28944810f0a6c03085c30b6e00bc043808985ca34546e58d6e810f0294195402f815a0bcc052829b0e861794017832b127200040448626805f00045428a890bd22a440178cfb0b3a021a056c29b0e8602940a981831b4200042f48a83164e2cbc05681ff065609646bf8a9f0292035412a88eb0e9e0e446be40ad814a0a6c3a1832b00022a0c2e185b7015a372c68a82e4815b00043a18a8301ce3632052c29b015a1d0c6da80a501c60bcc0c180010bc617945448a910a6a256c0da87030ce20c6a052c29b0e86000454180b11602029402082d3157502b614d80ad01c7080c13c8061014a005c0fd40d3831e033a058c20300c236f2056c001151e02a613c85e31179029610180ed1b19028e0008a87040e2d5a01dc061007607ea050c7610451021e00085e30bca2a0c54582f30a6a0b02017c001005d01ae12580d51af9)) (q (ReplayFast.packedGroup 6 0x1d429e475785860b8a369c11511151a2636986890ab2155c3ab46898da61e8c2af86890ed91e8e3d186898d12142436c84590aa20e4c16785168da701c403a81db061e1b4a57fc6890dba2bee258834f07791d3e3a782f495f31724173419d833a139257bc3530ed52bd625f829a959f05045d14abf8bba080a2b7cabf17da15bc5f84abf959e2afa577ca0f06a627ba576c9590b11037e0dc827103dd00fe06f803e872b0cc41d78394866b072c19a4ac784e2177a2bcc17302150aee073806e856f155c286839f046506b607681ad03660adc15d84c3158d15de2bb80cd0af12bae117825895cb16e42d985bf0b8a08146b082791b492b8e025809895332eb409c8c36891f123c2498a00808b011468540e981d22a62545c52315152b5e02f8ad706ee0dec6424ae1898a095256fc37317d52b76216843e8e0f1c1c27a4adb895e12b456cc4c50862095256bc05f00ba2ed456ac37317712b4e2b48524959f0df41bd8cd4959b06f419b4ac78aba17ba562ce0102fd2b0e2298aa895832f9c1d98b9e8fa71f4c2924abf999a0e146674abb898a1b3a233c5ab0b4a119a1ebc55f012e0f5a55bc1db0a392a9e28385148c17182c031805f00ba006c0088aa702462aa4557813f156e0dcc09a8bb6956f017c02e813517692abe0318aaf15630dec1c08c5a955f018c02e8aad97520dcc5d34aa79aa2182c06380c30942139c553805f00ba0dec1b98bbd17ba04d42298bae95570dec6404aa9803e00441af4aa780c6017c02e8be302723232552c115088d2a8e2ec806300be10c42434a9f80c6017c02e8bef177a11845f1460b9aa2182c06380c309c9182e305805d0382173406380b5153e10843178aa1818e02d4212855b08412a7e02f805d153d182e02e81c10b9a017c25385d9044e2a7c05a80c7084a10842cb85ad0c152a7e648813917d52a762ed82269537004400e855f03d114662eb85191aa52a66107806e952308ec16182c0951f11e40984a8d83722a2e13980689513347468f4a87819602ec0d9415786760c0a095c4b302ad03de0c080f702552a161fd8545068e0c02541c39308b214e2540c4590d5d29fe09882ea906f044408a88368e3f044408a871e94fb017c0988021019d25ae0308da50046033a189c083062625aa53dc5e50bdd29e621885dd0b9529d61a88a5b8a121452527c34f0a29292e0c882628e1f134438785a70b4614e449285f88e1f134438784b69493125c1a886e49477141c28a83b709621b22519c5dd09051c0e28487030a7112de26884b693db050c27a49778abe025c12d496b82e218dc222495d851a16224adc56d0a4d25662a886ec92af10242c349418a0e2d7249cc939183a0ebc60c493987620ecc64246ff89920304059807f00f20094009835f079e0f542c984248df71bfc44f44a389461bea498cce50bf5243603f8079004a004c2ab890c87230e4425a843e925b13241e94921817a02cc0d74917852e093c2aa857e921b0d7c1ea48d9881e19a243bc07900fa0ab443b48c9821e05f245ec4bf093e1b3a45ac1db0e7d22ce2848516913f12646a5472382220454391488b8856123c22046a38a9a1a8a443c3930c1e161a43bc55d04b521ce1c9840f0a29219e22c853a90971ad429d48498e2617ea3fdc4d109711afe35f86e08feb1bfc21f47f184fe072c6d247ef809602723efc89b069e222a3e9c5a10b4e119a3e5c56d0c1a1c5c3d741d183a2074c2e547c78b96074c18347c389f2139a3dfc3e70666148c1b3454f80ee0f942a747af8ba617ea3cfc0ed1b090f1626083c50bdd1e4e0c980ce8f030ffc0fd477f838a08c23b5c5090a351da613180cf00f60c1a3b0c3b1075e300a09dcc0b02762fd209bc13709711d3e127855706051d0607780e1181105460c080f702a1098e03e8281019d0896155855f011e096a0ddc263037608fc11242959b6e0a52397c0cd017600ea393c47307fa07ea1dcc3f707711c5629d8711862a086c110470f8a3e1c6c35784590ace14e4386c5a10bf11c2618e82c304411bf628385168def141c2b485170a4e1bd61e086c08d4f13541e586a189e21a46290871a82bb12fc2f74125897e09d207fc0ff02b9048609280150241194e2b385fa86c3194c348845b00e20d84393807302dd1a461d1865386c20c4439345c181fe057a1b0c3610f8601cc03b848b0b821f4c26886c5014f029c35d84f088ab15542f743b98682347a1b0c07300ee01c41dc87d306c21a9c3d784c50f3e1bd43e1436186c21fec37b845487730ee43b4869106261c9c2e0c1a90f250ee63ef86530ff6173403b80710b8217bc2af855d0ab21e7c3fa87f1069e0ee2348c65306c21fec3ef86910f5e0d4437e469180e201d413a86910d5e039437745c186c21704384827506a21eba329c4bf0d4e1eba22ac7af04ea16ec6a4436186c21bdc3d787df0d42115432987690abe0d2c3fd85cd0bde1c262f187f10a121a24381c5150e03154436c46f78f8601cc03b86f70ce9194e32986a08dfb1c0424686fc8e031a8408786798dfe111a329c34b021e0c3c3ef807100ea076c12686530cce154416a85a90a350ee620483b886c31a843cf836108aa0d2c3fd85cd00ee01c41de868b0d260f1c2a587df0d121fc42f1867900e201d437cc30f0ddf076c12643619a621a821acc35900320d82363c40d0b17) (ReplayFast.packedGroup 6 0x28a29fc3151679088e6ac8d3f0726116426886c5096e051c2d385a30a7e2a5c10d82228bf7159c2ea85fa95e3159c29c85a10bf5232618e87090bba2bc2072c6e10726199c07282d5049a02044644753885a1d4a59ec2c30bb62cf25a8c3650ca12d3e19d82fa969b13443c74b4b861e23ca5a4c55b0c112d1e17f82e2966b179459a4b45861e23c25a1c30f11d920ce26888329683076c42f4b3f861e207259ecaf104412cee18788f6967313642688a26966f0cd41104235860e0b041408234902b0c44187881490bb076c42e4b2f8b562cba59ac2c30a85088e18a82229667173c2ad84c514f5288626c8a2096631b84597c6670aa20b54597851a86c3007c00c8360965f0d2c087825495a715b456989250f5d1a562ae8694965b15b45074b2b8552097a594cad3124a2c72593c42b143d2c960ed885496470c3c0ed8d1a964317946794b1f86761c8258ec56d0ba617e258dc42d0fe92c660a38a788d1b1a343704b17861e2c42575caeb0d3e10fa58ac30f0e1d2c4e37086670aa216a616a85a90a2d11161a884449623076c486409981c20262579c4c115e52c3e2328c0c8d03086c3404a2394461b22586c2c30e120c742ed833505c52c2e2ed82e29613142c2b686f0960f0c74581c2b106552bfe57f83a296031c2418e8af095ff12d43694afd8562167257dc5db15cd2bce20b850295e30cd43ab470f8e1e1b82575c40f14b52ba61c9845915a52b9e294822695a7142c2b68538954714244394a83861e23a253cc2c3063a0b02024c0490135290646c82d494771b24365854d096a111616a85ab0889288e25a8446868f0d1c2884a17843200fc12f46f987de1be2508c42b0d7d283626a8d4e9287174c532490d8a121c2a445c50915051d7e5288a73146a1d7c53748358baa136454b436180fe00b408e83609067135450b46b7898a0d5c35b46d98db2154452d48278612250a410c0cd10e91d7e2b4875e903f15b45204803854a097a3fec19105811fae014801902451f9e25a86c88fc70fec141823b005621d2241c5c50b72120a3ebc2e50f9f0654082815e8f9303bc21247c3862220d22bec3fb0af91ec60a382c08f571af40b847a38a0e21ca3cfc40d0e0d1e6e15e82c08f2b1bac2c34791881a161a3afc4d90ebd1e3e2e985690bf11dde2458d508ee313446a747598eb228423b6c9c90ad2270a3b1c2c30ec51d9618888328ec717342f285db0b951d7e1b28cd28eb315a450547438ace15b45064675885a1d0c33a4753896e1d0e6a0843e8b3314bc2cc472989b2288a392c439025a1222390c05106bd1c7652e84d114a11c3e2a88a748e03104c37cc3fb0b391a3e184868e8de30d9429246dd8916352217bc2bf05ed1b4622c87190bf51ad62b487ae8d670c2418888268d271c0428b468d8aa21a2e1a8876a8d130ab419541cb839609fc11d468386120c44410465786120c4440f40a1830602822f0c0d50bc119462e98ad28c730d3c51d45eb81ba0da201bc0d9006d16de1868d5c8b63156457545798ace1c3a095c1850255150e2e78a788a7b09ec3cf453783261f0a137c26f0b6d12c602d85b0872b0f6c1ca43d789920f5a21ec4c112190ef60c78130877701cc2f1807715e6349c578807515d21d0c5738def077a2bf2178c5e502c600a42f18623019621d40cb802e82df1284551416b84fe0bc2038c16f0aaa05ac3f3868900e201dc03a85590f1e1dc21b0c33b04a905be0b5868900ee01c403a83bb06c205bc29e87e286c305ac1dd807700ea0d8428586d0877b148c1b043bb861e05bc344807700e20eec57f876487771a2403b80710aba2bfc3f3416f8ffa15743b6416b80e601dc258816b099a10f41de865109621a2403980710d5e1acc21385370d061d8c0d483bb02de1ca21dec16b0af21564266807300ee0c3c1de86390d150ef625887210ab21a2403b8071077a150c1a987588af317ac344807100ee1ad22a1c07700e21a241de834b09621a0c3b185590bda01cc03a8777051604940c98d090af230942a18c208ca312ec3e446399a7e12ec3af443d896210f4266807300ee1e542ac86390ca234fc36e443d8cae15643ca416b82d610f231cc07100ea1d4c3778790887b1a2403b8071087a156432b83930c721bc232bc30f0ea518e62048688887b12c43ca416b896205ac3b184b10d121a0c213868b1a7e01cc03b843d0ab21b143e4443d887a0c3c1c9443d80e601dc362875e87770c4418787290ab21c720b5c4b10d1217b4039807700e21a34281840501de068c0d483bb0d2614dc21e865702d61ca4188816e82d701dc0388689080a0eec349854b0a6e0eb42f6807300ea156404f8639021e05ac39286f90e3918e6039807700e20a6c145810b19ee309221ec3ad087a048431c8559013e045403b807100ea2ff42a18c068c731ca40f186388d1b12c434487770cae122c03b807108120d341dd868d0d3a2a92390c79b0ec9195e039807100ea1ec42ac87590f560c3c0ed824d0cae116c0d4816f0e411dde258868900ee01c425288030fd61564204834f07761a342a8851d03b61dda3cdc5590fc51d8e344807700e201d43eb85590ec61f3c3c7c30f0a7b076c1268afb0cad12c6258853c8dbb12ec3c744b18d1201dc03886dd09621ad620483ba8d131a243cd855f0ab6155c3b287e70fc60c3c35a853d80ee))))) (q (q (q (ReplayFast.packedGroup 6 0x130c5a48995048217442b3813711fa088c4fa413789b204dc2fc81470e2e0b2c18342418b9a10ec0a38567026e090447e41378baa136421781370bf1106620c85398352029a20cc5e5014e130c5a48418897b1c4c35a4419935a26ac29d88ea882310b421789f68447159412040e58832104406740a781ca088c0538a568447039411180a714d1088e16180e5014e24a418785a5148e1344111860d072635644f5871708b234fc59985a314d6086c2b384bc81cb0b0c07244bb8a722a0425d40e5814e03943498a5c8d17136434546938d26232407280a7147e248c0ed8b3914b21bf45368b1c8d27039405389b88d1b1a8411082c1066a056453f468b885e0e8c41a851f062a1ec425c44df86aa0952234c4df08d114ee2b382408597086c36b8b7e81cb039446485a501ca10c429d85cf014e17743e38b3b0746147c2d18335168d039629d85a5098e029c072870914f20cd40a387570b761344345851f059612e40ed830f0b4e16ac598468b8e360e8c1878933163a24ba072c53b0b4a131c0538b3b0dc2356469f84d10b46086c0728147059612e40ed84290b4e2cba072c60d0e2e0b0418a88350bfa039448a453b8d16232434580a714a2287c28484d50e12086c526856d0a762c72345c0a7135d0cee09889a50df60c5419d45a5814e1694504892914ae27043458a468b4b029c2d2892303b60c3c52e868d0ea116963a885a50d260b0c0538933123e29e40a387fb0d5e147c22c871b16b224ba1d2c3a50a9a045416a46938b4a1d440538b1514a21a2e1878d591a7e2c643fd45a58ea2029c2d28693123d1696053875116761b8434e85a5084e29422d2c0a70ea22cec1c9840f0d1503962d280e48f230d4c5118af68ea3029c50089090f220c3c53c8751119227da29dc9250a751e4605389968d272cec3494241848218346ac890d0dd60f1c2c48245847e2dfa120c2410dd61b0c36b88b3048a2dfa36cc6d916fd1d460a38b8513f51c162ad8b20814f2c34053870513611ba649886e88e0b2c34053870513691c3618a86fa8d17076c3454705961a029c47680a716862c4237dc5d5085e136409b85fc8d43009c5af40a7961a029a22ec45d0d911a0635085fc8c7329b445943cb89922d221dbc30f1235029e05383b711de0f2a25ec70d0a750f2e4de8983044626a21dbc0a70d020f2c26884bd0c1a1aec1db840716f50ede4c286fb076e25f225ec0a70d0218e45a543cb89a212f41e588f3071e2ca447843cb861e088c30689a10e2e0f2a25ec4d1130a239c4bf85090baa10bc1878a97097a2d7418a81470f351a0605386808df7131c5a9834b15451a064c089ab11d60c3c1c9840f0d01168e2688221060e0c540a38a970593168c25c4249898e2d4a053c5e509922d2405389bf014e26a426888ef0c1a1c5c3c789ba814f13242f28b49014e092416489ac89e712746a742c9939223d418781db07261b84207869d0ed60d2c5a984271329092626480a70366092447588f309a20b244748115113e1a641618d3f16de1ff2164c5670ea21324164424983661324053824909a2182c279830f0d27045437d44f3899213cc4c9830f03b62d4c29fc34b1a3513ce264856716ee0b262508b530d9e046c1aa82c909e509264d58567049229244c5424996a60d2c3c8895914b509062848589048209243498b7e89e71c543c840a79702051c2f284c91692266404384f3122624743828493014d13ce043890b171a24442b3853f0e36148420684f28a7f14fc2ff490b810e242c5c5891a93332e040a38998943b134426a8a1c933317942648b49171e2d54187860d1ab21c5c69f8999171a12e44d085a3173d26664cc89ab0baa2e7e2b385f8971f268c4d68b8d8e0a147c38d83cb8a7e0f2a5c5c5d50926159c5c4c6a10bf12e1667887049707159c5bf408789a2021a072c1db01c92d562688b5497030b0c11a830703a62e043b146d18da22dfa5c0c2c1046a009c2dd8307066a0c945be4b7f8a1214ea5bec13105cd23be18788ee849b076c1268b7d11651f1e2f287c704692df62a586ca96f712742774a49881a29243ca4aeb86a210b457548678726142443347fd8ffa08d2340c34f0ed6076c4754639861e239c203838f0c7223c21dbc681076e239c24b8351061e2c6a340c49906a22d2c58d4675871e0d4c56e86750d3e051c22c8681060d2de619e835c96c70d4c5b14b77931e2c5c474443b8bca08d41838027005610ec0e847e78fce14725bac42b13312dce242848707fa13925b4c017004e2da25b8c4370b952dbe0a387fa96db13645b5cd3f09712da6091809c96cf13543c746f38a421bca025c09d009605f23fec017004e1ff238ac6eb0dd21b5c67285f90bfe168438a4427822a227a1dbc42d071e125c1a68407087e0edc213869e813b05f4070809c8ff710b43fd47fd82461ff25b1c42b0fe9123e5b18497091e27da5b1cb6314012d9603d802304692d8e2468a2696c304c41704b378a16159429d4223871e088a3fec7fd166d06ce05980bd03652d7e0ad82348597247c382891485930b24165802c96b701ec03c817c897b356469f8705097a25fc1c789a0966f05f407081b286930d24016433b966e0baa180c33b060115e61c7857896b3142c2b687150f5d2d5e26a85d50be52d5626a89988eaf0c743ab4b538862128413a46c587fe) (q (ReplayFast.packedGroup 6 0x182221dc567087622ca3f1c409069e1dae2c389590a29194e37587170b121dac32947db863e0caa3ecc7bb0ed615a457686fc8cdb19b429247d18df215cc11947cd862a07b417147c788ae1c623b5c3150ed51eee35a8a6d0df91ee606e83df1af91ec618687068f37063403d80ef1b591d6e0c8875a8f2b01f413f80ce83a708dc11881d304651dde07584f70b210076030805d0022007415881e9042107f60fe867e8c5f156c31747758eea1ddc30584ac8eef1dd430587c10eea031c06184e7071a017c54f84930272324a17cc2bf06120be23bac38d09aa13443dc473b8c1e2572294c06100be118e2e385b905cd0e361c687da86e30afc1b8438d8c16133439d806300c2017c29485db15f60b9c3ec85c9057a1f443e684890a0e1eec2eb836508c60e3422b86508a531cec06380b500c6017c02e8a9d0a5210943ba8c89176e0e0409f8385190230cc5618c8a8eeb1cec29480c7016a10943e8801f00222b5c1b2835f02de1eea3b6c21b04b1166e2ae82ad0b351dae146832a8def174c37b45eb84d217aa11ac09704690f462a487e2879f0f442f683ce8557148c3df8ab303e50a7e155829f019d1da608986be8ebf013c1ad811e8ea303bc48c4637885a044c22086370b6d1a3609684870d1a121230bc21d0c2d1c6e2e385b905c91c560c68d6a8afb2ce42be8a3e8e1f02d406384208e1b17745b846fb8aea1bec2ce417f871e2b4a0a9c1b502fe054a382c07b00fa0c1a37dc27704fa0bd2378c2770461181e0ca813082ff1894303824302fd1b6e54c813f026a2eea368c30f0612236a358c3090c2d1abe140823a8d5b178c0ee8ac48d430b9c171819902611a4e1428da48d1b0ff468f42e985d20b82208c411164e27ea345c2e70ceb04242e54633852e15d411845a3858a168a238c4710b95179e05c80bb0b01168e163802c8b230fcc210457d89aa287a2b7c49b093a280229dc9790ada25d2275c5dd08720b1c2e544c3885e13646a943c5898e338c016811905350ede2ff87af149a134452c433b812e24b217dca330bba1724171424589aa134445142418bb60902081c4c30c11040608081030b95090616382e2846b132432c40a1837a02820d3c407069a125c66341a18ab21b6a06bc0a70352035c24581a7034208d46a884951469069e06b848b034208d41618b171aa2069a11ac5cf05860f1405341a181ae06842ee8235091635244e54235846a035c0d085dd0dba2cec387423581ae06842ee848b1a92265a0d0c2c3046a2d2c0d0857c846b035c1618b170eee069e59d89af0d1624520d0c77701ad054624d815082b300841db4151892a27da06bc0a70352035a09bcc8515562ed206bc2c3026e173c05381a70e0a056426185e501ae22f4218811b04ea17745bc40d7826e173c05381a70e0a1a840ac81a10262090412280d715ea179c0a3833a81af029c0d0858309d6059c176817702e616441608235193230a463c8323003a00ac0a885a305f618cc6568cab0752035c1d88d10834f04dc2e780a70586069c1e2c8bd086217740b987c6834f069c09b85610b9e179405384c30bdd069e05384c3026e090416186a116ca05640d381a1026215bc57a828b0b7610cc1ab868d0a76342c19180e504060f122b7c0a70342069c1618b65023605cc1608235060e0c8c00e802b066a03941738d0b157e0f16295856e848335440acc1370b9e029c24f84a51676090438282c3078a091416185e70afa05640a386a1014e130c19d8255069607243b5433b858616ec19d43c5826e09040b983c48ba317542e98a30878b11341618b65014e173c38284a51676127c1608235060e1f1c18a832506460074015821b0ba22afc2d1857d05f613e435884030ac61b42122cb3b0789090616180a7048204dc24f86a10489090616182408c73076c497457d94a21a2c51a43c583b62454345891e84832d9409b80a7094a127c2e784c30bca17bc2b08241064a0c8c2be83070a7603940b9825506aa0f142bb820309f2100c358453b900e200429d87748afb0c5405384a50b9e086c17f87c70ba2272c36885670ada29c2120c5e5014e130c09b85cf0bde15840538137093e12942dd863902b20c8c2258315098615ac27c8175079e349c2be875f014e04dc252844b09860f3c1c5849f048226ba31cc6a1014e0c1c19a81a116f9179e05384c3046a005c04e45a58672080a2d1c415083a1da2109c2170bce084a19dc33b135d0906569892f146209045384539885a2dd209bc2c3026d0ede009812316b50b2e2b286f0826f04dc16583b68973076c49a443f881e14721dbc539076d10ee3618794876f272c4cb8aeb135d0b2e25180a6826f04dc1658539132e26bc4c3867513950b2e05381a90596051c21d83b71326268421684d909721ab434e8add06a626121dbc9db143627e41db8b62887710ec21f89890cea25fa21fc2cb028e1c3459e443b814e130c2f286090ac22bec43f42cb814e130c5b48234826f029c09b81a9059510665b58d588597272c59d82cb16222452165cb3b0d1626ba122c2c10442056419a8b608483159c2ea84d90bf21c5438b86390b121b5c12241378a72106409b85e5014e130c5a4899305961744216824106a2051c21f82c10d320c543b689308597264c2e6843b028e09062168351087e1a645b689a0826f106457585e5014e) (ReplayFast.packedGroup 6 0xa4c2a385330b960e6c1998c0509021b121edcbf710ea01642998549014302845fe43a9952a2a4c1d48c0d07d20f946028c07039f1b140e789bc8753037c54a8a93068230141ee8c0907520f8c60343a98afe106c20e8a850b9611fc273434188fa1b12177c00d05be04145fb818303d62fec02c8073035a00a40328341181a0bbc1ee83db180a301c23e81f485df00340828bf7030601cc0d681eb17f6016416f80650042006c06f83d905dd0d061f4864718090b7e00d802101be034406d80cf07ea3022006c01b0042037c608800d01a2036c16f80ce80d314cc1498bfc801b30440828bf7030607ac5fd805900e606b41a086a91b4e235c67e83a908be27e4602852306ce003403443a993ee07ac5fd810517ee01cc0c18341005218641cacc050a462b1a1a0c107020a00a41f683e107d630346048c0508f60c12149c2c1047507ae1498c050a6e0b746008293180a009c6d281eb1822006c01080df0ea107ae00d802101be07ac16f82ef8e82033a16fcc0907e627da0f5c1eb14b50a4e16e8c01025a00a436280a318220ff44fb427387360bb427b41ad835a09840138da505262ffc133827285270814607427398020b7407641ad97f609c4600826517fe00840d6801b0a7906b65fd827318220ffc602801b0a6e09cc60880df07ea06b20e7c3fb0a8a21d20e6c293152a2a4c0e681cf08de302c01580171a3e02ec1c28b93040e345a149c02b040509ae00481ef82862e4a06dc0db033106ee1f683e51822301c1a0864681bf002406f41b981b206660048b9281ef300c67f8c0481bf037c5c940ed97ea002407b40df831e28c206ec3eb07da0f9c6028c0d0332301a052c2df1805011607680d280870dec602403b8702300a004cc0f00863014004803b1801010e073804317f6081c23080191a2d010e07380431822191c00c8d0a808706e4600804317ea029409e8c0a8087039c6818bf9057606e460080df1256197c1078bff0bd630241f8818f13f2187a01dc03b17f6037415d4009808630440dd8bfb00120fd40228c088377039c0dd81eb1a2d06ee0dd81eb840e303a0ddc0170d2506e60f58008814b029407bc1391725029607380a51a16303400c85f70c8e304206ec0e71a062fe406f892b0cbe191431486410dbe083c5ff82710372010c60880dd17fa01f414181bb019606340c78a6d01ee2fda0ddc28300fa039c02e89111812011406740dd8086039c6818bf9047e1aac149829105de0374443400981ce01740c881bb180a010c6088289001106ee02e80e714962ff46818bf90576083c5ff826b037206440f786410dbe06ec2998777146630420f5c1eb17f6081c39741eb87ee0fc41fe83d900ba039c0c88777182207ac0748bfe83d709cc0738d0317f206e402c8c0700ee303460480dd0b0a07ac601876103de1904324892b12e60ea46d3839509a634423bbc2890c8e0ffc01280ce8e4f342c5c9467b97ea0b746004675820e19d207bc0f717e913de299823a88c31cbc68f432f86f60df460484f7181506b6132826b17fe232c5fe40a583d6300c27c8727180a2a5407380a5035a0dcc60441ad8eee34141e58ada808b02ec1b98045180500ee0218c1101ce0a1c103803a80df06440d6404394fe039c0228c0308c2010c5fc832f17f6081c037432f865e148c33d88d71519118622f846115022fd2230c46508c230341f985369503063c098801514ff33e429bca1f1811118622f846108ca302c29b8c0c94db039c02e80d3019e2fd40c98b0e943f287c52dc37b172528fe29a828e80eb01d45664301877e0c0251ac3bf180528ce29a8d27180d28c609c8bf4943f0dcc0f58c02943717dc600432f8a460cbc1f5836693f311f44fbc5f7181927d64fa8bdb06f6331a4fac37306ee2fa249bc309126d11de38b83b688df11dc23785ca93b7276c123823f182d276e609824318ed26f624085ca8dab168c36a48138222045440948d1861e0c2446849b58ec2317a1d9c9b518d60ecc60449b5876a0ebc6034839822a20e24d5c4c716b5186e03f807d0c351d3620584f48d7b0c24187874c8b6f1af42db499980f201f43004985848e090c62049818abe33ca4bfc0310bc125f603c807d12bb25744be8b95047e2e624bec243048e2f12236c0c1017a11b427347a18fee1f543f987c50af21e82382c2c30e09245e06080bf00fe01f448b495d972e2f0c1258bd092b31fc457282f4926317342e784aa925b2d0445c483f845e1c222dac2d30df9125e504849714ad16be08a883e890f16bc2da805f00c6121a464c0dd119112ee1c784ba85fb0afc10e82fc924b13143fd42a7854e097a1a1c5cf0685066623981f480b7173c17182e703321a2c2a1813080af015402b805b176d11a62ea84690bf924762f6825a923722f425f849f1233013c13a4913898e0952327c4170c9d244603e82830ea1242e141823a8e270e4c22c871315e123ce1f881fa859313446728d3f059217e20cdc19b09d123c63f681db0ef123b62e7815c91d700941ae410182020472474c1d10635053e178814e816f02dc065842286030fbc18048e786f630ca303c0150c0d236e0aa85ee919309a46bd85ea91472ffc5fc80fb17f9181e014835c81d703ac03741038ab2040a19bc1050c0d001e003800d066d20d66bf82109003157412c47fd80a207a23fdc5e30aae))) (q (q (ReplayFast.packedGroup 6 0x16660083f101be061c0c58bf5181a11f427d84e680a300141dc8c04808700245c9804302760014602805103763032028c0dd1822001460284730f01010e0028c05001a037c098847d181a0f7c1f680511811001600680df008602bc002404380b2287c60480091726002c01a8bfb04ca010c0078c1106ee300c0f98649075601a41558c0707de0c0405085330c7501a600680df08be04a40344059801a037c002c0ed0c4e0012021c52300a1001600283e307d2301c0218c0c800b287c604800b006a2fec13281b9000a01460078c108087287c60483f300122e4c1bb832f146a108201ac009172600d46048043006a302402c80cd00122e4c271803a806b303c0048b93152a2a4c01a8c0506da19341a2870d05b628c201ac0ad006a33dc603403580b209fc5fe82871822002c0dc828d0a6a00d410088a2806b016413f8bfd050e304405680cd001606e40288bf9147e160c01a4051838601440f340ad8012036c5c9405980c2037c02c8c091b5e301c07b80ad180903de02c8c0900c2037c1f880cf004a1932056c0591812018400580df071602b460683f30f2a033c5fe800f182214d407b83f300122e4c197842481ef003c6078bfd0372160c2c9828f04a22fe41008744815b0164604800b00122e4c1be800f18163044082826906660f8c03b81b900122e4c02a8da719fa03dc25880ad17e903de13481b900ee00245c980550c42019c339865b01e709a428082990b06159420f83ad072d016602c80f6801703cc6048bff00b2002a079cbff0016303c0048b930b2e0fc4079400b981e301400581830b2e00d206cc42301b2341a06dc377180502861df8422806b00245c9837d01b61092005cc050016303c0048b93019a028401a8643025500d606680c70182037c1948c010212304450f8c09006a27da050c0cd018e030460780091726037c105820517f22fec0848c11151a192433e837b181200d41f78c0d180e12c43df80a117e9042600481491725002e0048b9300162fec0848c050a4630440a4c00f02570dec6044109981e0164604859707e223cc21284a30a5501660048b93070a302c518800d01be2a3a005cc0f040a01640058c0880b3303c10280df04f225ac02c80f7943e301202cc27901ee0162083c00d01be04c2082c189031619ea07bcc0f040a07346d240f1870a302a054c37d070603da007c00f181e10143a08bff0b1a0fd40548c0b0afe06e41308283050e2ff45fd836f1256197c148823f17f207c40f740a98b1a0fd4054400f981e16341fa80f1001e2e4c079c4250286036e2808c0a81b3108c2608424815b0b7450d40a1801a037c313407584f60ca469e40738ab2097a034c13117e9001e2a4890a800b148c002800706cd01661f88c08801b066451881ad01e600a454a8a93020a041c0848bf700e600340508075182209f41448283050e2ffc6008bfd17f606e4179805900d230141a08c0d039e301c09583e5103101a6006807518220a1c5fd828317fa0dbc006807518220a1c5fd8059020a2fdc1448c0105062ff417981bd04fa2ffc0dc80a1019a01cc0d680290c8224ac36f8da704520f8c299806880eb0364320800d00ea2ffc13c8bfb04ee2ff4056826f180903660828bf7001a01d45ff827b180209dc5fe82f304f22fec0de80cd035a00a436f82290a6614d4034407580ea02b46024075820a2fdc006807517f60a1460080a100e600245c9805507d623242fb8c0919f6303203ac1b900ea30341f680a1020a2fdc03981ad015a301429185de815b003406680ac80eb00a406c83e107d6302403a8c0481b301640dc80a1001a04145fb8073035a00a435488d701b23004050810517ee01cc00680cd005218541ca40d9819a0a045fe81bd1516185460240a1801a03340828bf700520614606800917261854602837d181611d40cd407588fa0c12006c00d00ea02b460240758042006c06f800d00ca033a034c875180d019650f8740801b07ac5fd80d900ca2ff41ec8059020a2fdc03981ad001a30141fe83f707fe30346038c11030a12cc29a862100ce0282006c00d18120054034400d81b201945fe83d90176003460081eb17f604145fb81ad00420fc40a483f3180a30446068523030a01d206cc00d1802037c06d8c0900122e4c06c8bff065215ac1358c0a80cb04145fb8065030a30341fe83f3030714dc6024065802a01941fb83ef180a3024034c0bb04e501960828bf700e606b41ec81eb17f6016403286310c42019c03480bb01e600540138c07030608ec176812b181a0ff41f98c05181209ce1bd87268307301c60883d900e606b402c862100ce1aa41d38533014212cc60683fd07e630146048523066615c4204839681430f64014801507360e6419883ad06ba300a034c3d901e6009c1ff840107f630146068c07096604ac1998272801b07ac5fd8059020a2fdc0398107035a03cc01383150306003416f82ef0c6202841ec83ff08020fec3108c05181a301c03384b302560ccc179806907350286014800d05260b7c0828bf703d62fec08381090042006c06f80cf0752160402c80df152a2a4c29983db0b96151c05043db88fe13a2149c00d05be04145fb8073035a060c0f58bfb00b200a408381090042006c06f80cf0752188403382ef0c620c540798027152a2a4c60683db180e12cc09582f317fa) (ReplayFast.packedGroup 6 0x31e26487fa818b0e3c38140c38b9e041205ac5cb00df003c07c40698de604ea031c35504e9018617f862280bf0ca4037401d81fa04c200dc675026100460f88b9a801f003c6a885db02de006c18680108037003c30583e70ee900460078aa91a92004400d81230e3e00741f2405d8a160b2a007c00f018a018402f801f86520b82007c01f018a003c02e81a900c612ba02ec01f001e007606180b50a0206ba007c749001e007c062821f018e02d40d48775084a1c3c24389810039003e02f805d0036004408e800e80c7087c55086550e1d007e030805d00c601a408f8749042212fc2e7806100be007c1778254803f087c00f801106ba2a6c2f7411f818a01a40d4801100360472034c06900c60e3410f805f00ba02a42068407100e0ce43d3406980c201743a4821103ae043c03484ad07bd01a6062806100be0b8418e8787062a0f8426682730cc633942fe85d30ff1018e03480c50036004403181a9023d0f9e26683e080d301a402f805d095e003a034c0c503521c7c55483e480c7018c02e8aa9095e01a21f2c06300ba2abc6338c5f06ee2eaa186c1a901890a5e186829687c7041405340ed812e03b21f0c06300c2017c177848887bf018c02f805d0f821fe424a836517c204e4645416f894a05bc3ba40c58f2e0314061806100be0b8417785290ec60c9a1eec5650b0d014636086cb0c22152c2a6805087b70c4440d43d385e60a0466043bf880e10344a640098012095a1d8c3e111910eb618488d483ff07fc39643ab99c609521d4c42f1315073e49c81cf18360ed464743a7862220b21d2c27312cd0e6e20e859c873308bc300439793a20d444f34395861220421c3c98500090e161e98ae3079907f62468d3303fa0e1a1c1c507149d0dfe248842f099e14620eac50f03a90df624c863686f335343734375802623aa1b7c07904ad0db62e385c5025a04321b4c1df03c200b2092c43102490d9e08885ae86c733943d7435b94be126450a4349840a072c12b43458c0e09521a0c4470d4609ca19dc309062220a219cc5cf0c5d0a3e077828e84ff174c13f43338aaa1f42176c5b305d9066e2f1819a837701740dd4331898a137a0a9c8e102a50cbe2ad864e8207178c081432d855a2002182c27b0eb5062e0bb818a832b10c448d40ab832a02aa163c2c70d150c062aa863285fb155437d42958bca1ab206ac55b0e01021606a829501090bbe2dd8af880d301a44fa837d06f20dd45ec406980d20bbc1c1837f17bd0bbe661838517a901a60348cc485db16e42e385bf03110b7e22e8cde85b70d8c0f682fa855715741a142998ad209e20f9c36503e501de0c98076852f053420c429389b20702148c55f14f50a3e1fa800c851312946a8428786b23182142c5070392293a034c06919950a0e28b88d904e50a061408a710ada29ca140c5670ad229ba13fc50b12b509f6283878f0f8e194213cc6e90b0d01662b4805884eb131413a41ef88a607ba13bc5010be107ae0f589db1829013e027845306b6048a139c2bf06120b52137c5e500cf0b0c18e806714f109b62ab8b2084d7076c36186650b51098e24c8115074a16ac35f4261843a1a3a0f3c1e503ce15743c1424386a20d3c4ea423f8236114c1a4422981be144469c8017023907ce2eb86a507821f4a0f8cbd907622f5a0e7c9391905070e0e181cf112107be02787eb06bd07ae04089db18ea092c63e41cf869a1f7a0e6c24b048632820e1c3510fbd06f60888838813f038404f41bb81ce292a0dcc3ef060506b610e8b36833715643044199861a16da0c5c0e1008e026a0c4c26d0405061e2688b888307060c206840713b9060e51e840d081223e44f089e302d3076c3ec41498ab208bc12e413b8816161a095c4c5169104a62ad8ce68213207c52141078aba078459541058bc6115207bc55d055a167a079c5750c5503c61ab8ae081db157c12f40df8052006408e40dd822a044441e40db926a248c20588fa815f01fc1fc8792815b044442840a9815230d409f8bb8815304d409c8baa814b286426a8a388143287451e40779a42139a039c5bb0b920b92034c9f507022f82033c5cd0bb62a746a88b0b05ca0cac5728471066d0196102832a80b3141c3b54051857e0c440ed82fd043a1bbc0b482d48087157c19d403b8afa17e201ac5c70b720b8a007c6db027a050c567400d85123612005c5770afe0fec14b400980e6072a002c0ed020e00146028479181600245c983851812041c0028c0508f2302c00480a917250016032800d01be0014602800b001e0ff4606818917ea00d4098400f806a003c6048005180a00245c98381014900d6005800f181200146028009172600d45fa8189181a11cc0784035801e30240028c0500122e4c23c80f08017003c6048009172600ec0028c05067200146028d1f00122e4c02a800b037200d45fd8265000a30141fb8c0707fa30342a7865b001e30241ff83691821003e0078005180a0fc4031803517f6037c033805904c62ff402185bd0d09010e0028c0507e2347c1968051180e304406f806300ce01641318bfd0a6a303c0218a9515260e5c1d684230c26164c27f406780a2301c03b8069001600d45fd826503720144603807700122e4c02a80430c42019c60886730cb6001460283f11a3e02a419680f3181501a6021800b006a2fec13281b90bbd)) (q (ReplayFast.packedGroup 6 0x84412b800906560bfc53c4361854a1a1c0d5831d07be0a9401f8d0b078a095c00b86ae824b127c092402980520d8220ec0290839017e3ae805e87d314342ba40638866018a110c5e5044109ee19883e8847f046411f405f84f6017a1a4c201069117de1a5800e8beb0c4418488228bd7173c2f545f18ab208bc00545eb8bc615640ae45df8ad2255a2d2c5a5169e100a281c4c7002a046c1f3433585860c74384833507f110060c782e0872b0c3c188839485370b146d2428f88621b3c14d828e8773148c69085f107710fd645e81950862127c147c0df051e04721b8c31d0d5d0bf6152800285eb0dc434c4233835603ca118c3f50802140a0dcc029004e08cc17a81b905fa08c205ac5e301690bae01180250a210436175806180c204321f5c3eb1165176637e897080d301a43a645c794020d4c4f245c190ce284a07ac4c101e916fe2e88a968963075c385447f893a12c20d3c359083e15bc25781a68813102423f45bd8baa174c514452586ca14922dcc4d90be516de25684e719b116ce0fb81f9053115962b289f0873724cc551892885670acc1cd43f987f20b022d7c0f305e9149e3dd87cd0ded111e28385268603155c180417f94d227ac532817f148d0e6e2f3839a85db15f466441cf9a96111c1a989de82670ecc0088133039d07d617681f48b47321c5de83771919069e0d3859b198d0ee62c0859c819b0ee4066802b0b451506245864b09cd14a6037854100fa14a22d5cb2d1425149628385250dea145a269ca1309a625422c6c7430eb102ee3e386b4813b1c5404e40b9817202ec2bf45418aee01bc2a38541017e16322d1c50d0465166e2cd85a3141116a60eb84818dc2243468d855106a212022d1c34d06a227aa2cdc34f06a2275a07ac5e301e9165e283870a8b27129c25785d915cd033668f8647077203340e943018bc61952119c555060208ca01dc5d100750a66118800a8413174c14c414b8bc615dc001820b0412052a2c6c50d0a5234742bf4575873e18f22b8ca0f093229622b5ca071a9629122b2c3531429153e0c38a468a9719e44ff45498a5a2a722a2c5570015115622a8a068a7b27f41a689e08a7314c40a5441b9132134444b40e1883603841e7445388a61d7a29bc847148e25bc31b8a088a6b126c450452f9562317c1bb8c6689d72ab45d543b3876626d462e43e5893624221dac49d117d050e26384c906b104f61f28143027a2efa05bc0b7076907d60fa8534815304dc2758135155a02a227bc52f01ed04de09b84f715aa2eda211cbf30272325a0c8c55d0d1206440d780ef0bce16721e2c55910050ed621183f5078a03041da45358f02093a0d3cce113e228540d38a5e8017002c17a453397ba2b7c5f1452985ea094403f806e82272184432880b0226216227fc4ff0be903de43b80f68a4702e406481ae80672f245e58373178d00c601980310009145609c813709ef0e041bb8c8882a7054c19544eb827e04e447380a8892b125448a44e9892a22aa273c49d092a289a271ccdd197e161466a40a1943a02821c7c893071e22da089c11309bf0d445118a7489a708744844407880e27c2050ca2509b20282267c393081e0d4428a85a70fe912c620687b083fb10241a6836503f90ae605980bf05710ea629c83a8890f099c3dc448194160e0c4e943dd881a0f7223fc40d13c10f8e2838b5082bf156c0af426b8bca0f8a06bc4c901ad065e187826a80c3065c030433188660cc223ec17908a2048211fc44d047d11ee1028958854f1894474424d861e093202ec5d700b909762af808f054d08ee12f825d053a08ea239c351069e251a238c5670ca50ea61d4898888df0c3c42a43ad861e0eb2234c309127d1196184893c88c30c4441843f790660fda083c091020d022e0458106814b072c10b4085814a1344394403d807a0212092c8bd01be049222fc55f0ca9117618788f488ab0d344f4442186120c3c46e441d88720a3a130c14704c1106618783090622237c053881687b70c3c18483db014e238a147c5dd0d1903de2cd80f7051e1a22209c41b0826033a1fec38f15d10fee69c84ea87f30cdc17043f7944228da0e9c1d304a10fce187830910a504ee161813b058104960ca81248537246414d435d832a127c092c35d02490a5e21784d9052d0b9e161831d0fae29e2171c4d9085e0b8c1738315024e11a21f8c1d701d90b1e16386a087df105c0768043163e0f5a07cc4c901f10fb624f812480d709a40354345843a2e0a15ac2a5106a200a11cc1d10471088616182ab04420b043f887cf05d5057e15a8d468217042c0af85c106890f8e15585cf098e0f8a157c1db04e50a8615782a1019d0fae36083c716fd0fa608680f1005907ae4ae813903d50ed6037824e875f073c09c801180222b041d783b517390f9e38a817c87cb2fc409c8c9487c3141443943df8a5608621d5c3110ed1003e00783aa86d3003c1b4428f801e0a3a11fc00f047d02be00780ae81e7003c07943c5801e36ba006c00f00190e3600786d4853f003c14f4339801e1d42186c00f0789039600780e485df003c2d142cb801e19c213ac00f0cb909b6007861c843f003c69d40cf801e033a016c00f005907c60078ce282df316c6318465186104ee19b82e481af0a4413680d6823f129c6a840fd83b60a0a07cc00f012e0f5c11a879b02f9) (ReplayFast.packedGroup 6 0x154c38b816b050215dc01d85dd08621adc2958b9107f602940cf8d6a814b14ac2bb8281034a327c6858089054a02944bb4089850215dc5c882390c060edc65c8cb505e6022431c827f12f100ee140803a82d7001c1ea413384b6097c0e28370800f0c0400340cb8c1a353c38b8a5f0f1e2962064c92303b60e92055c52b0b6d022e1a5836c800f02ac06280070116063453c408b86422c0c014c3210d0e032c064857f064200ac2f6818f00e60b8438d81f702d61d3c014824e805715fc0e983030056143414c400781560314003831d0529001e05585e30b9e03141c485dd0862071c1c8831f05fe0ac42aa8217034206c427f8d210596039c045859d123a0f1414f85630a8e001c02d82d906162dcc245844f026627944f789df0ba6061a1e0c60d08ed0ea62aa80cf01e61be40e942ff842e1b842a8852b05fe075c58986fd015a29644ba847f10990e4606280ab05290e262be8389062a16fa1c4c2db0d12085a14ac32b1a420a82055c2950b9e131c2f18677042d012e26380ab0262007421a804b12250e0e1208b6086ff0a8419540f1866203c468e435d863a1a1c19a4093886a112c2268092847f021410480a0846701941704093801e024c1f341f18a5633720eac52b18e507462ab82b1082e08cc2ce409d83b60d8a016c19f034a342c1b585db073a07c40cd81e9018e35443ab8211013a1bc4150891303ea0464037802d074208fa04ec1ef0c0e027200fc01f0421071e2f182c503ee071c0e881d4867b29344af891f01fb141c07e4319877a0b9216dc52b095a139c20f83bb19a907ce0d483f4818b03140f984a304fb2bec16d80c506d607ce13e80c50bb607cc6a4848b094a0ea414282df0ba615d216fc991133e0d4408a8a750856110a142c993138626841a8811505bd035e4d18995138a035c4e441f3818a2bec2ed82850dba0c644db89a7133635642b484d903e50c6618c8b551aad0c6650689a2858f176c2e685c50b920b1a13ec0c515f609f4251836b05b70b6c171c49b099d0596206816485b726444ca862113190b3621682cc84fb03142ed827d05b6352216fc42b08862a9a16dc48b099d0b361c88add059a1a7c207851a84fb03142ed8afb05b6352425289910ba61e343c58995131215a41b283e30a4a09f422b855303b6137438c86ed0d6a161c243858885b703142f18afb050a0b6c2e989a7136e266c2b485b885b72bec142850709c2188405089ad1346176c2e6836509220dfc15e82cd03120b8c654820119a10a164d9808509e5031606282de81af175c53a86f51611031614285cf0706177445e83ed0632272c4d782db018a25142f282c3166a0cf411480d706b903164e3856d07da0d2c1fa80c50db21c0c4c3821d0716105c02188f686330a1425f85cf020a0b6e142838307da0d2c24f89cd138e141c2e98569154e1b0467283c10d6a1e3c3288447062a133416d431784e60c5c18c81db0f710e0e14289a5138e175c1c489cb0ada0e0a1c4c9a5138e175c25f85cf135e136408289cd0ad217ca1c1c5f309b226ba142c28505bf271c2fc8996850b271c4dc82df050a271a186c34b07110b7e4c384c5135e18343d186bb06961504373428b869e0b7c1c1406380c60c341ab811b051501460ed80508887110c364462f859e0c441f5884e8c570b3c18483110f762092314c309062220aa313c30f061223921efca0f1212141c1ef462586a20db2310c40d0bcd187e20684ef0de6161a30ec3df120d185e59189028c2b0d441c445f986a21e8a2fbc351150515d628385748bcf15a44434443896a110a06dc1db01b516661c986e1081e1a7455386e3141d145e3d18393099e103c55b8902897b0e5c25e8242872f0d3c1cb443b881a10ea203c55b08260fa42f3859887d3156c20980cf01aa0e121eac577083e14ac1408cd7077733842038a5e873f0afc2fc439b85a6346a1c4cb230735085e1b682170726103c1b686fd03b60d3c47d436d96461e8c497432d92be185c528429d968611745a2840d00b1085e1a789ee83bf076c58941978d86065c55b810f06962b6c55d41b58b9e13242af81e103be03dc0da80b1053a0cb410b8368865b157c198839f02e62a42030c0f70a4634842bf80610d0d085e096838c80c3157c19681df063a0c840d7822501ce1abc10b82b705ba0b5c1b4843900c10cb603e807904b506d60a585ee8203173c0f081d70a2e06d42828100853f17740f885cf0bde0b7416b829f0a8602d4311847d06d90a7e2ee841d16e610dc016429d83f20a7410b41bf8122140a0dac1d703be07842fb851c8277033c14f87da82530c7409d403782aa04a455e8a77156a00dc55c416593da0e220a7c55f15fa21dc152823d08be0c0431188e10776179c0e58d7f04da19840a781bf038206d40b281850c29072e10081cb06590e7e26283e906aa0e7c12983d4818712fc061417782ee05cc53c834886df01f41b7439d804e0b140fb86a08673142414141e7812e079c07642958aae178c1a14235852a06d2116c1a5033e157c04b82a5100625dc11680cf073a08d40218339056e1c8230cc55b1a6d185613287b88aeb15d44a0460b8ad211822fcc50706fd166657e85988467068c11943638dfa0d8c360457390ee1a54344857303560032028c051116515d6166870a87bf076c38542ff854a156450b4009854a)))) (q (q (ReplayFast.packedGroup 6 0x1bf45054009801e031400482b10322001c004802b018902164a882af121100260628007001e02d40508687063e0c8469080cf0596039c04280088143032c1b380a081973544245801f1026076c24040c98b5a17ba05ac00f000e03140308d510aee025405a80dd102606f411181e2816b122c00f4095854a1a1c17e855f0c1204cc04785ac803f0074267860d0dd62c4c28981db0c3a241448183dd11fd007633c8aa30f46282a007c007018a003c00f8afb05621554257801d034a067c58180f3063e167420980cf0c2609d42418332803b2bec0908367012a15bc257801c812b2bec2b78367024212bc56485dd0bc600ac34480f7064201c469084e5086e143416c848480572bec1b38afb160e015200fc0c5003e003c00380950056069a054c35b0ae22a9c3c785c709da179a052c60d0e2e0e8c25a8599039e159457785c7169a27ea050cb130c7212e406d85e68057031400f8007001e02541d18521005604544fd8a0102821b9a015c0c5000e003c00f8095045a015453c81730055015602a83de812b178c2e68a9d1aa2031c01985590c7e0f14042c1d700e7346c3858507072d00ce2458033062a01cc3068717010a0e6a039c60d0e2e01cc439808584861ad41cb40738b4e141c35f83970c2d00ce245841f06b20cac14682050416083c170812708f201cc09f82d3006501ce306862d00e6162c38382430a9501ce0a283810a2d00f629784ea803f001c090800f018a007c1b3803d0ade12bc1dd841f18d901861b3812100550156370866701920e8c25a889f067900f669085230aae0d9c2ee82e7024215fc15b803d054a01c4030821904b206ec02a40718bba1a1c19081af044a09740f0820106d20bbc21c812d0219015612e83c501a602541c6403d8dc2199c1d1851f067a0f7c06481d3085a0e2c25b402b8ade12bc0ea401f818a2a742e680070242003c2918d210afe1f2401e84cb06b2066c015807100e60c5418e8321065206740d7862301ce12f400f8c5f18aa30f46328c63174e061402a83b0805729ec0154073852a0cac097820505c100f606285231a4215fc2e6800f0bc6001c2ab82b71a3e00f418e8321065217bc0ce81af05961c94073807306d20f12039c5570a4634842bf812103a60f0c03985050a1e14a4258805280e7155c2a285b30efe0842032cc6f18d20dec5d7403d818a3484291857f056e347c0078295007304bc0c980730911007e3d181bc803b166c143400f800e031400e84e1023e123c254857d170e059c2f1819f034a007c1588b070aaa041458180f30c7e32f40bc831f19b630ac134800f075200e411e85e0803f047c247857d0195007608f84a9091e04841b384e1001f15f46384007818a001c57d801f083e01941b584e1003a15dc18f83210142069406785a5098e059c2ed839d06e20d7454e85cf0652000c02383430ac208f40df8d0b001e043c08c818b02ee1a8412b82bd03ae00f40428a410df900f620f80a517ba2f4c5d08beb17e61614134803c814b04e463d8c1f18fe09944bf40a1818a0194190800706d6007457d801f0aee176c1ce8371063e35442e783291a4206bc165800303f6039c023806b123a095c0e4810080d715dc1948003083e173c2b085ef089e1144054401f898a031400385db06d60e7400e806506420c7c1ae8d5115f602840d28093019e069435b8d0b07b213842bb839d06e20c8418a835d0b9e0ca40018977008e180c00f82d70b96062469c8511068e1c54078833f0806038c202823f00af015c2bb84230b4602940c08139179a2f4c0358ba0814b327464d83771781028600e80c5000e2bec032836b06ba0c842ed839d1aa2188c043c0890aee0c8418f85cf065234843e482cb000621d41e7804706ae112c0f782ef04f5019600380410189011e1de8d39003501061b5803b153a34841bf818f0465007600380c50bc6019c0038925003900a6626813f1799007602080070bb603141b5839d1aa22a7457d8029062a0c7c19083291a4206bc16580e7003a0f140eb80470e16168454b4047810a1eec050401d83f60c7c2bf8321083e122c18d802b0bda011c00e80df08a60c0c3a7850508c6080402583af1a9e1c2c0ed88f8809f32ec65780fb196d012e28a83af12ba021c47c40478096011c12a404b8b8a10cc3a740478696055c1f0824e80532a74032836b15f600a41c140418bc6001c2ed80c506d60e746a88a9d15f6131c06381a5033e066c20f803b063607d4016c04b008200b4163844d040e02a2016c36b0076131c2ed85cf1226046c08c802d05ae02d2020c6070fde013c1f3403b833e2a740328382800f0314003803b0e122c1c10d828110ce2974539862114dd00ee00380c500760104023855b098a0ac4581831f0642104c203859d0b3e37e41ff814e8113037c198404780820ac410b855d0771010615884c7034a067c581831f019e01042ad841301aa010c18683cc80832c0c18a821705560bf42b183c08077001c052803b07aa1314147848b0a5617742e782810aee0e8c5c8852107f6058c64f816b1546222c486834b0716075c56c8229023a150c02380410cb2085416b808882d7297438e84f08113183438b86e10aa60a042958577172210c42e782390116022465c8ad9008e01341e98c2d196a091c472403b8c1a1c5c01d40a5800e173c06286e10c1a) (q (ReplayFast.packedGroup 6 0x189c31481a5033e0c5418f80f70aba06a4067801903960ad40eb803f11661b0467283b7061214ea01fc30912f10066158810715f6178c079833305561a5430c850d00de164c2b7835f0b22166c20e82ec801f001c00780190f862cec1848945058600fc4e58309128a271c167805a807f0b0c34b86cd064601042f84019801e001c2ed80190946352424584a5007e035c02c82c3059e149c16f828480b324dc14282d109bd00fe01f82c30bb6173402c810303421d94230860b0982141c3f183a680b311745a282cf0a4d00fe46881030cad0066007800700b2006401f82cf13922714161805b8ada0d8c38883ea80b3001c0078019007e001c16782c30bb6016429389b280b3176c16785270876270a01fc827059e0c24337843b1275006600c800f000e156401f82c30d2e1b3411783150646002c020876508c2182c02c86b503ae1c6439d85b080b308bc2ac800b00821eec23040418a1a056c03783690122052201fc007001e006411e8827000e0b3c184877b0efa24ec23486fd0ad21eec37b86c10d8609c467286eb0f1e161c2c484d70f710066007800708ba006418a8b4516861034104401991a20b0c2ed82c105ca0cdc14e836b0bed003e003800f003200c434381a9063a18a200cc007001e0064251835d03520cec1ca8687062a18aa00cc019006220fc0d4862880630c440d48b3e8033178c6a881a900ce0e5427e819a801f001c0078019006e0b3c1848031063a00fa018c31105a20c241678037054a08f401f82c30e1229e410d818d050215dc317815b02e605d41748c5718b2313c002826703fe17840188bb0807f259c4bc843b12f500de6a886870aee122c18a831d012a0b3c18480370d92148401f8965077e13d201fc0370d9214843dd89630e9a252a01bc8b30bb1006600c80070612003c41f897b059e00dc18a87bb12e900de343800e8033003c41f8007153a35440cd847d0d0e0c540cd85590bc60a9411e830905a20c4400c80c7068605ec0a183c5041a08042398005174e3154628803104ca178200cc62b0675003e0038019001e001c00c85db160210641ed86d10ba615a42068a4904f20eb418a80408033189c53c8147061e0b3c4918935125e1bf42b4891f05921b02007c5e3000e019c3688395018e0c3c18488d3077e238c46f834f00b1001e0628007001e06a457d801906ce07cc06182d315f604444268841109e17442b68524803f12fc1f48417070a02244104019818a001c00782b1034606a4583858300321a2407b855d035604ec20a86f90b3a15cc13681cb02660ad46bf804904a60cbc57981ef006d006600780c500320e8c37084b50cce007c57d8b07010a01cc222401f818a001c007801916062bec0d48b0703e600fc00f8b0715f607cc4aa8afb160e175429d852512e900fe18a82bf160e2bec01f82730cd2198c207861105f206a402d814d065a247a01fc1f315f600fa039cafb03b6242449983e509bd016e37e884c807f076c31c891519de247c2838495006b10bc28c4019801e03140038b070562068c00c831f03560ea200ccb070aaa033415881a3035603cc1d4859d03f2105c28084fb05c200d417d81b90261003e06280070352003c062800700321a1c18a803f06ce02b40f985eb0c1a1c5c088884f0bf6210201fc0c5000e003c00c8687063a0c5401f83a30dc218346ac845b0cce1c5c308805b12f625e441585670e2605b42ff84b312bd016e15282730d62075c10d82590abe0d8201fc03f03ae2c4a01fc559054a0f1412c808104360bdc3d5882a803b156400e827303ae097c12c8081043605c431a86b0803b198c335861108b61ac40b8821b0102180200cc00f018a007401f8d59078e006405681111056213c1a2881c8033003c062801d007e006437086670c2a021200cc00f018a001c00e803f03e6077c00c403f9602177419a401d801e0314003801d06ce00fc25f8a790602068c085403f86ce043c04584bf0bc6095410b85bb0b8a17242ab85b300b5007600e8121001e001c2958acb0dc2085c33384c10aae29ec3128084803f076c00cc019123d00760078301042d006640e88e5052e2452007c007018a06a42ed800709460e740628d51094a122c2e6800f054a1a1c0d581a3062a0c7c27e84f90a02033c0d0857706e2025417e860d09021c5c0eb8257010200fc04d821100320b5c28882030b96100c214838b003a037435a81bc803b0e8c22d801d02e21afc12187131075003e0038d51094a003c0de86e10aa216d2007cd51094a122c25184cf0dc2154c0ef890712060f8c47e40098b9a03d2003c0c5000e003c004801f15f60ac45838b0300e603dc2ae81cb02660ad404b85a880e718542d584d30b8101560a0879e803f003c062800900aa183438b86e10aa2007c1528007050202842cc834b014e01cc3848a79045605cc07c80a4814f04542da8a0e814315c405483f10df901ce37086670c1a1bac38b80a10b320d4c58981d701da159457787a90f4a01cc4a740a18f661ed450a8951141e01ce2f3878f0b120c5c3d74055803e031400780071aa21a1c2bb848b062a025402a82d300e50156267858d0c1a007438b87af072d007e004800f000e029c00f8d59078e015408a84d3142a2e0c5094055814e0152015c56f095e07c200fcd510916003c003801f0dc2154426782d3121a) (ReplayFast.packedGroup 6 0xd4437283410cfe1aec45a81650e6221dc3a3400d8e7a3544245836b141a1ce2000c0010946001c2ed8023001e3524245801710fe22141a88507001a0b3200bc5db1a9212942e680170aba06a415d84fd0bde048408a8154802f122c1a88aa50d3e103c5538ab710c5003e2ed8d49094a122c251800710f6225c44a889d04de10bc283886d057e136428c40018002003c2ed8d490916001c43d8351099e0b441678a230a390006000800f0bb6008c0038d490916005c44c88bb06a2141c2e982cd1159005e34483151a92122c00b83510dca1aec38b84f5080a1a542b1848b0dce1ebc4584017891622742e9841b0d01003e0008023000e005c44085db1a92122c1b5800d0052088418a800e8053001c00b8881000e0dac43e888510d60e7c43f40178bb63524245836b000e04a41b58689062a003400788a5117621bc4568507057e136401a400f848a1a02006c5d30baa22a2000c00d0002001c007846f10f6221408a835114761bf2007c00706d6176c6a4848b110211bc43e88850baa135437e83650d821b2c352854d08d6119c09a82d4801b00040038b248003008c000800d001e0dac6a8800705762c340f2848b07e601540b083cb0901003e6a88a9d000e067c58685db094e0aec0f285cd006605841a180470b2a0cac0ee801700523424007402983d600a442f403387e6122c02a402982a607ac1e5885b10c60a2c42b4017827e04d45d94001800e0004008c5db0a46348403a804505ca0a6c1704001800e148c69080231aa2003400884a7002e1604000401781320b2c00b8da5006d00060038d5109160034011801102262c3429182371a420aec0f285cd12ba0004019803f0ab600a42ce403f86b2070c65181cd184d00ce0908033000a0e1c1258c5280232c3429182371a42354400382bb072a122c2ed85cd06d6009c0fd83211bf201dc0d782cb02a603bc0af8047118e079401f80550a7e012c0088caf0702329a006c00703ca2a742e685e300ce008c2aa800d018e067c1a1810506b20144151858f01d211ec10f803983a60e846a885cd0c7e11f403a8053007101460cf832b034a0c7c1d4403985de2c2a01bc321025e0b82006c051004615542f18067019a001c00684db00ea00e2006c0230aaa17346a885e31a420034014c27701de0322006c00700a20dac01185e300ce34846a882bb0a461554066848b0b9a16742b1805906560c5419085ef033a003416584cb00520d2c07083d1006d00a609081e50052106c3f38aa480b30e5402ac92d0ee2217201bc12103ca015401b83630379015609081e5125a00cc42e84d100c9014601185550bc635442538067072a001c0f2848b0bb6173429182bb1a42009c19083290bde0b2c32a84ff003711f4224844f0b3a0a9c2b1803f00a22a1400d81eb10be2d5c42d4051876604fc00840278bb6009c6d2804188020e0a013c027058a0c6201fc88f141a223201bcc4718920dcc6224033902604fc4ae4023953a001c296400f974a04e46174007800e01ec0098021001e1e6453c8789006606a4395811d0222008c152836f1332075c19c8804804701e4009807d004601ec478877903d230fc61d838705e60ca46214033800e003c03d879914f21e2418487dd006620142848037054a12c41b740378a1223c43bc828300a2043c08a872b13561eda019c79900660a944cc40338f3202cc009802311e21de40f4803310120ac430d85050506342c09f897c80670c2402a8b12801f001c01280210026008c57d85db001e1c1401b84a31a922a2424584a5006601640d486b30e46137c3414037800e003c38286bd15f606cc1528999006d003e2ed8afb000e02fc05e8079004a00840098023001e00fc2518d49044e2a24252803300821c141a483270705010600380b3002600fc6858afb001e0ae401181e9004a008454485db1a9212941af80bf017a03042518a7d0a0214544be87548067004c012835f0042048c05980bf017a03042518a7d1a1601f421e80b7006604d409b403f801e09f201ec201040a0dba007cafb0b9a001c06080bf017a02cc0128021002601ec53c8d511a3e342c245800f0352128c252811d14fa0d7c3918155006600fc06c803c807f02fc060857b007e010426f858c808330e409c8bb0807f1fcc3b780fd0f0900ce05980131a1602fc010807d087a02dc01e400f800e2bec06080bf001e15ec01982a5012a0dbc3d081d70b2d00ce00380bf15f60304007857b05d6354454e80bd007e010402d8329040a0e0c1b586ff0065016e0038013004607a40598d0b1aa2176c57d85cd00f20cac0a98211062a07b416e82d70b9611b402d87f70ee615b404e405b8ace108c02d87d509a21f1202dc0bb04fd01063ff87f302d21dba01fc921000d003e003807900fa003c1528600801f001c009802303d22bec06080b3084a342c0128d1f017e02f403f8079004201f42bf82510bda155c272837512420564124803b077a0ca40258137027214ca003c007001e2bec01f87c316760c242ae82a9128a179402089cb00b623b41f78997130e126c16782d10f21016e003800f007e2bec3e18b3b0612251402089cb05860aa44dc89c700b614242b68b1d0e2e1b5c5bf821b060e25dc0a38987097626ba02dc4d1135d010616182a90aba0e6434b86cd045e023419280410b5d00fe57d8b071606))) (q (q (ReplayFast.packedGroup 6 0x17a42aa85950352068c19580470576027c0ee81ea8063001c0d480070512000441b81211aa2173415d84fd11b500be002801f0002231400381a9000e0a240008837024217342ad84c10576236a00fc0010a5a2a744624005800a001c00f80298946006a00fc005003e00044ce898f000223bc57f401f800200140038289138100160038005094600c40d480098946000442381f31412045c1d184b50936352c523400580122bec00080070352211c5178a65000a28242158117091a110434c86a50986291a002c00915f600045178a6506ca2c1c4b780070352211c49481a30222007c04f89eb0106001406f80ff0406308c0a68a46803f0ac40d181a903a2156c159801e8013001c00080090352205200ac8371421002600a8001001200bc00380011aa2122c01481a9106e00d41c9860f006e284433c834d13b100de50185df139d00d65168a07108a11544f4842b0625002600381a9000200540038837001200be5178aff141100260008d5104de002424580290b7a00b41c9845708b200bc5088a2912a606b4515402f93e6280c02e8a04805b28b45038a6312da299c369842b0a160bd2014c90f15fe240200ac00700020a240188a6b0726183c0d4801513d600042ef8a64802b005425f85cf14f6155c19a401580020a244238a2f12de0a5c5234007800e000400a8a56804f1f1c584401b8002270200ac007000224a4523830f093a1dc2008c62114c9003e27786910f1d00360008882800f0004003800d11de26c424e800a801b000457d888280171e7c4df4007800e002c57d81e48017001c0f2800104de10840038a9d04163544245832b062a002c02185db09420e740f48b050a05002e54e820b06560c5413780011aa2122c00584210085002e54e820b06560c7c1908d2104de1dfc0a582011aa22b442ed84a1073a0b1c0fd81e90ffa0054026813115c20954231806b0bda002a003c00d000209bc2108afb001e1734003831500be014401f4007801a003c0088afb000209bc21088b9033e0cac10f800706b200d454e858f0b2a0a8c57d82bb0b9a178c082847b0071001e54e858f0546069457d82bb00020f2c063802f03b202bc00381088023354457d826f0b9a1284263810500220c540008421007d004657d832b0546009a007c00d0002003c57d88b915f609bc000880d10e2226c1be88ae801f00040068afb005a3544250800f06420c7c18a826f102a176c2e68011057634841658029007e348413b8815091604142aa801a805b2bec007812b0053004415d823502c100360068548801f0044195400d9aa2122c000826f084200342508045051a003c18a86e11ab21a7467280290d8e00b2007ca9d040a00dc1508d51094209bc245800104822c2c17084db0b8611d423c84210b9a1b8434e800f018e13242f7804b13fa1a6c51b404b8aee1324370869d0e0e101420183c907ce043c3cf856a801f003c4fe8a370a7a2c6a022cd51001a1284000826f0842122c195831500871b846ac869d19ca00a4383840d005b15ac08a8a068053295435a8a52801f353c38384d1030500361378a9d001a08141828040801b0cac190831f0bb63544245826f023e00340d280cf07b2131c1ce85cd00021384014857700060d0c007856101261adc686821105ae06242e585111a720cc41aa8d6b1a120fdc02b4029823e176c6a8848b04de0cac18f8321001a131c0d2839d06362a742f187fb03ea107c016400d873a0c6c00080771a4206bc30287c905960344073821105ba00a421083f70846159c0278585194a353c006403f91861f2c46040359186230445783fd112100a60f58926801f063c023400d908628dc4b082d30331001e26881c080030004003874b001a001c000888909ee00a40038001001e22fc4508499116e00ce1bc8426801f001c0008889001a003c3448321063e0c742ae82ad0b9e00cc26382ab034a06fc0d080cf1a2e079c46686f9071e06da019c31d10f20c24190831f062a203c00bcd2102220b2c00e8132801f003400380010b9e21a40ed800f101e131c135810510f22334284821d049a22cc14180810d82043c0be861104c1003e088830f03bd003600380011112003400781a9101e0c4400b82e31141005e0d48017117a04946d8853908bd005e40788ab002e21e414b88b6801f00040038889001a000400388bf119e0ed4007400d8002001c006888903ca21a40ed830f0066228408a8263117e06a40908535189500ce0038001001a222401981a9006a22f40ca806d023a14c4096813c806b21a40f281db0a6213a465940338002001c43481db03ca003400080070a620ed4659400d8916001c000800d114204541a888b71a962c6c34f82cf087d00360008007119e222400685cf097e127c4558029002e068443c88cd0baa0afc28484711ae210bc45b4029800e000444481a9006221a4407811103bd0036000800d095d008e1eb804306960e2c3a9401785861c2418e87f107f1003600080070916222446788bf001a003e45b840d09a2187c6aa85670612233441f8878801b233c45f840d095a14c40f2886903b632c420f80eb032e2f3c35d89ec800300040038013018202f401280210e6a354400684a3026206a4252873902421c8c051835f0e6e0d4427c816e801b0004003873504de1ccc1848d5109161cf40068737022a) (ReplayFast.packedGroup 5 0x44e08005000e15741548afb00021a24583862912de211c190831f062a005a003c007001206a401480028013000c00384a30036000c003800509460a94195831d0c520022003c0070016006c0018001137e26c4204836b131e12644dd800f09a226a2005c00700022704002800306d600044d8898f0932002c54387c9004626a2005c9b1131e12640058311105d001e0008007001a29ac52b89eb000a00445348579148d0046000883f12de0c240008a6b0022295a006c005000600041378d510d0e122c2508315008600341848960801b0c244a4896d001a25a2003c001000a000c0038a57002a29ac24b801d045a29a42b389430a9d00760008a57002a125c5048a6b0abe0a944238311003a29a41d582630ace169c0eb876d109500760008497107e14da00ac001054a005442380ed12ee14ac0da4015893a29ac188879e800f157c1528687002a025c0034015854a1a1c1908d5109422a742af8121035e023c05c8133056e01c2001c00315f600044e0800315f6001400a8001145e157415481a901ee1a2458381a30baa06ac42385f514ca0c5418f896f019e04441b282bf082a007434a81cb14d204cc2b18781056a142c024866d029e104200ac00100062bec517800514ae270434485d5062a13542488680800f031c0994003800e000400189bf133a2704144898f137600540fe8982802b001c00080031382176c113839d0b9a0014260855f052200540818097130208ec1a4814b008100560018001000a001c4e085cd09820a44232899d0512263c2ed8d4909160052001c007000a000c34382a5035606a400f83610162000418a852b04260b7409e84ab0bd605fa001c001000a001c00f8a6b03561a1c18f81a3019e03942af84c1054a14ac001823105fa138c22f815080070a9425589310bd605742bb8002803f06a40008687063a17d418a82891aa213f40cd85bd005a183442484710ad22982006c56900d1001e00682db0002003400289c1054a12b400384c912ee03b40e28063045a15dc140802a801b001c000801f001a26c44df8983081600044d8899d092626fc26a800f137500360008d51001a00ea00fc001000a001c00f84c9012e157c152803b11c21822003c0070002007e4d8899d092600044ce89b109aa26fc27886b919ca2d9c4dd4007800e001400082db1aa21a1c006c48b062a0fdc2de85fd0d021c6452a8a5313c2183c2ef4007800e047c0304007800a13840038d510afa02aa003c4c50abe12b42ed86870c121fec1ce82f1010d001600280070002003425188c4801b00140068005003e000401788c5000e079400085cd0bb62a7413788610062)) (q (ReplayFast.packedGroup 3 0x4c05980010fda1cfc6858afb0fd22a743f080c1017e02f43de8a7d0bae00141c18463062a245c3f280270d69001603c807d007a080410281eb0ecd000e0038003000a00044628a9d1aa21734251852d114e157427e84f9057617bc14988ae800f001c0018001118a000445c8d5106d6226c2458033115d001e00180011106000c0028001118a2a742968689062a00046a8848b11721a9c45340038002001c57d8009000606a44e04003800e2bec00480030002270457d8001160e07cc504849b0a6d0026004800715f6001400089c10aba0aa457d80010d12067c0d28315063e033c00c8133012e05fa004c00715f6) (ReplayFast.packedGroup 1 0x2000c06080b300fe01e4012802100261fb439f8afb000a128c1b584250f5a048c1af83cf022a0ecc3ce40058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26062 : (runProg 6 (evenMask 217) (s26062,get4 s26062 0) p26062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h36 h46 h52 h54 h63 h64 h76 h80 h91 h94 h100 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u28 (R u26 (R u12 Z1406 12) 26) 28)
  have u20 := (R u28 (R u26 (R u12 Z1408 12) 26) 28)
  have u60 := (R u28 (R u26 (R u12 Z1410 12) 26) 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26062 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4714 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1000,(R Z5772 u60 60),Z1000,Z1000⟩,⟨(R u71 Z2023 71),Z6892,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3318⟩,⟨⟨Z247,(R (R Z5120 u20 20) u32 32),Z247,Z247⟩,⟨(R u71 Z1169 71),Z5980,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2235,Z7265,Z2235,Z2235⟩,Z3658⟩,⟨⟨(R u65 Z421 65),(R Z5271 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u94 94),Z6356,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u80 Z2498 80),Z3866⟩,⟨⟨(R u7 Z716 7),(R (R Z5600 u32 32) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1831 36),Z6680,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2877 u115 115) u127 127),Z4405⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4969,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,(R Z5796 u114 114),Z1041,Z1041⟩,⟨(R Z2078 u100 100),Z6920,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3390⟩,⟨⟨(R u7 Z302 7),(R (R Z5155 u20 20) u60 60),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1213,Z6060,Z1213,Z1213⟩,⟨Z2271,Z7504,Z2271,Z2271⟩,Z3713⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5292 u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1585 91),Z6440,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2631,Z4083⟩,⟨⟨(R u80 Z788 80),(R Z5621 u32 32),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1909,Z6728,Z1909,Z1909⟩,(R u57 Z2939 57),(R Z4536 u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5027 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1078,(R (R (R Z5823 u109 109) u114 114) u115 115),Z1078,Z1078⟩,⟨(R (R Z2159 u46 46) u58 58),Z7084,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3500⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5178 u20 20) u114 114) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1253 57),Z6136,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2388 126),(R Z7796 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3775⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5517 u32 32),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u65 Z1698 65),Z6512,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2746,(R (R Z4171 u20 20) u115 115)⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5641 u32 32) u60 60) u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1954,Z6776,Z1954,Z1954⟩,(R u121 Z2959 121),(R Z4614 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5067 u20 20) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R Z5853 u114 114) u115 115),Z1129,Z1129⟩,⟨Z2198,Z7148,Z2198,Z2198⟩,Z3550⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5231,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R u91 Z1388 91) u92 92),Z6224,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,(R (R Z2448 u109 109) u127 127),Z3821⟩,⟨⟨(R Z649 u109 109),(R Z5566 u114 114),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6616,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R Z2821 u114 114),(R Z4224 u109 109)⟩,⟨⟨Z902,(R Z5732 u114 114),Z902,Z902⟩,⟨(R u7 Z1987 7),Z6865,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3120 u92 92) u128 128),(R (R Z4676 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4724 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1008,(R (R Z5777 u60 60) u114 114),Z1008,Z1008⟩,⟨(R u36 Z2042 36),Z6896,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3322⟩,⟨⟨Z270,(R (R (R Z5125 u20 20) u32 32) u60 60),Z270,Z270⟩,⟨(R u71 Z1175 71),Z6008,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2241,Z7273,Z2241,Z2241⟩,Z3670⟩,⟨⟨(R u65 Z428 65),(R Z5275 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u26 Z1507 26) 62),Z6380,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,(R u57 Z2512 57),Z3875⟩,⟨⟨(R u7 Z723 7),(R Z5608 u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z6696 u52 52),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4416 u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4976,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5802 u114 114) u115 115),Z1049,Z1049⟩,⟨Z2083,Z6955,Z2083,Z2083⟩,Z3427⟩,⟨⟨(R u7 Z308 7),(R (R Z5160 u20 20) u115 115),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1221,Z6084,Z1221,Z1221⟩,⟨(R Z2291 u76 76),Z7549,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3733⟩,⟨⟨(R u12 Z500 12),(R (R Z5301 u60 60) u114 114),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u80 Z1640 80),Z6460,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2710,Z4107⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5626 u32 32) u109 109) u114 114),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1922 u109 109),Z6741,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u57 Z2946 57),(R Z4547 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5047 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1087,(R (R Z5828 u109 109) u115 115),Z1087,Z1087⟩,⟨Z2163,Z7090,Z2163,Z2163⟩,Z3506⟩,⟨⟨(R u71 Z330 71),(R (R Z5184 u20 20) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),Z6154,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2394 126),Z7812,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3782⟩,⟨⟨Z602,(R Z5536 u114 114),Z602,Z602⟩,⟨Z1706,Z6532,Z1706,Z1706⟩,Z2761,(R (R Z4182 u20 20) u60 60)⟩,⟨⟨(R u65 Z847 65),(R Z5647 u32 32),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1960,Z6799,Z1960,Z1960⟩,(R u121 Z2963 121),(R Z4635 u109 109)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5071 u20 20) u60 60),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1139 7),(R (R Z5858 u60 60) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z7155,Z2212,Z2212⟩,Z3568⟩,⟨⟨(R u71 Z366 71),(R Z5237 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u91 Z1392 91) u92 92),Z6248,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,(R (R Z2453 u109 109) u127 127),Z3826⟩,⟨⟨Z657,(R (R Z5572 u114 114) u115 115),Z657,Z657⟩,⟨(R Z1813 u100 100),Z6632,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z2830 63),(R Z4235 u115 115)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5740 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1995 7),Z6874,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3197 126),(R Z4684 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4923,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1017 u92 92),Z5783,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2058,Z6900,Z2058,Z2058⟩,Z3341⟩,⟨⟨Z290,(R (R Z5142 u20 20) u114 114),Z290,Z290⟩,⟨(R (R Z1203 u20 20) u32 32),Z6028,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u36 Z2247 36),Z7284,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3677⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z5281,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u62 (R u26 Z1519 26) 62),Z6404,(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,(R (R Z2556 u114 114) u115 115),Z3879⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5612 u32 32) u115 115),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1885,(R Z6712 u52 52),Z1885,Z1885⟩,Z2914,(R (R Z4447 u32 32) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4986 u32 32) u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,(R (R Z5809 u60 60) u115 115),Z1070,Z1070⟩,⟨(R u121 Z2112 121),Z7045,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3446⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5167 u20 20) u109 109) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1226,Z6108,Z1226,Z1226⟩,⟨Z2306,(R Z7559 u52 52),Z2306,Z2306⟩,Z3739⟩,⟨⟨(R Z541 u76 76),Z5307,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1666 1),Z6476,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2718 u100 100) u114 114),(R Z4124 u20 20)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5632 u32 32) u114 114),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1928,Z6747,Z1928,Z1928⟩,(R u121 Z2950 121),Z4575⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5054 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R (R Z5833 u60 60) u109 109),Z1105,Z1105⟩,⟨Z2175,Z7099,Z2175,Z2175⟩,Z3527⟩,⟨⟨Z334,(R Z5222 u32 32),Z334,Z334⟩,⟨(R u28 (R u26 Z1300 26) 28),Z6180,(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨(R u63 Z2404 63),(R Z7830 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3787⟩,⟨⟨Z620,(R Z5549 u60 60),Z620,Z620⟩,⟨(R u36 Z1726 36),Z6584,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2770,(R Z4202 u32 32)⟩,⟨⟨(R u65 Z854 65),(R Z5712 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1973,Z6818,Z1973,Z1973⟩,Z3018,(R Z4654 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5109 u20 20) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5866 u60 60) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2219,Z7167,Z2219,Z2219⟩,Z3608⟩,⟨⟨(R u71 Z370 71),(R (R Z5242 u32 32) u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1455,Z6268,Z1455,Z1455⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3830⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z5577 u115 115),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R Z1817 u115 115),(R Z6648 u52 52),(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z2848,Z4243⟩,⟨⟨(R Z940 u20 20),(R Z5750 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2010 71),(R Z6879 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 Z3228 63),(R Z4695 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4933,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1022 u92 92),(R (R Z5791 u109 109) u115 115),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2071,Z6909,Z2071,Z2071⟩,Z3384⟩,⟨⟨Z294,(R Z5150 u20 20),Z294,Z294⟩,⟨(R (R Z1207 u20 20) u32 32),Z6040,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u12 Z2255 12),Z7316,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3707⟩,⟨⟨Z473,(R (R Z5287 u109 109) u115 115),Z473,Z473⟩,⟨(R u63 Z1569 63),Z6424,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R Z2583 u52 52) u54 54),Z3884⟩,⟨⟨(R u71 Z748 71),(R (R Z5617 u32 32) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1895,Z6720,Z1895,Z1895⟩,(R Z2925 u128 128),(R (R Z4464 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5016 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,(R (R Z5818 u109 109) u115 115),Z1074,Z1074⟩,⟨(R u121 Z2125 121),Z7052,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3455⟩,⟨⟨(R u71 Z321 71),(R (R Z5172 u20 20) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1232,Z6122,Z1232,Z1232⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7687 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3758⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z5513 u32 32) u109 109),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u65 Z1689 65),Z6492,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2740 u54 54) u61 61),(R Z4156 u20 20)⟩,⟨⟨(R u1 Z814 1),(R (R Z5636 u32 32) u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1946 u46 46),Z6759,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z2955 121),(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5063 u20 20),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5845 u60 60) u115 115),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2185,Z7144,Z2185,Z2185⟩,Z3534⟩,⟨⟨(R u7 Z340 7),(R Z5227 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1379 91),Z6200,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u63 Z2413 63),(R Z7849 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3805⟩,⟨⟨Z628,(R (R Z5561 u109 109) u115 115),Z628,Z628⟩,⟨(R (R Z1759 u100 100) u114 114),Z6600,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u126 Z2807 126),Z4215⟩,⟨⟨(R u26 Z873 26),(R Z5719 u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1977,Z6858,Z1977,Z1977⟩,(R u121 Z3047 121),Z4662⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5113 u20 20) u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z5960,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2224,Z7211,Z2224,Z2224⟩,Z3645⟩,⟨⟨(R u1 Z404 1),Z5261,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1470 u61 61),Z6284,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u80 Z2487 80),Z3839⟩,⟨⟨(R u80 Z691 80),(R Z5582 u60 60),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u36 Z1823 36),Z6664,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2873 u115 115) u127 127),(R Z4248 u60 60)⟩,⟨⟨(R u91 Z948 91),(R Z5764 u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u71 Z2018 71),Z6887,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4702 u60 60) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4715 u60 60),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1002,(R (R Z5774 u114 114) u115 115),Z1002,Z1002⟩,⟨Z2024,Z6893,Z2024,Z2024⟩,Z3319⟩,⟨⟨Z267,(R (R (R Z5121 u20 20) u32 32) u114 114),Z267,Z267⟩,⟨(R u71 Z1171 71),Z5984,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2236,Z7266,Z2236,Z2236⟩,Z3663⟩,⟨⟨(R u65 Z422 65),(R Z5272 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u94 94),Z6368,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2501 u128 128),Z3868⟩,⟨⟨(R u7 Z719 7),(R (R Z5602 u32 32) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1833 36),(R Z6684 u52 52),(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2878,Z4407⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4973 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R Z5797 u115 115),Z1044,Z1044⟩,⟨(R Z2079 u100 100),Z6925,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3422⟩,⟨⟨(R u7 Z304 7),(R (R Z5157 u20 20) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1217,Z6068,Z1217,Z1217⟩,⟨Z2274,Z7514,Z2274,Z2274⟩,Z3715⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5296 u60 60),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1590 91),(R Z6444 u52 52),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2632,Z4084⟩,⟨⟨(R u80 Z794 80),(R Z5622 u32 32),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1919 u109 109),Z6731,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2940 57),Z4539⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5036 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R (R Z5824 u109 109) u114 114),Z1079,Z1079⟩,⟨(R Z2160 u58 58),Z7086,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3501⟩,⟨⟨(R u71 Z327 71),(R (R Z5179 u20 20) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6144,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u126 Z2390 126),Z7798,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3776⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5518 u32 32),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u65 Z1700 65),Z6516,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2755,(R Z4174 u20 20)⟩,⟨⟨(R u65 Z840 65),(R (R Z5643 u32 32) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1955,Z6794,Z1955,Z1955⟩,(R u121 Z2960 121),(R (R Z4631 u109 109) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5068 u20 20) u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5854 u114 114) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2202,Z7149,Z2202,Z2202⟩,Z3563⟩,⟨⟨(R u71 Z363 71),Z5232,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u91 Z1389 91) u92 92),Z6232,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,(R (R Z2450 u109 109) u127 127),Z3823⟩,⟨⟨(R Z650 u109 109),(R Z5567 u115 115),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1765,Z6620,Z1765,Z1765⟩,Z2825,Z4227⟩,⟨⟨(R Z911 u90 90),(R Z5733 u115 115),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u7 Z1990 7),Z6866,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4679 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4904 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1009,(R Z5779 u115 115),Z1009,Z1009⟩,⟨Z2044,Z6897,Z2044,Z2044⟩,Z3326⟩,⟨⟨Z285,(R Z5138 u20 20),Z285,Z285⟩,⟨Z1177,Z6012,Z1177,Z1177⟩,⟨Z2242,Z7274,Z2242,Z2242⟩,Z3671⟩,⟨⟨(R u65 Z431 65),(R Z5277 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),Z6384,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u57 Z2518 57),Z3876⟩,⟨⟨(R u7 Z725 7),(R (R Z5609 u32 32) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z6700,Z1871,Z1871⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4429 u32 32)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4977 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,(R Z5803 u114 114),Z1051,Z1051⟩,⟨(R u57 Z2086 57),Z7031,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3428⟩,⟨⟨(R u7 Z311 7),(R (R Z5163 u20 20) u60 60),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1222,Z6092,Z1222,Z1222⟩,⟨(R (R Z2292 u76 76) u100 100),Z7553,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3735⟩,⟨⟨(R Z519 u27 27),(R Z5303 u115 115),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6464,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R (R Z2713 u100 100) u114 114) u115 115),(R Z4116 u60 60)⟩,⟨⟨(R u80 Z804 80),(R (R Z5628 u32 32) u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1923 u109 109),Z6743,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u57 Z2947 57),(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5048 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R (R Z5829 u109 109) u115 115),Z1088,Z1088⟩,⟨Z2164,Z7091,Z2164,Z2164⟩,Z3517⟩,⟨⟨(R u71 Z331 71),(R Z5187 u20 20),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z6162 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2396 u109 109),Z7823,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3783⟩,⟨⟨Z606,(R Z5537 u115 115),Z606,Z606⟩,⟨Z1712,Z6572,Z1712,Z1712⟩,Z2766,(R (R Z4184 u20 20) u60 60)⟩,⟨⟨(R u65 Z849 65),(R (R Z5648 u32 32) u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z6801,Z1963,Z1963⟩,(R u121 Z2964 121),(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5102 u20 20) u32 32),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1141 7),(R (R Z5860 u60 60) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2214,Z7158,Z2214,Z2214⟩,Z3569⟩,⟨⟨(R u71 Z367 71),(R (R Z5239 u32 32) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1393 91),Z6252,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2454,Z3827⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z5573 u114 114),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6636,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u63 Z2833 63),(R Z4236 u115 115)⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z5741 u60 60) u114 114),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u7 Z1996 7),Z6875,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3198 126),(R (R Z4687 u60 60) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4927,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1018 u92 92),(R Z5784 u60 60),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2059,Z6903,Z2059,Z2059⟩,Z3372⟩,⟨⟨Z291,(R (R Z5146 u20 20) u60 60),Z291,Z291⟩,⟨(R (R Z1204 u20 20) u32 32),Z6030,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u12 Z2249 12),Z7287,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3679⟩,⟨⟨(R u12 Z453 12),Z5282,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u62 Z1520 62),Z6408,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2570,Z3880⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5613 u32 32),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1888,Z6713,Z1888,Z1888⟩,Z2916,(R (R Z4451 u32 32) u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4988 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1071,Z5811,Z1071,Z1071⟩,⟨(R u121 Z2117 121),Z7046,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3449⟩,⟨⟨(R u71 Z318 71),(R (R Z5168 u20 20) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1227,Z6116,Z1227,Z1227⟩,⟨Z2310,(R Z7562 u52 52),Z2310,Z2310⟩,Z3741⟩,⟨⟨(R u12 Z548 12),(R Z5308 u60 60),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1672 1),Z6480,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2719,(R Z4136 u20 20)⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5633 u32 32) u115 115),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1931,Z6750,Z1931,Z1931⟩,(R u121 Z2951 121),(R Z4581 u60 60)⟩⟩,⟨⟨⟨Z87,(R Z5059 u20 20),Z87,Z87⟩,⟨Z1108,(R (R Z5838 u114 114) u115 115),Z1108,Z1108⟩,⟨Z2177,Z7107,Z2177,Z2177⟩,Z3530⟩,⟨⟨(R u7 Z335 7),Z5224,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z6184,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2405,Z7831,Z2405,Z2405⟩,Z3789⟩,⟨⟨Z621,(R Z5553 u114 114),Z621,Z621⟩,⟨Z1729,Z6588,Z1729,Z1729⟩,Z2771,(R Z4203 u32 32)⟩,⟨⟨(R u65 Z856 65),Z5713,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1974,Z6836,Z1974,Z1974⟩,(R u63 (R u57 Z3029 57) 63),(R Z4655 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5110 u20 20) u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5869 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2220,(R Z7168 u52 52),Z2220,Z2220⟩,Z3609⟩,⟨⟨Z387,(R Z5243 u32 32),Z387,Z387⟩,⟨Z1461,Z6272,Z1461,Z1461⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3831⟩,⟨⟨(R u80 Z679 80),(R Z5578 u115 115),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u36 Z1819 36),Z6652,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2854,Z4244⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R Z5755 u114 114),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u71 Z2012 71),Z6882,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 Z3229 63),(R Z4696 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4934,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5792 u109 109),Z1023,Z1023⟩,⟨Z2072,Z6911,Z2072,Z2072⟩,Z3385⟩,⟨⟨Z295,(R (R Z5151 u20 20) u114 114),Z295,Z295⟩,⟨(R (R Z1208 u20 20) u32 32),Z6048,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z7374,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3708⟩,⟨⟨Z484,(R Z5288 u109 109),Z484,Z484⟩,⟨(R (R Z1574 u27 27) u32 32),Z6428,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R (R Z2585 u54 54) u58 58),Z3885⟩,⟨⟨(R u71 Z749 71),(R Z5618 u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,Z6723,Z1897,Z1897⟩,(R Z2926 u128 128),(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5017,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,(R Z5819 u109 109),Z1075,Z1075⟩,⟨(R Z2131 u109 109),Z7054,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3456⟩,⟨⟨(R u71 Z322 71),(R (R Z5173 u20 20) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1233,Z6124,Z1233,Z1233⟩,⟨(R (R Z2319 u46 46) u61 61),Z7724,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3759⟩,⟨⟨(R u12 Z555 12),(R Z5514 u32 32),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1692 65),Z6500,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2741 u54 54) u61 61),(R Z4162 u20 20)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5638 u32 32) u114 114) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6760,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2956 121),Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5064 u20 20),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),Z5847,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,Z7145,Z2187,Z2187⟩,Z3545⟩,⟨⟨(R u7 Z341 7),Z5228,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1381 91),Z6208,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u63 Z2417 63),Z7850,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3806⟩,⟨⟨Z631,(R Z5562 u109 109),Z631,Z631⟩,⟨(R Z1760 u100 100),Z6604,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 Z2812 126),(R Z4221 u109 109)⟩,⟨⟨(R u26 Z882 26),(R Z5728 u109 109),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1981 7),Z6859,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 (R u91 Z3048 91) 121),(R Z4666 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5117 u20 20) u32 32),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5964,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2226,Z7224,Z2226,Z2226⟩,Z3649⟩,⟨⟨(R u1 Z405 1),(R Z5266 u60 60),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1471 u61 61),(R Z6288 u52 52),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u80 Z2489 80),Z3840⟩,⟨⟨(R u80 Z693 80),(R Z5584 u60 60),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u36 Z1825 36),(R Z6668 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2874 u115 115),(R Z4369 u32 32)⟩,⟨⟨(R Z966 u115 115),(R (R Z5766 u60 60) u109 109),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u71 Z2019 71),Z6888,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4703 u60 60) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4716 u60 60),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1003,(R Z5775 u114 114),Z1003,Z1003⟩,⟨Z2030,Z6894,Z2030,Z2030⟩,Z3320⟩,⟨⟨Z268,(R (R (R Z5122 u20 20) u32 32) u115 115),Z268,Z268⟩,⟨(R u71 Z1172 71),Z5988,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2238,Z7267,Z2238,Z2238⟩,Z3665⟩,⟨⟨(R u65 Z424 65),Z5273,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u94 94),Z6372,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2507,Z3873⟩,⟨⟨(R u7 Z720 7),(R Z5604 u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1836 36),Z6688,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2888,Z4408⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4974 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,Z5799,Z1046,Z1046⟩,⟨(R Z2081 u100 100),Z6926,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3424⟩,⟨⟨(R u7 Z305 7),(R Z5158 u20 20),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1219,Z6076,Z1219,Z1219⟩,⟨Z2280,Z7519,Z2280,Z2280⟩,Z3716⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5298 u114 114) u115 115),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1591 91),Z6448,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2634 u52 52),(R Z4099 u114 114)⟩,⟨⟨(R u80 Z798 80),(R (R Z5623 u32 32) u60 60),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1920,Z6734,Z1920,Z1920⟩,(R u57 Z2941 57),(R Z4545 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5044 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1081,(R (R Z5825 u109 109) u114 114),Z1081,Z1081⟩,⟨(R (R Z2161 u46 46) u58 58),Z7087,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3503⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5181 u20 20) u60 60) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6148,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2391 126),Z7799,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3778⟩,⟨⟨(R (R u12 Z568 12) u16 16),(R (R Z5519 u32 32) u60 60),(R (R u12 Z568 12) u16 16),(R (R u12 Z568 12) u16 16)⟩,⟨(R u65 Z1701 65),Z6520,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2757,(R Z4176 u20 20)⟩,⟨⟨(R u65 Z843 65),(R (R Z5644 u32 32) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1956,Z6795,Z1956,Z1956⟩,(R u121 Z2961 121),(R (R Z4632 u109 109) u115 115)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z5069 u20 20),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u7 Z1135 7),(R (R (R Z5855 u60 60) u114 114) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z7151,Z2207,Z2207⟩,Z3564⟩,⟨⟨(R u71 Z364 71),(R Z5233 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u91 Z1390 91) u92 92),Z6240,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,(R (R Z2451 u109 109) u127 127),Z3824⟩,⟨⟨(R Z651 u109 109),Z5569,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u36 Z1773 36),(R Z6624 u52 52),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2826,(R Z4231 u114 114)⟩,⟨⟨(R (R Z912 u90 90) u114 114),(R Z5736 u60 60),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R u7 Z1992 7),(R Z6867 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4680 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4915 u20 20) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1012,(R Z5780 u115 115),Z1012,Z1012⟩,⟨(R u36 Z2047 36),Z6898,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3331⟩,⟨⟨Z287,(R Z5139 u20 20),Z287,Z287⟩,⟨Z1182,Z6020,Z1182,Z1182⟩,⟨(R u36 Z2244 36),Z7275,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3674⟩,⟨⟨Z436,Z5278,Z436,Z436⟩,⟨(R u62 Z1510 62),Z6392,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u121 Z2550 121),Z3877⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5610 u32 32),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1876,(R Z6704 u52 52),Z1876,Z1876⟩,Z2910,(R Z4431 u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4980 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,(R Z5804 u114 114),Z1053,Z1053⟩,⟨(R u57 Z2089 57),(R Z7036 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3433⟩,⟨⟨(R u7 Z314 7),(R (R Z5165 u20 20) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1223,Z6100,Z1223,Z1223⟩,⟨(R (R Z2293 u76 76) u100 100),Z7557,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3737⟩,⟨⟨(R u91 Z535 91),(R Z5304 u115 115),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1659,Z6468,Z1659,Z1659⟩,(R (R (R Z2715 u100 100) u114 114) u115 115),(R Z4121 u20 20)⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5629 u32 32) u109 109),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1924,Z6744,Z1924,Z1924⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4568 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5049 u60 60) u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1101 u54 54),(R (R (R Z5830 u60 60) u109 109) u115 115),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2166,Z7092,Z2166,Z2166⟩,Z3519⟩,⟨⟨(R u71 Z332 71),(R (R Z5188 u20 20) u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 (R u26 Z1290 26) 28),Z6168,(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2401,(R Z7825 u52 52),Z2401,Z2401⟩,Z3784⟩,⟨⟨Z609,Z5539,Z609,Z609⟩,⟨(R u36 Z1723 36),Z6576,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2767,Z4200⟩,⟨⟨(R u65 Z851 65),(R (R Z5650 u32 32) u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1971,Z6803,Z1971,Z1971⟩,(R u126 (R u121 Z2992 121) 126),(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5105 u20 20),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u7 Z1143 7),(R Z5863 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2216,Z7163,Z2216,Z2216⟩,Z3570⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5240 u32 32),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1447,Z6260,Z1447,Z1447⟩,Z2459,Z3828⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z5574 u114 114),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6640,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,(R u63 Z2836 63),Z4239⟩,⟨⟨Z917,(R Z5743 u115 115),Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z6876 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3207 126),(R (R Z4688 u60 60) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4931 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1020 u92 92),(R Z5786 u60 60),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2064,Z6905,Z2064,Z2064⟩,Z3373⟩,⟨⟨Z292,(R Z5148 u20 20),Z292,Z292⟩,⟨(R Z1205 u20 20),Z6032,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u36 (R u12 Z2251 12) 36),(R Z7288 u52 52),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3689⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z5283 u60 60),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1553,Z6416,Z1553,Z1553⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3881⟩,⟨⟨(R u71 Z742 71),(R Z5614 u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,Z6717,Z1893,Z1893⟩,Z2917,(R Z4455 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4989 u32 32) u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R Z5812 u60 60),Z1072,Z1072⟩,⟨(R u121 Z2119 121),Z7048,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3451⟩,⟨⟨(R u71 Z319 71),(R (R Z5169 u20 20) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1228,Z6118,Z1228,Z1228⟩,⟨Z2313,(R Z7566 u52 52),Z2313,Z2313⟩,Z3752⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5310 u60 60),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u1 Z1677 1),Z6484,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2735,(R (R Z4140 u20 20) u32 32)⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5634 u32 32),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1937,Z6756,Z1937,Z1937⟩,(R u121 Z2952 121),(R Z4583 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5060 u20 20) u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5840 u114 114),Z1114,Z1114⟩,⟨Z2180,Z7120,Z2180,Z2180⟩,Z3531⟩,⟨⟨(R u7 Z337 7),Z5225,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u26 Z1313 26) u58 58),Z6188,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨(R u63 Z2407 63),(R Z7844 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3801⟩,⟨⟨Z623,(R Z5557 u60 60),Z623,Z623⟩,⟨Z1743,Z6592,Z1743,Z1743⟩,(R u126 Z2800 126),(R Z4204 u32 32)⟩,⟨⟨Z859,Z5714,Z859,Z859⟩,⟨Z1975,Z6856,Z1975,Z1975⟩,(R u63 (R u57 Z3030 57) 63),(R Z4656 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5111 u20 20),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5956,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2222,Z7203,Z2222,Z2222⟩,Z3613⟩,⟨⟨(R u1 Z392 1),(R Z5244 u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1464,Z6276,Z1464,Z1464⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3833⟩,⟨⟨(R u80 Z680 80),(R (R Z5579 u60 60) u115 115),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u36 Z1820 36),Z6656,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2855,(R Z4246 u60 60)⟩,⟨⟨(R Z943 u27 27),(R Z5756 u115 115),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2013 71),Z6884,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 Z3230 63),(R Z4699 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4935 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R Z5793 u109 109),Z1032,Z1032⟩,⟨Z2076,Z6912,Z2076,Z2076⟩,Z3386⟩,⟨⟨Z296,(R (R Z5152 u20 20) u115 115),Z296,Z296⟩,⟨Z1209,Z6052,Z1209,Z1209⟩,⟨(R u36 (R u12 Z2260 12) 36),Z7380,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3710⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5289 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1580 91),Z6432,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4055⟩,⟨⟨(R u71 Z751 71),(R (R Z5619 u32 32) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1900,Z6725,Z1900,Z1900⟩,(R Z2928 u128 128),(R Z4532 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5018,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5820 u109 109),Z1076,Z1076⟩,⟨Z2136,Z7060,Z2136,Z2136⟩,Z3458⟩,⟨⟨(R u71 Z324 71),(R Z5174 u20 20),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,Z6126,Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z7727,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3762⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R Z5515 u32 32) u114 114),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u65 Z1694 65),Z6504,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2743 u54 54) u61 61),(R Z4164 u20 20)⟩,⟨⟨(R u1 Z823 1),(R (R Z5639 u32 32) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6761,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2957 121),(R Z4600 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5065 u20 20) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5848 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2188,Z7146,Z2188,Z2188⟩,Z3546⟩,⟨⟨(R u7 Z344 7),(R Z5229 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1384 91),Z6212,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u63 Z2420 63),(R Z7851 u52 52),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3808⟩,⟨⟨Z646,(R Z5563 u109 109),Z646,Z646⟩,⟨(R (R Z1761 u100 100) u114 114),Z6608,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u126 Z2813 126),(R Z4222 u109 109)⟩,⟨⟨(R u26 Z884 26),(R Z5729 u109 109),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1984 7),Z6860,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 (R u91 Z3060 91) 121),(R Z4668 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5118 u20 20) u32 32),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z5968,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,Z7227,Z2233,Z2233⟩,Z3651⟩,⟨⟨(R u65 Z415 65),Z5268,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u61 61),Z6292,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u80 Z2493 80),Z3854⟩,⟨⟨(R Z703 u94 94),(R Z5598 u32 32),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1827 36),Z6672,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R Z2875 u127 127),(R Z4371 u32 32)⟩,⟨⟨Z997,(R Z5768 u114 114),Z997,Z997⟩,⟨(R u71 Z2021 71),Z6889,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4711⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4722 u60 60),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1006,(R Z5776 u114 114),Z1006,Z1006⟩,⟨(R u36 Z2041 36),Z6895,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3321⟩,⟨⟨Z269,(R (R Z5123 u20 20) u32 32),Z269,Z269⟩,⟨(R u71 Z1174 71),Z5996,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2239,Z7269,Z2239,Z2239⟩,Z3668⟩,⟨⟨(R u65 Z427 65),Z5274,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u94 94),Z6376,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u57 Z2509 57),Z3874⟩,⟨⟨(R u7 Z722 7),(R (R Z5606 u32 32) u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6690,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4414 u60 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4975,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1047,(R Z5800 u60 60),Z1047,Z1047⟩,⟨(R Z2082 u100 100),Z6951,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3425⟩,⟨⟨(R u7 Z306 7),(R (R Z5159 u20 20) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1220,Z6080,Z1220,Z1220⟩,⟨(R (R Z2290 u76 76) u100 100),Z7543,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3722⟩,⟨⟨Z493,(R Z5300 u114 114),Z493,Z493⟩,⟨(R Z1603 u127 127),Z6452,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2635 u52 52),(R Z4103 u115 115)⟩,⟨⟨(R u80 Z799 80),(R (R Z5625 u32 32) u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1921 u109 109),Z6740,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u57 Z2945 57),(R Z4546 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5045 u60 60) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R (R Z5826 u60 60) u109 109) u114 114),Z1082,Z1082⟩,⟨(R (R Z2162 u46 46) u58 58),Z7088,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3505⟩,⟨⟨(R u71 Z329 71),(R (R Z5183 u20 20) u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6152,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2393 126),Z7808,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3780⟩,⟨⟨Z599,Z5532,Z599,Z599⟩,⟨(R u65 Z1704 65),Z6524,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2758,(R Z4180 u20 20)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5645 u32 32) u60 60) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,Z6798,Z1957,Z1957⟩,(R u121 Z2962 121),(R Z4633 u109 109)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5070 u20 20),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u7 Z1137 7),(R Z5857 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z7153,Z2210,Z2210⟩,Z3566⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5236 u32 32),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R u91 Z1391 91) u92 92),Z6244,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,(R Z2452 u127 127),Z3825⟩,⟨⟨Z652,(R Z5570 u60 60),Z652,Z652⟩,⟨Z1791,Z6628,Z1791,Z1791⟩,(R u63 Z2827 63),(R Z4232 u114 114)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5738 u114 114) u115 115),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u7 Z1993 7),Z6869,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R Z4683 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4919 u20 20) u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1015,(R (R Z5781 u60 60) u115 115),Z1015,Z1015⟩,⟨Z2054,(R Z6899 u52 52),Z2054,Z2054⟩,Z3335⟩,⟨⟨Z289,(R Z5141 u20 20),Z289,Z289⟩,⟨Z1198,(R Z6024 u52 52),Z1198,Z1198⟩,⟨(R u12 Z2246 12),Z7278,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3675⟩,⟨⟨Z440,(R Z5279 u114 114),Z440,Z440⟩,⟨(R u62 (R u26 Z1518 26) 62),Z6400,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,(R u121 Z2551 121),Z3878⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5611 u32 32) u114 114),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1879,Z6708,Z1879,Z1879⟩,Z2911,(R (R Z4439 u32 32) u109 109)⟩⟩,⟨⟨⟨Z35,(R (R Z4985 u32 32) u114 114),Z35,Z35⟩,⟨Z1058,(R (R Z5805 u60 60) u114 114),Z1058,Z1058⟩,⟨(R u57 Z2095 57),Z7039,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3443⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5166 u20 20) u109 109) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1225,Z6104,Z1225,Z1225⟩,⟨(R (R Z2294 u76 76) u100 100),Z7558,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3738⟩,⟨⟨(R u91 Z538 91),(R (R Z5305 u60 60) u115 115),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u1 Z1663 1),Z6472,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z4123 u20 20)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z5630 u32 32) u60 60) u109 109),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1925,Z6745,Z1925,Z1925⟩,(R u121 Z2949 121),(R Z4571 u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5052 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z5832 u109 109),Z1103,Z1103⟩,⟨Z2173,Z7094,Z2173,Z2173⟩,Z3521⟩,⟨⟨(R u71 Z333 71),(R (R Z5190 u20 20) u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 (R u26 Z1299 26) 28),Z6172,(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,⟨Z2402,(R Z7828 u52 52),Z2402,Z2402⟩,Z3786⟩,⟨⟨Z615,(R Z5540 u60 60),Z615,Z615⟩,⟨(R u36 Z1724 36),Z6580,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2769,(R Z4201 u32 32)⟩,⟨⟨(R u65 Z853 65),(R Z5711 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1972,(R Z6804 u52 52),Z1972,Z1972⟩,(R u126 (R u121 Z2997 121) 126),(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5108 u20 20),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u7 Z1145 7),(R (R Z5864 u60 60) u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2217,Z7164,Z2217,Z2217⟩,Z3589⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5241 u32 32) u114 114),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1449,Z6264,Z1449,Z1449⟩,(R (R Z2475 u46 46) u64 64),Z3829⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z5575 u60 60) u114 114),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6644,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,(R u63 Z2839 63),Z4240⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z5745 u60 60) u115 115),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u71 Z2007 71),Z6878,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z4693 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4932 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1021 u92 92),(R (R Z5790 u109 109) u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2070,Z6906,Z2070,Z2070⟩,Z3382⟩,⟨⟨Z293,(R (R Z5149 u20 20) u109 109),Z293,Z293⟩,⟨(R Z1206 u32 32),Z6036,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u36 Z2253 36),Z7291,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3696⟩,⟨⟨(R u26 Z459 26),(R (R Z5286 u109 109) u114 114),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u63 Z1568 63),Z6420,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3882⟩,⟨⟨(R u71 Z745 71),(R (R Z5615 u32 32) u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1894,Z6719,Z1894,Z1894⟩,Z2923,(R (R Z4462 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5015 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,(R (R Z5817 u109 109) u114 114),Z1073,Z1073⟩,⟨(R u121 Z2123 121),Z7049,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3454⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5170 u20 20) u60 60) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1229,Z6120,Z1229,Z1229⟩,⟨(R (R Z2316 u46 46) u61 61),Z7679,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3756⟩,⟨⟨(R u12 Z550 12),(R Z5511 u32 32),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1678 1),(R Z6488 u52 52),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2738,(R Z4152 u20 20)⟩,⟨⟨Z811,(R Z5635 u32 32),Z811,Z811⟩,⟨(R (R Z1945 u46 46) u54 54),Z6757,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2954 121),(R Z4584 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5062 u20 20),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5841 u60 60) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2183,Z7127,Z2183,Z2183⟩,Z3533⟩,⟨⟨(R u7 Z338 7),Z5226,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1378 91),Z6192,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u63 Z2411 63),(R Z7848 u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3803⟩,⟨⟨Z625,(R (R Z5560 u109 109) u114 114),Z625,Z625⟩,⟨Z1756,(R Z6596 u52 52),Z1756,Z1756⟩,(R u126 Z2806 126),Z4211⟩,⟨⟨Z864,(R Z5715 u60 60),Z864,Z864⟩,⟨Z1976,Z6857,Z1976,Z1976⟩,(R u57 Z3032 57),Z4659⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5112 u20 20),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),Z5958,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2223,Z7204,Z2223,Z2223⟩,Z3620⟩,⟨⟨(R u1 Z398 1),(R (R Z5245 u32 32) u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u61 61),Z6280,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2485,Z3835⟩,⟨⟨(R u80 Z689 80),Z5581,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u36 Z1822 36),Z6660,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2872 u115 115) u127 127),(R Z4247 u60 60)⟩,⟨⟨(R u91 Z945 91),(R Z5759 u60 60),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u71 Z2016 71),Z6885,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 Z3231 63),(R Z4700 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4966 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,(R (R Z5794 u60 60) u109 109),Z1038,Z1038⟩,⟨(R Z2077 u100 100),Z6914,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3388⟩,⟨⟨Z297,(R Z5153 u20 20),Z297,Z297⟩,⟨Z1210,Z6056,Z1210,Z1210⟩,⟨Z2269,(R Z7397 u52 52),Z2269,Z2269⟩,Z3712⟩,⟨⟨(R Z488 u76 76),(R (R Z5290 u60 60) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1584 91),Z6436,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2630,Z4082⟩,⟨⟨(R u80 Z787 80),(R (R Z5620 u32 32) u115 115),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1903,Z6726,Z1903,Z1903⟩,(R Z2930 u128 128),(R Z4535 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5019 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R (R Z5821 u60 60) u109 109),Z1077,Z1077⟩,⟨(R (R Z2157 u46 46) u58 58),Z7083,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3498⟩,⟨⟨(R u71 Z325 71),(R (R Z5176 u20 20) u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6128,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u126 Z2386 126),(R Z7728 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3763⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R Z5516 u32 32) u115 115),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u65 Z1695 65),Z6508,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4168 u20 20) u114 114)⟩,⟨⟨(R u1 Z828 1),(R (R Z5640 u32 32) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1951,(R Z6762 u52 52),Z1951,Z1951⟩,(R u121 Z2958 121),(R Z4603 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5066 u20 20),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5850 u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,Z7147,Z2189,Z2189⟩,Z3547⟩,⟨⟨(R u71 Z361 71),(R Z5230 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1386 91),Z6216,(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2423,Z3820⟩,⟨⟨(R Z647 u109 109),(R (R Z5564 u60 60) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6612,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u126 Z2818 126),(R Z4223 u109 109)⟩,⟨⟨Z891,(R (R Z5730 u60 60) u109 109),Z891,Z891⟩,⟨(R u7 Z1986 7),Z6864,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3119 u92 92) u128 128),(R (R Z4675 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5119 u20 20) u32 32) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5976,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2234,Z7245,Z2234,Z2234⟩,Z3653⟩,⟨⟨(R u65 Z418 65),Z5270,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,Z6352,Z1487,Z1487⟩,(R u80 Z2495 80),Z3861⟩,⟨⟨Z705,(R Z5599 u32 32),Z705,Z705⟩,⟨(R u36 Z1829 36),Z6676,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R (R Z2876 u115 115) u127 127),(R Z4392 u109 109)⟩,⟨⟨Z999,Z5771,Z999,Z999⟩,⟨(R u71 Z2022 71),Z6890,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26062 ok26062)
