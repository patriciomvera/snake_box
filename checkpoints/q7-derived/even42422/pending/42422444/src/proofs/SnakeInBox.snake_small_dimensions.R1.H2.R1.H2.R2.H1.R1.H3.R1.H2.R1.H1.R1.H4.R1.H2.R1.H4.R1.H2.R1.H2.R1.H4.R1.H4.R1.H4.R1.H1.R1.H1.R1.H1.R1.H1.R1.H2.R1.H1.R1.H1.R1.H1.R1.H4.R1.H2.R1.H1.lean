import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s33276 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 8560199059796312801302) (lf 90117)) (node (lf 12013854883) (lf 981896878281670732) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 119852807651372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735087) (lf 134702523662358) (lf 8523735087) (lf 8523735087))) (node (node (lf 106507) (lf 1105931) (lf 8191210143922015158310) (lf 106507)) (node (lf 11879702695) (lf 1245236) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1035933474257109044) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 134705074077790) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570256915) (lf 1105974) (lf 1071971072872398928) (lf 5570256915)) (node (lf 855787295844221082) (lf 1116978477548273692) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451415) (lf 1117018059967332406) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227907) (lf 7674755336560062316552) (lf 3227907) (lf 3227907))) (node (node (lf 120409073901723) (lf 112155286732811) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235375299) (lf 12482723894) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 1008926169741606998) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195179) (lf 8560181039900245147660) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138823) (lf 3408225) (lf 7453277323980437848090) (lf 1138823)) (node (lf 56628540137507) (lf 136348770959444) (lf 56628540137507) (lf 56628540137507)) (node (lf 121509793849485) (lf 981886979388424236) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449944113) (lf 134702523777060) (lf 7449944113) (lf 7449944113))) (node (node (lf 7526974222789667537028) (lf 102264783069242) (lf 8191210146121038413866) (lf 7526974222789667537028)) (node (lf 105564995960976) (lf 125354526933044) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232641470535) (lf 125351037157428) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812360920) (lf 1103496271203270726) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10182981046450943836164) (lf 14630838362) (lf 8781587036667273412678) (lf 10182981046450943836164)) (node (lf 69823216672799) (lf 1035913683047727132) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144037465621381278) (lf 1144016568389894202) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326217) (lf 7453151215494289850380) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 139647305891892) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 136351925076026) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 9371972930014716657754) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424565) (lf 972862191839690772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 8781587012478017601562) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 139647305891926) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 125351037157420) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 1103496269055787046) (lf 1007667) (lf 1007667))) (node (node (lf 1433739) (lf 125354526933003) (lf 972881984928333872) (lf 1433739)) (node (lf 1387172460461703204) (lf 1144019868669952064) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765696389844703002698) (lf 1144040757645852724) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2007229) (lf 1103512764549021776) (lf 2007229) (lf 2007229))) (node (node (lf 711652314142883974) (lf 17046790270) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9371810785588751483038) (lf 8412697168098940895260) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859683) (lf 1026926274868330560) (lf 1859683) (lf 1859683)) (node (lf 3162391) (lf 7305604284502109274124) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 125353654517814) (lf 6375596059) (lf 6375596059)) (node (lf 13356277897) (lf 139651667968076) (lf 13356277897) (lf 13356277897)) (node (lf 15638257893) (lf 1103492968507588616) (lf 15638257893) (lf 15638257893)) (node (lf 3244351) (lf 8191237155624174780436) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 3219847) (lf 972885282657959972) (lf 188423)) (node (lf 11068532859376786292772) (lf 1117018060974129252) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 126450682740788) (lf 16040845519) (lf 16040845519)) (node (lf 2007157) (lf 909823890007081008) (lf 2007157) (lf 2007157))) (node (node (lf 5435957257) (lf 85770967367708) (lf 118760007991358) (lf 5435957257)) (node (lf 16644513944) (lf 112160655638556) (lf 16644513944) (lf 16644513944)) (node (lf 14832853197) (lf 112155958018102) (lf 14832853197) (lf 14832853197)) (node (lf 140204310257855) (lf 7305658325498614562824) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 972878684850667668) (lf 9328836652) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1153027620231119024) (lf 15301640236) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731139018789) (lf 123151745466452) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522845) (lf 7305676342096147333132) (lf 3522845) (lf 3522845))) (node (node (lf 1297071879068286992) (lf 918839882200645643) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 15638143113) (lf 136354072559706) (lf 15638143113) (lf 15638143113)) (node (lf 130857051963562) (lf 936825696562053132) (lf 130857051963562) (lf 130857051963562)) (node (lf 3260743) (lf 7453250300183650320406) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 6493992588950267789338) (lf 155659)) (node (lf 8338730055520019054755) (lf 1117004865827602443) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928551710789) (lf 136347495333932) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718439) (lf 1103509462121775126) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155211) (lf 136348502523915) (lf 7674755353052736733222) (lf 1155211)) (node (lf 12819226795) (lf 13691453516) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 981896874993221684) (lf 6107619411) (lf 6107619411)) (node (lf 139654621749478) (lf 909831586185822270) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 14161191059) (lf 12482723851) (lf 1044957171689521246) (lf 14161191059)) (node (lf 12953559227) (lf 864776894657495068) (lf 12953559227) (lf 12953559227)) (node (lf 105785658223678075989245982) (lf 7527136375461634375738) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3318163) (lf 999917873659625480) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 9328820276) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55531042021443) (lf 704566) (lf 55531042021443) (lf 55531042021443)) (node (lf 56631493189671) (lf 1026943867054456918) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375405) (lf 8560199054298754662412) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3375461) (lf 936849887898239002) (lf 1335435)) (node (lf 10847144912192639614982) (lf 119852807929867) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323533) (lf 1144016568389681196) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315529777) (lf 909817292534661156) (lf 7315529777) (lf 7315529777))) (node (node (lf 385041) (lf 112160387203083) (lf 972888581595545642) (lf 385041)) (node (lf 105564995960976) (lf 102264782405686) (lf 105564995960976) (lf 105564995960976)) (node (lf 12618104422856248672326) (lf 1008926169741606964) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445854496202495295672) (lf 1103512763877933126) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 702645114753925252) (lf 15033171979) (lf 972891882277961802) (lf 702645114753925252)) (node (lf 96114251527134608588390430) (lf 8264979100320919928860) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 193520556818512) (lf 9371927876426256826426) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260685) (lf 8559955859918876213260) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 105562176487478) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687948871) (lf 12885606464) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 9372063005305799114848) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359031) (lf 7674584206371291693076) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 7453250307880231714852) (lf 4630814725)) (node (lf 12550791339) (lf 1117012563684425818) (lf 12550791339) (lf 12550791339)) (node (lf 6375989319) (lf 1117015860944044076) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 1103478677137915946) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695879) (lf 10470088732) (lf 972886382974910512) (lf 1695879)) (node (lf 34638307680279) (lf 125354526933076) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610379350219) (lf 102260219002934) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153055660864929980) (lf 1103509466953613406) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 86871553228934) (lf 3624239115) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592305) (lf 8486529180390187106332) (lf 4362592305) (lf 4362592305)) (node (lf 15504023779) (lf 9372062987713613070400) (lf 15504023779) (lf 15504023779)) (node (lf 3293463) (lf 8191048000041778364428) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 139646432886795) (lf 10671579287) (lf 10671579287)) (node (lf 15638143175) (lf 15301640276) (lf 15638143175) (lf 15638143175)) (node (lf 16040960227) (lf 999873891919446024) (lf 16040960227) (lf 16040960227)) (node (lf 3408193) (lf 972888580119150612) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1237127) (lf 3441021) (lf 999917875538673700) (lf 1237127)) (node (lf 1433647) (lf 1117019160485757030) (lf 1433647) (lf 1433647)) (node (lf 6510223439) (lf 918836583665713204) (lf 6510223439) (lf 6510223439)) (node (lf 958517) (lf 134704671359024) (lf 958517) (lf 958517))) (node (node (lf 9731940489) (lf 1026906483658555403) (lf 909834889216999492) (lf 9731940489)) (node (lf 34638576050203) (lf 123155772080156) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1117004865827602486) (lf 14832738461) (lf 14832738461)) (node (lf 1153061708849987774) (lf 7453277314084833198088) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 50031738724379) (lf 123154631229484) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 442420) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076771388835266596) (lf 1008926169741606996) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 7674638245168773726220) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 105558888153099) (lf 1335331) (lf 1335331)) (node (lf 1044953874094915720) (lf 136354475212896) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 892973) (lf 1103509461450686476) (lf 892973) (lf 892973)) (node (lf 3244363) (lf 909828289865531414) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548883) (lf 3359067) (lf 8191102050933888303130) (lf 548883)) (node (lf 10773348923200854310916) (lf 9328836692) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12249124497688531386380) (lf 5637586988) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718383) (lf 1103492969715548186) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 1245319) (lf 8781559997477323096102) (lf 1155085)) (node (lf 16040583343) (lf 15033630816) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 119852807913524) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161204) (lf 134704671473726) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013756563) (lf 12886040640) (lf 972886383914434622) (lf 12013756563)) (node (lf 1564735) (lf 1035913683047710748) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 9150449853951027707962) (lf 140202833862863) (lf 140202833862863)) (node (lf 3514795) (lf 6051198665889813790732) (lf 3514795) (lf 3514795))) (node (node (lf 1946378261) (lf 119852807651339) (lf 1946378261) (lf 1946378261)) (node (lf 13758931139) (lf 15435874358) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777123) (lf 1144039658134208598) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506477) (lf 1044953870201847820) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597603) (lf 3506533) (lf 7453367395972985421850) (lf 1597603)) (node (lf 1035923583015338118) (lf 125353386082390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707800064226900869260) (lf 1008918473160097836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260282928) (lf 118758262661156) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 647215) (lf 10201686100) (lf 855785096081817648) (lf 647215)) (node (lf 3959857203) (lf 10201251894) (lf 3959857203) (lf 3959857203)) (node (lf 15101272217) (lf 1144034160575987764) (lf 15101272217) (lf 15101272217)) (node (lf 1007725) (lf 134704671572042) (lf 1007725) (lf 1007725))) (node (node (lf 85772108734596) (lf 15436144742) (lf 999917878491463760) (lf 85772108734596)) (node (lf 140200686117051) (lf 8486421093999130017820) (lf 140200686117051) (lf 140200686117051)) (node (lf 141302345490649) (lf 8412634137495366893632) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211535) (lf 7010438364923710062604) (lf 3211535) (lf 3211535))) (node (node (lf 990895282651824268) (lf 9328820278) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217821735768159698950) (lf 126456722931776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 134705744666728) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 7453250299084138692628) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 972874287541518372) (lf 10000375941)) (node (lf 26941055131661) (lf 1026943867054456839) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 1144050653250650156) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 1103509463463952426) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 85771235459100) (lf 8781560002974881234992) (lf 7600842271574581133446)) (node (lf 65424633159703) (lf 126454038577238) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 1116994970222805046) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529086) (lf 7453115184498247565320) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715094462601) (lf 102258474057739) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691389105) (lf 442412) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892579) (lf 1026932871938097228) (lf 1892579) (lf 1892579)) (node (lf 3244315) (lf 972867688861040652) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 102260353220619) (lf 14966579351) (lf 14966579351)) (node (lf 15638077637) (lf 14630469718) (lf 15638077637) (lf 15638077637)) (node (lf 16040878283) (lf 1103463281961631756) (lf 16040878283) (lf 16040878283)) (node (lf 3547567) (lf 1044953870738718740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188959098322862084) (lf 3359103) (lf 891813892429758502) (lf 1188959098322862084)) (node (lf 7449485359) (lf 10470227996) (lf 7449485359) (lf 7449485359)) (node (lf 14027448525) (lf 1026922976333217844) (lf 14027448525) (lf 14027448525)) (node (lf 8523817079) (lf 1103512762401538096) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940553) (lf 1144000076319801372) (lf 1044943977549987910) (lf 14026940553)) (node (lf 11585104751532957843482) (lf 139648446742556) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690034767) (lf 136347495596086) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249067233) (lf 999900281473581064) (lf 17249067233) (lf 17249067233))) (node (node (lf 85232590957989897477251082) (lf 136348770959404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 688180) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1144034160575987796) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227941) (lf 7231979437793722482700) (lf 3227941) (lf 3227941))) (node (node (lf 3422871587) (lf 1026926277217255488) (lf 3422871587) (lf 3422871587)) (node (lf 12175202411205714526218) (lf 139653278580836) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941733) (lf 1103475377126588436) (lf 1941733) (lf 1941733)) (node (lf 3440973) (lf 7453340372176197894166) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 7453250302382673575962) (lf 1138821)) (node (lf 125355399856260) (lf 125351037141003) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510062301387) (lf 136347495350316) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449976937) (lf 1103509462390210586) (lf 7449976937) (lf 7449976937))) (node (node (lf 112709673787525) (lf 10201686068) (lf 8781650069469870669862) (lf 112709673787525)) (node (lf 35737416605713) (lf 17046896766) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531287650685304900) (lf 136347495596084) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 141303956185305) (lf 118760410144836) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46732801122323) (lf 688139) (lf 999917877283504190) (lf 46732801122323)) (node (lf 35738356211759) (lf 85767678771228) (lf 35738356211759) (lf 35738356211759)) (node (lf 1144037465621479630) (lf 981886979388637242) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211529) (lf 828743704692031500) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 136348502523956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758931077) (lf 112162668904506) (lf 13758931077) (lf 13758931077)) (node (lf 131407277777063) (lf 8486511200076538052698) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244337) (lf 7453160227091591118868) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 8560199061995336056858) (lf 1409359877)) (node (lf 1400875) (lf 126453166162006) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 119852807913516) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1103478676869480486) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 119856969080922) (lf 999900284157935664) (lf 1302673)) (node (lf 12550824099) (lf 139648178307126) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 1035953265466703924) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 134704671621200) (lf 2105565) (lf 2105565))) (node (node (lf 47832447049751) (lf 16643981323) (lf 1071984269159415912) (lf 47832447049751)) (node (lf 140200551866527) (lf 1035913683047972892) (lf 140200551866527) (lf 140200551866527)) (node (lf 1153045214564942040) (lf 981890277923520576) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326223) (lf 6272586616372495335436) (lf 3326223) (lf 3326223))) (node (node (lf 516127) (lf 119855827861558) (lf 516127) (lf 516127)) (node (lf 1035941177349128326) (lf 13690912844) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755045) (lf 1103478674856214536) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 909828289731313684) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 118759605174308) (lf 13221666949)) (node (lf 59926403964941) (lf 1117015862219309152) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 5771804724) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 1103489672657010736) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 837755301926486044) (lf 1071975470382039088) (lf 3288473613)) (node (lf 136902151184537) (lf 10469343260) (lf 136902151184537) (lf 136902151184537)) (node (lf 999920078253801626) (lf 981890277923356726) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 141304358887615) (lf 7305586267904576503816) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 119309428007061) (lf 112159514787884) (lf 119309428007061) (lf 119309428007061)) (node (lf 869299194305118384) (lf 688172) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859747) (lf 8486529206778466173004) (lf 1859747) (lf 1859747)) (node (lf 3391773) (lf 7453232280287582666764) (lf 3391773) (lf 3391773))) (node (node (lf 6510092319) (lf 1035930177937129530) (lf 6510092319) (lf 6510092319)) (node (lf 15637979273) (lf 17046683734) (lf 15637979273) (lf 15637979273)) (node (lf 130857723248842) (lf 1103478675124649996) (lf 130857723248842) (lf 130857723248842)) (node (lf 3227973) (lf 7674593214670058078230) (lf 3227973) (lf 3227973)))) (node (node (node (lf 145136608681990) (lf 3473791) (lf 1044936279760633894) (lf 145136608681990)) (node (lf 4228243495) (lf 1035913686403563548) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 105558753935412) (lf 14027432081) (lf 14027432081)) (node (lf 8523800679) (lf 111063023444042) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 360459) (lf 999910180299456586) (lf 1543675923)) (node (lf 105015911276699) (lf 85767544471580) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001951) (lf 1026943867054456886) (lf 53332690001951) (lf 53332690001951)) (node (lf 17248821441) (lf 8191210127429340741640) (lf 17248821441) (lf 17248821441))) (node (node (lf 102814874558611) (lf 9328574516) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 15301640244) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 1144039658134208596) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 8191210129628363997196) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 1144019867529101376) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 3624304684) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 134704671129620) (lf 8523735143) (lf 8523735143)) (node (lf 3244369) (lf 8191246163922941165590) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 8781559988681230073878) (lf 155653)) (node (lf 15235080355) (lf 1026932871938015239) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 123151745187884) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 855766400827375638) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 221195) (lf 9060122635) (lf 7453367402570055188518) (lf 221195)) (node (lf 12819243183) (lf 1245238) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1116998268757737524) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 122058139721822) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 442379) (lf 122060287705182) (lf 10134659219)) (node (lf 855787295844155546) (lf 1144000075715149852) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364451407) (lf 1144039658134208566) (lf 69825364451407) (lf 69825364451407)) (node (lf 3252619) (lf 972888579313844232) (lf 3252619) (lf 3252619))) (node (node (lf 120409073868947) (lf 112159514787892) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 12885426230) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 1026940568519524438) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244331) (lf 8781541968785162420236) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204359) (lf 3440993) (lf 7674638252865355120666) (lf 1204359)) (node (lf 56628540203047) (lf 139647037456468) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886871693) (lf 1008908577555300396) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449747505) (lf 101166076616740) (lf 7449747505) (lf 7449747505))) (node (node (lf 918813498284261508) (lf 105563317919808) (lf 7453367404769078444074) (lf 918813498284261508)) (node (lf 12886352046) (lf 126454038577204) (lf 12886352046) (lf 12886352046)) (node (lf 52232641470487) (lf 126450683002932) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812360888) (lf 134704671539270) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86321931657363) (lf 14630469643) (lf 999917877820375110) (lf 86321931657363)) (node (lf 96111964126363120197550110) (lf 1116978477548355612) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144036915530023070) (lf 1026922976333447226) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178765) (lf 7674512144379207122956) (lf 3178765) (lf 3178765))) (node (node (lf 103914386137229) (lf 102263641554998) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834057990211) (lf 139650460008506) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805726941351) (lf 9372063002007264231514) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473717) (lf 6493992585651732906004) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 1044953871141371930) (lf 4630618117)) (node (lf 10994520702001000833034) (lf 1008926172627337306) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5302214727) (lf 136347495612460) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 134704671277094) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 126454038847590) (lf 8560145030894435418160) (lf 1695883)) (node (lf 1387172460461703188) (lf 112160387268684) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765696389844703002650) (lf 1144050653250650164) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1941725) (lf 134705074339934) (lf 1941725) (lf 1941725))) (node (node (lf 711652314142883974) (lf 3490021387) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1144019871287591070) (lf 8412724189696705167388) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6913040483) (lf 8412697187890150195264) (lf 6913040483) (lf 6913040483)) (node (lf 3211543) (lf 7453178237092054122508) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 126452897726518) (lf 4228112407) (lf 4228112407)) (node (lf 14564335815) (lf 704596) (lf 14564335815) (lf 14564335815)) (node (lf 16712016103) (lf 909801899774525448) (lf 16712016103) (lf 16712016103)) (node (lf 3309887) (lf 7453376399873705295892) (lf 3309887) (lf 3309887)))) (node (node (node (lf 319495) (lf 3375485) (lf 972886382169604132) (lf 319495)) (node (lf 11068532859376786292748) (lf 1117018061242564708) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 136347495350324) (lf 1712209) (lf 1712209)) (node (lf 991349) (lf 936845487368699952) (lf 991349) (lf 991349))) (node (node (lf 401425) (lf 85771235803164) (lf 999903583229689918) (lf 401425)) (node (lf 136352328261784) (lf 10469670940) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853149) (lf 1008918473160097846) (lf 14832853149) (lf 14832853149)) (node (lf 140203773386943) (lf 7453232278088559411208) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 972878684850667656) (lf 119852807585803) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1153027620096901296) (lf 15435874348) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 59930162274341) (lf 125351037157460) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178785) (lf 7453250294686092181516) (lf 3178785) (lf 3178785))) (node (node (lf 1297089471254331408) (lf 105562176651328) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 1044953874766020804) (lf 139652607492186) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1941613) (lf 134704671064076) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 7453277321781414592534) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286731) (lf 3408215) (lf 7453223280784909303834) (lf 286731)) (node (lf 1351717) (lf 1117004867103031372) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 139646432870444) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 1071939182941552662) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269899) (lf 85772108619804) (lf 972888581327110182) (lf 1269899)) (node (lf 16040452267) (lf 1245268) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 1026932871938015284) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 1103492972131467326) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 12483387450) (lf 1071984267011932264) (lf 10403111059)) (node (lf 12685107357) (lf 85767544537116) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195727) (lf 864793388674187322) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 8781650052977196253192) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 9060401204) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042086981) (lf 14630469686) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 1035951066443415638) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391789) (lf 8781559983183671934988) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3391845) (lf 999900282681540634) (lf 1597579)) (node (lf 10847144912193109417990) (lf 119856096297046) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886822541) (lf 1026926274868150316) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047094321) (lf 909817292937314340) (lf 7047094321) (lf 7047094321))) (node (node (lf 647185) (lf 112160387719244) (lf 8191264189316566958122) (lf 647185)) (node (lf 12886352016) (lf 105563317338166) (lf 12886352016) (lf 12886352016)) (node (lf 12618104422856248672278) (lf 1026940568519524404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040507) (lf 936859781019861066) (lf 1040507) (lf 1040507))) (node (node (lf 85772108734610) (lf 15301927012) (lf 999917878088810570) (lf 85772108734610)) (node (lf 96114251522628260181950494) (lf 9150422815860589019164) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025212121) (lf 8486529196882861523002) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293453) (lf 8781316788803793485836) (lf 3293453) (lf 3293453))) (node (node (lf 990895282651873428) (lf 105557411676171) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027664488512300269574) (lf 119859653066816) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266394278) (lf 9371981942711529554020) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408183) (lf 7305658332095684329492) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3506547) (lf 828759099465662500) (lf 9463472261)) (node (lf 12550758563) (lf 1144034161180262490) (lf 12550758563) (lf 12550758563)) (node (lf 7449731143) (lf 1035953265466703916) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 909820591069544490) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 10469212171) (lf 7674755358550294872112) (lf 1433759)) (node (lf 30239992635415) (lf 126454038577236) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350171) (lf 102260353220662) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089087) (lf 1103512766159634536) (lf 2089087) (lf 2089087))) (node (node (lf 84122774184073) (lf 9328574508) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028272) (lf 9371972895929856196636) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876195) (lf 1026932871938080844) (lf 1876195) (lf 1876195)) (node (lf 3326231) (lf 8559982881516640485388) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 864793392096739386) (lf 12819095707) (lf 12819095707)) (node (lf 14564253833) (lf 15435874388) (lf 14564253833) (lf 14564253833)) (node (lf 16040960203) (lf 1103509461182251016) (lf 16040960203) (lf 16040960203)) (node (lf 3440961) (lf 8560199058696801173524) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1368199) (lf 3473789) (lf 7453250308979743342630) (lf 1368199)) (node (lf 3288719403) (lf 1117019160754192486) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 102260219002932) (lf 6510223437) (lf 6510223437)) (node (lf 2040053) (lf 118759067967536) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 1026906486276390940) (lf 936856486981271620) (lf 11879456909)) (node (lf 32439015923739) (lf 125354795368476) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197264028) (lf 1144026463994478646) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1153061708313116862) (lf 855785093397463048) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 50031738740763) (lf 125351036813323) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 12482723892) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304034852) (lf 1026940568519524436) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3326241) (lf 8191147079233580695564) (lf 3326241) (lf 3326241))) (node (node (lf 2617548835) (lf 981890280943468608) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874766020744) (lf 139653010145376) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7315693645) (lf 1071933684980760588) (lf 7315693645) (lf 7315693645)) (node (lf 3342667) (lf 118759605059606) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3391835) (lf 6494019610548032061466) (lf 548899)) (node (lf 11074289796) (lf 119852807913483) (lf 11074289796) (lf 11074289796)) (node (lf 12249124496039062568972) (lf 5771804716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203773452495) (lf 909811795379175450) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 42334217805837) (lf 10200907787) (lf 8781587019075087368230) (lf 42334217805837)) (node (lf 1450033) (lf 15302066276) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 123151745450036) (lf 14698569875) (lf 14698569875)) (node (lf 206716307144808) (lf 1103509464806129726) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 14161240211) (lf 13691314252) (lf 7674755366246876266558) (lf 14161240211)) (node (lf 35738356244535) (lf 1116978477548339228) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862815) (lf 918836584202731578) (lf 140202833862815) (lf 140202833862815)) (node (lf 3547567) (lf 6124985642184786214924) (lf 3547567) (lf 3547567))) (node (node (lf 1946378253) (lf 119856096297012) (lf 1946378253) (lf 1946378253)) (node (lf 15369543875) (lf 16643981366) (lf 15369543875) (lf 15369543875)) (node (lf 128108608643271) (lf 1144040757645852758) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522861) (lf 8560289126291302236172) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 7453376403172240179226) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 125351037157387) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898132620) (lf 1026932871938015276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657384043480219696) (lf 1103503965503078436) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 81605370723245044590002182) (lf 10201653334) (lf 909828291610361904) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 119856968712246) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930329) (lf 1026943867054456884) (lf 136904298930329) (lf 136904298930329)) (node (lf 208915397509228) (lf 999910175803162698) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1237015) (lf 15435874315) (lf 1044953874765250640) (lf 1237015)) (node (lf 140200686117039) (lf 9150503880653881835548) (lf 140200686117039) (lf 140200686117039)) (node (lf 141302345490641) (lf 8486421113790339317824) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244303) (lf 7453160222693544607756) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 9060401206) (lf 1302559) (lf 1302559)) (node (lf 13893165251) (lf 136352327729216) (lf 13893165251) (lf 13893165251)) (node (lf 9076870067985174806694) (lf 675614719150833672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 7674611227969055965204) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 8191147092427720228900) (lf 11074117765)) (node (lf 59926672416811) (lf 1026943867054456843) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966989007) (lf 102258474139700) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 101166881873968) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 85770967089180) (lf 972891880533131312) (lf 1187857)) (node (lf 11437512784544503578662) (lf 1026940572009267290) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 918839882200645686) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902398014) (lf 7453151213295266594824) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119309428007063) (lf 105557411594251) (lf 119309428007063) (lf 119309428007063)) (node (lf 141300197744825) (lf 12482723884) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 1117004865827684428) (lf 15504007363) (lf 15504007363)) (node (lf 3277083) (lf 6272640659568023879692) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 1008908580172857402) (lf 14966841503) (lf 14966841503)) (node (lf 14027366537) (lf 15301640278) (lf 14027366537) (lf 14027366537)) (node (lf 16040878251) (lf 666609718919331852) (lf 16040878251) (lf 16040878251)) (node (lf 3457347) (lf 7453178242589612261398) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 909828290939273254) (lf 1188959098322862084)) (node (lf 3154468903) (lf 85772107956252) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1035930175722176564) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 134703329247300) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 1144000076588236828) (lf 1071965575314260038) (lf 14027202705)) (node (lf 11585104749883086422042) (lf 85765396987932) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701915) (lf 139646433132598) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067201) (lf 1044936277747367944) (lf 17249067201) (lf 17249067201))) (node (node (lf 85232590957989897410068490) (lf 139646432804875) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 704564) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 1026943867054456916) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309861) (lf 7305766414088694906892) (lf 3309861) (lf 3309861))) (node (node (lf 6644097059) (lf 1026926274868150283) (lf 6644097059) (lf 6644097059)) (node (lf 12175256455500821782538) (lf 136354877866086) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1941709) (lf 1103478675661520916) (lf 1941709) (lf 1941709)) (node (lf 3457357) (lf 972881983183503382) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 7674611231267590848538) (lf 1204357)) (node (lf 125355399856260) (lf 126452897726548) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082829) (lf 139646432886828) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976913) (lf 1103473179177041956) (lf 7449976913) (lf 7449976913))) (node (node (lf 112710479126669) (lf 10201653302) (lf 7453277332776530870314) (lf 112710479126669)) (node (lf 4362477613) (lf 10201235500) (lf 4362477613) (lf 4362477613)) (node (lf 1531287650685304852) (lf 139646433132596) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141303956185273) (lf 1103509465208782916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801187861) (lf 1106006) (lf 1044953873557291070) (lf 46732801187861)) (node (lf 69823350956087) (lf 981870486713974812) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708908190) (lf 1008908577555513402) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227913) (lf 7010429357724455305228) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 136348770959412) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 12482936890) (lf 15369543813) (lf 15369543813)) (node (lf 128108608413863) (lf 9150593986731289870426) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309873) (lf 6272586620770541846548) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 972891879056736282) (lf 2483101701)) (node (lf 32438747504683) (lf 136348502523990) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 125351037141036) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 1103490771497566246) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 119856968712203) (lf 1044936280431722544) (lf 1433745)) (node (lf 12550824083) (lf 864793393237590074) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905995) (lf 1117018059967332404) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105533) (lf 118761215451216) (lf 2105533) (lf 2105533))) (node (node (lf 10256632915856606773254) (lf 16644137080) (lf 8781695136252470034526) (lf 10256632915856606773254)) (node (lf 864796144299262110) (lf 981870486714236956) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153045214564942032) (lf 1026926274868314176) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178773) (lf 6493947545257412608012) (lf 3178773) (lf 3178773))) (node (node (lf 778271) (lf 119856096297014) (lf 778271) (lf 778271)) (node (lf 14027382981) (lf 119860458373196) (lf 14027382981) (lf 14027382981)) (node (lf 8121032807) (lf 134702523547656) (lf 8121032807) (lf 8121032807)) (node (lf 3522875) (lf 7453340371076686266388) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 1044936279626416164) (lf 13221798021)) (node (lf 26941055082509) (lf 1144037459715145824) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 119852807667764) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 1103490772168654896) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 864776899422322716) (lf 891817192172601406) (lf 5435957261)) (node (lf 12886417560) (lf 10469408796) (lf 12886417560) (lf 12886417560)) (node (lf 990912328639266970) (lf 1026926274868150326) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141304358756543) (lf 7453160220494521352200) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 119309428007049) (lf 5637505035) (lf 119309428007049) (lf 119309428007049)) (node (lf 9445602264933595545776) (lf 704556) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 9150611993433217990732) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 8191102043237306908684) (lf 3440925) (lf 3440925))) (node (node (lf 6509797393) (lf 1116994971229945914) (lf 6509797393) (lf 6509797393)) (node (lf 15638143185) (lf 123159932829786) (lf 15638143185) (lf 15638143185)) (node (lf 130857723248810) (lf 909804098395127820) (lf 130857723248810) (lf 130857723248810)) (node (lf 3162439) (lf 972868789043773462) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10268844169) (lf 3506559) (lf 1071957877524906022) (lf 10268844169)) (node (lf 7449468967) (lf 1116978479696379932) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 105558888153140) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800663) (lf 134704134553680) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 1105972) (lf 1044946176573243466) (lf 1812111379)) (node (lf 105015911211163) (lf 981870486713892892) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 1117015860944044086) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162371) (lf 7453367386077380771848) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 102263641554996) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 15435874356) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1117019159478976596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 7453367388276404027404) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 1144019866924613643) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 105557411659820) (lf 14698520779) (lf 14698520779)) (node (lf 7449927759) (lf 1103509461987557396) (lf 7449927759) (lf 7449927759)) (node (lf 3260753) (lf 7674755344256643710998) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 999917874599149590) (lf 286725)) (node (lf 12013887651) (lf 1026932871938015243) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 125351036878892) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291503) (lf 936831193717538838) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 352267) (lf 102263641554955) (lf 7453376409769309945894) (lf 352267)) (node (lf 16040468655) (lf 12483493946) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1144019866924613684) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 134705745166440) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 1138742) (lf 127557845844072) (lf 10403094675)) (node (lf 846779546229620890) (lf 85765531271196) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364418639) (lf 1144040757645852726) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260675) (lf 8191264170624869285896) (lf 3260675) (lf 3260675))) (node (node (lf 6862900449933387776138) (lf 9060384820) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 13690830902) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1035947767908483158) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260715) (lf 972888579582279692) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335431) (lf 3490145) (lf 8191147086930162090010) (lf 1335431)) (node (lf 10846928735012479320070) (lf 139646433132555) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724033677) (lf 1026922976333217836) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 1103489671851704356) (lf 7315726417) (lf 7315726417))) (node (node (lf 918820095555379338) (lf 105563317338123) (lf 7453376411968333201450) (lf 918820095555379338)) (node (lf 11879694480) (lf 136349643374644) (lf 11879694480) (lf 11879694480)) (node (lf 47834326425623) (lf 136347495612468) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812229816) (lf 999907976779907142) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86321931657349) (lf 14630871130) (lf 8560289158177139441734) (lf 86321931657349)) (node (lf 96114251527134608856891422) (lf 1144000075715231772) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 1843297) (lf 1116994970223034426) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 972858892767887372) (lf 3195149) (lf 3195149))) (node (node (lf 121506572181645) (lf 102258474139659) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630151012419) (lf 112163071557696) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143297191) (lf 8486529217773582450784) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506485) (lf 828752501322055700) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 8781650062872800903194) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 1026940568519524363) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989323) (lf 1035947767908483116) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1103509463195516966) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 136349643497592) (lf 7453367408067613327408) (lf 1302663)) (node (lf 11363716796102272647188) (lf 1026932875427872844) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844702937114) (lf 864793387331960886) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1941693) (lf 134705745428584) (lf 1941693) (lf 1941693))) (node (node (lf 83573018345606) (lf 9328558124) (lf 83573018345606) (lf 83573018345606)) (node (lf 1144019321196232862) (lf 8486511165991677591580) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6913024067) (lf 9150593972437638709312) (lf 6913024067) (lf 6913024067)) (node (lf 3227927) (lf 7674539165976971395084) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 136348502523958) (lf 6375596055) (lf 6375596055)) (node (lf 15638077639) (lf 14630469716) (lf 15638077639) (lf 15638077639)) (node (lf 16712016101) (lf 1103496267042521096) (lf 16712016101) (lf 16712016101)) (node (lf 3350935) (lf 8191246162823429537812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3391869) (lf 972888581192892452) (lf 581639)) (node (lf 11068532857727317475340) (lf 1144039658738401380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412365) (lf 139646432886836) (lf 53331750412365) (lf 53331750412365)) (node (lf 958565) (lf 1103496269726875696) (lf 958565) (lf 958565))) (node (node (lf 663569) (lf 981870489734168604) (lf 1044939579503476798) (lf 663569)) (node (lf 136352328261784) (lf 10469687324) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305037) (lf 1026932871938015286) (lf 15101305037) (lf 15101305037)) (node (lf 1153061708850118878) (lf 8191102041038283653128) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 972878684850651272) (lf 119856096297004) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1597507) (lf 16643981356) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 126450683002964) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 8560054939110678544396) (lf 3211553) (lf 3211553))) (node (node (lf 10625756967207314882576) (lf 105558753935371) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 972891882010476680) (lf 125359358771296) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 893029) (lf 118756652048396) (lf 893029) (lf 893029)) (node (lf 3342663) (lf 972874286601994262) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 6272640667264605274138) (lf 548875)) (node (lf 55528894341157) (lf 1144026463994478603) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 102258474139692) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 765696607303057434) (lf 16040911023) (lf 16040911023))) (node (node (lf 1400971) (lf 85772107743243) (lf 8191264187117543702566) (lf 1400971)) (node (lf 12819226791) (lf 1245270) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 1035940071326974004) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264583272) (lf 909831586588475454) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013723795) (lf 12886007872) (lf 7453367415764194721854) (lf 12013723795)) (node (lf 12953559197) (lf 981870486713958428) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862875) (lf 8043645209526441345082) (lf 140202833862875) (lf 140202833862875)) (node (lf 3449251) (lf 5534689831825006821388) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539877081226) (lf 119852807651335) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11953940561512599404548) (lf 15033172022) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118798918) (lf 1117015860944044118) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440941) (lf 8191291194421656813580) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3424613) (lf 7453340374375221149722) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 123151745466379) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 1116998268757737516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657385143260479568) (lf 1103496268921569316) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 385055) (lf 10201653332) (lf 8781559999676346351658) (lf 385055)) (node (lf 1466419) (lf 112160387203126) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 1035947767908483124) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007707) (lf 1103496271471706186) (lf 1007707) (lf 1007707))) (node (node (lf 83572884127876) (lf 15301640203) (lf 1044953874362597450) (lf 83572884127876)) (node (lf 106115691405487) (lf 8412580074508629049372) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025212113) (lf 9372062984415078187066) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326221) (lf 5682272791614206427148) (lf 3326221) (lf 3326221))) (node (node (lf 990895282651873420) (lf 112159246352438) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736546106338197510) (lf 123158187999296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8781695141208057757862) (lf 134701181263908) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424567) (lf 7453232284685629177876) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3539315) (lf 7010555471708161441828) (lf 10000343173)) (node (lf 837765199679471754) (lf 1144034160575987723) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449862223) (lf 1117018059967332396) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 909820591472197674) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 10470121500) (lf 972888581998198832) (lf 1695903)) (node (lf 34638307581975) (lf 136349643374676) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 981886979388424246) (lf 122610245066955) (lf 122610245066955)) (node (lf 69826438225983) (lf 5460866824533992112136) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462613) (lf 102258474057735) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691421881) (lf 9371981903129110954012) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789635) (lf 1035940071327039564) (lf 15369789635) (lf 15369789635)) (node (lf 3162395) (lf 8781343810401557757964) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 864793387331960843) (lf 14966579355) (lf 14966579355)) (node (lf 15637995657) (lf 16643981396) (lf 15637995657) (lf 15637995657)) (node (lf 16040960171) (lf 1103512759717183496) (lf 16040960171) (lf 16040960171)) (node (lf 3473729) (lf 8781559987581718446100) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1630343) (lf 3506557) (lf 7453277330577507614758) (lf 1630343)) (node (lf 3288719399) (lf 1144050653854679160) (lf 3288719399) (lf 3288719399)) (node (lf 6510223377) (lf 981886979388424244) (lf 6510223377) (lf 6510223377)) (node (lf 2007269) (lf 999895882152001584) (lf 2007269) (lf 2007269))) (node (node (lf 14026940557) (lf 1116978478555529244) (lf 909835988728627270) (lf 14026940557)) (node (lf 11585104751532957909034) (lf 126454307012636) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 125351037141046) (lf 1826911) (lf 1826911)) (node (lf 1148553160883421374) (lf 909828288926007304) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85231410240267290920763402) (lf 125353654517804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644359235) (lf 12885426228) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425509) (lf 1035947767908483156) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178789) (lf 909828289194442764) (lf 3178789) (lf 3178789))) (node (node (lf 2885984291) (lf 981890277923356683) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874766004360) (lf 126459138850916) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7315693613) (lf 1071933685383413772) (lf 7315693613) (lf 7315693613)) (node (lf 3375437) (lf 999900282413105174) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 7010528444612839030810) (lf 77978150488493595035746308)) (node (lf 15302172834) (lf 123151745449995) (lf 15302172834) (lf 15302172834)) (node (lf 12249124497688531337228) (lf 119852807667756) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 140203773452463) (lf 936833392740794394) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 80999653353768227677749252) (lf 10201686060) (lf 999917875672891430) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 15436284006) (lf 35737416622125) (lf 35737416622125)) (node (lf 119860928987282) (lf 125351037141044) (lf 119860928987282) (lf 119860928987282)) (node (lf 141303956299993) (lf 1103496271069052996) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 7748434236364146507923) (lf 13690830859) (lf 972888582937722942) (lf 7748434236364146507923)) (node (lf 35738356244527) (lf 837755296490635292) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202699612367) (lf 8412634134196832010298) (lf 140202699612367) (lf 140202699612367)) (node (lf 3383707) (lf 6272559594774731063308) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 123154631229492) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 17046683702) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608643239) (lf 1144050653250650198) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178801) (lf 8781650055176219508748) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3359079) (lf 7674755346455666966554) (lf 1089541)) (node (lf 126455515504774) (lf 125353654517846) (lf 126455515504774) (lf 126455515504774)) (node (lf 8707854107422429315212) (lf 1117004865827602476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007735) (lf 1103509463061299236) (lf 1007735) (lf 1007735))) (node (node (lf 1187979) (lf 10201251851) (lf 936849889374634032) (lf 1187979)) (node (lf 3691405347) (lf 123155503644726) (lf 3691405347) (lf 3691405347)) (node (lf 16711884953) (lf 1035951066443415604) (lf 16711884953) (lf 16711884953)) (node (lf 2105589) (lf 1044946172076949578) (lf 2105589) (lf 2105589))) (node (node (lf 47830836371475) (lf 15436177510) (lf 1071975472529522768) (lf 47830836371475)) (node (lf 140200686117023) (lf 85767679016988) (lf 140200686117023) (lf 140200686117023)) (node (lf 9445746397716005191888) (lf 9150503900445091135552) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260687) (lf 6051225687487578062860) (lf 3260687) (lf 3260687))) (node (node (lf 253979) (lf 5771804683) (lf 253979) (lf 253979)) (node (lf 15503777987) (lf 139650862661696) (lf 15503777987) (lf 15503777987)) (node (lf 1908841) (lf 1103472077786349576) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 828759098391920660) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 8560081973902582349860) (lf 13221601413)) (node (lf 24741897609229) (lf 1117015860944044039) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 105557411676212) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 134702523875376) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 85771235524636) (lf 999917876343980080) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 1035951069798908000) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867210) (lf 105558753935414) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 141304358953199) (lf 8191020976244990836744) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101715094446217) (lf 105562444922924) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557171377) (lf 12885426220) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 8412697194487219961932) (lf 15504007331) (lf 15504007331)) (node (lf 3293467) (lf 828753600296828940) (lf 3293467) (lf 3293467))) (node (node (lf 999903581552459926) (lf 1026922978682372154) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15638143173) (lf 15435874390) (lf 15638143173) (lf 15638143173)) (node (lf 16040681643) (lf 1103472078054785036) (lf 16040681643) (lf 16040681643)) (node (lf 3178821) (lf 7453223278585886048278) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188959098322862084) (lf 3408255) (lf 118759605190694) (lf 1188959098322862084)) (node (lf 4228243499) (lf 837755302798901276) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 1144016568389681204) (lf 15101206735) (lf 15101206735)) (node (lf 8121147479) (lf 134703463465030) (lf 8121147479) (lf 8121147479))) (node (node (lf 936845489248239752) (lf 360455) (lf 936859785516154954) (lf 936845489248239752)) (node (lf 105016045559979) (lf 85765531205660) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690001999) (lf 125351037157430) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249018081) (lf 7453340364479616499720) (lf 17249018081) (lf 17249018081))) (node (node (lf 102815008792731) (lf 9060139060) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 14630469684) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 1035953265466703956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162407) (lf 7453340366678639755276) (lf 3162407) (lf 3162407))) (node (node (lf 6644129827) (lf 1026926277485690944) (lf 6644129827) (lf 6644129827)) (node (lf 12175256455500754599946) (lf 139653412798566) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676941) (lf 909808496441638932) (lf 15906676941) (lf 15906676941)) (node (lf 3490125) (lf 8191210135125922136086) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8191120065332397817882) (lf 1335429)) (node (lf 15302172804) (lf 136348502523988) (lf 15302172804) (lf 15302172804)) (node (lf 121509793849541) (lf 918836583665713196) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449976881) (lf 1103475378200330276) (lf 7449976881) (lf 7449976881))) (node (node (lf 112710479093893) (lf 102264783036474) (lf 909828291207708714) (lf 112710479093893)) (node (lf 4362477585) (lf 119856968712236) (lf 4362477585) (lf 4362477585)) (node (lf 12544308434414017740820) (lf 119852807929908) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303956054201) (lf 1103512763743715396) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46732801122309) (lf 704523) (lf 972888583340376132) (lf 46732801122309)) (node (lf 69823216705591) (lf 1008892084880850972) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621479582) (lf 1035930175722389562) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260681) (lf 7231790286609372577804) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186389) (lf 139647037456436) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907840311429) (lf 123157785346106) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 8486529214475047567450) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375413) (lf 7010456383720266088468) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 8191291202118238208026) (lf 4630585349)) (node (lf 32438613270563) (lf 139647037456470) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465223) (lf 136347495596076) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 909818392046288934) (lf 1007715) (lf 1007715))) (node (node (lf 1695889) (lf 119856969113690) (lf 1071957878195994672) (lf 1695889)) (node (lf 102266595197074) (lf 1144016570135068730) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232909905947) (lf 1144039658134208564) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007277) (lf 999913474338046032) (lf 2007277) (lf 2007277))) (node (node (lf 10256777031044682629126) (lf 17046757502) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1144019871287689390) (lf 1026906483659030556) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1153045214564909264) (lf 1144019866924777536) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195157) (lf 828747003226963980) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 123151745204235) (lf 2080595991) (lf 2080595991)) (node (lf 14564253893) (lf 125358016593996) (lf 14564253893) (lf 14564253893)) (node (lf 8121032805) (lf 1103489669972656136) (lf 8121032805) (lf 8121032805)) (node (lf 3162431) (lf 7453367392674450538516) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1105927) (lf 3539321) (lf 7453340379872779288612) (lf 1105927)) (node (lf 59926672416781) (lf 1144037459110920203) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 123151745204276) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 909823889604427824) (lf 1728691) (lf 1728691))) (node (node (lf 139273) (lf 864776894657298443) (lf 909831590682116158) (lf 139273)) (node (lf 16644571321) (lf 10469425180) (lf 16644571321) (lf 16644571321)) (node (lf 999919527894007962) (lf 1116998268757737526) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204310388959) (lf 7453178234893030866952) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 828746454143238280) (lf 9328820268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 14630469676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 59930162520101) (lf 9372062994310682837068) (lf 59930162520101) (lf 59930162520101)) (node (lf 3473693) (lf 8560036924712169029644) (lf 3473693) (lf 3473693))) (node (node (lf 6510092317) (lf 1144016568994218042) (lf 6510092317) (lf 6510092317)) (node (lf 14564335753) (lf 125358956118106) (lf 14564335753) (lf 14564335753)) (node (lf 130857723052202) (lf 909804098797781004) (lf 130857723052202) (lf 130857723052202)) (node (lf 3211591) (lf 8191102048734865047574) (lf 3211591) (lf 3211591)))) (node (node (node (lf 684626317392527492) (lf 3539327) (lf 7453340380972290916390) (lf 684626317392527492)) (node (lf 7449600047) (lf 1144000077460652060) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 981890277923356724) (lf 15101206673) (lf 15101206673)) (node (lf 8523800631) (lf 16443441336) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570207763) (lf 425995) (lf 118761215950928) (lf 5570207763)) (node (lf 102816351084699) (lf 1026906483658686492) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701855) (lf 1144037459110920246) (lf 69825498701855) (lf 69825498701855)) (node (lf 3187075) (lf 7453376393276635529224) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 105562176487476) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 16643981364) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1144040757645852756) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 7453376395475658784780) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 112159514853452) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 5637570604) (lf 14698537163) (lf 14698537163)) (node (lf 7449927727) (lf 747680009770287126) (lf 7449927727) (lf 7449927727)) (node (lf 3342673) (lf 972888580253368342) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 6272631660065350516762) (lf 548869)) (node (lf 15235113123) (lf 1026932874555457612) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 126450682724396) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538181550126) (lf 134704671146006) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 614411) (lf 9060401163) (lf 8191246172719034187814) (lf 614411)) (node (lf 11745452199) (lf 12886147136) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 112155823800372) (lf 5704933443) (lf 5704933443)) (node (lf 17114783975) (lf 127555697860712) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 12483354682) (lf 130856380727406) (lf 12013707411)) (node (lf 855786745484361882) (lf 837755296490618908) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658228184424395685918) (lf 1144050653250650166) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293443) (lf 8781559980984648679432) (lf 3293443) (lf 3293443))) (node (node (lf 8043492070650799079562) (lf 5637570571) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412128323) (lf 688182) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808365639) (lf 1117012562409111638) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309867) (lf 8191264172823892541452) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3514795) (lf 909828290133966874) (lf 1204363)) (node (lf 10847144907794593103878) (lf 119855827861590) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301325) (lf 1035930175722176556) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315726385) (lf 1103490771363348516) (lf 7315726385) (lf 7315726385))) (node (node (lf 918820095354028164) (lf 105563317952576) (lf 7674755355251759988778) (lf 918820095354028164)) (node (lf 105564995960976) (lf 139648178307124) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232641372183) (lf 139646433148980) (lf 52232641372183) (lf 52232641372183)) (node (lf 9187586568371679461560) (lf 1103509465343000646) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 702645114753925252) (lf 15033491552) (lf 8781650087062056714310) (lf 702645114753925252)) (node (lf 96114251527134608856825886) (lf 8043618171436002656284) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510338129) (lf 8412697184591615311930) (lf 6510338129) (lf 6510338129)) (node (lf 3244301) (lf 8191020978444014092300) (lf 3244301) (lf 3244301))) (node (node (lf 846763051944411276) (lf 102263909990454) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687883331) (lf 12885590080) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805189808295) (lf 9371972933313251541088) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522869) (lf 7453223277486374420500) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 7453232293481722200100) (lf 4630683653)) (node (lf 11745452195) (lf 1117012563415990362) (lf 11745452195) (lf 11745452195)) (node (lf 7449731147) (lf 1144034160575987756) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1103512761730449446) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 139648178380926) (lf 7453376415266868084784) (lf 1433735)) (node (lf 1387172460461588500) (lf 1035940074682630220) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696388194831515674) (lf 918836583665713206) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1810621) (lf 134706148081774) (lf 1810621) (lf 1810621))) (node (node (lf 86871620378758) (lf 9060139052) (lf 86871620378758) (lf 86871620378758)) (node (lf 1581121) (lf 9371954881531346681884) (lf 1581121) (lf 1581121)) (node (lf 6913024035) (lf 9371972915721065496640) (lf 6913024035) (lf 6913024035)) (node (lf 3277079) (lf 972862191302819852) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 139647037456438) (lf 6375858207) (lf 6375858207)) (node (lf 14027382921) (lf 15033172052) (lf 14027382921) (lf 14027382921)) (node (lf 136355080093924) (lf 134704671031304) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375425) (lf 7674755343157132083220) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122439) (lf 3416479) (lf 972891879727824932) (lf 1122439)) (node (lf 11068532859376786243596) (lf 1144039658134208523) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465229) (lf 864793387331960884) (lf 5436465229) (lf 5436465229)) (node (lf 958549) (lf 936845487771353136) (lf 958549) (lf 958549))) (node (node (lf 5436219409) (lf 1008892084880637959) (lf 1071961177267748926) (lf 5436219409)) (node (lf 1531963) (lf 119857237147676) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 1035940071326974006) (lf 15101304989) (lf 15101304989)) (node (lf 1153061708850118846) (lf 7453250292487068925960) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1269787) (lf 123151745122315) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 17046683692) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 136347495612500) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 7453277316283856453644) (lf 3244321) (lf 3244321))) (node (node (lf 1297089473536049168) (lf 105562176667712) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 1044949476048404616) (lf 126458870415456) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 893005) (lf 999876090942701580) (lf 893005) (lf 893005)) (node (lf 3195211) (lf 855785094336987158) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3490135) (lf 7453232287984164061210) (lf 286739)) (node (lf 10773132750418740527108) (lf 9060401236) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12249124497688531386436) (lf 112155286749228) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718415) (lf 909811794976522266) (lf 17114718415) (lf 17114718415))) (node (node (lf 1663115) (lf 85772108652572) (lf 8560199068592405823526) (lf 1663115)) (node (lf 16040452263) (lf 14630977626) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 1117004865827602484) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583272) (lf 936853183950094398) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161207443) (lf 12885426187) (lf 7453376422963449479230) (lf 14161207443)) (node (lf 105565801365660) (lf 1026906483658752028) (lf 105565801365660) (lf 105565801365660)) (node (lf 123710025195679) (lf 8412580091001303466042) (lf 123710025195679) (lf 123710025195679)) (node (lf 3482023) (lf 5682263784414951669772) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 119855827861556) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 15301640246) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563847118798886) (lf 1035953265466703958) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 8781587004781436207116) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3457381) (lf 8191210137324945391642) (lf 1597587)) (node (lf 95668720124038) (lf 123154631229526) (lf 95668720124038) (lf 95668720124038)) (node (lf 8117504253868195217548) (lf 112155823800364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479536) (lf 134704671260708) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 647199) (lf 10201235467) (lf 1044953872215113770) (lf 647199)) (node (lf 3691421747) (lf 10201235510) (lf 3691421747) (lf 3691421747)) (node (lf 16711950553) (lf 1117012562409111604) (lf 16711950553) (lf 16711950553)) (node (lf 1007675) (lf 936859781422514250) (lf 1007675) (lf 1007675))) (node (node (lf 85771907383428) (lf 15301959780) (lf 1071975472126869578) (lf 85771907383428)) (node (lf 106115691405471) (lf 8412634117704157593628) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179345) (lf 918839882737614912) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162383) (lf 828744804203675660) (lf 3162383) (lf 3162383))) (node (node (lf 8117414155484147122316) (lf 9060384822) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736550504854511622) (lf 125357211287616) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076843046387410583718) (lf 16443441275) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522871) (lf 8191102047635353419796) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 7453277329477995986980) (lf 11074084997)) (node (lf 26941055131685) (lf 1144034161448697946) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1117019159478976556) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 134704671309866) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 85764859985931) (lf 8191264192615101841456) (lf 1695919)) (node (lf 65425170161687) (lf 139648178307156) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610245066907) (lf 1026922976333217846) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529118) (lf 7231754255613330292744) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119307280507029) (lf 102263641554988) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115691421873) (lf 426028) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789603) (lf 1117004865827668044) (lf 15369789603) (lf 15369789603)) (node (lf 3195163) (lf 7453223273088327909388) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 102263641784378) (lf 12819095703) (lf 12819095703)) (node (lf 14564335813) (lf 17046683732) (lf 14564335813) (lf 14564335813)) (node (lf 15906463915) (lf 666609718516678668) (lf 15906463915) (lf 15906463915)) (node (lf 3522881) (lf 999917874464931860) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3539325) (lf 855785095410728998) (lf 1122313)) (node (lf 4228259887) (lf 1144050654123114616) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 1008908577555300404) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 1103509463866605616) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 1116978478823964700) (lf 999907981276201030) (lf 11879456905)) (node (lf 11585104751532957909018) (lf 136349911810076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034775) (lf 126450682986550) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249067257) (lf 118759604944904) (lf 17249067257) (lf 17249067257))) (node (node (lf 85232590831888008332066826) (lf 136347495268363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97322144410151951708749891) (lf 13690830900) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307766132901) (lf 1117012562409111636) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195173) (lf 118759604977676) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 1008911876090232843) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 136354743648356) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 693635714730115092) (lf 7315497005) (lf 7315497005)) (node (lf 3391821) (lf 1044936278686892054) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 7305676349792728727578) (lf 1106053)) (node (lf 125355399856260) (lf 125353386082388) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082885) (lf 125351036895276) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712428351662) (lf 134704671178778) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81000833945388945089052676) (lf 10201653300) (lf 8560289140584953397286) (lf 81000833945388945089052676)) (node (lf 4362477615) (lf 16644243576) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 126450682986548) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456441) (lf 134704671522884) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 1106004) (lf 8560199081786545356862) (lf 1220629)) (node (lf 69823350956091) (lf 918820090991263772) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699612319) (lf 9150503897146556252218) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178761) (lf 6493920523659648335884) (lf 3178761) (lf 3178761))) (node (node (lf 1946329101) (lf 136347495333895) (lf 1946329101) (lf 1946329101)) (node (lf 15369609413) (lf 105565599039546) (lf 15369609413) (lf 15369609413)) (node (lf 131407277777095) (lf 8412724223781565628506) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211569) (lf 8781695091172493295628) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3424615) (lf 972888580521803802) (lf 872488965)) (node (lf 1035923583015338118) (lf 126452897726550) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 5772050476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 1103512761596231716) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 10201686102) (lf 118759605272624) (lf 1187975)) (node (lf 3691405331) (lf 126454038577206) (lf 3691405331) (lf 3691405331)) (node (lf 136354476007576) (lf 1144037459110920244) (lf 136354476007576) (lf 136354476007576)) (node (lf 2105581) (lf 1044946172479602762) (lf 2105581) (lf 2105581))) (node (node (lf 47832446984211) (lf 16644104312) (lf 8781695128555888640080) (lf 47832446984211)) (node (lf 140200551866543) (lf 981870486714220572) (lf 140200551866543) (lf 140200551866543)) (node (lf 1013431976714764496) (lf 105558888316992) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293455) (lf 6125012663782550487052) (lf 3293455) (lf 3293455))) (node (node (lf 253975) (lf 9328836662) (lf 253975) (lf 253975)) (node (lf 15503843527) (lf 13690896460) (lf 15503843527) (lf 15503843527)) (node (lf 7047274597) (lf 1103473177297993736) (lf 7047274597) (lf 7047274597)) (node (lf 3473723) (lf 7453277320681902964756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 855785095276511268) (lf 11074183301)) (node (lf 59926403964965) (lf 1117015860944044043) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198023) (lf 5637586996) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 101166881923120) (lf 2023603) (lf 2023603))) (node (node (lf 139277) (lf 85770967105564) (lf 1044953872617766960) (lf 139277)) (node (lf 11437512780695877238806) (lf 1144040759390879846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867162) (lf 105558888153142) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 141304358887647) (lf 6124994647185017716744) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 119307280490633) (lf 112155286667275) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197695665) (lf 13690830892) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859779) (lf 9150593979034708475980) (lf 1859779) (lf 1859779)) (node (lf 3326235) (lf 7305658327697637818380) (lf 3326235) (lf 3326235))) (node (node (lf 6509813789) (lf 1026922976333217803) (lf 6509813789) (lf 6509813789)) (node (lf 14564237449) (lf 16643981398) (lf 14564237449) (lf 14564237449)) (node (lf 15235375275) (lf 1103475376589717516) (lf 15235375275) (lf 15235375275)) (node (lf 3195205) (lf 7453232285785140805654) (lf 3195205) (lf 3195205)))) (node (node (node (lf 145136138895364) (lf 3441023) (lf 999900283486847014) (lf 145136138895364)) (node (lf 7449468971) (lf 1026906487148806172) (lf 7449468971) (lf 7449468971)) (node (lf 15101206733) (lf 918839882200645684) (lf 15101206733) (lf 15101206733)) (node (lf 8121147447) (lf 111063023394890) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1105964) (lf 118760813297738) (lf 1204243)) (node (lf 105015911276715) (lf 918820090991181852) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701911) (lf 139646433148982) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249018049) (lf 972881982243979272) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407194837147) (lf 3624304651) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 15033172020) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229092) (lf 1117018059967332436) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211559) (lf 7674701295563557027852) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 1116998269764829248) (lf 11208532131) (lf 11208532131)) (node (lf 13893214411) (lf 139654620758136) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 1103496267847827476) (lf 1957999) (lf 1957999)) (node (lf 3539277) (lf 7453367393773962166294) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 8781415875692177211418) (lf 1597573)) (node (lf 1368103) (lf 136347495596043) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 102260219002924) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 1103478676735262756) (lf 7449944145) (lf 7449944145))) (node (node (lf 702640716170477700) (lf 102264782405643) (lf 7453340383171314171946) (lf 702640716170477700)) (node (lf 11215908654132681342992) (lf 10200989748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531287650685190164) (lf 123151745466420) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 136904835801273) (lf 936857581996605510) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182836931262867980292) (lf 1138774) (lf 999917877686157380) (lf 10182836931262867980292)) (node (lf 69823216672815) (lf 1026906483658768412) (lf 69823216672815) (lf 69823216672815)) (node (lf 9371954918371161129118) (lf 1116994970223018042) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293449) (lf 7305577262904345001996) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 139646432870411) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026932878448541828) (lf 125356808634426) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526567) (lf 9150612001129799385178) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391797) (lf 7453178241490100633620) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 8560226083593100328986) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 139646433148939) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 139646433132588) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 909818392448942118) (lf 1007699) (lf 1007699))) (node (node (lf 1302667) (lf 123155503644683) (lf 7453340386469849055280) (lf 1302667)) (node (lf 29140480991253) (lf 1026926278358106176) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909840411) (lf 1117019159478976564) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007261) (lf 1103509466014089296) (lf 2007261) (lf 2007261))) (node (node (lf 84023517546408279781031942) (lf 17046683659) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1144019871287689374) (lf 1035913683047989276) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1153045214430691536) (lf 981890277923536960) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227925) (lf 7010456379322219577356) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 125353386082358) (lf 4228112411) (lf 4228112411)) (node (lf 15637995717) (lf 136353133035596) (lf 15637995717) (lf 15637995717)) (node (lf 136904835916005) (lf 909801899371872264) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211583) (lf 7674728321559367811092) (lf 3211583) (lf 3211583)))) (node (node (node (lf 73735) (lf 3187075) (lf 7453367401470543560740) (lf 73735)) (node (lf 59926403915789) (lf 1144037459983581280) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 125351036895284) (lf 16040714439) (lf 16040714439)) (node (lf 1108019663920054450) (lf 1103492971191943216) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288473609) (lf 918820094950866972) (lf 936853188446388286) (lf 3288473609)) (node (lf 136352328261784) (lf 105563585773596) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305051) (lf 112155823800374) (lf 15101305051) (lf 15101305051)) (node (lf 140204310388927) (lf 7453223270889304653832) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 972861642219094152) (lf 5771722763) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231151792) (lf 15033172012) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 55531981545509) (lf 119852807929940) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490077) (lf 8781397853597086302220) (lf 3490077) (lf 3490077))) (node (node (lf 6510092305) (lf 1144016568389681163) (lf 6510092305) (lf 6510092305)) (node (lf 15638077577) (lf 126458467762266) (lf 15638077577) (lf 15638077577)) (node (lf 129757540335786) (lf 1103496267310956556) (lf 129757540335786) (lf 129757540335786)) (node (lf 3227975) (lf 8560036930209727168534) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 85770966892555) (lf 972881984257245222) (lf 1138699)) (node (lf 11879702699) (lf 1245228) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 1026926274868150324) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 14497022075) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 1138740) (lf 1044949475108126800) (lf 1812127763)) (node (lf 855787295844221098) (lf 1035913683047645212) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909938767) (lf 1035953265466703926) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195139) (lf 8191246156226359771144) (lf 3195139) (lf 3195139))) (node (node (lf 120407194820755) (lf 105557411659787) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 17046683700) (lf 14161633475) (lf 14161633475)) (node (lf 57731273482311) (lf 1144050653250650196) (lf 57731273482311) (lf 57731273482311)) (node (lf 3162411) (lf 8191246158425383026700) (lf 3162411) (lf 3162411))) (node (node (lf 11476983971) (lf 112159246434380) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 5771788332) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 1103478675795738646) (lf 8523735119) (lf 8523735119)) (node (lf 3391829) (lf 8191264178321450680342) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p33276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4002821ca42702cc909813ca59701ac14080d0a58b06fc04192c4a59302f406782a4a58f0b343be52c581fe0b3492352c3848a003c0b6423580d608d2960c0bd05514afe9258782a57b037c2218702a57710ec02f836b07594ae606f84490b0a1c0a95bd24b00e91ce639c80b2a56b017c09e52b38172032c15252b186260782381c05f0e054abe129915ca55b032c062822ea5571cbc059421d843a089a424c86710921922954c31717014a9602f92a48f33492c3cc51d9a3b201e2953c05f00f14a9601d8070a5470374136877ca3cf017c01e80728efb017c90e881d0efa0894007800523cd487602f871f0e924872908d21104554a861a382a0a53f03fc0de808505d20b340b6928f253b48543a851f1802a02cc8f886fea53720743c347d9909e1f6292bc10324ad1f963e287e4a5330d44154529783f2084a94ac73101654a4e92681e0a523017c06a809500e6492c393528f81fe04ea11fc2e9047d4a3624484ef09854a2e2778da6a4db01ac9365289819647aa943c085047d49ae331926aa50b0c5c1a5528390ea1ece43387b2a50348543b3527f90761e12396c7fd0f8a1cb293ec787103a1caa93dc0eb054149e614082a8a4ef02240759236a4eb0a04117468f8d1e49ce359885310ce219290cc0b9018a4862938c06924df040c0a247118e222012936c28123ad49ae338868ea4d321d4409c8671025499e90a878290ab215c42a47378e6e02ca932c80f104e21ea3ffc8670ffd498e33482b1058546463bf9191053d48ce0f787c7a466476a3d8c34b0f8e1ec2369c67b09ee1b4a930c2b10581497e159831d05dd21c643988712395497622a80d0a4b7118428f525981d24832922c6692489495e03481cf028149161589244a4ab217c3bf525381d201f2928c1ef0b1608b2927c84f0ef149363b3924b909e1c6a91fc063247d492629281e4a48f01840599213027d491616091b905dd490e43987b0a48319a416091c90d1d48fe01c80708e4b2184392515d8c921acc8ae884682d71cbc3bf80b302d6091291ec7150da548ee8a68828a3c319248f08828a47303b491bc053013d48d6042806303de488c919c2410eee48c64308780a42348443bc522f80c6488a916c1b5032602cc04b872f10be1c8a906c0890096027a385c04b009a06ba384c7e501661c2c39c46fd8eea1df437e87090e2e1f8c90647df8e6602ca381c0b30e5e1ccc37e87030e2e1f7c906d20d00e948ae05983ad0e6648a642787dea44f1dd491152258efa20743f1522383de089a910c36b094e0ec290fc0ff241d487603880030275486e04a829f0e4a21843cb5219809a01f290bc08f089e0342907d20f016548564278744a4271d14908c84f0e65483e39a918902751e6e384879aa41b001c1d6520b80a6084a904c85f0e81481e030803b01ba481603891d98166476438b5203851a4806035822ea3ff20ec3a951fd8fb61d8a8f1d1e30ee947ee0de813aa3f3217c3ba51f780ce01f28fac8610e9d47ce22c85228fb7217c3ed51f190c21cc28f7c76303c547b607181e1016647643b14189811606228f5c0b9054147a60aa807c8e8f1d1c41d877aa3cf04ec03891e58e82478e42f87168e7b218439e51e190e6211a8efc7090ef94776025807c843b1df405987090e6d085610a801d04390636045818ca3b707bc112418d821606323cac29f01661e548ecc85f0e5d475e0fb822e908718bc387c70f1085475633886d123a7453c34651d1803e00c410948638da21c5643887150f5f218c359433f8116063219ec33f01960cf2389c7130f5d46e68dc87b084030804101865ea39f0c348d647118e22216a8e6c09b086d472e33891bca36746cc3d851c990a61e7e433879e8e1b215438687cb0695471e33384830935471606785208f8f1c543e351c38cfa1b4a8e0c7c70f5321cc3d451bf8a521ffc4338820a37b1aac36951bb90e246e6439879ca2ff0b0c3d0c6b322fe1e82348c6630d21200642b8800a36f1a0c37351b59032209c3dc481190e620428d9c87310a146c638687ad05a920264398808a35f215c3d051ad89d2026c0d651658c9a45928d5c30d0d9146a6144824ca34f17cc27083fb0859469635586cf0c5a21c4439883ea3471a348d0c52910aa215c411519f8dde1a8a8cec67d06360b4a8cdc667090612628ccc1fb03f20c128cbc1f9049946561988300a327019c077807c8a5b0de429646a98dea1aa28c8c85f0f29463e05c80bd0a35463622e81d10a351ef642f87bca3171f848c4c83b0e8d461e0e88148a30b030c0648032a30719942b591818d6620b48bfc85710d145f60fd81fd0cbd45ee03686a10d0a0ee28bcc46101a145de2728432a2eb1bdc35446a78d0a1a9a8b9c02f025d45c62728436a2df12bc354516d8cd61aa28b5c66b0d061a92299c2850c2d14b6047845708011476299852d0d91146628e80cd0a3145a6359834b10ca219c3e451678c9e4596186916389d21b228b0c4c122bf1acc408915d90e6218a8adc1ff049920ae433882aa2b309848abc6b30f1e2114435515589ca1b228a9c5a5046d454623a847d01a1453e428914d90e621c28a5c6630cea1a428a4c113030d451e33186770d2145162f4829b0c65450e35782b306260bb211bc1ff050e08da8a0c6ad09de1224260513f8bce103a89ec29b0bd20982346c6630d19) (ReplayFast.packedGroup 6 0xba412287810f0e218440e87310eca1d5488b874102e203dc07d816b04de01a47dc814b01c60d240f281410166074427890f8a22f03a4034816b25ce443e0c88fb8a007038c1a4829e8e9f09441278f4e8e8302140df82e9260a05b2121c26f20d6403c04281bf05d2038c3a78f5904a2064c1218787103a1cac3aa87408e9f05ac83942cf810a1da43b2883b10c21e143a792c282d7012c03492f080f301e40b5907d217e40b484f8ff100c609b404181bd03de038c1678f7504a2064c12087810f0e218440e87310e5602cc04a80430e8b44341e983c1222610f488742cfa1ba40b407f81bd01061d1407182ce8e8b012c07480891d16019c127920d01464174274925302aa06ac362830d05ba084c10a854f0b8a0e5c2ba42cf83de09b40318241246a1e0c3c0884f10c21d14398813d01660ea488783cd078e445c315911282d705ac810906d21363f8c04182e904f207bc12282c98f06213c3a281f482d705ac16482cf20323f847b180d90692064c3e34fffa152020c033807d01e20f5c1e590a7214642942068043087a48b23e3c1bf03ea4a040f042cf84de02140f782cf1fa63ccc0df82e901b209441228787103a1cac3aa81930e830254001816c8e670a7c281c34705b512f605d8616859f0b340f7808500c609bc1678f4304a21f1a167c2cd03de0214031826f05d24c32164c26f20d6403c7eb8f59010a06fc17480ff04a2090c3c3881d0eaa064c0b6416b82d60b2480c8fe1037e03a40fa874110be1d8c071834909790b261648fd301c60b340e1804b01d20d24281884f059e409a281c0e90ece12f60f0818f24190b3e03180670e8a4bf48f48f9e859307bc042826f05d209143c18781109e21843a2876501c606fc02580e900ce07d47f4834903c206448f48f9883eb06fc03182cd251d05ae80780e31fae03fc03081bf20d60ba40428e3f01d209bc0b5818f243a1e0c3c08787109e218440e87450e621efc3aa928f027a02cc0b982cf091213fc2608819104e21ec1a483270bfe1b3a0b5cfd701fe06fc174808502da1d3c430876525c101e691981f520fa42fc816909f1dea3fc425e81bd01be07bc041826d00c605ac7dd82c901be07bc13680631d1a3a240c78079077303fc0de80df01061c5c38d885f109e1d043bf8767256a09040f1825322be45020b5c0ff01be07bc041826d00c600e491f871710be1bec3ba816b002a089c21c8365074a443c03683b8897b06f406f81ef010609b40318503031e06447dd82c98592090425e87828593037c13680630112093c82e8053013e02dc05e80ed22260b244278733016610f488791730773018c03c83b90e2e15f442f92268593018c1644753a5e6149c397885f0ec60a6c0f3450381fe06f4041806302de1d4425ec84f05931c6c03c41f5a466140c836906b1dc6403c7eb826f010a0ba402f80df037e03fc7ff82cf05921d4c0b9816d09720d240c88fad03ea423425e878110c21d943df81e7064e14943658518897b0144042826f048a07a40f68213208d07d607f80851c7a38fc25e9003048a090c0fa92aea43b0214044824503da48dc82350038f061e0442788610e8a1cc4983813c8ea70ba4042826f0ea620ec3c2824503d207b490590469fff06fc06f805f05d209bc947874110be1c5c02f8085243a20743c392d50489140e919808900c609e498182cd1fa63f8c76d8fe1010606fc06f82e903de09143c187810f0e213c430881d0e361de439887650f2e1efc3aa8227016615f421c93090972140c7ff8349064e0a7c2ff86cb049e400c7ea861700a602ec065809f0a3e063c924530f81f63e62281c0df0166140c1a48326a613037c0418173000601c2981d3031dba40847e981c325454c0e13c806301064c3c0df930921354ade0288130a4674adc919930320da41ac771900f1eb209bc042930b85d2037c01b825104861e1c40e872b03260252981c2cd26063f4a919d2b724664adc04181bf261641b48358ee31fae3d6413782e900be09441218783109e1d14947530b837e020c031827926163ba484d8fe31ece0ba40f780ff01aa00dc12287830f02213c43087010ef21cc400a822d01664c561b283a50afa10e4989d0c7262301b41dc530b84f2018c041930b261f0ba40f7930d848a1e0c427877923b54c2e0df93099fc24a8c773530789fe02ca95bd07d217e40b484f8ef51eea018c136808303de037c01b8251256e0902919d00f20423d0c80c806304f202041289232a60b091493fd27f0ea54c0e041806304f20b347f18edb1fc23ccc06f82e903de00dc12292b7a56e1e0a3e1c81d0f850d863bc884f0f810d661b086bb06b11fae3e287eaa327013c8c952e7809a4b9a980c85f0e994bfe42787710ef208442db8226845f01ac016822ea5fb03e409d52fb805e0e7a97cc08b039a4baa8ebc06b23ad08660fb8218a5ef02e405e8522a5eb11742d952f381ce10fc05947358e6a02ca978c15124a54a7e031929ea5df12c429f52ed81e6114406852eb81e64ba622980d0a5cf052c03e52e5850a0aa2971c28306894b861a481e0a5bf2d545a9831716cd4b7606880eb03614b6e3ed87168e13017c043870925754b668fa87dca5af0dac1fa52d5800a01c2908d21101654b4e13991daa5a303cc96747e790c21f9a967c08d04fe0342966c05f00eb02cc397885f0e2e)) (q (ReplayFast.packedGroup 6 0x1c2237ec0650df946460db92068e8309d43a0423f810a08fa8c3c08725ad45ee13c92c4a2eb01949285173888a48828b7c081252144fe335917a90e706dc97e486f81de4772436c06d25d921ae0db92b490d306dc951486784e648d2430c6af2489217e357925e90af015c109484f8d564752426c6ab238521160349186907b19ac8b7407780be01da039c05f00e5131635684c489831ab426045698cca15a20b6c08302d90896031822484830214120416f810605ba0b9c08302e50eb603283ac812b020404a43f1810e0fc21d5c06507550ec603283b0875f01941d74171810605c2114c063045108b6031822c844f018c113422b80c608aa09fc061027d04f6030813c8277018409d43f3810e0fca04bc081012d20ee235913e858b19a416242c38cd20b0a163c669058d127e333849e893b199c24e449b8cce126a160c66905810916042824487eb021c1fa46cf8d561b3a176c6af05d9131e35684c689871ab426142f38d5e0bca178c6af05e10bbe35782ee8d27198c34944998cce1262368c6ab0da115ae332856a8acb19942b245678cca159a41cc06925cd20de42b8836901b215c40647ad90ae1eb2416c8571059209e433884c8fdf219c3f7478b90ce1e2a3acc8670eb11c0642787008ee3213c3b8473f909e1cfa3e8c85f25551bee42f86fa8f9f1f443e747bb8fa21eea3d3c7d10f4d1e4e3e887928ec31f443b04825904e209240cc8271031203e413880e900b209c40247f5904e1fd23afc8270ebd0dbe422836e906b211441c47f3908a1fca417c845105d1c1e4398706903f21cc41a47c58f8a207a3fec7c50ff9207640e883c8ee720743b9476990761da237fc8610dfd1f5e43087d68edf21843b746b390de1aca432c86d0d65213643286b2909721ac359484790d21aca324c84d0c911f4e42586488e0f211c324436f8fa60dba00ac70700291c1638280148e031c0400a46ff8dfe005237dc6fb002901c606e805f00e1456e02f81b501be00e40c88070a2a7018c969514981fe01848fd471b836a1c6a88bc0e91fff012c8fb4fcd80d649d23cbc66924c11e3e356928c8da71aac3694787811a46a23c0c66b233d1aa633586a88d4f19ac353477f811a465a3bcc66b22e910060478400814f022405340a38112028a2bbc66d0aed1d160359152846701ac119423180d608c2126c08d04991cc6046915a8d4319ac350414980d20522050c0890141027e044809e814b0224052414380d2050a2bac66d0ae915e633685788af719b42bd46a38cd61a8a352c66b0d491cae0459148830f022c0c34185811606120c5c08b031508de0a69256828b01ac11b40b38de21b2203ec29124b901e603c807d20fa42fc816909f00c609b404181ef036a038c0a28f7504a2064c12087810f0e218440e87310e5602cc04a803700861d1477a4145a17e40b484f8e8d1d12051477a874d1f7649c40a690dc8eeb4644120474d81c606d40f7808304da018c07d8191007248fc38b885f0df61d343ba877f002a1c6c0b7922323b609042a2848f05d61a049574145828a054486e4145809601a492941418bea1b2203ec07900fa05040a2877882970534938414584de05148078f432032020412881ef0f2d05160df878f00c605147738f6301be00dc1a4819300e34a4c038414584de01a40f7814b1f1605123dfc06300e200d4093478f810609bc8358ee326163d620a0c07902821de6810906d2136020c0df82e904f207bc1228787103a1d54859871b1f6e053438d92711f6d1c6e04180fb032205b20a0c07d00f2050480c906b1dce06fc1a4871b1f6249c40a6909c8e5f155c019471b81be0644949923e8bf71e8c0d4c8450f1d050603e8079028206a40a58edd0bf63e7c0a690268297052c38d814f029a43da38dcfb90487054c7e441a984de3b8c80780df037e0ba41a481a91f5a0534839414180d2090c0a08edd0bf649bc7cf45fb869206e406f81ef00c602141378089247e1c5c38d885f109e1cbc3bf8767016609040f381e1049e11a40c7900b247240d20a0c069029649bc0a0414b84de07bc07d81910e810506137808503de0ba4122878110c21efc3988783109e1de40df806300d23b4c06f83490166488c19384390afa17ec3658fcd0c2e02ec065814b0281090e13780691dc6403c06f81bf05d20d240d4926f1f5906a60c882cf03c105ae06f923e828f01a40a3414b81ee006c13780890e82063c04f407d80f201a403e902120da426c04181bf05d209e40f782450f0e20743aa816b1ece06a40c9874101f63edc0a591728353020c07b810302da06547db416b82d642ca03ec07904de090c03e90190106038c1a491171ec6064c8f48fff2139069e0d486c7034d47a601a804f2092096c90d4fff82a23ffa8b9d21902813ffe0318f632032038c7ff511782d642723b2c06325fe1e0a03ec26f010a07bc3b2807d1e8609443cbc797048101f60f7826f00fa3db406c8251032643e27c5c0f702061d0425ec19303223c8203ec15104de02140f782e9048a1e0443087bf0e621e0c4278779037e018c03482270afa445c128824f1e9e038c1a4804f01660c9c2fc807d08721b2c25e8f8aa22f09bc04282e9048a1e5e3c088610f2e400a87cc08505d209143c3881d0e561d040018094a00709bc80147658eca05ac813476583de0214031826f037e) (ReplayFast.packedGroup 6 0x1dd47ea522781c64a9c847c0e303de09ac38b871d24aa1da412281e105ce0d1c16f908f244e19ac3644eb79d6e3ad43a68fcaa3df027c051818f09d249bc9574edfa3de012c0748edf21f647da76fc04b01d23b7c8fb815b206d4946393900ea3df445c0ad90cca25710fc89581d3219d44be253813ea25710e422080d10522434287dc15b21513c0e3e891ee9df710fc77d81d321553bee21c844101a20a448564edf80de07926e0c2910c2d0afe39380791ffe0afc3a9c3dd21ed0afe0f780e3009606d41358085013e028c27481ab0d8a1aec21682bf043a0f641e090fa857f10e487a843f08820f5c0b0853f225644bc0e79250841f11a40f141e58e4e01e410782bf017602e407480ed1e021d4c0f24389a332084a0f2c2371db603fc02880e3036a07bc031826b010a370439b87d125361d8c12282e707120cec1a392b7031e188c0f28f070a4e4bf26e0c2371db603fc0da81ef04d610fc2208f051e0e1b8c1c4c34506860b9c1848305257e0aec0c78126857f01e4393820f07120afc3a9c1591e050afe03c8727041e0e2407181b51e060afc7808dc100a24adc0d181a5258a028a15fcdc100a202240f7806304d6021415f873725360904122824f05ce027c0518edf0346069484792d2857f10e421f843d08823c1477e8f0703a601b415f438980a20b460aa91f6841f06d40f7826b25fe49d404480e3036a07bc031826b010a4a046df8dc31da6064407d92bf041e0b9c1758edf00a61d4c780809f014613a421281ab1df60c3402382d10e6e1f7c10e91df0e7e1c0411285450d024ad2168c26b03de3b4c07d81b503224afc173833d1df6011c042806301c636fc6e1820f05d610e49818f05089a11247838efd052201b406881cf1db60e24168929d03c61d9c39f924f0e0248bc2a292b4a53b13d4278813d253a05ba981c6e31e0e112c77e83c31e054bce0da8785246247fc3b4929502de078c21c84b909e21494782876583a6146a3a9c0e304d602149798241013e028c274875303563c14186833d0dc61d92979c78524621da494a81e1087e1104979528183de09ac025815b26060904127809f014613a40d586c525024192981c0e3036a018c13580850f0a48c48ff8769252a10e47e4819101f6078c0b78525097213c4981851b22554c0e0e9912aa4eb06d40f7826b24ea4bfe07480ed1da63c040c880fb257e0b9c05c80bb01c606d4031826b010a0cec1a2834703c21d8c3e88623087e3c1c97ec6e31e094aae955833aa4eb07bc13592fd0482093c88b8edf00a649d404f52fd81c606d4031826b010a1e1491891ff0ed24a5488b8dbf1b863b4c0c880fb0e36078c0b781e1041e0b9c27883471dbe0cf478292270dc61772979cf051e0e0d1c371833c86e30dc498852f183de495412292ed85ce0cea973c0df03de4b5e135824125ab42143c152c588524b1436452d38d9217d410a52c586a61a7416f52c38afa4c4295fc16d24fe091295ac11f256a048295ec5f50ae210b295cc0df04d6093c84652af83de018c1358085255e093c7d38e291c5603ec0b580390e2e1c648fc92550df61cf4112922f048a151408f81210d020bac95ac797090e1c1c3ce52af81be07bc135908d04823e9c3c1924b02d547ee8fd8782a5570a4437250fba1f6161487652a38b0a4a461b383aca51f1144988528d88be0342940c213042a07f41cb857507be10b293ac0a309d249be0d586c524c3084c0fe85dea4bf1794413420f83de09ac1278867041e0902929c30d035549463718520a49317cc36447718dc60a441a147658c463c1a107c1ef04d61e0c92782250d021dc439f929b00c602140228765041d49168c085688713454c3a39148857f0a44068420f808a005410782110242151415f85e50712159424391e0a47f3f2c31585851f8e0f1c7e1523d868e0b7291bc02d025d420e04a800504811cce40884f109811c9e071807921063b8c3998f5904a2064c01b80950e4e48ce92580728e671ccc839508b88d2079a842d24b254d3f5e0da8191007201c2399d0851f5a08dc7eb873302b2422a8edc57104291cce0718e3f1c7a1ccc95b9091831e1dd611e92a687731094051423d81fe06d41358717260205bc0b6823d07711cce07180850e6601cc00285038a061dd2399c26b01c61c7c3cd8732a11f0d4c16f86ef067942360f6803b24660902842c05f01c606d471f8e3d04d602140c880fb007201cc03887170e321c741a393010fa21cf43b4871b02de04840f182e7090a13c419e84c1211a204437187af0c3a4242841c1b5246e3d640c99073246a09ac0718f5904a20104823804f010a01e48ed823723ee3f5c07880612112422c1f083cb211e4214841843d0fa1010602081ed2473025493e8240a3b73d6412880e304d63eb401f850323b548de88b9073246b056c845508381b21c8c04a80430c56420a919d2bf00e50dde1bb83750cbd48b6029842b0145489e02985f30145489603991e52291488e14886d9068545ae377916aa4431dc43c15083a1060f4c844521d8e2a1b3a90dc19523d148664329211904a14a2906c7f510c9481e0818142a3f7493c8a951e981f61d028eed22507591d4e07387528eeb09ac3ba50f984ea43e28edc08124350876031821ca3ab018c90851c38d5648f28d4c0d72459467e04392bca32f09b495c47098886))) (q (q (ReplayFast.packedGroup 6 0x1104868404184aa0102281c03701aa48e2107c19501f600dc06a81ef010609cc03180730e2e1c648fc92550df61cf48a9922f04820914340854504aa0bac95a41e5824e01e40b5826d01c6083c80c8f4303de094412087832496079476e825d806e01ca0f2c26d20323d0c0f781e51f3e094404280e302aa140a0f2c0e3032e00fc0f2420f841e1cec7b180370326392c72681b501c60c4403880730e2e1c6498087250e7a025412e86b30f7621847d882371fc203fc434914302d9218607d871b023e1dd615882ec8e7709b40f7873b006e15ba39dcddb1bba1d34790873b02b23e1239dcddd1bb61d34790823701c63ccc6ee8ddb0e9a3c8495c8f4f25ce424402b81308e4f103404b420f841e3d8c0c98ee721f63d8c53881a7009a29fc12d8df52091119e05d842581720cea107c1ef04da018c2128467006a1c9c39d820e8e4f3b4476d803f046e3b4a107c20f046e0554799825114fd083e25e81a7041e00fc799815114e1119e21281ef04da15bc7688f3302a208dc25e81a714e110960f7826d00c6119c01a8727084a1cee07882d10e751d3e7be85851f111cee1ef873b04a200fc91f88668e773c8402383d31ef51c9e07f808301c63b44128819325e60902212c035084a05546fa874f14fd10960f7826d00c612f40d3820f007e1092107c4bd036a020c0718f211f8e0944120878524621da4107929488cf07bc136856f1da2119c02681550e4e37d47a74727849e29fa2b7c0e303260792233c1ef01c609b425e81a703ca1096538815b1f090796128923882d7403c393906a824f01e476f812720da408484d8ee902d6079486543b98e761d8c08f81e106cb0b043cf87c90695094e0ac82e083cb03b406e81b5010609cc0f7806301120c4412980730e2e1c6498091f924aa1f4439e9153245e091421c82b30d0207947f182d500d2073c11b87ab01a23edc409829101f6064409090d10df605bc243844d0981079604180ff03c9094e0768035007a0ee486241e584e607bc03180730e2e47e43e886fb262a48ba0b5c0dd036a02240f28fe3039e08dc7db803901ba06d404182731fae01cc1a3871702d602ec97841e581fe020c0f2803d218a090c139806323f21f449178439087a15f41b890c683cb09cc0f7806300e61c5c8fc87d10df648bc21c843d06ca079211ec747045907962be931282d70384139806300e61c5c97887d1018e44aa093cedf00f2079483590191dce018c136808301be05ac7d882371fc206f407f8127214e08f48248051046e3f8406f826d00c64a9c38b871924121f443eb813d04a607a4009800501da028c10d8403084a156c1c690a284a710e48fc8063044e15f41d490a526220eec1b290a3007a1bea11ec06303d64a9401d91910e2e1c6437f8439241247e41b2813d044e0e9c2be93112149049e11b8fe1203206f402880830112476421c823d088210fc05d80b9215a42ac3718343068a0d34182865d057642a40ac81270a46069426d42438e2e4a9a0b5c0df2032020c1368063062203ec01c81b5032205ac38b87190e3a4c043e8873d0ed21c6c0b7811f0242078c15882ed090a13c43dc8819098108f677d843d00da42920f2c24301da49440f7826b1dbe01e418880e303ca383c7098edd10c23e7c02882371fa621a416592e704a6028c2129031007a01cc38b925508ce09120f2c24324a201e40f2856f257208dc02881b501c603b404f80a3031e068c0d28425085208f47fb8fd523ce423c0ac8ffc847b4b9c1358051013e063c0da81ef01fe4afc35792b924c2038c714823d20bd15be913805301da028c214926086a70d4c3644243a4a23b7c03c82431c1e384c76e90350eea3e7c95c862b201640e442b821503fa15bc2ef477583de09ac188816b0e2e47e492a822504820914129856d8566119e17792430f5d090e3ba80d3017202ec928806304d6021476f807903ca06d423392b904860564894862b225a15b4715c7170e3a1f449788769068e422a2b6c073007a44748ed9064847b00f411e8072848738ac757862b1d6e090c0da856d02bd38ae05c80bb04d6456c0b5834725e21c5a2b6c0d300c609ac042856d0e2e1f4421e83c91f8515b606992a688cf119c11b805101a64b9c95b818f0ada37d610a85f124c115b695c8e2a88cf3abc0da80d300c609ac04292270c5615b4538809b1512119c0f1846523b1119e069806304d602143b184670fa115b6029818f0322029c7e585f30bbe15642b682168eeb47bc9288edf00f20c443ba8edd10c23e7c0ac90368eeb47bc928807903ca4a040f78775046e0564973809f0146063c0d28df51d6a4af410a4eb59d6a3fec31590009d6b06d4071826b01fe4afc3579129254e08f43158eb49beb4ae48324775813e063c0f780e325ae1dd46fa8fc902a63e623bac1ef01c606d496b826b01fe4afc35787751beb0a6c8ad477581c637d43ba4eaf9d563abc3a68fc6a3df494476f8079062247bc76e88611f3e014495c926f201521860f7826b007205ac95c87170e32402c8fc92550e7a014c112922f048a1a0443082b3013e0bbc0c787b5023e1eb407c82d4a3df494403c81e523de4a060288053244d49d6848809e800f01cc00383aaa4df028c2f99260a44f4ae495781911f4d47be8f78237036a038c95c92e7013e028c0c784e90346489c715ce291c56) (ReplayFast.packedGroup 6 0x49c03c81a501d606d41b78f7521ba3a34744820f07823eec1a3911502b20b6a215c05702063d3a1c3c357055507f608180511e9d06960da8127008209cc0f7808500c6069496a824505d23dd401b80730e2e1c6438e87d10e4a1da421c8193012e078c201852508ca11fc88941a580f2049c02081a506de43741b78e8d1d120e1c099829308563eec028814d01462a1c382905d10ae07f43b3c5f30bbd1c1613981ef254a1c5c8fc925522a648bc122868105d60b54247d1c1069510ae13981ef010a018c07d8039032201cc95f87170e321c74175930123f21bec39e876902de454c917854503c6123c3408ee925690e1e1a3838708560f047ba442b84e607bc1748edf1f1609140c784bd0f06492c03980371eda05343df4387868e0dbc7eb8fbb00a2027c0c781e1210a1d9a1b7c27303de0ba496a8244834b3b8c155834704e607bc0d28ff105d23b7c122818f0f06492c95283c11faa49dc79941a5868e09cc3be82cd21ba0d5c1aa8fd71f760f047ba8e8b00a2027c051818f034a01c4364803d08564432020c12700f201041b783871db9121e30786e4870f03bc141838705510e96813817181de05c21c3c351204d0dbe13981ef020202e407780eb1da2064c0da836f1db63bb411b82cf1da60b9c07d92be86df06d4141827303de03fc95f82e706760d4477642d18a9615d2167c1cf05060d4419d4171809a0b42080c28305490106093827303de02140318079008203bc07580f31dba3bd476881b51e020ba40c982cf257e091475781e3000648c4391929508ca025a020c12704e601e4080902d1dba05c47a1836f1fa60e1c020900b232605448134387832e20e47cf436f82e23d0c0dc8e131c1e09cc0f7808500c60b343c28f9f007e065c43980f90e861d248c487050e4a1cf491891df0e6a420c04b8121045a09641c384870a8a0e941b7884a8f0b0b340b88f430f0a402c8c98155204d1e1613981ef04aa47ec120417185920b340b8873380c621cc3a491df22a50b267e98f89204d05c67cf8f67204d0406093827303de02140318079059206d40c98eb71b7e370c77a82e90e8243e41678245020209640f18785246247fc94a87af0e6605c275bc27300823adc82e91931f5a437275bc273008207bc90d929f1d6e20e47dc8fa702a2464a75bcf991faa464c0aa8fe889e30a1415242c9824e09cc0f7808500c601e416481b51d6e3bd476882e9253e022416782451db6078c3c2923100d214948ff929502e210e425c84f11e0a07448c680d11dfa0a142258f069d6f049c0f78eb7024e01e47bd90dd00ce21bc7d6c15b22293dee0f78741253e03ec7bd8f8910723ee27c4c06702a221ba7bdcf991ece3fa275bcf750e824a7c07d8f3310723c8271fd0dd03de1d0407d8fb88593049c75b827303de38fc1648f749ecf019c0aa886e9dc706fc0de8ff09d6f38f47684e3f831e4962164c4bd05d220e412282c91e6538f60c79259013e014411dc1911da5049e03c8e3d201e38fc83581271dc63adc7ac803701aa3dec1418193036a3e247b382a901e64224039916f0e2e1c7412c823b26021da40b6817103c6040429391609ecf01e480781271dc63adc7ac81b50326035401b805f01063d9c079908900e61c5c38c871d0fa21c943b4809708ca078a7b3c0791ece3dea7c4c35120e53e162a185689ef7049c7718eb71eb2035401b906b201e41f47bd900f1d6e064c7ac4eb780f203ac75b8f6785064a648394eb79ece41ac807907d1d6e403c835907d1ece049c77180dd1ef73abc38b80729ecf01e4075818f201e06447d68051013d3d3e0a681289df7074c19d4ee980be1f4484684f104ae458276fceaf0e2e01cc75bc003000a1d02757c2e904ea4c0492a8eaf001e0912757c2e9037e05b2093d00f00f2049c8398f5901ae064c077906b1d5e41f475ac3511cf13abe13a8eaf00823eb4823815523253abe90d81e903da411c02782129cf30a0c154412780f2049c8394e61865e034272ec28303a64baa715c2831c5303bc1524df583a605aa6edc1ed0482488410848678c2e21862a885de8e770d9c1d5456fa3ee29c402681a6824f019c91a886e80f3049c03c90b28a07040c0a4407d839e01a403e4079824e01e484e43c1806e064c03842bf88c20afa1d1c45d262105ae148917882af152c2ef4079824e409c0b581ef04da01e41288241253603640428063024e06d40c9856f0e6e140c0218eed21d20f4c87a843d078243b203cc127204e049c7b6816b024e01e40ab8eed07461cec7f481cf020643dc0a781428e9b49340f1473b836a038c39d80bb017203b487a92a701c6021413680631c551cee1d180511cf239dc071927525cd0e8e73b8e790e9a3ee215fc6e31b81055e15f812701d23ffc0ab90f6857f03a409382be83cb20e47f4412780f2049c0f2906d2042426c7b383a31dd209cc0f781930a06096401b80d7036a398472e831100e60ee606b871d0ed245a40f043a39ece41b413990210326035c020904f0106018c02783a302aa47dc07890cb219a0f5c1e590c5218e010c1dc43a39ece41b413990210326035c0208fb7007e0e8a1dcc40d087a46a21d1d06d04e606d40f780fb257e0bac041806306220ee490493010df61f440b783a3027a3f8c0e78151028d0e8e25c8439074613fc86390cf078e074c29190cb0dc6)) (q (ReplayFast.packedGroup 6 0x42ae41588270c7a159a854c85d0d193e767ce81971e7d42960c881931e35428e02a80a2a13b0814103865ea13702141358736a1231484847c0b908fd4236079847ea117162c1d7508981fe3fc2842c279038e1f7a841c051055541f633c86d0a0e709fc152506d8bca3ec2438c87110a141ae24284c2880f101c2028f1ca0cb198c9399146a0bf0a6c8b4505d8c5e413e3878858a0930df41d55047a4d2130a81ac5e10be61002818c2db0d49402e21e837d075d4006128809524fa4a1a7ffc5a504613ff6046828901a13fee2f985da9fef03e407f8f0e9fe301849094fe98de21b92120c26b03da093c1204fe383923f8608581489fab072c17d828906753f4e17d87869f970c4411c82fe855703ac05142a3855602ec1514fc9896214e27e1cb7d0b7a2de27ddc363039e4b8a7dbcfb706c53ee625986a89f6f397429f4fb18a86159a7cfc4831f3d3eb6412887a9f3f1b4c24d880110ed3e662598f8b89ce14e2098c6f70d9104ae098801b02553e261c284989ef717943d74f6d86220d727b3c28906853d3e333884a9e0f118430b4f0581da11fa780c6f71dfb0b6435247618ec2066277ac84b0e1e18ca776c0ed01453ba615787a705813b9e40288649dc71ffc41585650c86126276fc38b08253b7624187ff09313b6e18b82f09da7020404287b89da3179c4234eb78bce1cca75ac5f70d9d3abe37c85349d1b0abc18d82d49d17383c24d4e898a96176273bc4e107f6135271fc4e31c7d392e41085289c7f05f426b4e3d8c3e1b3a708c4f30989383e4028dc390b61a426dfc083010e1cac242886f902a20e6400849a85e7191c17947e38ce21a423e3c8530d211efe23585e7082115362a7854d00651ee614d82628f0b046c0cc478382b206aa3bec6b30c6a1a423a9c7af0562490c179474185620bca399c08701021cca39ed2730d211cce23584108e5f1b84180472b890a131a382c0630fc648a48ef87df0016089a2fdc01b0425168627491cf061a034404481ac8adf1b14363842c8a7b138426d453786d60e1a25ec061094e45cc8c5813e88cb00f4215c0df00e50f062a885d8864709bc1a487370f860c8a1dcc4e703610e9601e8387875a0df696d807286df022c288850d01a2008c0c3434f899e1caa167c4b1059714f435c85368593070c166813a82af17c40ab4259830a062408984d484770144096423781720a92107c0f3054907d62ac872e83cb12e428d41a588a6148203cc59d0b42197a020c37d06f6197a01ac035008201e406e8ee6824f478c1134079808200d403c80d71ec6069484e411fa3ba089a020c03501ba00d4093807900823b740f2902d023e409a0f2c3a503ca035c7a141e59f3e0b241668732808300d403c804103ca07d41078171046d07d60f281f51ece039487a8f670ea507960f2811f046f035c7b641e583ca07d608f8eec83cb034c025828324b2028c27481ab069e0a9a08fc28301a64a62020c035024e01e4020811f03ea08ec0f2820f81ae3b420f2c17103c907d608f8041024e00d4054807903ea3bb40a5820e83eb3d9c86e81e581a64a7c0f2411f808201e40c9811f1da205c47b6411f806a034c71e4041824e07bc01a80a900f2010408f823703ea38fa11bc23701f61d0411dc0d71ee908de06b8f2083eb019c7c4886f02b644540f7929f261e1d0208fcef523d23b4a020c1ef097a010417482450f0648540fa811f04763e24887420f83de3bd476d82e903ea499c122411f83223e62020c1911f7500d609380790082083c01a811f213907f624284c0823f0c4480c8e4b1c9a0a4c08f8fb1046e3f840de83871ec600dc03987190e4a064c04a80970bde0ee208fd019007201cc38b9301070e3d8c0ca81fd1fc24894165811e83fb0b3c173871a823f00e4039871d0ed21c5c980920901f60c440de813d02da05bc17687b9103245040f14035808242740208127041e01e480c909f037e09e49638fe1006a3d8c01b80730e321c940c98095012e17bc08f8fb1029a040c0a180cb01724a841e0411f80e61c6439e8717260209e40df829301f63f5c08f816d06260a8412c4035a13e09e480c81bf258e3f8407581fd006a0aaa150c1eb254a478c112403581d60d1c0388035007600f4824836f214507f60c7819103fa3ec2107c04100f23b9c107909d050603bc94c42598f2e17ec130420f8082427c03c8ee7024e427410780ef0555083e80c81711f6206947b1819501de0d1c2b787c702a23f820d2c06721f621ba020c12700f201040d2820f04b20a847a1442581e60aa2150c03700e61c5c813827305060d448f592f084b3083c1c39026841f06d410781ef04e64b5412082a1048a0c4435782931eda0f0412c8e7722d10a860f7827325aa0914173828306a21094150442980d2073c068438781d63ad2107c0eb020106960d2902d037201040d28079024e083c1c3902c884f015c91b8856870f3d0c01b827303de4b549638073048a09047e9871704aa47e480591530626409c038818f032e10ac7cf420fa05a06e4816902704e607bc10783870e2e1c748fc92550ed2454c9588244870f03ac9528073201600d401e903106df48b4930420f81d63844139808500c6063c93b900b254a1c5c052809f23f21f4400f922f0afa0e1c10790350852109c155835586aa1b22107c439087a4c4481941a58082) (q (ReplayFast.packedGroup 6 0x138c0d851eb83d647a613d8226a3bb0eb405882268fd311bc91987f88fb31f643f451db8aa217828e0c60b0aa216a2800c37308011d5613880d90fbd1ca6267833e847f0804900409585d2094404a816d0006003c80040958eaa47fc94d8729047e001404a51638616458a8d8c4bf02e540061359000a35306f407f813ea31701840e28736a2b70e0432f50eb84e608b2863c059073d42960878148a05711ec29d4aa182ce0bba53bcaa114ee046c5644fa580d2019c0af4f71911622b408d889694df24ac10688fa94d701ac118802901a1297e429882b0ac9296618486c8949f1a1c3724a498ce61a32521c3e9251e0fb251cc645058928d631c863b225128be273853a94571b1435b835e8c87190c24b8568942306b40d580510145282e1fd843492c315244b04a01a41a20ea4fec393073600ca4e0c01b25f526ee02a80a690c3023c046886093370d6c149862e92e319a4863492f811e02342de8157125d256634286f70d4523be42391af0581049e0938072916f198c39e41298252242a25dc809095504a609484bb05d61be445b84af0d4922de06180c1011e023432986850d06252a25dc1290b42241445b82eb12e223bc25d859189ca270225dc08f011202340458a0b0126055c2c884bb149116465318a0b018202fc044802b0032137c4fe8a21073e0d14537838b063a3dc225dc1691e7904a645b812912e2241415986af1442199c25d85910bd225624b0c5c10ae92566047808d0be6177c2a0855122ba1a0453548f386221b9a471c99b023623ba2c8c08f01161204242853d149112ee06180b508fe0bac45b812914b2282c510808f00560064046846b02ae298c1cf838b21d504a637b88f302520c3433586af12c228442c88089011612ec24289bb145516462f19163131112ee33380890116219440281a7022e126a094c8f311c612ec47982eb0252030c05f808b1456146c7d2412985d6463409444bb91e60bac27684bb231a257409444bb91e60bac51784bb025304a44b044bb92b213a436182eb0dee23cc5008905011e023404581570bba177c01a8a2f0d4616444b089890975256618686f711e628bc276866b120a023c04686c90bc6290c0ab89590dca182425dc2b30d5e28ac51c8a3509761a04520c5430cca4572517c683145628bc2798a4094872804047808d011600d24aec08f0116138c26c48f391e60c3417586f7018602fc05a895d0d06290c28d86e509e20d8a521c30d0112022c4ddc4e303592576186895985d61bdc06080bf22b523ce48282eb0186030405f808b12b2146c4ae8683068a290c81590e3063a26ec0b488f29487297c52184f7149d297e277850114bd3e960b4902a92bb0bac4ac812912b928060608965805248024aec0c3017e146c045896911a225940b484ef2055256637b86af05d6023c045918d0d461a948c584d909da46a4094896912ba256433390a508d64862094c6f70d4a1a8c0138019005212d42e28217025222c45008fa4a353023c04483db07aa10ba8c5c2eb0d8e1bdc06080b52315464e15e865ea31b030c05f808f01161954341852109b9462e1528362a2f311dc29f515b868a0d72867d14d0da1270604780890be6456a3e9c7d3136f201424c49898bde26224a5c6170bc1251628d86ea916f251433186af116e19dc34888530bd2209a45bc6631382209c42986910cea26da175c8b712760bac4a2c90b1296433c4a2515b88ee10ca4a2c2b30cee25144ae50a5811e0234852494591a22514896c11b21bb0b0c3d3885d0d21433e4a58677061a257434888530ffe022404581ad034e138c08b897912c942962f5815712d9401e2b38f3f905e1e8a79ac2af05853cb6044808b034d0bae175890a8b430c3486742eb916e24ec2d09007018202d415282ea940f3cb479b82cd1e7d1d863b086b285d722dc49d8029011e006404682eb140e437479a42eb811e0234175815714021abc33190a510a6451c48250a58f3e209c16090a4a1bb055c10b50c78f421e5a803c8cd21ba269a7cdc8530f3e1e5a503c089011609541278f3a940323fc106892e93fb023c045850d09b1269e7cd81931f36022404681911e29264e2da85769313023c04685ed140d168618680c3018202fc01080890116069c0d685a1022e138c4c492630f4a1e9c402899313fa25e450049938d5e198c4d349898d5e198c4c18989132617bc86348b785b2401c45b49b1a01225e24d3c5ef0d6525e6242849a916f0b6445888b7134e25e44d882b105861e9440291c7136d22c64478899023622c245bc8b705b222c245bc90b05b222da895c7a5100a126a45bc2b311fe0b0c3d28805238e22da894c49b223b0b0c804c7a7100d401e04480270032022c09681a69e6b0224046808b1e6a401c1289008a22b00640148212a227212c387862c9087210c425510f909620bc2b24f9b811202340458f39032e3e6a4ddca4f063a26ea29bc4430a6d4436425870f0c61281e0ab8a06a1f71abc41350a58bd225127cec089011642947ce50ed8cee43b287cd1b110ed43de2f38864a1eb1e9c85450ed85aa1a44389885c9383023c04685ed138143a6158917ea1bb009c00c812ea1a313cc26149c182ae2702867c0890116139c0d650cd8e22126a865c0c1016a0a92863c485107320e442350c59dce1262859c6c706c542b6331868d10a6) (ReplayFast.packedGroup 6 0x1ccc2098411142a118c29f88c1095e28644ad8a13143e4cec28685bd23a628924ebc5e30d6e1b0c47e8a050be2020404384130e662854208846325de14fc46088ae8f13281433485e3010e020485387890d66212c3c987f31da6104c9a593448f13178c50290a70f12275c50a85f1010e020435586ad267e104c99e8a670716289299ec50d26824cf299fc7f70fe61e4c9a38ed3267d275e39987f70f26077476988ce8f13429c50286690bc6021c04087891da64d144eb884b0fe6104c9a5c38b12b5275e2f885e30d5a1abc706896302fa275a3c4c5f109da281433485e30106021c04087890f221e4c0d488110fea1acc9a784c50e66104c3558a151c1a384c52293418716284a709c50d02fa277a706c083010e021470985cf1c19429e2768a050cd2178c04180870be24d2c3c48791035220443fa84c50e6627b450a850d13f6294e355884a8fe323f49a087f092df1fdc3f9879326991fc650286c30d6e178c0438081214e294c2f886690d6e178c04380850fe21fdc3f988550f264d2c42593471da625bc37285cb0b9a39329a5c081010a254c9a189f2a14f17c450284030d6e178c0408085142a11ac39987f10fee1fcc42a8793268e429c9a586e4a6a31aac3568a4c91830e2c46050a78b9a021c04080850b96183c8538f051ec54d2e4b7826304ca0a6c10689f2a68323f450285e32682285439987f70fe61e4c9a553478cd2212c3559346a69f19a4357884aa69b19a42f1884b0d5e17c44eb534b8cd21b1435b85e310961aac35785f113ae4d1c19886eb0dd217349a4c65705fd4d1e040808512e64d0c53349d7810202144eb934312a14d0647e86c30d6e4d0429c5343841a09929a0d341268617c446047118e22452a460c4b111814d162f8896aa687281433485e3010e02041c584130fe21fcc40084990c7e212a9a0ca050d861adc2f18087010202142f8895b1432083413287910fea294e20884630a75285650285e3010e020404285f112ce294c10682650f221fd4209838b14294cfe286896292df19bc3438683126625bc2dd868ca67b4cf4529533b810e0204042915704c6188c42587f3082128162f8933b0be6281299ec50d14894cee47c85e3010a0204106826526731e348d787930cd20b0432086b28fdb45343f6533786621b9a99ac28104694cce2f28564a663196c2d7532f8a9617c42bb5035a06a176a996c0df23f54cae8f280728a07051c2818164a007093c80151fb870e47ea994c46103a61b8c28f50eb83de43aa993c6f10dd14c9602b812e9a5716f42dd8d2aa64703cc165516f81de0aa201bc03722dd1ca6089872882d7019c074816aa64307ac13c8224842f07e410b531f8aaa00ca8e9c67123a61b3a98ec34506860c24182531b8226134c19f531983963f8298bc59904694c5622c84d10a3d4c4e2f9855707f21762987cad915d6083456d530d8bf21b4443b87ad106e0b4c322858ea6170c34984c6f306b90c9635586af06494c1e02a809e81ff020c07f81bd23e14c162f5856494bf19cc2a18a5f0d194576157915ca3d3162c8f4530389d206c2980c48509314bfe367914f0d21484e0f592128ad717942b552fd8a5e079217ac2f50efd4bee0db80e31fe14bce48b88c9023623ea978c4950cbd4b9e0cb81911e8d4b6e08d8a0ea5af1dcc10852d5894e04f2969c4e10865370e33a84a9101e370a3a6c1b701ba1d3239fc19701ae025a090c1210e7e1d42963c15f11894b1616688688e9b1d34039435586ae0d5295fc5f90b194af62fc831b20f94ade3d382c6a56b1a348e482c2a563037c13687d11fe21c5c0018072a55f07bc10e522f84e648ba950c8f70536243294fc023002e04ba94ec87124d54a6e9278226a51f1a0c3505287a1ea3cd2940c0c7016e0a9293ec63b058549d6429879f1e6907ce0f981f10e0d49be3f0922923121f7c004813ca4cf15242bb48ed91da07744fb52618fce1dda928c279258d16c63cf82c68b5b16c432985aca49b19c4367522d87f6176289dc30b068142260de9088a263214c3cf82c0a23f08342f6856a870f004c00283868f031a0c3c050d5861648b284cc38d0fae1c62537d21b14de118c86a9099223e1bbc350891b0b8a24ac84c911f0dde1a842da806d00ce0f942e18385126217942a185651062245c402919aa1ab29bc0368069200a448c231806d00ce246c25283eb07ca17142e185b5070a24ac49885e50a86159441889b7122d0d961578364874b0d9c1d24a6fa1aa426490d911f0dde1a842da85c50b86240447d893112560abc5379127a0da449679f82c094df29bc47b511f8192031429050998192031484c50d5a24a435488cc2d91121435690d806d224601ac84a8069200a44c448d8f09018e031402e8881120204e409b82cd22320d0c34186ef0d42489c2e183d121aa24c488f826d01be08841d483a7007a47c2784c0671e11420618d9080a24b486c88180c9018a44943778520a24b032406286a521331a0c290413f845a1d1c09f5097a24a425c84385812131449689d91250b06449a89dc5850b1644ea91fc30906b948e690891bca46f17e43675211a42221ea91ac31b109a48ce1a587cf10f948b6271817d0355489e06380b705514896184835ea443138c364521b896a2242003c71d0fc2001a90ac5d50bae16a2909c26d043947ee37e8226a3df))))) (q (q (q (ReplayFast.packedGroup 6 0x12d416c8778a89f13dc91b544d896a0b6aa25c055035d5126a1484da9ecf50841828f670601511e14d862ea88b0a6c735454f805a00c424a42998062153a14ac299052a1cd2a21cb5f05362eb2a04c0bd0a412926a04904f1491510642c88350b1d50fe23184ed0a511f56157917e8df71bec3ea838ca87b082c2bc48038fe6200a8d0d1a10d21457e8af906a8c771df43d382c10c8218ec39e50d1890a4342a1dc29b0e1950e61ca857aa86f17a4347530d8cfa4c32a1ac21f055e19dc16954338a32440aa18c08b0042509aa17c06702c5153e01684950a9d50b6a1082fe9b2719c46c9542b88b2116c9dd4c598cee19d462c542988b21482653d429196213bc653542989ee13cc64e51958cc64652a13c30106060234a1054258116023418154238a4e434aa10c2b9057600caa0fc08b011206baa0ec6770cea335a8bfc66922fd506e198835c8efb21743be541985360d2a818c6ef2061505e14586e6a82b1adc373541385fe174c32f54118de60cc4374454f8cda0ae42a7865e9c9713bc7259140a43f018490f540f89ee4844926540d855a0b02919d2330da1502e82e926aa81317e42dd862ca6eb17d49ba5407a6fa0c6c91953a7a74e15eaa02d17d0425447688e91c6a80708349f9d3f32159500625a86a6a7af1ab49eb53ff822e059c0d553cb841a460a9ddc6ef27754c5618493150de64f2a9fec29b041a0d92892c63b22494e3e279938ea7f70c6c36953f9841a2d7a51cd1af14714fde1068b649b1b14042798d8ca7eb08345ae4d938ce619d46c9468f8cc61a3a9f9c63b26d54fc60719212a75f19a49d753ef863645a29f6d1af27694fae2448c368e1b1c3434653e9a34249aa9f3c31b06c94f962448d66a7c717b441349b7936e20c29f0c4831b0d4f7e1068b54a39b13a48e653dd8cce209a9e8c7a727a14f6e333915ea7b30ab47e553d7890a43129eac2af10921f1a9e9c38b1dc536262808d88a7a318ec16053cf8c9619342d453cd894e3c9a9e5c33126914f2627b86cea78f060419c84d70caa1ba2895c48322554f1615786810e0d4f0e79f82c6a783120c8958f34a77f134c32f50c58cce43129dec20d226344c48a353b3861605f49d953bb8d061b929d2c67327494ee602980a6a76f08349dac2af05811fde271830b0fed456e1bf915aa56f4adc35953b389ae4ec632786c8a75f3ba435953ada2ae0992209c09310ca1fd420953ab82364dba9d4c2af274d4dbe51a936ea74f082c16053a58b721a329d1c7a50f4e2014359863f09394e86334873ca73f3b9c24f5349a6921ba29cec4850906360a9cdc2dd02b94e668c08566a2630abc89845b18b621a428e4d1c90d254e5e367861b0a514e5633d850123854e4e0668342a723179452f538f89ee360a9c6c6630cca32ea9c5c6ef251d4e26331866913314e1e33a873c86830a240e583409c97204c72553678bca4d9a9c2c47901a14e0e33586f50d914e061728e20a6ff1e7c32382c0a6fb19f418d86d0a6f71bcc37251b9a3721dd2874c6af0cd243a29bcc80510614dde34385b287030e041b98574a68f16ec91b934710ed29262dd8a48a6eb0e5c4b05373870a15d29b8c5f90b76213a9b7c691236f214c3cf87ff236d4db610583850af54dae8988692a62b0cc498a53698b7a18ba9b3c5bd23294d964298692a4fb209c4238853235e49f4346535f8b7e15249af53638a8616dc2f2910ea6c33b9c24e52378cf248da9afc6850b514d7685a85272171357e27984f71abd29f608d8a7c8b6316c44294d8b8a02362a9adcee310a54d6628090e29d17120c74553578c961b22281c50302c54c563799314826319ac098487190e21a429aac11b238d3a2e08d8e8aa6a7170c2d5534f872e15ea745c6751d154d3623c8399086d49d693a9146a6971e9c79a534790aa49aa9a2c6630cce326283ec5f920f94d062c291d2a67f1aac413885324d54cf60ae8896a677214c34653178236127c80482c6a62b175437552bf878a16cc2e3528f8d061ba2939cec90a4e3afa906c31106bd46de24d864705851d4e3578752a3631aac338873ca32b49cc34951758bf245ce27b91d2a24f19c433b8c64a14f149c76150918b6e449a3f4c0e10fd10256137809494bf16e452f508b8cf24afa003c0e1000d1d560408754a10b018c842506d88a64242805c0e1201512f60e284bc86df07341b7470981c21c220b5c08902d53b4e0e091b0941713845054e898896422a393c0db0e4d393622191869c2709dc8ba4e0d80ca45ca460c4e3118137761409316948b073498a4a2581d64c1a39fc03f0e7d287e2db906c94330c6c426477183a61dc2439c06110e528561849194907b1bd441e4a138be23a22394c1cd0e510bd614482f4940b1bbc947434f839a0d3a4ebc6ef236d1cc6143873092df162c8fd48c182fa13623fbc17d09ae197418247f1810602143a0478988c21cce14580d0898b11ac294441191fa28142f18087010202142f884110d5a13144b18a45142608341c582650e66104a262c8fd0fe2104470686af0d561e2450284030d8a1adc0438081010a13442628e4d1bba275c052896f01d60bec1af47338f261fda262ca050bc605f4709896f0e662852208c8fd0fe213b433485e30106021c208915f0989104647e86690bc648342f888fd0fe213b450286690d861adc2f180870102) (ReplayFast.packedGroup 6 0x13b447d94df0cde195471f88e129b20abc96d90dc823f01dc251892709ee537c47d86630cde194c8a588530f3e1ffc08f89dd0d5e0ac43cb88490416288c8cd9387070a157c2f1857b14c9047ea6f89272296214c3ff84f7149613b447d86551c7e23c408f91c71445047e08d8a2280ef249c03b94dd023d0db63579480864f01a403384b71446471c08b815c864b01a4a17411fa9be23ec03b89b3147a292c276866f0caa0abc34890ed10a60c743cf89d31c7e238496d8f3480ef246c34386cb11f6249ca6f86630cde13e427a807713860abc8a590ed10a621443cf87a905ae047c2418a1a823f0d1c1928279101212b40f9870706da047a192c2790d5e0b0419381eb25361f0203bc92709de13e4a6f86cb09da23ec33183470cde01a403394e70d2221443d48809095a0c9415782d721da162411193d50d5e36cc86e832700721f049258076864b19bc3488851101212b442987ff0f3e198c1a3806b00d226e49aa83250afe3f6a192c66f00d2162c2c483250e0e1b7c705457f80d601a46fe87070afe3f7c1ed83d5234e3f641b0c46b13590c9603485890e0e380c160832506c24c829aac6550562268c71f88d726aa26baa73c483122d53962fb8d60a683162c9a044bb90e20b3425d914a9f5701a41668fec9dc301b4033806b1dc205647d5811b023a01c2a6fd4df126d3f068f38ee49dab09f4294844101ca06e439a87d10ed21c5c0f0818f023604bc76a91e71f81538e0b3885ea9bf249ca6f8a6e9497249c52584f709e6289aa70c8c709ee22caa6fc6831236537627b893ca9b703140118a590d920c340c254d9936613dc4e35181a3024c12827d04f0d194336866868ca93b129c001549385660c4c169541b8de6506a8bcc4e522f14e362719492a51f1be4517416b83a605aa505c5f314153e6637a8f98a4df1bbc947520f89c65272694c6ab1a514576334938ca09319a48ae486b80c2483a191c1b9064510c6030926e885f10c4361842e802306dc6cd40078ef61c740398005044d000e003918910d600440019048a7c719949f1539f8cce4e7a855c6652155534e37884df29a54a3e34186e505224a3a30ac6870c2a1b9aa6bc11b24c51f1e33a87c6a93716eca4d54d5866a0ccc0684a2b8de20ccc37382851455534e286853aa8370c24a0d54d189e62132a67c5db0e6216caa66d4b10549532e044808f08695326045808f09b5531e32a8657022950c618580bf01820d0ca1854c581d2028a04ac0d90129530e18683b895530c5c5544d079a0e3522a60c03302f2509aa5fc4f7243134a635686af1a5152f6045808d060952ee35d81b0a973074c180549d82f65272a5bc52109b152c613f82850bb551962a5857729621c9e02d85748087010c39341fb8cb607eca32410b8392042c0a154b583960cfa2fdc02d0bf552ce331933e9b3703e409e437f86fe10026c3cd8d1b0e13dc6cd53458cd24d12a37c28d04614f860cd81649d1b19f47465089894e4222683cd2d0626341a9aed35d069251ba6b7d3e527c235ba688c17709ad33466688d10a5ff2e545d1831317694aa697f92a91705043e087865ea963152c2ef92970aed1cf63318d930e7952be0e88162a5ff0c6c18e8b96a29f0a3c11850e38ce2453a6b0c67125fd3446688831d19b9357e6af8d60a1730c5c8de928305e1360624c930109063602778cfed20ee42e477892c521c5296e0bb81aa9497296c52584ef147952b65c584f3171952ae7798fef21ca42ec96290788ea719a43a94d69a1c20d2485b4abd86262af26b0cd610a0235a2a54c2bd06ed529e02c812c99ab342c18e8cd499a30c6c18b8cd0a94b138c0bb84daa9471eb443b54a189ce4e0a083c1070212197aa26c6a3289a1a82a4fc4e309a9274e4e984f7139d46ee8dd937c9cc7398c77a549d8926135aa4dc5e70d1d526618983649cc30cb4730549788ba0faaa4ac4e70a7d524e0be84daa92342dc87e8623220d523e05d80b906852f462418bd0a56319d43474d3f890a120c69f4ff3841a2d6277bd0c11fe63bdc83f8061038a4ac2a29d4530f5d499633d92650d9d523634286f5095e522e2e186a0a08f19ec2808489208e1b3a8bcc6f5095e45e277ec6f509663bf238ac31b0e2a41f2a44c30b067205d418052ef88ee4bba9f5c48527d5521e25982daa90b1bc451753e5890a4f92a0bc337282e0bfaa41c47b08e60342a40c663270d4c7e7e5834a91df19944775125a24a159a2a9c553263d51fe0be8300a4cb499425548718ce221c225dc4bb10a151f633285ed28f91cb6396846ea87716f4a1d547d841a18ea9eac67727a951ee3329366a19f199439e449da0121272803d007140920fe867883ea8f302749815477905a287aa3ac20d16cd4fb610693eca8e719ec33e8c12a8e328648ddd1bb276951be29390dea8db0a6c91a546b853645143e6c7cd069505360a681aaa8a3116428d538588e24e12946c06d251923be10688eea0d751448355007858216d48035469855e4242a33c46b1de940c63419030847706ac11d81aca8cb15d402d8212a8c71714502514f8d22453c36847cd8e1e1f32a30c0cf05162512a2fc4610a3525163798944a8bb1a1c373545b8bee0c444eb545985362e9a8d8c6632361515e14d8baaa8ab0a6c421510d85364432a29c811098546fe8df9300a8a3205440093008ef3)) (q (ReplayFast.packedGroup 6 0x120c254880b101e2034413887b10464e5a442c70114de047c03b84f501920314290888514da031c062806b138a0d0c840488581920314290870114de047c536807709ea266444489270cde031c0348067138a0d0c18d923528e23be47fa923904da10f48c847c1823e1c045378a3a8e0301dc08f84f5124e031c062806d00d61c0451d86830d0a0d0ca6c8a37147a0c6c3e090e1222241fc34b858522351f063418927096a5382380c701023e24da380c9270d06537227ac92713ee29bc34189f909ee279a08fc07709ea25f408f84ed0cde194c32a870113ce26a4898820b0d22214c3ff82af226243744f1811b2336236c1c28e3f13961abca4085e30ac615ec4f84701924e27ac27789e689eb047c493866f0ca6228c34888530f3e1ffc27a86ad09de4e844d985e3276a082c5079301070a158c2bd8a3089eb2484451807709ea138c0118017025e1a2c03480670e024eac9cd88ac8e03008c00b812f00d2019c9cd888a89eb19bc49388a30d22214c3d9811f09da195426b81670376077c0ee84f50e02230c18984ac8e0301dc08f88a30caa13b426b81670376249c0ef81dd09ea1a2c06380c50e020b7c4458e3f0676227418988848e03249c08f88a30cde01dc32a84ed09ae059c0dd81df03ba13d4157889b21b913d6493865509da19bc34888530f661f043cf866300ba26cc27a84f711ae22e471f89a3135e225c35782b1095a1e5c18a87410906046408e87df03da21242a287009187238471f89ce9173271c34389c28f8307743e048a3823e13b4493865512ea451c42987b3131613bc4c788b9062625ec71f88a29173228c71f84e312f6135c1598aa091470774469488580da01a47f384a721b5123607c848d0955047e3378691110a214c3ff811f00ee228c4c2868b00d2019c26591c6914719bc4428077023e225c44dc1170d1601a4033939a912f1a4442987ff238e437415789ae910b047c03b866f0d1601a4033898b13660abc86e84cb822e4e6a09cc9e7063626ca08fc11f00ee228c438831b1135047e4598139118e19bc493868b00ee1a4442887a905be01b434388971146230c44d811f03ba0abc36e86e11116437408b90d5113a0c4ca4990e70b16436a211c17d06c30c2c180413980ee031434580c90a36231c34382df112e047e331806d00d601a47418fed21de41dc25288c3113616249ea40a180d601a484a82cd200901de050807711f6249ca6f811f0d16198c036806b0d1204e46b085f70b5a16d42e08a170bca4cfa09cc68b0d121aac331806d00d604e46b085f70b5a17049b38a3082731a2c344857d068e19bc34880ff8906214c428885b0ffe45344048825238e466c8e5924d095214a408d83670372112c07f411f8d160d1c3378a3d1446120c34489c70afa1a44429885110b61ffc4048825238e466c25584a90a52046c1b38139087a03fe07281e123fa0eb2050c07711f6537c32589270192031437980ff0a361b8408f8423099619bc32a80a104bf0fec29e40a18d22216c41280b7002e02842948361055e437412f846b11bd132e26594da88471b1437980ff0dc2221208fc66f0d0e1a4442d882510a620ac379864b061a138c364811f1386251c26289ad0bea26fc1068a1e823f192c18686f309c61b2436e866f0d22214c3cf86530cae195408f938d018e009412685e0823f138c18680b7002e134450a88e524c6045c0d78423014503fe33794df124e23ec34888530f661bcc03b864b0caa047c07f88b909c6527c26b94db02ce172c3758311095a268c472c5f1129e4ef44ea48b981fe19bc34888530ffe0b544d9935511ae44b44d742d5855e4bcc86e40ff8cde1a444298813016e005c16a830d013e03fc4d989b91346235c43fc1690f1d03fe337869110b6209429480e5018a008c19f885110120d1c157913121ba011407f83110372097c47288e1091212ac166887e84bf01ac0348191032e281a07fc2af0cde1a1c348885121ba44c40628023067e216c4128853068e019c49086ad0a5222dc07280ff0dbe3de477c902f032a097c01b42d58cde1a1c348885b104a2144429834711720c4436f852901ca248407f88130f66194c4d989a322821dd41f782390bc103fe35688090f52204c3d9879f0cc6017415782d305aa274c51b89d9091245043c792630f2e1dd425481f306d6110c022827301fd274e47881b710261e7c95387170e3a48243b481e11e6a06443c78d9a91e301b40338eff0b163c2a45cc6f3110b4a041af487f80d6019c772901100e60644949436d9236466c48b411f8de60cc4375833106121bcc05b84f106bd01de47d892729be01dc08f836d123513e608d8f3486db19bc3488853094e13bc27c86f3038a13b41b689168aff4c5426a436d8ffe471c08d857f06d91f0643f87f11c7e22121b6c64b0caa26e446b84e31c7e0c3436489a30bc60db22bfc7b30caa15fc08b834700d2019c979892109c638fc0af84d7120e3b840b382cd095915fe08b855f80d2019c0ae44f98cde1a44429879f09f2226c7b88f3489f313b4379866f0d22214c3d9830d09f222cc27788b889f3192c32a84e31c7e527c26b86c902ce172c3758311113a12b615882ee823f01dc0e288fb29be292c08f8a3d095a274c15884b90cde1a4486e885301f2366c96d87b30e8647d40b7885f136512b6493811f1496) (ReplayFast.packedGroup 6 0x107c1cf49e78bca150c88749e39aee16dc6bd49dd8b7616f46ba48e3822e1afc360866b283e238c51049db8d7e1b0496e49d98d7e1ad423e853e93ab1afc32780c32992146a4e9c5510bb5273e83c8fef059a43924e5c5510c12176a4e3c31313871abc8b448f3869617dc47949bf9dc64cea4dcc6090b5108fe146823e935f1ab442349ad8c124eea4d4c3fb1181268e0e694b8933b1a1c30485aa9337017c03080651db1263e36186c5035926160188029004a0074185942c8f331e64952497d8b7a2d223ecc67509de468a1f8c36907e21f641c6404b80965312176c31d05660bb24bdd3bf060925d620d80511dd925be2db85f90cf246924b6c44b12dd253e01e8369081642644a7496584aa102c5ab494f81aa01ca4a3c1b901ca1ce23d8d14306261ec2478c6f329aa1ba2476cf2503263e82475c8df17de16dc5f948e597de4fdc5be48e1a09e18ca46fc5bd0b762fb246dc04f2809235e475896d04aa269a469c96501a1231e30682470bb5231618681ac9187427412648b983960bec12c48b3836e01c2456d09d0f0d1e663cc829e91470dac22183ac913b0acc177489b83a2051a44bc08501063ce2445c031005e52a2444c6f50a7d221e2a485bf0aed22160ff828724010136026812c9107115c1bc9310843b1c141d6800d801a004e009821c8a670a14960853290f71134220852883e717c40f942d780c2018c16b44fb8bfe13ec3674871851e08d2411c4f915ed202e31b9124901316f4401c5e50fa7199485686370c6a4e623e0c459080104c62f981308e0f17e47d8870110560c44420899a8e0341f491d8a1e8c93106c7824587904221d471e85288ac746d4261455d9076200c8cd44fd8b16160c87844f584da4cb225dc67d21f22132252c30b06021944246c5f322c50c9e02f9204862b03c403381d325d105be07d81b502dd081e12682070bb108f60e2912e83e7152c2ed4137a256498a08fd38b096d03fe18a834a8143028449380c9018a14840f9811f133a452c428914d0da613dc6b0827d1106216c412880910a61ffc33a806b00ce01744c28483238e466c29484ab095212340db80e5087a1f7c435924b09763f02050c23d00ee02840f9811f026e249c19389c722961a2c91e80fe864f08f403b80a103e6047c34584b7026e03240628521124e05644e384f729ca01ac034806709ee35842528fdd1dca0c9c7d744a580da01a42c588f11ff23f14193c0dd10e600e4995423d83e6047c493914b10a2453433a866301920314290806d00d20abc49e86ab09ee1b4c9fd8d6101fe08f4166858b1ff108f6036806b00d2421c7ee8587094a1c1a07fc4f70cea03fc48b413984e6095c2ae8dda826f249c8a58851229a214c3ff868b019203142908139026e0c9a09cc9272296214c3ff868b01920314290832700da01ac27b8d6121de41dc2fb9341138615442d9413780d613dc09b86d2823f07cc4c5811f022e28f43f188530f3e3cd44d9411f83e6262c08f8a3d13ce1f8c42e87cf110e249c036806b00d2019c02e8a0f26de046408e823d09fa13ec09c90e30696077c1388ff10fbe48a492580731dae3a2476c423d8fc621448a68a191365047e03b81f31316221c51e892701920314290806700ba008c00b8347047a047c5078a270fc63584438885310b61ffc4129301070a3b5211eca3d019203142908a4b023f19c43558a0f023e13d43f1936f10a64b6c3d988e1047a138c92944f580da01ac24086590b5e28dc33189b30d224f5442985430ffe28c424c85f126e5047e33885b50d1a214c3d987ff023e120424d92db11c2138c18681ab02ce05f44d9885f139d047e33885b50d1a214c3d98663267e08f426b84e1023d08f60b389b310be4dbc96d88c2844319ec87c86d283e707cc05084b5126d07ce49388c529c229ba050c22101920314290892700da01ac034893d0d5613d433186710fc621448a6856309ee1b4c8919095200a3f3c0508279094a4d0407c81c3027607cc11e456384423e9445944f5927a088403b892709ea28ec53784fb1166221c06380c5016e01ac03480671e020aa41a181391ded13d6493806900ce13dc53792c689973f9425390c88753179c5004221844228f44ce811700ee008c00b8a23025e04b48e38807100a1e9c42d8a3d0192031429080c724c62774185914b14da29bc7808a4b068638fc0be82a18cba0c02110c11701920314290892700d6005c012891b09ee3c24537909501ba088405082790542084c834422189ee21c47cf8a1c826f3eac83b411f8bce27fa03bc077023e1c04537938913321f0441184cb118a29bc337892709ea1a1c53489c5055e287424183a707522224329805d11da07640ef85630f56202c43d8649095604dc110464994de2714444866f0cae0324062806b00ce0174a4982d313b60c4418c830b0e5e1f441808a470a361c5c0b38ee523ce41aa110c2af044608842c491f10c921f4c0248ee88e5f195c32a872e90f7195c32a86ad0d5e291c4ed872f82fa38fc185872e8ac70abc03480670f3e1ffc9da82c32336045c0ae815f0ac6209c35686af148e276c271817d06161e0a2b1c3850416178c2b1857b14c1132e08f870114de26644e282af00ee1f04337806900ce287446284830952202c3cf84cb0585208e3e0811f0e0229bc9c489270cde29b43558885143a))) (q (q (ReplayFast.packedGroup 6 0x2d40568ecd01e23bdc086cdfd1e4502b6069803b00e61c5c92a80ad04823c5a056c0f31e4602b421e84411e3e169479540ad81e63c8c06980bd017200ec2be80851ba207b478f900b1bde1c743b48f9d015a09d413b8f1b1e56167c2d1810d1e1a129c79386e30ee214841a3852503cd04360a4810d021d3e7602f919119a21f420f6c0f31e4600ec6f7857d0e2e47e40f68f130b4a166c79582278c3e3ca20f6c1ed04e6089a7b8d1e300e53cb60798f231ee2034c0778ecd01e63c8c7968f1301763e8c78f8f9d04613e8e0778ecd036e021402f80f31e46034c00184a7254a3c9c38b924b0fa23b9413b8f1b1f430afc7954f9d806202f49884f71887610f479088831e3d3cb604281b704e64644928843f08823c6478d8f271e563c2e1a887709e13129c71e4f0587863c9277fc4411e452d260e986e30baa2d242914ed981e23c8c0778f17079a3b6277cc3c71e453bde03380ef01a13ba62978f249dcf06e413787d09dcb021413a87de9dc709b41398f1725a23c52770c4550dc614bc2904ed98c563ca276bc3e11e4929f60e281c114f93b563118f169d1300ec6f74e83807614da723c3511e3138f60a48f0c9c770f2c7924e0d9bea4f3218ac449062a3c9a705c6231e55380e3118f229bfb18ac78b4def81c201ca69ed1d71e21348604292ae9a233c547ea8f0e9a0f06dc668c1b514fb29f47864cb987be2bde3108f28959f3c94560c15b1e312af60738aab84f625b218ac443087a3c84791808f062924be2c18127125d2aa6791857d04da049c010806f05263744966843d088210fc78f8f2b1e4e01b407a8df51e364b1478681d11551049e000800b024d2aa60a490a5021a01e20a3c1471e32054c7924aa7836a29f67f18f0e94db0c5c5cd4a6391a22af456048d191a22ae24d3ccd11a0d26567168e25081a37520f0c0dd03c122f645e8ace9313138c688496989d210b2205c9691f8e102c7914969881a1014790496585d2091210cc66d0431256607c886a92ab3b2c753858b1c890e7e335938080ab0154336839e92770164097439f86e60e7a497c27b259924965408a8b023629c2476c45f2621236646c85830b0a3aa246cce470b0238ea46bc66b05ba36ea46ac44d23211a8e35094870d4523465548aaa917b29f455348b183f60852455c65f05ee177a437c48510de1302453ca9111432a1c0ee8a7085d7147c17580d0913333cc69083131a7922565b693df175d223e2f78264804324bc01047b1811e02340458303060e1b1c32e84da8b5b046c8bf459d85361ec22bcd1472366450a26ed2e711d910be27380b28043008449d42eb818602fc047808b296d00862d680c300564c442d680c3011e0224015802700320234014808b0b6a008437b877912b2233489f82eb060a0f0c1de812d0cb610bc0d388ab1162084c2bc88d6804316d401084b5111e24920c9c089004e006404581ad025d008601089a70b3a229c00c8027025a022404581a71162064c26e88a1056226540ee88d48327022404581a70d5e37bc6e9819311b116762f188608437471c3338ee6804316b4342866b011e022401580270b6a008425c86ad043624942ce888f078612d41de8495085e197c4c482ad09bb2264044808b0032009c09681a7116245fa10dc5b5124a223c25a88948043249401089a70112009c00c808b0b6a223c25a812d034e25544b481dd11a100862d685b5124a0224045888f0032009c25a812d034e030405f8021016a023c015808d054e086c18294270cba0d0c37184dd1179223e34280c30182023c0468a050d421adc433421b818600ac013801900521b1435d913f096a0ef409788b112c2086c65c888f04aa09447d148d792ca235a4d3c5ad018600ac49d948d2621250618494bc924b023c04691da9223195c32d85a8921717945258a62920b17a482f48ff81261052466c309025116b62d6893a911f269c44745ad94da030405f890b1222241447f88cd0b5a24941a1894106363e72492ca6d0b6a247e34186ef289923fe79685ad822e24144888021017e030c05a80c111a616d447f82db055e0b0c0ac879d140a45343d4894126fa46742fb85830b5a24d2485c0bf018229b4046808b0b6a1e041a18dfd0d46195c57b8307017e030c29180c10686244448289411216249448f831326b137f62da878101860304047808d0d6e35ee43385dc94db04a401080bf018602d406085b511a602340458a6d06624c7432d8d7b129536ce8eb92669b37030405f8129067535ee32b933091af022404581a7011e3e9c7de856111ae3c824b2c089080e259265cc089011a3c54788824f1e2d25960478089085e02344b24af7811e022c32a8af723192d262908af789be136a4b2cfa91f663c8c4b28fbe955f0c748e14aa18eae2a7e3f583f49297030c060808f011a252a536c08d01160c241814a699c1a4b6476949b98d0e15444dc4a65806200bc15e4a618bea15d20c1c0330306509a525c08d011e055a523c5e526d128f614885da9443288464c4a37953e2abc08d8a7294630fdc2ec4a2782362b72511c5bd0b7632e2510c38b191d287607083a49437194436094bd0251285e07080df1cc908a60f58228941f116423085d8940f19dc87a93b494034fe45f246458c8a0b024ffc35f05b927e62f6940293ef47842b249f183d627ae1368226873f) (ReplayFast.packedGroup 6 0x3b4a7d8c3f3044b08940394faf8856089600282248277051c78681b7028e3c3407b813a9da7051c786806107e600bc7d78281050609fc7898f1b1e2a070c0428ed30fbe03947828f228e8f1d1c8754faf828e3c341f980f70046009c00480d11dee034c76681b7027621ac8c480010e3a01ca796c2c91ffe3caa771c281045d3b4e92792c321d51d463a8924f03de0b341124cb98c4632e479141478012051a0dac1b51e1d3836790857d11052b3e5678b4981ba3b32567c0e515832b3c7914aa18872117c230845b1e3e3c9c79084bf230d1fe601180270012034c07280d108aa3c8a1f9c269005a48041f947eb805e3eba3abced31e410fce78982731e2a09e478d8ac105f62a8413d8f2b00120fcc79384078dc62d24249852287e73c4c1398f1504f63cac2ea8f2104f23c6c56082fb1e1e0b9c01187f91e4602c407b84bf1da61d5c3f583f507e60dac2038d3d9e3e0ef47924ac19e2609e478d82731e2a00b43c34aa19e2609e478d826900122b041a2827b1e56116c790845f1e3e0dac2308f2704e63c5413c8f1b016203dc17382fb1e1e12fc5508ed2958309ec3078f2a8ff309ec795800908aa3b8a3ccc6e50ca617622d3c03111da102e7958235044d043e13d84a70b16043a164c4410896111c7918f1f1e42023c4364223888209f43ef421d83723c6a0d9c28524b904d614082a4804b4cd4789400f9e2e3ca43108f2a8013087479180e5001210fc793800f0f323b32004c0091d9a003e00781348013087479180e5004a3c4c0d980830002002478781c903963c3478d932b059106ce10e8f2301ca088c0128f130366373c6e9840b1e521e649668f2704f209b429392a70e3a1da40f3862522d1102e0078f1f046b0f247924223801e3c7c1118e3b1d99088e20580251e2609e41118f1b158208d2205c57d1e4a003c78f81b3077a3c7401e8327010e169a007c21d1e46009478981b3087a003c78681cf03923c6c7878279010603942058ecd1e4a47ec2c28f2907aa3c7401e832688170874791843d001e3c340e48f0f010606cc0128f1300c603940e78f1b04f21f7c914840b1e49003e10e8f23087a009478981b301ca003c2538f2703a6073478d8f0f1fee09e4166808310d5102e1f083d71e524a8c78e400f843a3c8c072843d004a3c4c03181b3001e3c6c0e58f0f010634f420587df24520eba205cd3d043a3c8c0078f1b03a63c9c293843d01ca000c7668f25004a3c4c13d82731e563c541eb83af1e3a48a43fc846f0baa102a69ec21d1e4610f407280031d9a3c940128d3d1e25003e10e8f23087a03940018ecd1e4a00947898279001e34f62c283e11e51087610e8ecd159f0f7479248d5878a3c7a10ec21d08633ca41ed8f24843b037446a80251e2606cc7828f1f0b0a087413c8f1b08622b068f292a6925f09ec49749658aa217542d548d581561e643eecf2708923c1478f4799804a3c4c0d981d103a63c34381d2511e35169e4418f20886306cc0e781cb03a63c347fb92d51e4d08d60e781cb0e063c32012c02508623b32012c235004a03740e78f1b0172032c039871f0f36480444281f71e2a3c448018276846b032c01d8d3c815b166c118402588623c3476680dd004a3cac95681f703fe3c4478a803b00e61c5c38f92090f3602b478d9003046902b60d981cb015a3fdc09e44318172032c900801d159e47da13bc2a51e2d08d62d38f168053112c2208f1f07863c8a012c5f70172032c9008885046a07dc78a8f11010a09dc0148431004a3b32014c8851e2a09dc04280cb240207dc788801d046a02e478c802923ee056c79240299d9a00a48c88f290896166c78f45a7817213c2014c5a700523cac76680dd1e3606cc065805f24da3c4401d88712402221403985a503d23c5438b924b1e3e09d4772925508923c9c0e689651e1d1c0e8a48f0e8b4f00a479580cb1e2e080e7668f1b069209bc06e91d71e2200ec3cc824f1e2a1d140a28f1f0afa175429b8f208053167c76680dd00523c3c0e687dd1e4e11349368f112322080644280851e2900a63ee81b31d9a020c0148f1f0b02112c38140298266059c0ea80830fba03342fb8ecd1ba24ab4018820303ee07fc78893110b4e4644100844700523c823eec0cb04ee3c540ff92008dff0384193443183a623547934025804a04d671d8f1e804b00748fb81ff1e2a3cac13b808503ee0a34016857d089600941d781351d063c3209ac28d026606dc21880e301ca3c5c79183dd084a0d440b04025805a3a0c7868025094e074c7934029899a40d2012cf111e1a3c942538f2703d200a4012801d01a2114c22c8f231e4204d47668ac123ed04d61b5806500764aec38487dd026a1bfa056c1ff1e2a07dc7888029004a3cb42d280ad1c1a3c7a796c1ff1e2a07dc7888031005200944768f1f094e3c9c7928df503a63cb477080f49f5f16944764fab84ee3cac1358f17015a3cb2054c0a90afa21c2741c1cf029102a60548fab1e2e49b47418f109f5709ac7d4c8851e293e9e2ea8f149f47167c7954f9d8c3e3c8a2cfc6211e2d08b62be813f1e460a1c78a82811e2e0a3c795806104d2426c40e8607019e032c36586cd1e4e07b67748520827f0a0478b828f1c15003e0e18061059a002c3ef9247249e003c116400b8012002c09f410f845a1d1c8d440ad8b323ca405e80b90176)) (q (ReplayFast.packedGroup 6 0x3c5c07181471e1a0a3478d81c30459004e0028f0f001e3c7c25c84d11c9a3c82006c023004e002406980e501a2114c791400b805a002c78992031e36002c7898ee31e2e038c0a38f0d038a00b4119822d2401002e0a38f0d00160b3409d8f1a8017003478b800f1e3e004c795858b021e051c78681c5094e0fcc07b813f0016491a09dc00d1e2e003c78f80131e56162c08780051e1e051c78683f301ee3c641a88fd51e2a021409d80dd22de3b3209dc1c5094e3fc2087c00f1e3e051c78680f704fe0a0c78a8f1b059a1d1c11e401380de003478b82850ff2004a006c0e3028e3c340e2800f1e3e129c1f9800d0b163cac009806f810a021c25e8f148027051c78683f3038a003c78f84a701ee3fc2006c705001a0ec2002c00f1e3e051c786806107e6020c0de806f1e260c5478b81ef01c615f40028f27094e112439c87e500260ec2002c13b1e36009c18a8f17021e008c00480051e56059c0078f1f005e006c371817308860ca47904173800a3cac09d8f1b0dc6009c18a8f17021e008c00480e3048a03440a38f0d037a020c03083f301ee4a548fa834505ce05cc25c92f682770c5478b806f1e26051c78682cd02750c560028f2b00de3c4c0a38f0d037a020c0078f1f07e603dc011802700120a143fc824501a203cc791843d1e3242244358f27059a3c2c78d4245800a3cac0a38f0d037a020c0078f1f00c20fcc21c845b08c21ce47908f270fca09120f7c0051e56051c78681bd0106003c78f806107e63c5c07183f50e721f940f7845b08c23c84793824586d6129c1d541ef9e2e038c0a38f0d037a0fcc041806107ea1ce43e29295246201bc78983151e320b3478d810f000a3cac0b3802f0036008c0138009080e3c9c2058f15064601bc78981ef001e3c7c0a38f0d094e001479581bd07e600bc0048dd10d961b642848507097212fc79084010b960914173833b069a1b2429384191e45102e0078f1f028e3c340048167000a3cac78b810f062a01bc78982cd1e363c642038f27094e038c0de83f3010601841fa87390f8a4a548fa80f708161b2c28484bf097b1754790440b80120d142ea82e70ead101e0138023005e006c3718771068a0d34a10840706090fd60a38f0d00de3c4c18a82cd1e363c5c08780051e56059c0078f1f005e006c0118027001211242218f271e421b8c194c5d506470d14a10931c862b3c5c087806f1e26003c78f81471e1a04ec78d8323062a21a476643239e2e04ec78d80e3000a3cac0a38f0d037a020c0078f1f07e603dc92384a705d30afc793413b821e038c0028f2b00de3c4c0a38f0d037a020c0078f1f00c20fcc011802700120ba494a873722f604ec3f387c3094e3c547938aa101a21754790836b07ea12e497b86cb06920ca2174c00f1e3e051c7868023004e002421c843d01a23c8c07892c51d99043e07180051e5601bc78981471e1a06f40078f1f07e603dc00480cf05220a2c78d8f15059a0ba43a8813b02e6112425c8f270c22148a002c06f1e26051c78681bd001e3c7c1f9858b089600140878f1701c60c8c16687eb1e35043e00280cf001e3c7c0378f13028e3c340de80f7001209fc1418f151e3607bc17482cd021e384c1918f271e4a1ddc07291f51e464bf40b94005801e3c7c0378f130b16051c78680f70046009c004800501a60394071813f01a23c8c78b82cd08a6113c78d8f191e4e3c841a892ed14d100160078f1f089601bc78981471e1a06f4041806107e61cdc8ef840b1e2e32e48f48ecd000a4812205c1471e1a01bc78983231e320b3478d800f1e3e112c0de83f30106018439b881d0b1600241a883430d96181a191c00f1e3e112c0a38f0d037a0fcc041806f1e26162c8ea413f801e3c7c0a38f0d01ee008c013800901a603940688f2308a6113c79384bd1e4101be0378115805a08ca037c02d24063c6c0378f290b32165408a413b828e3c34041806105d20c8a08ac00f1e3e3cac22581471e1a06f4041806107e603dc017802d1dc63c5c0719201110a4a540678f1523ea0ba40b984b9206901be0a3800f02ce16d4037828f045d01bea6389110b52196408a400f828e3c340db800f1e26009c0a38f0d02760b3478d83f3081615f4037813f1d9a1fac0048f19125e3c5c1a8886d1e4603946908f151faa3c3c04192cc925f04fc766806f081615f41f980e3024e4b323f5c28305123c5c78a80e31a41003e205802d0b4a166c7e6800e827f04ec0a38f0d005a1fac09f8f1a8fd7102c011802700120edc1e68ed91e52034414882831f4501be03787eb1e3501be0378ecd0276051c786802d027f0b347899201027e3be23f5c06f1d9a10e4011802700123b6406882911e560f1c77f406f80de02ac953406f80de10e409d81471e1a1c5c8fc8f051e46110421f8f2b1e4e1fac78982cd125e3c6c78c8f0b01e924be205857d0276051c786802300120b349178f1b1ffa3c523a4c1471e1a008c01380090e91102e017840b26211d2672e80f31e364b2c1668f128817051c786802d019e10e422e845108be08c47938f231e563c4c0e280e51c763b34792892f07923ca209dc13b08a2117c2058f22827704ec8c4871d1c763b343a48f131da63c5c79283bd08ca3c723f5c4410fd63caa769c02d00123b4c1408f2c8e9338ec766813b23121c743a491df07e63ebc7d88f170156) (q (ReplayFast.packedGroup 6 0x43c7918025015a3c4c136810d1d9a038c78680750afa04ec79591fb0892044209dc10d1d9a00940568f1304da038c4b64075804a02b4789826d021a3b34071805f02763cac2c5844b126601d209dcf0d021e3c8c01280ad1e26043476684310b0a24cc27a91970223001c793410f874200940568f1304da043476680e300122af4087843d1e5647ec2be81111e2a023414580d100d23c3409d8881026904ee0e181ef1e3504460568f13021a3b34012826d087a038c8fd857d157a3cac1d0810f02223c6c148813b03de3c34214808b036907be0e282e8827702b47898085087a0434766802504da038c09ac05f23b104460568f13010a10f40868ecd004a09b4071805f03724762056c025015a0a3c7958e03015a00941438f15010a0a3478d828f1e5609a4071810d1d9a188479483c507a23c7c78e844b007a06e419340ad80d600240568f23242e3c8409a81111e3d04d60568f2300d6002422880d100420f147944111815a3c8c035800902223c9c22980d1004210c2088c0ad1e4601ac2188025021a3b34004802101a21154795858104e229f48cf40ad804a0a4c0568dfd1e5102b601280ad0b32382a056c0ad1e3e009414980091daa08c40888a6a815b166c05640259e2e0094794813502763c4c2cd9334827707fc0f78f2301ca3c5c09a806d02760094794810d1d9a017c0048f15010a09cc917924f23be088c10180d10872117439b8f27154e462c7864203811e080c49a42239e2a0214072810d1d9a017c14282831e563c6c10e82228407164c2cb85e083ff41cc78b41ef83de3c5a09ac025086204d478f813b00123c8c0ff8f21044a3c5404692cf25963c4c11380691e1a043476681b70e1209e410142259e3e04ec0868ecd1e4607fc790822904563c4c139822519a21c22115c135001201ac14088d2845307fc7908f1f1e4608a493c8f12845304ec0868ecd04e61c2473c821c83ff3c7c791843d021a3b34072813500be0014004808f25963c4c0ff82271e2a0aa497282831e563c6c10e8ee5249e384c1668e3c844f002491392ce83ff04d4004808f25963c4c78f813b03fe3cac14280d100d23c347d38225887a043476680e500be3c641a88f1b043a0b34772924f21d5080e7238f1a83ff09ec0868ecd01ca25b209ac4f108723c7c09d810d1d9a07bc79180e5070e1bf479591e9026a3c4a0f7c025086104ee09d8f1309e23cac2c58f1f004a08d479441ed83d600ec6f782110ee61c7a0f3c5f7142504ee2be9334804b04ec2be80250276008400485830b0a3cac78f8285251905ce114813f80763dc209dcf19027604fc0639298827f0434766806b1e2601a406e8f0d1e36070c928413b82763cac0868ecd001204fc7898173259e3c545a481b3a45e47e4121413f82763cac010810d1d9a0024965813f1e3e49b478880dd036504fe1408021001204fa0d9c10d1d9a00ec21c8005001214dc0398f210e2e11643ed8f271e120eba0b9c27b004204347668009019e10e456791fb1e3e04fe4368f9c827700840868ecd001200341428f2301a2116c790845f1e3e4aec3f2872101ca04349538ecc821b3b5c794810d1c763c7c76b8f29027e3c4c2c2813b1e2e18ac560413b9c763c7c09d8f2b1dae3ca4010806700120034142811505523c8c0688f21068e039421e846106d63c9c1d681bb0a4e1f843b481e6827f04ec7958ed71e5200840338009051e04fc06884551e4618ac13b413f9dae3ca4086c0ef01e2043209dcac11dae089a08ac45b050a3bda089c43d2521043e78f8f1304da01940728439000a00243118f2b08b611847908f27010e0dac08741119e56116c79084611e4e0dac043806501ca10e4002800903fe3c54135810f94fa1f7c9148f09075502b62d380ac81634cd422e8f17262200c48a78e0a8157118c13680e300be15f409387d11552110479485971e5501be2a5857a804f057c4484013878a3ca4010800910da167a007c0070fb9003607981b2800f3b34003800d25023c5a003c00f0012001c14292ea801f023c0108f211e52110c46a400d815602bc004806b1e264b1478d92a70ee21c741a3876903ce149400640079d9a3c5c0038f13001e3b340058202801f10e400486e303d9001e05580af016200249628f1b0ee20d1c006852503ce0afc3b4857d000d003637184390a41002e14782911e264b1478d40059ba2003c78f80051e1e0444089800b08961124221843d1e563c9c7908f230ba2197c36e8ee91489002e0878f1300163c9c0078f1f00123c9401380e501c600347918f17019e14bc3a4828504fe146c7958f150b1643ac9308012804f051c78681b7021e3c4c0138f1b001e3c7c0058f2700de043c78980051e1e0fcc0168d211fa63c52037c57d0b163e82013c00f1e3e051c7868f25021e3c4c03083f3059a009c795806f0fbe492c927813b0b0a3ca4112811482770fcc08791d51e2504561f08ecc804f04540878f13001e3c7c1f9858b23aa003c78f810f1e26162c2fb800b1e4e00147878023004e0024042808712663c54790845909a2034497b85d726ed04560878f1300163c9c0028f0f001e3c7c00480cf022a02140438f151e420a2c2688f2b0a46175c2c59377126504560878f13028e3c3403083f30fbe493c08a8f2b0516454c78a4115801e3c7c1f9858b0455043e11781150502) (ReplayFast.packedGroup 6 0x16ec68e49358d5e4652497c313113924462de93f291ab437c858862321cd234e333866916e123461ee8436918f32cc58781dd18fd225e2bd83bf0aed0b1680482c490e3122428084a88da70c74369486b863a2132434c6770ce233da41ccd871b4520762f494468877154421d47f98bd64f4a3f5c1d31dc11f9e33d93c88f3317944b741bf81961e6204ac1bf01291f8637c8f8a859f11f41674115811e04522aac551133909762aa88c681ab035412e47df817e2752324c4b113b105be2278648805706440b7401980560062399c4e50e650ba637882e885a317c416841c98102225a0c6c1c903191f7618594c08c7719a431d477d8cc61df23e8c5e922191f3633393a28f8b1a149a947c38bda4d0a3ccc33328c11dce06f853680330064a18476189ca4bba3abc4e314b51d4628b93c68e93138c9d947338df240aa04cc0992699117e2ec85df08be1cca3a3c6630cd232ba0f7c4d103dd1d1627285f508ee0e5c21644c1871626fa134c48510ca4f5c40c826909811cde29484c108c60fbc4b44715a6b61a4a384c673293508a62a181270b6e4de4114470589ee48e2381c7ad05a5133e32e86552822133c50a45478a86151c37d46fd86be0a4c2cf43ed89ee2aba1b8c3ed06e20faa116c5e70459181e37c84e7061a3edc0f045a789ca02ca2d1c16928a5167e82e868c8b2b12144bc93ff0985164e1c289608acf17a442345098b865002283c11b093d12fe29f83d302bd12f6106909088cb145c23284d909aa072c32a86ec88cb1b0c35c8798888b1454307937a8887024c8ab82668877182439885e08863177c2ec828b0c2d0826125820888330cc430489d688274f0c50f440b8cce20e2203c6770d1d01be2f8806e880b1abc159884887eb1aac38a43b18cd2212c359882f0f4e0ec21f9c5ed041a20ac3cf83b18c8a159a194c3170da50c8e14881d30dc60c8c19486e303a60a44230852302fa0d12001c43d00050e1e0db81e2865306b4462913a8647138c2739328813f17d40378a0b00a6027a18ac59910e10ba634385110c261b92164c28d1df50a1e53c8acb02362a8a13cc6f914b109de95586e884db113c2004269880a102490c4245819a423a028c1ad00a206aa0d7c05700a606ba121c8470c7a159211ec105030d08d66c38da88467143c4c442318be648b2018c031049a0a2c989422f85f61ca2116c46b0c5908ae334916884530e2c98242278f9a18ba112c6352329088e33a86731b090876624846b1869080e23b91708403361427b8d9883ff1b1c1ae41ef839a51420f0c6f9061a0d720e2c30d061206120e1c5ef082506d62f780932759051e2fb81f282230c2c088413b8f4e17a435941358be2092c4fe82d0824f120c1c58498822338fc9c689a32851043e0e98520821b0fec3b3409f813e03b48d340b181da027a057c6ad0cce457a056c8d114c60c6c18e8aba81570c341af40a98d7252ea044c1cb034d01d630b845b0bbd003e044830b001d00a606e949c804b03ac839401388360292007c09d298100261fb80078be60f02002c41f214500060048f13028e3c340008005000e49b47888fab1f51001e0048f13021a3b3400080051e2e03d4138826b000e3cac78a8f1f0862051405485b50b46485479040099e32051c086800104f23c6c1368f1706a20024005c2db05ba1a7c0af4009800a00041368f1704f23c6c1a8827b1e560024a47922305ba1b7ca264007800209ac78a82711e5609b43a28f1280030004086800b000a03d40038f1f028e3c3405d8013001e3caa005c001015e051c786800501a602ec0868ecd001203cc1648f231e5610fc0058f271e263c6478587028017001c78f843f08823c9c79585a50161001e0a38f0d021a10f422584491e4604447954001828e3c3400280d3021a3b3402f8dcf1ba600a478b8007068e000438b871d0e3e1da43cd829f036e07842f487d101061d82000c00501a6043476680731a0e000401240078016001a012c025000900a60038f1906a2002e00581471e1a00140db802581a6043409a8ecc801702140418d10800f051c786800501a604347668f1b0386001c9288f12800f0434766800700763c440fb800501764802003c1471e1a3c6c0e1810d1d9a017c00280d3240a051c7868f1b04023c4c1668902800b001c0058f23000a3c7c0368025028e3c340e181bd038a3c6c7878f27011637d47054007800e001478f8025015a3c4c136810d1d9a038c0148f1d007a0c9c09380871c1900a603a8f15011a001c0028f1f00da00940568f1304da043476680e300be002401487df010e3c8422b80d105163cac055857d024d02ae0028f1f015a3c4c1df89330b063ca203ac007004a02b4789826d021a3b34071805f010a1f7c014c10d1d9a002c791924b00523c740028d3c805300f46f7400b800e001478f806d004a02b4789826d021a3b34071805f001211440058431004203441458f15010a00a43ef924b08ca0eec78e40298016001478f806d08a20024218802101a20a4410e400b9e56001478f8025078a2bda003cf25028e3c340028f1f00da00940868ecd001200a479580071e4e10fc2228f231e42002c90b400780523cac0a38f0d000a3c7c08683bd1e3a01d40038f2280eb0434766803d015e001478f8025015a3c4c21d8def1e421c5c0558882800b341c00280090292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153600b854c85d7005c17549db802e276a478c01711e1398600b942c9beb005ca6a47dd802e1f72627c0171cc12b3e00b9482957b005c9c24aa3802e5082537c017284d27f600b89fc9477005c7fe49d9802e37d24e2c01725f1034600b80d09367005c8a84033802e00ca4cccabd2289262e2868e76927b1bc429f493788c64512495c46b0bce486212cc25909b1249e00b928f001a25b2490c46312370e148d34639a18a18e445b491789662222489c3110959241e2a894ce82630c342748130920317cc53548fb86222412207c61f081d1fe604881a6890f1fe49b2419982d2024c0cc437f8caa0dfc701848691ef154430485e09193179434748c18ce61a3a053c0a71376014c03748b9a96249ea15fc2bf05f6097a15fc5f307f604342ee8551057d22ce73b89a90cb22202448c4610a41220627083fb021a22e426c40a189be02823fbc4df0a1a196432984d50ba2132a3a4c8c10e92173c3fb48078cbe07d600b81f48e0f18841a5455f89be14e2278c2a31cad132e2868fe886db13849244357a15621021a1c3370c221b9a192c4e10be629620a3c239028d0b56a08865509be15fa0c2c609149d02de27083fb0be639dc26c916709260612050c50d1a7901de0bc8c4e80db154430485db0d6e293a033c6ad22c1009e17d8188802f009c00b9119004e019c192889080cf005c01386f700ce01dc90d86a480d316dc3834067804e446400b405d807622ca013c891004e005c05b806900ce01742da893700da246c33a868d10a61ffc16a815d06ae0d4403b80a109e21b9a16ac117068501b602e85b5126e23ec4d98901100e0abc08b92b480d718d431f90cc80bb24dc265805d00da019c1f3838513661a4442987ff06d9017600b846300d2019c25880a1124e01dc4d9869110a61e7c035815d2836045c02e406b802e1bcc01383510dd213b48d04027802e009c23182d5112224dc47d84cb00d6240425880a10cee245c493807712361bcc348885323421e7c3d984ed09de13e4374941112422324188834d120e138c25681670f0501ae00b855f00d60c3449e83628abf005c2af896d253d132e03680671202245c1f48677070a1a4442987ff13150b5601383db0b6a01a4033889102be24dc47d8117120226cc943406b922e23ec979936e80bb23ec9318906804f23ec480893700da01a403382af00ba0f941c2806b072e245c48985e7159e045c013406b8cee1a44035885280bb24dc33b869110a60174035c79f12564edc47b405d926e0b5433b869110a61ffc0368067122e26641f384cb1122245c44087ff126e19dc331801700ba12c4050891b1596120c8e3919b120e047408c86af00d610124ccc3851317466c48d42d58cee0b524b6c6f9061a0d8a49ec6f3014124c62798594921b1ab4347480789623e92192c4b306491c2625c8400899717044984017802e2242064ceed034d031e2f290ce80d71c242a34023855e2a8a00bd2a11236005c480806b018e02dc034806705520b7447d84b5055e008ca468f99126245e40af80c91226045c49e85e70a1a45fc3568920804701b403484cb14dd005e403806900ce008c00b8937096a04ba41ec6f128b904be097815e898317ac26047118e22466a064c0c9018e1b2c2fc861721b1201e4ec806a8f0317ac2a1918080d7245c03587811332201c3c0898a900f1e0403480672296120c42987ff0936045c99e478180d2019c3c0811702ba22423c0c06b26de28ec8e388070f4e3cd44e24343a38e245a062c6850d4901ae035921b22d501ae49e8901121a1e042e180c7018a0d0c0648617016e0aa418d806d00d6019c85890e721b63bac8378297053a25b23c0c83d0f02028276ac54328813b4e30493769d9b08c432c8e768a8f15142a345658a8616dc2b24e798cba374c72ec24b0609393602c944a9c8f19949b148c38cbe0bf446149b38cea19dc4d94e3fa9aa4c2271ec6730cee2e4271dc5d90bbe0a2c4614e13872e29823e6c7cd05861904323936080534424878844921e243fc7f780291de528065008b769953187c31590d8994f1aec0d54c9f82d21d4a283cca7193e32a21a2c33b26f60d12162c50702360b12706c081010e3d0a705c083243d380e266845906fd1d0e3a187d7071921a633a88689bfb0194225922a9a73122469c4dd19ba2146a6f7c65f1ba7124c24880329ba3148c37886e69b9f188485a4da396ca0a6c5d94d998bce11ac31885f72776362627684c494f7171453d4d858a96287e50f84309a7b1bc429c4d2da64a24ec2bd49e78d5a279a690c6ab0d5e34b2688c66902364ada3c4c08d0f11327e65b8501193d341e6c48da699ef469ca1f8e7699e73e6c3464cd1866232e618482fe99671aac9d74cafa8ea2dfa627c123034d13f688584fd20f12d2689a862121a52c967b3833c95ef313c2db8c4c959f1f341614acd810a02047b04acb8de60cc40554ac188664c1c2164abd88c6534a55dc45b20012abe2f387ae800f0fec0034aa98d5a1abc6364aa78cca179487d4aa5839a0622551c67725692a86235863294fb198c93e4a7b872e0b4253cc3ef14d718241e04a69872e01ba531c2dd02c1296e9048010948b116c2004a1f8c1a0f022b1c5631139276634582dc93ab314c58a811b199126fe592811b19e506562f28dda812b065404a499d959a29ec08d8aa492df) (ReplayFast.packedGroup 6 0x1a1c30484cb107a1544164833b0b660a241da8a9e97a312145e846d787f6138412f84d90cb21b5c11850db8cb2176266fc5e719bd2cee242848316751e061c58780a1b31a3434788530d5e18fc3ff84991735435e35686af1841434e2da82d0a19f17a42f38c34a19b17a42f38b56837f06fc3bf50c988ee09b285ac2c90aa942c62f49454a15f2b3c8bb50ada2b610d2855d477108d0dc6a4b8370a14719949224d0d8d5a1abc686509d8bbe1764308877ea13710041b98156a13309343c380cb019e18446e886ec9103173444049898a2e262284ac37725e11f0636e87c10bb100c60fa80310065424623084308593154430486870e6201b42ed82c92829423e2dd8cfe9df317942f48c24953b0f6c1ea91a6910322b437347f78a1a1fdc4c588811df1169e2f985a695372a744bc8a9aa1131cbc0be80170cbd421e2f485e51855420633b890c9ae3211c31c8d708113028c044507f8466034283dc0f3054d34260cd81d4989b17a42f28c4c8b9315642e442a7a9620a9a281d4af0a05334e669831d06363422669ccc7062e334a7cec1a51f3917260fa85c9011a417a83cc3910be60fe423b89689f2305f4271849107fe136a417c0cf2725190e425939f218a20bc32140318062361a30bc0bb017a185a2e4c1f50ba617240608f908e0719f4368870310ed41de355921c9ae31aac3568d7099ab0a6c2214a6d94da17ac2f68c2e87670de41d9843094db30ec2f78d4a913322645368cd4a0e716f424350718be61d9c14585d8a0df11dc2f99170a087179c2f28d5a9fa319949cc4d278d5a1abc6934da1a51636827c8c55720be461430b4d8787f21d9a619d44909ad2a7e1db8551206920e62f485e70bca30ca11acd87046a20e42778d94812b435c82190af22363f4404a8f908e732a7c39c4315910a0c540f940c58dee0312835d06b0b061614879506ba0e2160483d407580ea176a145c28b0499417e2ed85dd011e07d27e6cfcd24060d7a82ec6df0d11000e2538002a09f38f4347502f82060d72815c10306b24acc281501188a614e25a4cb492272435c3119132846f0d8c1ae92e3050608da804c797199940166648ccf090e331a801c31d20f93ffe346824390a6215441582428167137c059487b8d5e101a319c46b0bce08b4262863310f609c40dd91ec9f831f747e080328e8b17d42589375072e1d1423b8203110649641f248f391e62ff27fec4891fd924be0c8892e9a7f220c1f24ca99a7e32a27fcc4d1039a47ca39bc4ef0e6d3fde56a846b158d344e689846b1a353f060bc8ee116493be632a93268f631ec47e0487186623be206ec67b10e1000e06e80029feb1be4a4a40278396009a2b2c5e50ac9245e27389169c1b020c70642438cca090a7f8c4ed26b91a8e37a86a2826b023409a4ee781c63b9a0c1c7b103053fb633493c492e31abc4b84e618be2519271fd4251cc1184e3098e3e9a732b3c29d48f390ba1f3c42c870f053623cc40e4d3785364a12654cd391a6d2d266548b489fd3139ca61810511893e2ea408b889d0702e47c545a3891214042d1410382c6040c7414fe5a8b22d627efc67717112bb62dd8aec92fb16ec4be4fdd89623f6e37c853e8ec31be43b04fd9916e3f5633a867719e93f3e31090e28207059408181628c4b18945754fc78396488a683d38f1a0d362e33b867319fd06060c08d8b09b219744d14d8b8302136a100c20109e6362a2dccbaf0b722ec27e2c78305c13f061858aa328fd3efe95492fe9f7b0abc2d6434f839a0d3a7dbc6710da13ece33685f50b4d18e629e86389edb0c247b64fb1823600026e9d13116fd14f631f849882ff374c0bf853c8aa7154c2d54faf920a2d3a7d5c6750ce6328a476c8ed07461b92200c1f302ae183c200405780a6015c0d84fa98d5a24127d3c4e70df246aa7d2c5bb16f53e8e2dd8fa286a702ec067847e869b0d341a94fa396f62bb49d58bca83f7196c0fd85769f43046c2054f9d9e5a2b027cdc01b0145341e6838d969f170c3427181771ee3014405188c49ecf081c2ee4f61861a47ba7a1d3f516e93cb605c94089dbb3b7443a44d589aa1afc32f4f2b8a42073426d4f2983a60342793c6af27c5110e2f784429e1312c43788f09136614fa792c4df0a7e14e428789b2859f4bdc1674f238bce26ba73cc6f109ce12c473c8f0913653c3e413916910ea3c3a790c50b07fa13522c3c4f70cc6161a6b0cd610c3e468278fc6ad290118969d58bc88b0f161c312882690c71aac43146258c4a1864a074f1d89ee358278dc60911d525b6075896c9e33139429f4f178322217a78ac6f901553c4e2f284069e231794a594f0f8c421b42786c5511ff5181e2d086070fc13c2e27381ab031a0582306c60b0c1a03423a6c03b0e990f0630591c108ae0f02784c5130a713c1618894349dff15049994efb82020d7277ccd9b1be901c601e80709dd30cfc4624ee59dda14fa480c3fb12013b8e13b80890dd128be08581aa877328bc06880ed07713b860e581aa9db30cc4379941128be1b9a2bfc4cf0afd3b5e32b8cd0869f0d3c0c382bb28250b5628682d49cf3139c49e40a581d6029200bc0171cf11e2600b87889c7f005c71f4def802e37ba6e9c0171ba52c9600b8b2488bf005c22f4607802e181a09ac0170269154e00b8552801f005c007400d802e00320c1c0170305)) (q (ReplayFast.packedGroup 6 0x20e471e823f17021a3495a885310b2045c3d9870f24a643940b383f305de2e7a129c30d0a72249c12983b8840f005c30884e3061a01b437980ab054a03ac0d6817d173105c618686f301561b9c95992c90c9610bc4a240b38d162ef400b806d0c4a05c415588810dc202cc198833510721bcc28d8459040e0dc671e8764840f081c1b848818d16005c5de806d0c4a05c415586f3030a4dec3378017177a0cc441c806d0ecb1d94769823e8ecb20e4693868e81670cc46cd8333066a02cc3b2928f1cf21444170896d14691d960768eed1076006ca5a42ab8de602ac37386eb25664b24325851b11fe0aac059437194d623dc35e888082e3005c5de806d02e20cc45cc423f91821abc5b541718d162ef400b806d0c4a08fc379883901561b9c37592c90d0e42342e3933502e20b8444d8e87139e3e2a0b8c6f30dce1a1c2e386530dd64c2c3b2817102b20dc23b2c4e3061a3d840d5802503de178211fc50d0ec901b6379868b11d6237c34386090aa22214373806d0bb61af411f4c938bca0ec2460c8c116f518963128c9313f22d5c2438b5897030abc1588b809da727e434786ad16b9189600b862516f13abe19883091ae31bcc1af483d8c1220f269fc67109ee3c7430d91a09a6f16842738f2120fd33f69d58d4a977b005c5de8cfd1a5b16f45f84cfd8b7a1aac41c8fd899d716f45b04c9396de303e2438b70977b005c5de8bcf16ce2fc45e08b9516fe0e2c6078f3f223d321e34689f9224d30ee61d8c0515fa13e460b4c4b96ce2fc44fc8b7e981f2d9c5f893b716fd28d641d8c4f14692c9623e807b01e929be33194b314de209a532ca6522b52c2e186922095974bdc9914a7590aa3c8a29fd0110a7d29be3568c468a7b1ffc29e42cfa1960a9479282ce946b52d4515cf9b016520ee273830d1ee107b60838d2c8167139c7f48ee8802f005c0598d130c7207b48ca83158d5a1abc66641ed802e20ec0f6932f1a260c5451a8e3d145507b603780171076426c12581ed14960cc41cdc39b07261f7251ac54b1a7e3b4a41dc0b300de0e1451a8d131076344c05986392965005e0f680b3146a005c03783851a2629bc31c806f070a344c86e8e3d21b129be31c94b3107733f4675883b0d25005e271854b00de292c336830b02fa3e447268aa3002e42240884a35816628d405985f103da19b4689830b085e4334a598b94946b18e45c086af1f1528ae34582dd054643347b7868e8167344c33b80b30d1a2154037932f0d16198c16e90cd108e0f5473f40b380de02cc33b81ed1a2628ac2f886f3070a19b418692210d1a214c3ff9075107636045e34a2b9a2619dc059868d00de0e1486694b317d620ec5e0493d96da2d3c5b58d3716fd02ce0f6932f00de02cc27383d107aa24f2059c0b300de0e148668d130cee1a3442a88530ffe198c6b840b38be207b43368d130cee292c03780b3070a433486c423387a20f5429a40b39f4e139c185817d1f2202cc7268a6f002e08cc59248ff9f4e1684273941b15960b847848a2b04fe3b5a41dc8590e1e214c3f7883a9047046c51a91b70d19127662c868e83db07b424e8b8727562b7231cc5e90bce303a24ec1ed16d1082608d849d09f107b633b8d130d1a23fc429879f104629d468986770d1a214c3ff806f070a07b48ca94b30c721ab4037932f07aa0f441c9839b0a962f145e78c4b06120824198818291ff29d468986770d1a214c3ff87ef00de0e1487c863917fa324c6438b0b08d623fa53ad1251a2619dc34688530f3e4cbc03783d507a217c40f6866d104619dc34688530f3e1a3ca5986ad0d5e3abc27c8ae709be3f7413c8a749d5f2f3c5e284df0a1a3aba411cc2f0bd2179c41151258cee344c997806f07a20e1434688530ffe43e489286392966326a892c68d10a61ffc34786390d5a534c64844cb85d218243438a6b09964002891c5e71541446e35691949863179c2f48c30a2331abc5d15111a39213e2593c6af164d44360e680d0a21717a45ac42098572082287ccb6f0bde2d3a83acbb726022eea7b7c6ad1cae2b06a2b8b5c93770fec11884310c2e115456041ed8a96380c997806f0ab61a2c4dd90f907a20f6416e8315054643f477790591ede41d485b825b03d943e603783d5265d14f629e8826907720ec11681e787de079a69fc5970a5a284a104d32f062a08225dec6710d5649ac3478853177a4f8c2f58b569a2716d49974bbd96c217bc5de4c1d8bd2179c60e4c4b8d5e344c75d48d18bca312a21dc3d711a1081e32c860900da1cc484c843b26ee091c35b852d040d15be69f856e9c0717d49a7406d80da380c47b50f58c1207ca879ca4b20e5234636386c5222e2342878c3d9086d43be22a84530dd543b65778bbf01262d92875c46b1511237e2da855511bd439e1fb80d0a1bb1a1c30490dca1cb2d5c1168b5ea1bf1b0c535452b8a56057a2aec3ef0ab940d612480d0973340d45cc50738c22183c0685035907224d25cccb9b173e41cc5cc47658de64a3c23e847510e23c543758611054910ee3438609030a1b9c21d87648557144432986e11e2a0094155801f206930be2f485e7185d185637983330c292cee11c8b3787de055a59acb3b166a122459b4fdf8cea3f7a86ec1f3142617044428964887718242a8843a953f17a42f28b6088770edc22c843b26ed0b2637881850a26) (ReplayFast.packedGroup 6 0xafc64d859519611d460c184fb0c6711dc94744fb80da082c404446da4c64ffc256431fa4d621448a6867109f64d1c2fc8a4926e2071c2cf846d063e1e52316c85b104a216438788530fde3adc319436191921f720a1c10b02860aec1b0457f907628ac19f449d842a01b2203c5f320e628c218ccf5d0b163e02121c9cb110a15520c1c5bd11821d4424e8319030615fc33b868d04861794011811b13f223ec203457f8cee1a344fc885310b220ac38785e50afe243457d457f8be60fec2328a6b070a159457f41838afe0c6424e8751030623042f2862d0efa008c33b868d10a61ecc49785e50236101c3568d188efb19dc0c18d0d0d1d18b633b868d10a61ecc011811b0fee18b449781dd1a3518b65538d0a8aff127433b875111821794316857f0d1d18b63fb86770d1a216438784070efa1abc2318b290c5a17dc46391a08633127433b81830d1a1d44460887b11be090c2f286770d1a216438788530806199441386ad18fa26444c68c01287620748a28319088203940ee89470ffa11ba121c8590e1e1794121846587f613842f991a71416532c23180ed0c5a17dc76684650bba145481a48df893a19dc0c1868d10b21c3c3a888c11612179446f8b0d0d5a246a46fc5f30fee0fec5358af311be4514490939090f7060c24e8751118221ec33b85e5126a2aa434749358cee1a3442987f7154e31bc0ee8c6690f7127458385e510f5127624e89f915ea17944fc87050236304224ec1830ea2230462a85e5126a316c356849c926b2c143fb81dd18b91d460c188c113321d444fc893513321aac78947518cee3c446428c0b0d1a21643878853105617cc40e8751228a17dc27083fb08c608c44b6842c933326644fc8f11183526668938c650d1a1aac2f2885327ba315a4b6c3851dfd23fe2a18fec91f71ab461c4325864a3162464c24b1c7d231e2768ecc901719c433b88fb224d1d4634688530e2b27e49f186ad1961060e2de8182864b19d433b83251825090e1c282428aff1ab45934325841a17b44054183830627e42ad85e527e64c3c9d58b58830723fc78888c10306302c5fe85e50e2a231c1c28325223630020c1cf1111fe17b44638309030623042f68637232a0e143568b75064b0c2419894250de613843a8857f234e282c192851501da1944325941701a1060e2f688c7118217cc65b91271342232464386370d5a216c1c28cb1104a060c27083fb234e08c44dd818108f21832463c8c10c6e231c1c286770d1a1a3c42d86af1552209463783fb234e282c67b80b10cb2007483848ff9e22230447f830912da266449a8331284a25124ccc9f912db23fc4608f110b222dfc4a2c6f906121394924864b0ca217cc1988a1519a2505ca0886e7039a175456790af085a28941af48ff9e22230447f89f9126a1fdc86b947a926b306c61f9111160523fe78888c111fe1fdc554947a9237101c58248ffa24e31d435788c891f727e460d48c797f2314c2f689348efb246c12141838cb2155c2ac8cf7057e0e640c147658cca497a2dcc02f030d14b635586ad17c51316262801711822cbc67e8c8a898b231c3b28017118216e429684c51d1607746b944c5802e23042f3852d0b721d944638b1f11fe1df43898b432296216c41288590e1e23ec2da897d098a1a1c2aa860909da3c1437648fb96862a8414d8afc918f005c03688c10a5a231a3b2c01711822cf465093ab1ac516e6036801711822cb463f93ab1a7514b629685e71182005c2dc894512da270c74587651a5a266447d86ad17b923ee3318847235e198c2dd8d75107a23ec61d49998de21a2c286818511d51d9629685b912da005c46089451386179c74589cf080e1ab46b5852d002e23042f385b90eca005c4608fd50d1a216438788530f3e266461d49cf9182005c67649c3802e23043318d910de2270c2dd8d8f030a20f4620850d06223ea46c149c3802e23042f387050236358a4b6c945002e23042968fd50bce198c62f8cbd0de225b45118185107a301428683111f5232aa4b6c0171182101c34686ad10b232ac3878999180925162f391b08b7314b44608017163e3f542f3866323622d2c37885b912fa061441e8afd0a1a0c447d48b408b73230400b84070d1a1ab442c8b410e1e266457e452d80da005c46085e72362351c3788d4113ea25144b685b50b72061441e89b9157e143419b852d21be3c224b6c01700da23045968c7f104634ea4a2c6751a1e1abc34785b5216a16e2493c3ef0472177a47fd1b116951d96a598d790eca32f247bc3111385237e58881dd196923062de88c1170a19dc570868d10a61e7c5b784f9176d23062de8c0f0bd627e431b838b16b118de3318fff0c6e18d488748b38d56211a440d4b316fd18962f286248fa752cca3a87d28ecb046c382ca7d0c6a190495a46258bce322a0bfc01b02fd094e2f882528b0f155c6c344f58cf6161a1f6c66513cd0ee633289f686e319ec1f640698bca01a2177c4e7035505fe05f817e857f0afc45941bd837a382a155c43d09e9094e0678d84832b095c0ca423f8cf61c12103cfdf116d02ce32a949e80db081c059801710722ef40368609047e0cc41b8423f81662ef430480170bee20e403686250de602ac1498e3d0b3d081e00b8bbd00da18942718e83016617dc379868b0c1e1824308820706220cc46cd86e304a6))) (q (q (ReplayFast.packedGroup 6 0x60c274855b0b7a441423b8f190d76017488b90f080bb085482c818f1dde22543a68d6900ba3faa056c0ad08ee031a056c68b001e050c17180c70a4a060c274818f0ab608542de810b0d7610ec29d889b015a416c779874d1fdd02b621d830b05c614940c785c705920cf4056410b8d16003c0a182e30546031c2f9818309d2100c09483d50216027410141298a4a063c85d8e8521fe038c364853102f5042e11b855b042a031c0c1800f20f21644345814305c617cc274818f153a0f541f0820302e225a41fb82df021652141b081291f823b8412e80d08253045c34988530ffe2a6c4fc8a808217156c10a868b001e050c17180c70a4a060c274818f05920cf409481ab021602b605690571fce1d347754129864a1a3442e87cf001e1a2c06382c9067a060c2c8814305c60a8c094860d11aa4b7c4fc893c85bf149444d853124920e7c46b874d1c0108de2ad868b001e050c17182a3018e14940c18403031e171c16f90bb21fe14c4073817ba21210fc0dd831e8287031c23b80c7030641e40c1800f018e0cfc78c86f10b220b2c35d823702f60a8c274868b0ab60b742de91050d26171c42985510ffe0e8c054814287470cf478590e11ad2045c44c897917550cfe25880c682870d843b8814285bf031c23b8183001e41e434582df0a4a17cc2748403031e14ec364889b07460cfa1d9c5f322ee17643b3809b0f110cfe73d8e751c02039421e81b7063f11bc3fd876903c505ee2f983fb0a16143c8bb809b01a2287c32c81f502f6097a15fd0910bb1031e2de80c6844b0fe4019420183260afa063c5e50be6060c10083fb018e29ac40582bf063d08062f280c7044a17cc00785510d160b7410088b70d0e18244e58e7f110a0532063c55b001e1a2c16e85c71d0e38f4063431f916e52cc3578c7513f230a215fc30b0e66196423d42018d26214ca59871514dd064e2f984e90616064c9d88732832705f436b417188f247320a6c5b3079216aa007c5bd001d04b64238a391fa104a69388d08824725e464e40a982f2048c0d5407789d2072c0e981ad083e136202cc5f307ee11544b44031876a0eca007c18309f6003c02c83350662366c2ad821501521a2c18686f306c60b8427480770d9204a48b2818f1fc600c4981809b080e21c2018c36302b200c2094c30d0de60d8c274818f03561e0c0a6803186c605541a380308153003c02c86f3030613ec274830d06a201dc3648e850152026c8e780ef01e647341ea902b26060414a5340a986660a9203bc5f309f5017692b8a2e80b3003c379818309f60c341af805901361bcc2f99165299901660c1830d09f61a2c00786f306ba0b8411b835f09d24c0c462819302461bcc2f9924903ea4d5c32894b10dd21b9c95989c508660fec2ea8cd1067d00c67038dc700ba38ba007c0310ab6085427d85f302e2060c274868b00b219643268551001e1ccc1a685c70622416c6258a01253a13cc7a1405989f617cc02c8861129501660c1830d09f605c4018847b00b201dc18684e9065e05d4054814d0a32075203bc183061a13ec02c82370062156c096812901364c0c03b81430bee18cc149820106b20c444278c4a84030a4c0aa847901e9050e98981431ff504b60c184fb006201641868237025a17cc05d809b0c2e01d403b93130287092c019412d82e21a4c4288183061a13ec018847b0b2a17dc2ad8c4b23a6357ca56852d0402141c5e888fe80b300c4345817109f617cc0c184e9061a156c17080a900b2171c094809b239e02649818179025904a6306859480b3085482d910500b22802054d2b3065e0d6202cc30d08f617cc28f91090a4e43fc23c8abd07ba165419694b1051e050ca554031825213ec2f9818309d20c3402c91650ab2154405482370062048c0d5817b084508de092947880b3016409484fb0ab605c40c1830d046e08c42fb860b057e0fcc27691d318950afe1fd85f3013611e4969405982e2364c34688530f6613ec2f9818309d20c341a3855b046e0fec118810d0862118411c845509b2469c0b38385057e27e43a0831e801f0c3432d94bd0ab2155c00787dd086a016498144358ab2155c32d85f309d232e400785d708691cce1fd938c8c671a4c42c870f148d16562f98ffb0bb20924873451f8be6147c92d8a3088f713a41fd823113520604448431f984625346068ef912a230a418f8c2687e717cc1fd82310b2a183421840a98aa2060c27d84230cb20fec12f94a502f602a404e81f4846f060c27486650d26214c3ff881307e627e42f290fb046d0fce349885310261ffc0c184e907e63c9c23d43f398de0fcc63a459589d20fec0bb84d888f7300c6058bfd12623002211c5e51a521cf21f9cc6b126231b215fc5e514be301c7938c72815313a405488c5020a529c505833e846f30846118c291262307a0b8c4fb046e060c2d086f909d20c342f9924922ce192c4c582bf0a22144c0b8809b08f64734a618fe90ec2529a0b8c87120e605c215fc5a1251e1ccc23988f0846f1654349885307e6204c3ff81830df213ec274830d0d1617cc9249167046e18cc27682bf08451656893868d10a6204c3ff81830df213ec274830d0d1617cc924875122ce13b411b842306221df2211c651061a268c78a84232592148a11bc6f9061a08dc3b082e0857f0c4415f929d187e1654623477da53a) (ReplayFast.packedGroup 6 0x42da082ca970cea04141c28e0f0cfd041654b801704162a44545867521a61a3442987ff238e045c87587d9151e249486a81048cff466c545460b93623cd21d3c67f074d10360dc840c89572504255420185b2226a054c5ed10c100fe18580a8807300e401f401381da004a0c0c181040105fe016817e8013182c004434f869e2a9229ec6670a791f0632987c08b471ab42d143ed8b6e0fb23dcc5e90f7117262a885c8936f284c08549a38dea140e7dc84b3111214e41ef850288fb0b6423e499d83e608e489e48918cc62242386c67727ce0c6c1058d130e191f3633488470f9a46bc1c2943d058d249e77e86a292270abc9be8a191966467422681bb242521c62e28778903b16ec3d0c68d10a621643c5870f0c2b44f40a3881c8a1b182434389990c29070e0da8927038511f637b835c88e719a42f4886486330c642f6820d0536099c33487a1032e0b1a18cc20d0bda4ce216ac29b1769036e08d8bc68143534c05083db29a602841e782d101b5083e18c8f9681b7083c28684df1226042a021c0db008500fe01f80471d9d09664ce818314ed083e12c850d0de2534c10782d50dd5083ea69847d0a1a0964438938b041e0d6437884df068b3f24170420fa9a60a1410742d588fa21c212cc50d05aa1bc426f80cf017a0334a69844f08e643bc22a834504b1251e2df89468e4f275416345778e4e15da4acc11b1f6924f625885029017202c631490782d224f244bc32f244913f683584fc901f2da45a8820d171d1ec66578bf08aff2394710414382862a4a255cc4f197109f6364865105fd01de1ce83950bea19b41859163040205f455187b10de246b4182882f00ee28ea072c67b09ee120c355866704360b8c4329077238606e4072880f088209f44ac84aa868b0d142bf86551a6d185630486150d0e225a0c9ca69002d027e0c9809e899717c426582d0912f15242f890f5120e1dfc44b45458cca17b403343a7874e15142c6432594460c92401c5f91641119614d8b6c8217042c4e189b71006268a085c89513760a6c4e185e5136e268c8ae8b5b02163c7c7a1410ba296216438788530ffe0a6c0858b57024e2d62085c5e50c6e0e142f2810b21f611945a949c38e8626ee4db89a305460b7472b8a9f232926de4d182dd19d60a8c2de87431cae16f45c789a98bd241924d1c2a31b46085447282dd20952686320900693331bcc99b43b58d8a1adc77d83b49327424c2c291208e9729fc4828a868e774624008472d9e56146238dc74b0fca1cea090c0fb0322048438d440d81c64b82021c40d0e5a010a0a7c14f240d26463328f7a931b37ec364498b8cd61bbc246496da3a217ec24a494d8d020c6c2fc92329297193411849478d0a1a823c4ca3b0f12374249ed4d70f3a2044921872b16761d02236c6690d5e179c55786b3248611b249ac3110dce18c62fb83490c611f3633387cc88db1e9c23646338cda18ca498c16721a124be11c8b37098d248635593ee8a130b64284491ba3a201ba405c80b1645244e2578d3c91f713dc90887e68ce7114c7944325864a32ea191c6731daa4e920b5c16b0645237e25c851891af313483b48d588463022464c21511ca38d2463c057042510ce079843291834acc1af4141861a19b43798140913712cc3b88fda9133074c51d454d8bea1534a1c87dc91231acc9e8868e910346e493142d38cfa0b4ca51884c90f7082c68948738cd243ea3fdc9051f9645623a1c73d175d1cce33d8b88859b3cbc1668f54860f2a8c1834105952e2a146798a80809b06c40d681050099164684c89ca846b08d400787fb1a0e364210bc1af042d14762f290aa8327064c2c842c9859248da1d9c4e10be626ea0c0c30b09c617cc1fd87331352060432786590a3a0eca129c15704a61dfa254c4830cf213dc3f382df24ca21d443b87ff101a471c254804710e60e9c3a14861841a3e1242ec6f90fa520fe1058970907717a48ac90b10416264a3e9c66d0fa5202e08d8cf0901319a495b454f8a9e45f23fdcd071b41010602088ec8fef2d6c14d8ba888f3199423c47d38bea455203ac5f100e91e0631591008efb138c61947718d7242ca3a8c86d0b651d3623092f48e7b0a6c5b0471594fe0a6c54346d7873a01ba321c6ab256245cc30d93e88c6717c47d34617841601ba306c6ad09de24aa2c8c5f50a9601bc1fd909c8ad317a45b2451b899a146a03ac54b00e914c693b83588a3f0e14168450b9cce398a283c4f709f714a47d6923688af115c22f414189d2050223dcb4b197a046c6bc44798cce19a464a447182ce244a21ac11b1799108e61e811b160104a62f68128883f19e4203c67b17a9097e332825e87f31aac88c42c5951629c41628a8087e72a241c58a8a8287050c53f43b58d6e1b141b140318be600c41fc8382874719943c0439f8bf241da19fc6650bca0972192c5b7197d0c7e41f881c85c71aaca5f42df9dba1f9a12ec67f0bf20972058c05301610b2691d856484bf190c31e863f136e15a212ec4f720ed08de6ae838b1afd07fe35c81fe834b39dc118810d04be3cb40e6878882f717cc73b83fb057d04a6355812882870834540412d87f6469c5059071003a02c2094c20d0cca04b2085c7d31101031e2f693ca815b17cc1fd91a708e210c432c825f1cee07340d2405d815a1a2c007814305c60a8c06385250be6)) (q (ReplayFast.packedGroup 6 0x2f3c37b806906ba01a40308117151604cc19686f702ca38a41b14133a2d61bdc7dd816080d301a4030811716e20abc54586c706122e6c18e8161134604cc1108bc680c30b7c08d806122d62a640818af085bf01848b58b7e80c301848b581051346040626f81ff0ee22b2c080406180c22dcc08d806105be2b92030c483022e17e40308b7709ee2a04932813302c1018603486f722da1a94337811b0232047403082df82060412030c2af15d217e424186ab0cce13dca2782df0a0e499443a846b00c221242a185470b8a23a2034c36b16d20e640348b8702362c641d0833f16390e861b5806916d22e1c08d8b19090629cc0628803022e058409989a309be49942808b1a80d30e641b586f722da0c341d085c519da203c03443a18c0e040c1cc836b15620cfc55a439996d20314677811b1642040c55b436ba2d631944df916b1572040e18686f708fa040c7158362867f13dc2fc84fb08d60cfc254426393b20d7a0edc663104e214c346889118b1075e2de908e83a327744f141bd8b7a2fca0bfcb5705362e92096c6b321461e9c32240dd8f2e2e72032cc17001e3062003c4f70d56001c4958007080611ac47d86010bfe149436580dd0a3241b425c81db03ae019408785211d1e07340e8831d1c2a06f4702406588b211747558e9f010e01941b5873881bb001c201846b11f618042ff85f909ee3af429281db03ae0374228844f1d4a3acc1b580871bf9037623f908d01e203b47368dc91bce017c06a924b0ea9001e2c985870a52063c27b800701ba190c43a886b0b4633fa06ec5f30d96149427083fb015a0ecc1cc86590b9239dc0bf8f9c800f077430d85c30d0a14a42f985510b0e063c17386ab01ba0fec003810d0e6204b42fb82390b5e0ef41dd87e70d424b4c43a86f701221e2c3b2908718561d0c13140dd8c36170c34285510b0e14240b4887f208e20542fb880d0b520e8406e45098cfe350c2848ad28cff19942f2837119b2142455945a3926619942f285a301ca35b2321c5930b0e1aac409876510fe367230dc5290b2613d45f9858709ee19ec30d864310ea21ac68086650bca168c5f0464389ea1aac409876510fe367a30dc0070bee457446b45938b0e14a427a857d0bf2513c19f88750f661ffc409887f0e2a35dc6b5818f0d960ecc5648653096a3c040ee8d3a8b0f14a453d852926ea156c27a8bf30bf2513c43a87b30ffe1c5427a8bcc8a5314a42c984f70d56161c30d864310d621d43b28d590a122b12321cce70a122ab230dc2e709ee19ec30d8cd32379186e35588750eca077469845298b26161c294861b03ba34ca30dc5c50ef22b1a294c59309ee19ec30d8529010a020c85c89e10a1222a230dc55b0cfd164e27a8a090c86161c5f98d4f0a5313dc33d86ab0b26208443a85290d9e186c43580e48b271ffc9ee919b0bc6164a321c4f51412356c821866506e203946a744f589ee1aac27a86428b0f1aac2fc944f067e21d443b87b30ffe21542c387151a9e17e419f944f10ea1ecc3ff87150cff19fc0ee8d2e8e2b120c2548f17093519fe6a588711585161e33d84f50d19157e0bc8587091a07d42f98e3f1f8e176a28fc6852915121e331846b28ce18d447044198cee0fce8d78855276a21ec3464319a35e4ea212ec3fb0e5a39da0a1c6ab104e21d442387ad12420a744894105820a2a4c12e8a890bd62a2c1f9814304bd0b160828a9304ba2a2454b85bd090e2a2a12ec10515260b1412e8a990d56106454886f50cd62a040828a930cca29fc0a185ed12e2211c54291af091a2494163425d88322a4437a866b15020414549825d0a3e29c212ec4191522028454786ad04ba2a1c540810506322a4a20cc4190abd0c6618c8a7e8abf097429288a7020a2a4c2f28a990d5609740828a930cca211c42591af0352157c542830b150e2a040828a930cca29fc0a1874b227a4f64160455f9502050c4b844198cd62a040828a930dde106428fc48d150a29fc0a1851e8833228412eca7f15020414549855f152e097454c867f150a2a0c15784bd08322a5233fca81020a2a4c106851f8bda25c212ec6ab0a3e29c40828a9315162a0c2f2825c8abf147c08281831525147e0828a9302620b1602e8a96820b0b1454b8193151a0b1454b86750d22214c3cf8105150a082c3cb8a80820b2a341628a970cea0414331869110aa147c54485e71e462a3c0508a990d56520228fca8d058a2a5c33a81050cda17d4272839704f2434c543819304161e8453f42c5820a0b1454c82e3895e518a162c2c5151245e408242c5820a1aac37a8a8d0bce2a2c3338827291a12bc43a8a95246e13b4280855f151d047e3569112820b04142e2810514f6047a12ecfbd1501047e1688385265e082c08f8a8315020abc162411f952243ac12e8105151a047c54c850711f62a542fb82d1077a4d7a08fca8b151a120c54890eb023e14a441087ff0a3e126208fc1050dde2a4412e8a8b0cce19b427684ef023e2a3c18885f10e922c2c54286af0e9509760828a8d05c64dd454a87150cfe2a44545866704b90b8e33f8a9115162a34333810521d621842df8a0505c62a62430ca9121d62a340828a950a0e1c56a318a988cff17a453f42e58bce18ea082ca8d152e19d45488a8b096e04149ba8397152a434c34688530ffe471c8ba8a99124a050417282a30e2a) (q (ReplayFast.packedGroup 6 0x8149dd85d10baa40740e48083010a172c0b788b92036404c29389ef0536259a102c1ef0082081411789d7010a020c80a81c90b96174445c90130692254c4e6828992fe17a43a9422f808207bc10286e3010a020c80f822f0822176a117c083010a15442ac89331106405c2c5946f20190816a1586830cd617544eb81d30a3622b20f7c04103de4e2c93781cb06750106377866b045e0e442548083010e021480c8289008210447b34041810e020c042901909521e1c1028731201e1824813903712661bbc341866b0106021c020869f2066161481c44a9845e020c043808513ae12a480c902d0b9a174c45c90210692243a254c22f0dde19ac1c8c19f03420e42117c6830cd6021c04080851ec63834117938b13ae1ca42e685d31c7508be37786830102021c0428f631c1a19ac3c388ad040a08bc7c389ad00824c647be8f33094e2472179c2f3132112860408f791ee63cc42538a2d147e13cc514447d8d9a11d452e84ef149908a6377822888eb27a451f831713a10a1e1438eb6877327343f8897e85e7490c4088083010e021470884c705e6277a1c8c4110d91068e7ad8f950b163dfa0cec2b3082245e4a4684af09ce1bd4a50830b077211d429c81a3033a07347f0839107be1a8450285230ca6134421841a389ce1bd425785390616523423e81a300963bb400d88450723057c1c88a8088fb24cc0418081010a3ce470687310baa3cdc7a6858b0b063d041e28f4a88b31b344b9829b13f50ee627388888767020404287b88743252433e90b887331ee42f491568723020404288a51126227c1b5c7f106b71edc19fc1a90f710ace1598939065b12bc00342dfa7b61caa164c7c327da1e32159c2b3059224e416c82df115e2a0404380830e56206c3dd88170fe636fc37b866b0102046c3f8889f111a12343df88a885bf22ec16cc4b5000d0b2652b82c9000d0ace1598938859312d445f42b3800e1bdc33582b308222c2c25a888c8567001c15982c9096a22ba164c0070106020408d87850eb620048e384b511690ace00384b51501083e4998081010a083c1648f531eae17542c08f5e841f24cc1598081010a3d942ea820e859302042c185851f06175456642b3810e02043a78f58850f1fd487b423392ae262c4a8422988224882112c6ad274108862ad82018d16042a0b2c5bd0306059410085eb0c6e0e2c8ca86ad04422ff4382811721aa30e2110c5eb0c6e0e2c3578b9a840301745ab8165a8fa16f4100409d89d217cc4b48437013a0592100c5ed232a1ab431a820104420174644422189823242100c5ed232a18d431b83850d26214c793818310b21c3c0078221040231dc2608c78840317b400782010d262164387818310a63c9c31b8385232a088431a943b228a0c442358c6913064354540830b1f2204941b042218302469c49b8c66840351f45bb41ff811a023c06080c31af5075e71f85b9060505ee359868f0f4e075c9da8a2282cb023c11241338bb629142ef4131a2fe0ac45d041298d721aec0d740db871615aa062cc4f060102b63568ffc800f001c16c8104809b445c02640698d5616b2030d2b3112d00c61c88030800f02b45b480ad22d62dfc37b916d0b8a02b454080690d4a19bc5b980c516f201a4030923710f21c3c2fc80ad000e1bdc8b685b50bca1e643178463052608041ad8b7706223e7c5b840c586122de40628b6a80c302b427684f700c22dda062c6ab0a861994159900310ea21242418b70815b01a400380ad070a04a406d813309da031405686f722da17145e984f70a022f940988bdc826701a4062923710ea1e7c09480071e6904a637b916d0b8a04a45c7413189be08ca094c6f700d203148b68b89015a17e435583850b6a1a9433785430bca159416488291056453440f884120fa422c317831109420a4c1dc835b06122e02080c5e719c1036e2b2934b10650316056838500d2001c37b916d22d617145ec8bf10aca20c440291c7179d02b637b916d0b8a02b45c780ad00d2001c4078412815b1bdc8b685c501b601a400380c522d604a42f287d50a4a1aac29680ad020104a65f886ab153e1f52080cbd9178208a45e740db80d2001c37b916d22d6171406d8beb02022f9206dc607055e036c355810115d62f24081ca9f0b59040635585e50fa9036e5f884bd16cd01a637b916d0b8a1bdc0348007018a45b48b58101042a040c6828dab0f620abc2f680da820716d40948bec820303145b140db9c4645fa034c069018a325a034c0c51946001c062916b0dee3184660806916ee3e7c188831d247e31ca034c6f71502140c8b5810080c31bdc8b6853905961b1c1ef902e800f01840628b7b00c203148b58131000e040c0bd400782ca04c4334806900c21bdc352866f018a04cc06d8bc71a9a13dc0818b390bce001c68e8f6d2385036e08d81330d560594098866900d20184062810301b62cc423585e7297d04ce098811722d6268c36384df03fe1dc45658133065a0a920b2c13100c21bdc062810302ca036c272850282cb45ac06280610262040c0bd852502c905ee5a6811b1af9036e06d8b4482cb01a437b86a50ca61954062916b09ee05eca19413180c20314143813100c20314143860700d245ac56b8ad51fee13dc87e906d220501a603080c51aca03140308ca302362cfc0818ad080c301845e1806122d6) (ReplayFast.packedGroup 6 0x7143c090bc838b187c6e74187830e07140ce419f839206743418b650d062e4c341868717e62bbc5f086f30c96195c15784bd17d22fbc2d380a706be43b4959818d179a0004483823d033d07263418aef0d0606745eb8be1039205a443f8815103646bc3dd87970e82082c472823900de29a484d41c98d0606745f0865703aa17a40e441d5983230f446a860a83931ab4334886510321e3c0b3819f86022e8206ec0dd16ed05ee331863b02f61abc638419d833a1bcc343864b06da01b410582150be248847d1864b0de6067c1b6866f034306840e4419f833e1baa0e4c6f30bee1bf20d1d195034318e450390f8833b1a0c98486f30d0e192c0ce8bf2833f17c450984c90d9106761b690cf05c22e4c5be8b65055e12f45f785f124422bbc87680a7179a06342d6800102b237920cdd3b510160b1a0c6c43516f90606105819282eb380c00b416188a64432043c30d065e05d444b81ab035a129484140858312061c00d81d6810711ac2f3806f265e0e142da83a903ce444a040c6670d6501fe2da90b080ef323c589809318110106344907320ba0752016c8f9005a240c03b88530cee1a342de807f005a01044818081010a1ee43c6841911f901fe8a58a3280b317cc1fb80590bb101de03b891900fe255c4a180870106204c39589630f661d6404087f10f0a25440c088ce80ff02040c6804080ef1e2c016804101020214201807700fe005c3dc896a80ff1e7c3c5820b00fe0204042888e80ef1fbc03b8918808300b402086770cea26d2020c02d00821a4203bc087010217ac76f404180ee010203fc07f129101de041802d001e214c40987b30eb2021c040807712d625240b080171286256c3f887850e562544467818112c50586429879f041601fe9da894280ef17a4016800f10a61e2c040808504ca082c0c9892c808325fc4d5802d00fe020c0438081010a254c02085e913e610643ad878d0f6a205413283b90416005c03789e50f0a1cac46e807713d901060408085059100b601682b3121d00b647c8081010a00b419f875c805b00b4041808112321e1447e402d919624e4159819d02c2248c01680411316066c3568083010e250c4c089870bde0b7a0cdc02d00822464334898b0d5a0b9c04180870e562064432819b0bce08ca0cdc5ef12290106494890f02c2248c9a88081010a01040cd8973133e19a41cc40418106021c4e48949008225da0cdc31b0106021c708926929a10586016830b0cd608a40168181121e05845e38a5d12ce26f43338c31053624820b0c16112e6250c4ab86ab0cd20a1a0b0c087010202140b085e90f721e443fa87bf141a26043348a5282c30204042833e808311cc40c8e10805b00b402080870102021419e8161033625444ef89a50636427c7ba829b217e09fc93d419b808205840418081010a066c4b989c906260d6c44e419b8082058404180851db61eec43e819b137a0ca44da419b8106021476d87bb10fa1edc0d483b312ce4fec4af4161810627344fd89ef1356217c3dd887d0da627a2016c083005a13b40b0819b139a26ac42f928310d5066e01684ed02c2066c0cf89088337020c04283a112a10636042878b0f7105860208160805b01040b08085005a0634020819b139a0cf44d2831b2141066e020818d010a066c04181a10cf642e414441a193d201040c6819b033f0c5c0cf419b810602144a98951074225ca0c6c041033606340d0896709ee257a0d0c041033606340d08b9d09ee27420d0c04103de01040cd818d09e6020c04282f10f6e1fcc0cf89ed07f63adc4f0419f8106021417887b7035202043dc418d8106020404289fb12e606344ef419b808211d449f84f703dd06361ad82f082c3020404289fb12e6277c1b5899e805b07242ea87310bae00b40c681610f8a24cc441909682c3067c2e7866b03421b242ea85d70d321a6c0b08104831b1754016818d01023e547c6862305463daa0c6c02d0bae173c2ea816f01023e54398907b1ed618847c980810f8a0f140d18932805b175c2e785d50e6207240208205033608bc0c6907b0059063602081ef02ee09149a88a7b0f8a24cc2fc8a4d05e6299a016c5d70baa1cc43e285d7068217540168231031a11f444184a0805b24cc98d85d706821cc4335808106a60934461802d0292220c2fc820f13f625cc4e483db0d2e0a6c16690c0845f066c10281c9054601040f783410a4e02047b484591eed066e2e781c9008219ac0cf81a102de1b2411781ee82c3066c9f08161009608c40c6422f8b9e175c2ea88b90e62149c1c88411045e508a208c6990d3a1a544b28933110613f21c8c4b516921a6c87e422f91260a6c45242058392020402081ef0baa08146f68deb045e118c1c884f712be1f444f4439193f61f444b9422f8baa02042938f8e840b01040f785cf0baa1cc4335819f034205bc3648527226a1a6434a913712ca24cc4418992839307242ea81c9010602042e785d7040a3d24822816f207a22e43119024840b0724102822f04fe109219dc41b1dd908be117816f010602047a68f4b0c423cea117c083010205bc7a3808301021a7c79e42058392175c2e78083010208147a290411172408c310903f010640ec34f90288393020c04281c9203a05bc80d82058082149c0f7c083010202144f78a5d173a259c1ad8eda8083020c042804103de))))) (q (q (q (ReplayFast.packedGroup 6 0x152c04a40398052067433680b30de6005c01c85f10a9642741bf8a6522fa42642004095805219b405980418bf6153c4b6919280731bcc014819d002e00e402083430662504405980ab231e0a92020c19d002e00e4379866d016617c42758a58807300a437983310dce5044a0d819d0cda0c24059868b0c66144c1a78a152332197415d85f110ae236c0a482790a560b82014c19d0de6195c0148017081a01041848331142a00e4460801b030d01060ce80290166025400f8041080102560ce8029002e194c05985f123a24a5c0994041833a00a400b80b30de61dfc0fc828b066617c41364039a52e3342014c6f3005206743e988cd0bea0504329868b007201042bd876104060b842984041872e067201cc4e50de60ccc19a86e11a7100a620d819d149617c4343866f0ca619b42ad80b30cc61bcc365819323a217ec105909d037e0fbc441840103e6100c1fb85f70c2210cc020814900521b242128421083a3bdc4cd868d03ae214c42c86ad0f3e1ffc409883501ba45045ea8bc302461214980872b007203ec18c88490b1e16340f88367065d00a60ce8687032617ec02081490166106c0df81f321e6194c8e8840108661b7c36e85f1213a220c206818b0d161b1c0588427012a057c1708028812b496407780f1086e15c404a40b1833a02cc20d8193037e07cc02090f30dbe474420080b1087603bc0ad83588163067434381930416106c05981bf03e61b7c32991d1080210cc337868d10a61e7c06e8859106a204c3ff86c70bf601040a490f30dba18442fb85f1213a100c44183ef149619b42ad86cb133600a40e48abd01ea014c01981e903ae45045ea8bc302464c0439580fb008e0c64102832e80530d6407980eb086e15c40144041833a02cc20d8687032606fc0f992b3084a02e432991d1080210cc36e86df081a17ec0c58a4b0d160d6402082e102a6052c0a880b0886716d470940b18be2194c3438193213a0fbc2fd818b041619bc365839703ae15bc058868d09ba214c3cf881301ba450457244258dbe35c220dc40d033a195c3798309066228540c985fb1182061a206c40d033a050400b820b0166104636581d70d5a068a206c19d0282005c2f8865301660dde2da90d30aee4a5c84d4123a38e16c409143538dd21184373426d8f821baa0d0c07b05c1067605986cb03ae1ab400780b79faa02da0c2c1d70d5a02da0bdc377215902ce0d080b3033a003c7ea817b0d22214c3cf8185101e4c3c27c8bc8830b1e5c8988cce82f73f5463886af016f2a7c45b40b38166068424e84e3061a145c28a80a10de609b41fd85f32492184414487df01a202ac04d843281670674379817b016602e405b81a1093902ce059895d0de637d447886eb0caa262483940b387fa02cc222417b8de606741a986e9066a02dc262820b0342003c0c2817a86a71bcc0c281a10caa39dc262819d0416003c0bdcd8b02f6189489885e719c9067619886f30612067437385f703421a2c0078fd51d5e0a4c54f8f1b0b3d06861a986f306620c242068017041617c420885b50b8238f40ce81a10dcd10461a98331081a005c2fd813504990d4e206801704160d4c34988530f3e10448ca86af067e2daa1a9c40d002e16d4869857306a5104687c8797183910361cb809e86a7344c10590d300b60e14379866d1616090c1a983090662133c0ce940486a73e945768e3d262e25bc89886af06a62e121dcc8b70b6243e21d9d3b50f2e331a1d0c11d24e90e662a58e031c26082c2da86148723122413240e3a6fa2864226831b055e1f3c3d3871306964ed48ce80e303760b621b6c30b27050d86185836086d716fc34286a286b745fc323840a859306e4137840d0ed20b221aac5e918190d4e2f388b686830854262433f912218d4320924083db152c32f9095123612520a1c66d03d900b60168142865f00b437d40e5805a0392194c02d1e050c9e01693f0863300b42a34317805a3b9a179c02d064d0bc601686fe85bf00b48f84295805a0a5216cc02d24250b5601692fa859b00b484242c9805a1cd200ac02d00290ace016879485131184371810e82bb057454b428785aa2d9a13fc5110f1109b64a5836c84cb490c4088169125e1d02130c46b0bd21f4442580830bee06a4105899c84ab211c18c808284a30b642e3424d861222c417f42459aba354c6a78f9f1aad08f62f683b084671b2c0eb422f8d06144c16582db0d3e249a114c0072061088e35889a0841f4ed480441d797c6075c0e28be083df0a6c41d41c597c607bc5ae8b7503ae0a8c085820f0b6a344c86991d11cc20b741cb826d15760712107cac10bd2083c00b820b23a2088c31a88908447005c10585e90d1a214c3c5826104721002107c18126ea281c11187a119b108161b3858c83df2f8c5ba81d717c607bc3a38be10452081411e8141041e17a40c0822f140e1e9c119423d80da082c1178a070f4e18e4119c3150d6508be3cb8a07199908165f08229061208147d9806d0416281c5c5420586622f8411486f3040a0504055829317b62eec8668486845316ec2868bde841f305457d8023023630e2102cae727562f120f7cbe117ba17947a1891083af2dd437781d728c6147c5ee8b8b17be0abc25e8b5c83cf001c0ebc4b5020901860308ed883ab075412a825b1c91075670e82511c3d07261aa82a2838b) (ReplayFast.packedGroup 6 0x132c1c281d7180e323458886ad038501860c184c5041600a43318cab180a31fc5878c8b0d5a335202ec0b10989011e5d38ca90931009e0818029008e0284013805d0d0e19bc08c801721f2082c09185bb0d1e1ab40308c7c82472f5478f8cac8233040c02380a1004e0174343866f144620e434786ad16e9040e341802716f90176013805d0d062df202ec047004e028434386830cde040c9a28325153e01743468cab10aa26ba081c66f0d0e00a40238027014229a4080c101190231f45fd85bb0d5a50da080c20b00c21ab445b85e9169d0186656881d1801009e03080470de20284343866f0c96009c080810302321234091820b14d1048e09090d30b760e145ea87c70f3e1ffc980820e824344c418a904f19e60d5208cc047014201840138103020219bc08c913124ea1a44105811b10a601bc59a87ff1f1104669b78745146d040e32580470202009c01480610de20284337805d0232360c6208cf51a821ab4157812102062cf2090c48d1a464e8489882570af10466325804701421bc40308027020201749d581190d5a349c2468b408233009c54f948082030404013804701421a0c9a2866f0d22215441c81228203009c00b80b18416025689886390c75009e04a80b10be2011c34180a11ade0184378802700de4cbc1c2839307aa0f443e0853509ce0402013c04701421b2c0eb8683016202542f886f10c96195c08c842f004e1b7c36e812106024d242139297033e3f8c02782dd02b90486023864b012a17c4217820b0d5a1a0c0588061268a066c8d781211da2345a090c64b0be210bc341890715dd009e023864b012a17c4217820b0de202840f98a13047204843758311004e082c341813302721e740cd4139a4861dd45d041338d06018432b8a15084e2bbc16e82a31b462562090c3ef008e192c04a85f1085e018434184ed03fa20548d7819a823317c437880a1023207cc17a91d104d904663638a4b0d0618447848a9682032bbc1048b9280c31a0c0308bcc81f70c2c217406180c203ec00b820b005217c40238ba7014219bc329837701e903ee0148061174e19bc32984330d1a214c42c878b0e1e060405540f58d1a214c42c878b0e1e02ae055861517f902ae503833f0bd23042030c683179a01840238a6d014219bc36580ab121a075a055c6870d060742030c05d1791011e343866f015600a40b28047178e2e9c348885310a21e7c40987a900c203ec6768d751ac63cd49da8045020203d46b584ef0f1e02b42448dc302421624a49410181561a0c023866f00c2059407d86871aea4d1434888530f3e059467693b5041613140c78d4b1e6a045c42a8bc70b76179c7918873020235aa07dc0ab008e0184337869110a61e7c07d801704164ed466f863a81f702ac01480470cde2e9c5e386530d9603d4219869110b6209442988130be2075c356943703ba2be461b93eb072e1cda030cb71008f02ac0b280290d0e19bc07d869110b21c3c023806114462ddc63f8c8b22460a6c602406181560594023866f0d061a44429879f10aa03ec9a280610bce21cc08c8cf9173a13e479181710e5e08ca08cc683268a02ac0b280fb008e01842f3866f044a02ac0b28047275619bc341869110a64d1407d80610bce21cc08c8d831a461cbc59e41198156059402393ab0cde1a0c3488853268a03ec03085e710e61ffc36591c7022e075c08c8101200a1cbc58f410190a21ea415782d7020104663438d2b0e5e25f2080c46b10b21c3c429879f0c5a05c48a290d518490186014866f0d0e1a4442887a910a61e7c6728d591406354469884f907423cd42418711276a05c408c81011aaa1cbc68a80610af204e42024101863202b2023c66f0d0602ac348885310261ffc07d8165268a194c2f880170416061c242930112f20e1402390d30316040453a81330296338a0c5c66f0d2221547918b6e830f19bc05580290d222164387885301f6061c5bb8b6f0bce14f41c290d3224611945a7418781f602ac00b820b0cde1a4442987ff030e126c08d82330cde1a44429879f22620b9458b872f0765040689881010c75061e00b820b26fe214a0b8c4c527522c7a09cc1392925052e3cf87ff09324db49da40fb815603d434193450cde1a4442a80fb153e048e4d7823281f719bc055869110a61ffc07a86cb01f60e1498081d681f703ec05580290be603d420181650cde194c869857b0d1a082c42987ff1026048c8e3919b008e08cc099c7d9228211a41f84123a1a61a3442c870f10a61e7c3c58123026644c466b4133a76a1854609412398f618545ff40fb815603d4343866f16ee1a44429879f0ffe36041c280fb21a6208c09140fb82ca36942dd80fa824717cc329864b0cae292c2bd820b01ba2ba4246948902e21b542ca40fb82ca33e454f90811b2d03d6329865504621b7473b40f18d5a13bc0578191043502ae3418b7d0d062fa404a80ab01621a0c9a2868317262efc059c5e704a902ae05586ad0d5e19043418bd717c22e843978aef02364472058c0ab012a1a0c0588b9317ae4f0408d8aef02820b746d184f081630254341934514d2082c5c993b50f4e15a435940ab8d062f3204ac0950d062fba04ac68317260abc341868717e612f45b240619a2a21cc6454039a7563322014c095007206745258141128a00a405986f300c102560ce8193033a)) (q (ReplayFast.packedGroup 6 0x19b4326864b0cd603cc1ed92bf00fa058a006c0d5020a003432482a4801b4acc151835101aa01c4326864b0ca21ad4327800d079a0f8477b85b306a6116c23084d501ea3b0a006c2a300e216d4149866d0c9a192c00685b30bee025405b8a9f2815025600680fb0245003606a800d05460d44038864b0d6a165c1e486e7012903ee336866b11ca193432585b30bee01c42da82930bca0d5c31740d585460414038866d0c9a192c35a866b05060a0414282510b66053495f86e7079a025205cc6bf0d6a12c449e853880e3041403880b901f603bc07980d507cd00de35f86c10d6a1af46e58de91d0a00dc0ac81971319043e2d788ea81ab0e1407580f301de19b4335809f189a23940588db51baa36b47138e2d179a23ac06a843d0afa1c5c3ed83ad075e122c86240fb8c9a1af4a6640b9817201c432686bd01f60a9c3368761093903ee336816517ca04441c2866d02ca03ec08c8bd281f7005c35f864d0d821ad435e83e707c6056c73d852729623a0407d810f05d60d749444119802e21a4336816508c6468427b8bf0822304643368165002e21a434888530ffe1ecc32886c10c9e1c44980849f1942364467a8d83022e046c59e81110eae1df4a718d22823319b40b28bc8817319b400b8071017602e405e80ef01e619241f3838510d2059434888530ffe2f243368711093e328408b811b13b62cf2038c0710cd619b408540718c9a1af4a5886bf0d6a01c42588f09059d01c6038864d0d7a52c4336864b0cd6046409088eb0782090c959821511ca21b42908e330a4e38b2086c6bf0d821ad4327835d03a6072c0868e80824719ac3368bee824301c405841198cd62fa2038c0710cda05945f24071868e04640908e8506a23a4c0dc8ec507960ef46e580711d35048633680171a5a127400b88690c9a193c0d280f51ac1046608c8165002e21a4336869110a619ac3308d2d1f861aac41393ab1a7e358a08cc0170d7e1b0435a86bd0c9e3a1476283c302b249cc4c6845d0e5a146426881911c31043626b80f482070e2c12f40fd8cd62efa07dc64d0d7a283a07ac66d0cd608d206cc66d0cd608542bf40b78cda005c0078d2d1a061ec45038cbc801b1934325800d0ea102c6336866b119102ae33588ea813f19b410a40958cda085475c8e7d1c5e390c6e38ec701c211041a8880f0f6200ec13d82f306423a42044c4e706d9020e8dd861d27cd01ae41386b310ea038a02bc6650d661e9c41388750f5619e42a1904926fa3cd47468a19124203f4302860309460b52023c90528b642c2016c66907ea00b2020c6690bce20fc041403981b2096c14f4017816200a42a58057002e01040c9820b0072011c7d2806a808f0254158843326d500e65b5913100722c52020c0410496005c01480270d16152c02b8299021a131410582dd0112011c04a8fa4808f3a1c0d140418052152c01385f1149619b402b804102ae027c99785770aea0e041058385154638f432f8def0902100434888530ffe011c24c843301e9010602b8e3d0be2292c2a5866d004e1b2c04f85770aea384c09a83850576197c6f784810082075a04fc54b02ea022610580290cda015c01385b50ae217ec349885300d61e7c04a82c1013e0ab40f6406b9f562db43d08b4e80af437400b8057068101763318a9f104d015e365890103ae1ab400b8183016d014e15c8e5c8083198c348885310aa1ffc24c8c2f135d008e274830b00ad007627485f302f2022c185855f04960bf40bd8032802f007418580290d16042c3368a4b002e123401181790082157c12582fb252e1532020c4e900ae1b5a011c0290d16042c185802302521b5a011c0290d16042c2a5838902e9005e014801d0d16042c525830b002e47442fd802309c605f48cc81af0065008e014801d0d16042c00b820b004e008c2da8410804717c4525854b0cda0c2c168932f0aee07ec73085fb252e417c182897b0c1e157c800401d8162008c2a585f1003a0fec84e8a68803b008c2a585f1004e017400b909d041600a433684e3008200748be81f903ee133426990f51c7a014c08b8089035a1aec01480950d220ee47d2806b0205022634582dd0546012c05189750172119c8528ef1012a2ddc7f88b6c80a706ac35d82770dd202e404440418bf6215c10982bd00a6197c26684d302523b8a011c68b0052042c2a5866d0232009c01185b51a26434c3bf888b1c261002011c69310a21ea442c870f10a61e2c42a80290cc61b2c0208ba70156075c4d7820b002e03ec2f48c1117fa19dc011857929260114139819480831a4c36581d710a61ffc980838500de009c336854b008104660138611016207cc123909882032ddc3ba8b9c81f70e6460f405d81421b2c0eb80fb0d5a017488588b680bb03ec35688b7153e179c2f4854b00ba16d47098b5680bb2a7c33685e301f600a402e80a1004e1a3442987ff26020e14037820b0a9e1644090810081f7017401486630cea19dca0e8e3d1826332c41e85e9053623da02ec6ad28f6017405b866d0be203ea081c02711e62e9a058c029040101760c180a100ba1b2c7ea818480c30284119405d80521bc402e87d3061e02840138193072e41bc14c920a802b4b5c00a405d898a082c01480a100ba018487c80b103b61ab431a8c7d0f423002058c54b0be2131410580a10cc61b2c2da90d30b76) (q (ReplayFast.packedGroup 6 0x29446d3831721c5004600683c707a63f8c7038ea31d863a5c253801108921c6a01dc013001a00ec03283dd1bf2004c01d80170bee0034001866d0d821ad433582590306054423d8a63241a438a032c013006e0034335806502b612da032c013006e005c2fb800300aa39a47618eb901ce10fc8538bc716ee046c4738b470592438a02acdf9007700340aa812a807300340018e691d723a5c1ec862b1d8900de00686bf0d6a14ec1ee8538802700340018e55006e3a1473e83dd002500de00683e11cf9004e3158e7a801b00340098003006e15f401c803b1b72392471c8a17036500ee3368215007500e604f8055007100ee009803b1b8a18ac02a8dca80770034009803b1c8218ac02a8e44807700dc032803b0afa27c48fc8717085501962be800d002636d470d8e2d055618ac3118e271c6a165c71b4055806e15f4336866b00aa16d4006801300062a7c0328db91c3e38e450b8173254a239433b87170b3e47e48f540658b6a15f431180651b6a386c71b82ab0b2e389a032c0e70cda19ac47280170f62213c8e9826f087e071c16c8db700760bc202ac00d0026000c6e28e4100ca399201cc0370afa003400980030c9a192c2d585af007201543158dc51c8201967168a17027e27c202ac66b0cda042c00186bf0d7a387c472849d0baa10b41de8e6880731934325800d006e16ac2fb80030afa004c3368dcb1cde3afc7228e350162285c4f88017249e1ec442791d3087e0b3201bc013000619b433585c711d639bc6d88ebf0c52081c058400d8026000c336866b043e00342e388eb028a39bc75f8037013e38d44728b6316c2188c19140378cda08540018e6f1c6a093c728400d80ca00dc009807d006e02540328013001a19ac336810b042a15f401c85f70b323afc75380b11c6a10f400b806d00761ec4201900b1e3a1fa201cc66b0cda042c1a382150afa193432585a907aa00e43118ec680733b047508e2d04e200ec21587170e3e1f6c3cd88a300723ab402a8dde801b19b404a821500ca15f400983e70b3200340388ea0801b00342be86231d5201cc74e409580ca00dc009859b0b4a3afc3118eca80fb372c6e285990c463732039c1130fca1c8421540718006285c7608e9508960e92032c003006e39bc2cd809f1c3e000c6dc803b0026399472d80e10afa01941ea8e5906fa044a032c0031cd100de00180371b72004c73285b50afa187c73885a51cb60f9c1f5806501c2000c0388e1f1d121c6439280731bb200ec29b80551cbd01ce38e87690cd60b84001815902a637cc6ff873f032e11ac1c340658006395401bc5b50afa004c01b86210c563b042d28ea107ce0194038c05b043101960018a170cda19ac716803b0a6e3ab402a8ddf04b633ac4724037802618ac6e240138026371c0098003006e39a202fc5b7037900de04f8037002638bc02f8eb10c423b1c2ea92b91c9d017e04f80131c5e00dc02f8e970ac2003406f80730e321f5c2da83e908a2008432686bd07de253c1b48de3071a0e3c0768403081211fc03280cb08bd019601086bf0d6a034429c8daf0cda19cc0b0850f1d22385c9ce83491fae102a02fc013006e027c1dd8dc700be01c4758405f800639a4717866d06e6015420b805f218e378c262806480e3004c6e380031cd2027c717803b07763a8c3b9857d00e101962da866d0c9619ac95c825b11aa2bdc90a8df080bf1afc33686c106e6431c0d84013878601f444283c300fa02ac14784550bee00dc010809f0d7e1b0435e805f10ce019405b80ed002605bc19d80d1003e01440bb90c880cb1afc36086b50d7a02545b390e300ca0c4413e40658cda19ac87192df001e019418e8c24812b19ac5b2405f8156115404a83c3006e008404f80030cda192c35a866b002e1ba408588e5068e37d470f8db51c4e387471980d301da09ac02f81bb08920acc05bc00303aa37646ea824f1bad02ae1e180370b6a19b4326864b0cd616a447540958a5e0f0c01b85b500e226e422986bf0c9e41b412e851880e301c401b407d806e16d4336864d0c9619ac087403781560f6c6e5809f079e00340018e6f1c6a10ac38b87db01be0f0c75380950cd601f429787eb096e1f7c7658aab1c8a0a3433980ed006e096c6f4407d87860f6c75383cf1d360d9c35f86c10d6a19ac35e8ec908920eb41d5857d094e38240e7814f131a01f422a8dc10522005c47189b3096e054c742407d839e15f432586510d6a01f4372828d1fc6051498e40ab813e19b43358ec51c5e0f142e3857d00063b146e38e691d460f4401d80df1d2e01cc1b387170fb647e41d6844b1d8e166472181eb23b90256001866d0d821ad4335835f021500360068dbd009236d203ec8d912a901c633680aa807b27644ff400d807a00ec7124003a19601c400186bd0c9a377444285da8007000c151810500e219b412840038546041403886bf0c9a192c360800d000603bc1e683df0b663f7430986c10d6a0d74144864d0c961944327810d1d02045426a80f48007003403882a3020a1afc33686c10d6a1af403e800301d640bc1ea8437093a0362001c07d020a003406a80b90d820a8c35a835d00e215f4001842908720edc81783d51b7639cc73d8a1d1ce9000e36086b506ba19343258163079205341448dbb1cf639d470080031d0101f636082a30d6a00341ae8071020a) (ReplayFast.packedGroup 6 0x3c0c64131801e04c20c9c00f17e5064600788e48317003c2b44189801e43b20c3c00f046d061600784228307003c9fb4181801e28820bdc00f219d05e60078c4c82ef003c6904175801e368a0b9c00f043905c600789a682d7003c4854165801e4f920b1c00f1b190576007899682b7003c52a4159801e359a0aac00f1a49054e0078ca482a3003c6a2414f801e33a20a6c00f1869052e0078c8e828f003c6a94145801e34d20a1c00f1aad04fe0078aee8273003c5994135801e320a099c00f18c504be0078c988257003c66e4129801e33c2091c00f17d104860078bf6823f003c61e4119801e312208ac00f1859044e0078c508223003c67d410f801e3522086c00f1b29041e0078da881ff003c6bf40fd801e347a07dc00f198503d60078c1881e7003c59540ef801e2e82073c00f177d038e0078c4281c3003c5eb40df801e3022067c00f16c902e60078b12816f003c5be4093801e2eca036c00f172501a60078bcc80ab483c01b403da76a1e5c3934017a76a1e5c6064011819e0152007c011002e2e5400781930416374a008c011236217a427a8b5a801f003c00b803d17e100a618581af0711004600780110052037c03480b716ee2f945c68b9d17d60c7420c87b510ee0bb40a38fb680d3004401480df07f202e40348b6913522d3a034c06917020384014806d219a024a070c02926ea0e5c3b08d9321a6249495a4069801e01a206fc011001e037c05c8069061200a4331885d00da433410580e101262dfc5a78adb0d5606d422194b304723f3c2da85f106220932049c20b01c24ee40718b6715e2024c2138fb1179d038e35580e315ba34445c340e38cc6106445940e196de2f0457086ab1a222eda05cc0110052003c33180b881bf0044014800f0cc602dc05ccb7717ca2d7c5c68beb0cee1aac1f98566816f003c3198069893a1d84549401180d202dc100854b0d160b74151801116d22d4456e829b0bd2395c5c3811b0e0a16d43e640118cc600445a784650bd202e2008c2a3002e00447f2870d179d004615780df16ce2b6418d811b0021037e157829b0bd21c3472b85ad15e101a605b8b6d17062d5456f82af0bd2005c5d38069176902de10080b716da2e0c0c9820b226102de100868b05ba0a8c05b8b510bd20a6c72b8f8a816f02dc5a784650bd2198c05cc01712422dfa05bc2a3031e198c20c8017016e2d9c14385e91cae211a05bc41910ee1f2c18d870d14324df4a0c829d052e11340dd88f50651027e18684e9013d02b605b8036801f003c11040a1852e03fa008c67100224ad2021d0d5006d00e601180b8803b002c578820909062f62005c4af22d6281400e82290072001c1e8822f07b2245c8bc800a807300741df8a04803b45ac01c801d140a45ac00386830dea147c02183c5045e245c476802f003e052409740438dea147c0038a050b8a00742da80a1006e0f942318477008617dc4eb83110d5a11e4042946b169e2d445b08b6316ae2d6c2a180ad155d021644a8b83175e2db4a348bb0808720e41f28463140a16d401b8479023d007650283cd140a0f7c00382a322d6001c16d86f51e32222436384e7059602840218511009645ac003822f0d06055459284dd0f12007404240438096281406f85250b8a4c3c8308f5120c6419c21e804281bf0b8c10a40d98142144c13f40d597aa2f4c5dc83a3178500760e980a103120cdc1b7400b8b8a001c1f289c1029224ec005400380060072069c00314c902e6001855e816f000c58540b18006201a055c00322b5027e0019248812b000c217407d80060d3203dc0031f4d01e6001848c80e7000c03c4071800622aa035c003020d0196001916280bb000c52c405780061b2202ac249095501362708036807b1f8c42986ab00b900e600382da806f00dc0f38039175500ee2e285f10ae900e65ba8b8b007208cc5f180138bca1aac334801280732e2c0eb8bdd06361aac3348037005a24142f180830416221c1a38c451582253201bc03717c200e45c58bab0cee2dd420c8877038a1c3495e937d01c618848544039821600de5f0800f16ea2d745ee85e917c200a45f18663116610645c540218bda23ba009c05700d50046161879d0f3e45343e487070da100060a18000801b1adc44289d2800700440108ec7000639a4006803707be004a01bc02100223b1c0018e690c423b12010c011001a19b43358021006e4f3c1ee88eb0022000c7658e6f0c463afa01bc3e1001900861e5800c8027188c75c40118cda08540088013001a1afc336866b0d7a00840ad83dd07ae445c21b88e5132a03f2010c0110cda19ac4728e2e8023005c2fb801109da00e401091d3007600dc45e403b802200e408b800d00f6004c0a8815b00061b0435a866b14c6286c13140218022004c00680030d821ad43358021034200f201cc0390026015401c80110026003400186c10d6a19ac0b5835f006e05440aa8a628073004c00683dd02b60f8401c8037025500e600186b50d7a1afc3608df31bee18ac4c64037801a1afc360804c8023004c00686bf0d8200ec008803702b6013201bc00d0d7e1b04026800d02aa37e2008c03b0d7e1b0408b81b100260034008815b222d004601d86bf0d82045c0d5818f006e005c2fb80030cda004401c8e691d863ae407381bb087e429c5e381e30ec61dac3fe846f0716)))) (q (q (ReplayFast.packedGroup 6 0x7d401980b106ea0162011c00303fe008a002c30b000607fc0d68051004a05bc00280e90032026c38480eb07de06ac08b802f0622041c437819501fe2f1c0ac846b047d00be18581ad02de0dcc1bc83e51f8a0d62002c30b00a6001405180bb05760272012c0030032237c00180251af60c2c0d5811700a206b400c802f013603b407580e900620c4401c8109037e041c0ca837506f601bc1f382170322036c8294039800600946bd82f7062205ec18581ad01220144029801903fe00e401f82c4807300cc0fa84310bb201cc0838383070a01b409180e70242213423587ed082900c61858003004a06b4028802f1af60c0415d823b00060064083830b060206b40758359057601440298783118e01bc0c89068805f000c0ff80a30176008e32e80311545006600181610046023c05a80bf0182030c00c81cb00f60baa011c30b02c2000c011807b00a6007c01781a3006b0144019402f8616058400f8053037a06d40d680510146523c3ee402382c2000c01181b3039606f423090da804b0c2c12483050606196c51e402382c2007c185805300a21f745518033060a0154796889880070c2c001817d02c2014c02b801f0046023c028815c804705840be830b039606f436d82a0803f06940d881bc8007009c00f816b02f205ec03280030db21b6c0f98a1304963f4c035400382820c2c2a5802529120c0417f8249049600bc02c857b01a2008c04d8002804b0ae4012802f872a0e743ee402585760504185854b0af6009417e8038804b0c2c2a5857b09d20c0c0d7806e803f1ab400f802f004a042c3569345003e00bc35987a707de196c2ef808d004e197403882b9055a02dc1cd93a6804b0fbc32d85df029a00940c9800f0a8623ac0cb40259d5e0c2ca0d82fd05760092017c02f1d5e0c2c04a80350472007c1f781650d5a05349a2884b0f5e1c3c04c8301009217dc36c85d300ca033403380f5012607bc05980de80931ab40c98a130bb2003c2a0810d0156017c03688ff0092037a055c11501ee04d204cc6ad268a0c2c4328819006a092ca4494bd02ca009c0b38fd3098613b437686e920e61ae4055809b0132000a055c03506160254013824b1fa60594356934510ca20640b384c309da1bb42e985f70472053406680ab01eb04640f7815081574d1435688651032059c3c780e080cf03d40a78110806b007c1f781650d5a05340c9830b012a4d140ab85df0bba334417f8305001e150436c8167021a01e442588650f5e1c3c40c81810156130a017c2a329120c2c01380950de60cc40e79410804b0b8401281a7024a01ba00fc01f02ca1ab40a6830b012a4d14013806710961acc43287af09da1c3c3d388192822131c0b3805306060c14a3782ad0cb600d42ed860f0db20194384802f01be2ddc09a814b04c20602017c193005e003c2a1810d015723fc02f812a805f0dcc9d3401f82ca1ab41859345004e019c43284ed103250442638167015600bc00f810b00df092c04689fd071201ba055d34502ca0c2c03384ed0d5a219440c84c702ce009c04680ab05ee2a8c37486b900a102ae9a281650616025403384ed0d5a219440c84c702ce01ac013941110961c3c3d7814d0326522418080ab00ca488c50985d9001e1504086805f02563fb409a405f801e064c02f806d1fda037a02fc05f0a4e4512086c11916ee03de10681a081570c2c04a81650d5a4d144328819098e059c180948900ce13b403581c1004e5044125808d047205340c782e701561ae437285f70ba60334086803301ee05b48ff817301c213bc27f815b02320a5441d417382a245045d4410d8d5a4d14425870f0aee16d40b9810d031905ce0b99112821b4d1485840cd8d5a1ebc0c9800f030223fc03640ab80ae488c4db406b804e0534185824b049202342ea85d70dda1b9419c82f70d7202ac0e88709021a033403581af0e16393403785c707cd07461fb91ad01a101ae8c2806b035505360ce814d021505761b080330db601520a6c9cb049217046d98554816702cc0a6414f825609840a740498d5a064c340815d001e45741928a411c8e06842a290b1056e0ad41b48049088e077c0ec85fd05bd073e1a981e4839b25840c941cb82fa058401b418d82a208b40a240cd819a02f406184568307064c0078007016e060c209404b804e1b9a00dc177021e05c448240078036012c003815f831a04fa003c4b3000d012e492801b865a006c02587e082930c3427386f905c2072200dc11700360cb4025c4b10589006ea618ff509ce001c18681ab039a11dc0258eed003605240af82c483930d8c02b80eb076904b6332812c815302a479f93b682c72e442db8b8e821b113c384410782c6041c277810c838f01340da8036838b0ba453580d381a61c220e1c4b90a4506fe25c8494806f136401b41bd89b600da0dac3fb006d06ce1fe803683630ffc01b417d82fa00da0d2c491006d068e249803682c3138c01b40c589be00da05dc3090189004605d80108077152c01d408b811605820d0c6650a3900c62ab8030833f1abc2b641818326003c0c083ec81b701a40c8800f0716062c33285c70b6a05d406d882d033e03bc0ce88b30241067e007818b0d5e460a0cec6090d0e26620cdcb87172a03945c6401d979e2e5400e8b7e832f06447e8400f801e2fba03bc00f00ed06560078244831b) (ReplayFast.packedGroup 6 0x2fd45e7801317e200445e0838b01522e52009c01300020fe401d85f1070a022400e4013800200445e08b950b8a179c997820b275e2dfa008cb7f172a2f3c0088001000e2dfc33486f500f22d9c14385e9000e2e545da89c717450046578811b09f21e9440291c717b1003e0078007174e07745e3400f8002002c5e78b71170e003c0008007174e2f241b58bcb1fca2532007c007174e004c5c3400996a608345cf400783ce0002002c0010b8a0b4473083850ab9000e06591c4800302dc03480e1000a048c00380010be6003c37980030316002402e804d01e204fa004c0110006002400f40078906000c0c580211f4204fa002c027001e001c008818b000a018407e81550d5a086a013c1210d56003c003818b0faa01b2008c0030d5e062c15880108007003c00180010de6027a001c0030056048400780070cd2062c034812301de009c070402b82ee062c09840198cd21acc3d38797275e0062007c02b001e04fa015c0b700d2062c011c11b06b6046c31f8641225100660dc884b035220248ac8267023a09d406b809706561ef4391400f800602dc0c58019001e03fc5d3802d0251006e0da85f3038e06f432c82be801f062c05b80ef003201b40b8800f0cd200b400d8112801f19a4095810f022a19f400781450cfa00c401f8862801f1abc33480811e9e218c3dd87f30bee17e43ba8193047215440f985e1001e0fbc1c5840f018d006607780b70316008c5d381290626047c14d859d27fa08e400781f30bee0062011c09301de00ac24280b7031601b400085f30cd21abc35987a70f5e490c41387c906264ebc8a18f350142241402282391bb6272c011402b816e19a40c580ef0d5e1acc3d387af248601b4189819f275e450c79a9169005649fc12040318cfa1abc3d78863248617dc17682391e19009e1b880e480431aac090401f826e03ba002c00109ca1bc402e819d0bea060a000c0b702f600c4874815f01ce007c0028031000205ec9a2830d01c2009c37980690d5e1ebc921848308161834495811702c213b40d584710dd1007e002817b268a000401886af108e200407086f3029604bc3068127015a17c4007400581ce00140009345003e18340ac401f806600c4357934502f6000405b82b122fe0014235884b0e1e009c020800f0042007c35b86c30d8a24d42368184806700c4357934502f6000442391af016e1e5c020800f041a0452002c031016e05ec3578001268a211c4008005174e2ea435781270082003a002c031016e0ac40bd86af000a00460af917e800b0004018817b0d5e4d1443288251b1205ec002800108d600c405b82b10d5e4d143d7924310961c3c3f9802722fe045c0088167095a0c4431886ec802300dc1f787f90f7d00060088001024600c400392630f3a1e943af8033030618cc0308031009204fc01c82650912038a024c1390722051a01cc00700c2066409f4033800e018417386870c120ba441e85510622220411c80d30bc10006379803105ce2ddc030800103061a1c304883d149e0c440a984ed0266071424485630d861b140b38169017206b4028814903921e0c7724001800e18cc03b8000802300c40bd801101be04d414d82a305ba04cc72989c68023048c049817b0216033c33480310d5e25c410580e7265e004403f4001804e152c2f880a7000100c607780e702f600c475792c90006029405b818900da00cc3568061024642342358de08063000c151803902f60b7472b8e530d661e9c05b803100d900e61498eaf02e9007e356838b003e0ea453c8192802300442fb82e703e61bc4025802708ce036437240118bee07cc11c840302f601843198c9f027d000e00885f1000500ce9a286b30f4e00c60af8f348033089c43d8364801303cc08d80fc800b01a4273816100124d1400281230d5a09a2004c4e901cd001600284e702c213a4004814309de051a004c5e70d7213b401386e906224d1427381610d86000c35686b30f4e1ebc921800909de054408080dd0232093c8b4400982a62ea4071829b04550016273810702c1000e06785e9006201ec00c84e9000a000c004806902ce041c0574019800600c403d800900d20044090812301ce11ac00c40318126033c2f4806d02ea01a4333892100060482017c29b0f9e1e4c01c401f87160fb2008c10b0022003c067801f0be6002403c86f3020e17b4274800502ce02bc034401f819e003c05b820d0bda039c08180688023042c01985f30092007c273830b0d961adc0438183004a1544008865705723f34017928f0e9a070a017c4e7061614bc01782f900a200c2017c4e7068a0782008c0330092139c0c185510d6e1b2c00f80870b4200bc008805313664a3a029c1c31ff2118496485e105f63c52012c0250a710126024810b033a060a024c0fb001e033c10680330be617b400f86ad030e04b201fc5f9032500e698f913c806b0a6c3fd403380f6042a017c01f005e003a018c4e7118a3bb4947402f86160c0418880cf0bda19949ca80e0803f139c185817d0012007c029802f297a0c142e781bd03460bbc0198125047500be185817d00a6139c00f865d057606f40478034804b14fc0e1402391fe064a00cc4f3237e13ec1c281cc801305f400c40058616014c00c8005017a01445088023060201f4004800303fe237c0838689004a00fc25b9102804b)) (q (ReplayFast.packedGroup 6 0x17c402f4031803a004a017c02f002500a60128013003200a4017c6b1003900a602e80230025009600088d30032001c01c801f004a2d3c5af93b50f4e46bc0ee8ad9005e43344d786b312e205847188b5302fa00a2017c00700060064469801f004a00045af8b4f03ba2b6401793b50f3a490c03c8b5312e2450c54f86290472152c3b383ef036a392c5ad402f969e4ed43d288250f461c3c0008b5f293202345a9807916ad009601c85b50049006600380390b6a007c00c88d300c22d44012d445008d006600286ab000e16d400c805d16b217a44698b71104e1acc11e88410f2618545e44019800a001c33386ab0b6a01845b48b51003242c402880708043012c5c8401b80962dea00ccc93171d005e01d800780921aac00d820b0032005c00385e916a20124355801b0416008400c40178032012400d820b0d56005c010c027003b19a4019813b2769005e00b830b003219a4024801b04161aac030821516a217c42f488b10069001e00786690d6620243d393b5000d005e017801d0032012400d820b0d56041405682150bf6445401080310bd2005c3ce8025229a01942a48577042607dc2a985f728e61b42018c6690d6625c43d393b5002e241401840218cd21aac2f186b7104e21d4010806d014500be0448048804b1e748a6804920fa02b402a8025080e1b42012c0490d56006433487a70d66186430e801f2185008683e841f17aa02848de401d8036082c0108019003a00f43d38067042a01bc3e9866900921aac86686b2803b02b408280210032006c04d806523a2007494b85fb042a19bc3298655009201dc012802f1ff2094a017c077108a13b404784e7003a082c01781bd022e25d4163898f0f3a453475a905e804b006c08284e7013601948e8801d252e08540358067015a00940658074805f023c273806b00ce032425f8a608043008400d8105042a026c03291d1003a4a5c05680911b8207ca010c01b020a026c03291d1003a4a5c1099115042a194c03580671c7e0c1c4c286c50d8e3f8c21384bf0ae90076027805b0039006600c80490d5600ba00dc0490d5600dc00d80430cca16dc2f28021007e2da433e8f0e807f006c0218037009219942db85e50042156c3558765005a21d400687330da10086030803f0cfa01ec02080212385010e99780530086012400d80370d5611e40b18bed20fa2534026887480a7010c024801b0d56014c23c890516c1014e03292670d6e01f2021d32f00bd006e024805300d200dc00c8049020a017435585b70bca0224030806d007e0abc04f807b0b5a010402c89910faa204408b801b1262010a034c03700920414056831b00d2156c0b18065013617940cd8b8880d30124029d32f00a5006600c804880a7017c18d8b8e806f0124029801f00d24cbc3558037063600ba01bc087006e026482a406980d24cbc54f40698cd2014c02488b3005a46bc9da932f010d014e02486ab265e007c4079055012a17941d88b68809302b4002402f91a63ebc009402189ee0082006c00d00c21b2c407801f042a01540498b5105364132006c6ab001a012462f880f182e33b42f48d11163e0c2c04087a7281a00ba006c5f700e2019403485b500fa003402940718bf22e42034cb690bca1aac40783b080a717e42fb8b910aa202a2001c069000500e601c8002809b189c413401d80d6290a00dc6b9194d000e001806d0209001e5138b688007000c039803b000e11e423b88390b6a118c05786ab2226007c00d800708c602bc35585f90022394c77a85e911a100465b1829b007d001e00d80af000601cc2da803b003a001c20f86ab01aa00440268b6328da2e42026ca9f08f20e7a008c06709da140400840038006006e0258070800701fc04191031e5a000c0428053292201fc796800311be41b4045804d0035020e03f808317aa028600284f717cd020e052807f010642dc05780a709ee0282057c07f00090296883807f0bf20012042c0031e0d002e02e8b87173602944e3400180160002003c0070109011e0238000815b0004003891e8157088c00040a98f8a0002053c0070fed02960038fe48147251c00040a1800e510a04fc51f00010276003817e8137249c0004099800e119204bc98b0001025600387428127001c7df4091800e20ba047c917000102366cc80008113001c9544087800e2252041c0070a6501fe8b5800080fb0004003944c80f7523400040779f320002039c6a9000101c6353800080df001c187406d896a0002035c4b3000101a634d800080cf1bd400040658d0a0002030c0071705017e0038bae80bb001c5d34059800e2b7a02ac0070679014e00382a880a316fc000404b8b860002024c00719b501060038bac807f001c5d8403b8b8a000201cc69f000100de0038bfa8067001c5aa4031800e3312015c007172d009e0418cb2801f003c5714021800e2ea200fc0070545007600086f51e3100665b4831b0027001c5b64011818a14d2002cbcf17b22dfc002811b27822e52002cbd9000a041400084b5000e08543d8828705464142002c00709062bc40098bb516fe19a40028b67050e0a8c2f481050022431448283850c2e0062008c6ad07f2395c735830b02fa1e0a002c011000a2faa009cb7f0cd200445f5801315e213a40b08bc10c1a2f62009c00700222fac0ee8bb4802300045bf8b67291a) (q (ReplayFast.packedGroup 4 0x25c005400191a6003400a80010006001c00b80111fe600ec5e44011803e001c01c85b5009600ec00d9445000e00ec0258b57003211ac1e880108037011c5b08b5707462d8a00cc01f000e00e47358e99013a0e2c39e4011803e001c01c85b50a160274008873d1d760e8a00bc003000e00ec500401580060054003400d8006001c00680158076021a006c0050006001c2da8015002e00345c78051172219e42fc831f16a1003600288d30ab6179400688630cf2008200bc0050d56234c2da8349002e00345c785e51085005e00286ab0b6a01445c885f921622d4200ac00511a60c6c15786ab0b6a241401685e5002e005400c8703233a187424740198bca0c6c0f580190c3a47ac1a587770f921dbc3cf8211008a3cd200cc1bb063619f4368940710ea21dc19389f10f3e1eb4282877b1e6a1cec7464015863617e4986907d00c607ac43a88770f3e1eb441b8f351d1a011407c8211002a1db41d38a5a802f179418d82af246a213416984bb0c3a21d443b806303d606dc3cf88371e6a011407c8211002a1db490491f9027a0e9c4f540038032000c002801d004e00640018005003a0c6c003801716f21c0400d401d8026000c00286ab003a0062001c019000e000c01c8025002600a402c802f12e200ac18580310d5a18f40b080ab00ae) (ReplayFast.packedGroup 2 0x8b4f0002004c46980070bd2026400f8003000a24845b440038132004c46980390b6a39ac02340018002001c01d8a9e8003005400688d30006001c2da80010016012c01d880f001e1abc004809700464c3a007c0470f5e1f545b18b611c8e125c47f400b801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33276 : (runProg 6 (evenMask 217) (s33276,get4 s33276 0) p33276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h20 h28 h30 h44 h46 h56 h64 h80 h84 h86 h90 h91 h100 h106 h107 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33276 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7281,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4524,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,(R (R Z5200 u86 86) u90 90),Z1919,Z1919⟩,⟨(R u56 Z2834 56),(R Z6194 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3903 u20 20) u84 84),Z7602,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z4752 u12 12) u20 20) u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5347 u90 90),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z6558 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7762 u28 28),(R u1 Z405 1)⟩,⟨(R Z1496 u125 125),(R Z4935 u86 86),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2413,(R Z5497 u91 91),Z2413,Z2413⟩,⟨Z3321,Z6869,Z3321,Z3321⟩⟩,⟨⟨Z641,(R Z4271 u90 90),Z641,Z641⟩,⟨(R u65 Z1704 65),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z5789 u107 107),Z2619,Z2619⟩,⟨Z3519,Z7020,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3759,Z7347,(R u65 Z24 65)⟩,⟨Z932,(R Z4584 u106 106),Z932,Z932⟩,⟨Z1959,(R Z5227 u86 86),Z1959,Z1959⟩,⟨(R u56 Z2885 56),(R Z6362 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z295,(R Z3996 u12 12),Z7657,Z295⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z4793 u12 12) u90 90),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2200,(R (R Z5384 u90 90) u107 107),Z2200,Z2200⟩,⟨Z3118,Z6634,Z3118,Z3118⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4158 u20 20) u84 84),Z7826,(R Z462 u12 12)⟩,⟨Z1572,(R Z4961 u91 91),Z1572,Z1572⟩,⟨(R Z2452 u107 107),(R Z5550 u106 106),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3359,Z6895,Z3359,Z3359⟩⟩,⟨⟨Z687,(R Z4312 u90 90),Z687,Z687⟩,⟨Z1765,(R (R Z5113 u20 20) u84 84),Z1765,Z1765⟩,⟨Z2656,Z5827,Z2656,Z2656⟩,⟨Z3566,(R Z7064 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,Z7391,(R u1 Z41 1)⟩,⟨(R Z1046 u53 53),(R Z4620 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1987 7),(R (R Z5279 u86 86) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),Z6430,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4027 u12 12),(R Z7701 u44 44),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4837 u12 12),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2316 u46 46),(R Z5411 u90 90),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3206 126),Z6686,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4188 u20 20) u84 84),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1603,Z5030,Z1603,Z1603⟩,⟨Z2507,(R Z5619 u107 107),Z2507,Z2507⟩,⟨Z3422,Z6925,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),(R Z4348 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1848 100),(R (R Z5147 u20 20) u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2695 100),Z6006,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3609,Z7149,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R Z7542 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),Z4686,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),(R (R Z5322 u90 90) u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2965,Z6511,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z341 7),(R Z4086 u107 107),(R (R Z7737 u28 28) u44 44),(R u7 Z341 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z4910 u20 20) u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2382 126),(R (R Z5455 u91 91) u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3256,Z6811,Z3256,Z3256⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4220 u86 86) u107 107),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1657 u80 80),(R (R (R Z5067 u20 20) u84 84) u86 86),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2576,(R (R Z5754 u106 106) u107 107),Z2576,Z2576⟩,⟨Z3458,Z6975,Z3458,Z3458⟩⟩,⟨⟨(R u16 (R Z779 u12 12) 16),Z4427,(R u16 (R Z779 u12 12) 16),(R u16 (R Z779 u12 12) 16)⟩,⟨(R u100 Z1864 100),(R (R Z5170 u20 20) u84 84),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6083,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3647,Z7232,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,Z7309,(R u1 Z12 1)⟩,⟨Z859,Z4547,Z859,Z859⟩,⟨Z1930,(R (R Z5206 u86 86) u90 90),Z1930,Z1930⟩,⟨(R u117 Z2862 117),Z6226,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3967,Z7618,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z4757 u12 12) u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5365 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6577,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4135 u20 20) u84 84),(R Z7766 u28 28),(R u65 Z422 65)⟩,⟨(R u126 Z1530 126),(R Z4939 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2427,Z5510,Z2427,Z2427⟩,⟨Z3326,(R Z6878 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z649,(R (R Z4276 u90 90) u106 106),Z649,Z649⟩,⟨Z1720,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1720,Z1720⟩,⟨Z2629,(R Z5796 u107 107),Z2629,Z2629⟩,⟨Z3527,Z7025,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R Z7357 u28 28),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R Z4591 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1966,(R Z5234 u86 86),Z1966,Z1966⟩,⟨(R u56 Z2894 56),Z6377,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4007 u12 12),(R Z7674 u44 44),(R u7 Z305 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4799 u12 12) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2210 u44 44),(R Z5390 u90 90),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3123,Z6650,Z3123,Z3123⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4163 u20 20) u84 84),(R Z7833 u44 44),(R Z488 u106 106)⟩,⟨Z1578,Z4972,Z1578,Z1578⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5565,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3376,Z6899,Z3376,Z3376⟩⟩,⟨⟨(R Z700 u80 80),(R Z4318 u91 91),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1782,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1782,Z1782⟩,⟨Z2660,Z5852,Z2660,Z2660⟩,⟨Z3572,Z7090,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,Z7506,(R u1 Z45 1)⟩,⟨(R u117 Z1064 117),Z4644,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1995 7),(R Z5296 u86 86),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),Z6450,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4050 u20 20) u84 84),(R Z7714 u44 44),(R u71 Z329 71)⟩,⟨Z1353,(R (R Z4862 u12 12) u106 106),Z1353,Z1353⟩,⟨Z2323,(R (R Z5421 u91 91) u106 106),Z2323,Z2323⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6702,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4195 u86 86) u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u16 Z1614 16),Z5042,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2535 121),Z5652,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3428,Z6929,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),(R Z4367 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1852 100),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u117 Z2746 117),Z6017,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3615,(R Z7159 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R Z7561 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,Z4702,Z1129,Z1129⟩,⟨(R u56 Z2038 56),(R Z5329 u90 90),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6518 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4099,(R Z7742 u28 28),(R u71 Z361 71)⟩,⟨Z1461,(R (R Z4914 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u126 Z2394 126),(R Z5462 u91 91),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R Z3260 u125 125),Z6833,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z609,(R Z4228 u86 86),Z609,Z609⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2585,(R Z5761 u106 106),Z2585,Z2585⟩,⟨Z3472,Z6987,Z3472,Z3472⟩⟩,⟨⟨Z811,(R Z4435 u107 107),Z811,Z811⟩,⟨(R u100 Z1868 100),(R (R Z5176 u20 20) u84 84),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6094,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3665,(R Z7251 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,Z7329,(R u1 Z16 1)⟩,⟨(R Z887 u20 20),(R (R Z4556 u106 106) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1948 u46 46),(R (R (R Z5212 u86 86) u91 91) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2866 117),Z6270,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z247,(R (R (R Z3978 u12 12) u20 20) u84 84),Z7622,Z247⟩,⟨(R u71 Z1175 71),(R (R (R Z4761 u12 12) u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R (R Z5374 u90 90) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6586 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4140 u20 20) u84 84),(R Z7778 u44 44),(R u65 Z430 65)⟩,⟨Z1553,(R Z4947 u90 90),Z1553,Z1553⟩,⟨Z2435,Z5519,Z2435,Z2435⟩,⟨Z3337,Z6887,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z653 16),(R Z4283 u90 90),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u100 Z1739 100),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2640,(R Z5806 u107 107),Z2640,Z2640⟩,⟨Z3533,(R Z7032 u44 44),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,Z7371,(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z4598 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1973,(R Z5261 u86 86),Z1973,Z1973⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6387 u44 44),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4012 u12 12) u106 106),(R Z7688 u28 28),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z4804 u12 12) u91 91) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2286 100),(R Z5396 u90 90),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u62 Z3181 62),(R Z6658 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4170 u20 20) u84 84),(R Z7843 u44 44),(R (R Z492 u90 90) u106 106)⟩,⟨Z1583,Z5007,Z1583,Z1583⟩,⟨Z2486,Z5602,Z2486,Z2486⟩,⟨Z3384,Z6908,Z3384,Z3384⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4332 u91 91) u106 106),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1791,(R (R Z5122 u20 20) u84 84),Z1791,Z1791⟩,⟨Z2664,Z5947,Z2664,Z2664⟩,⟨Z3589,Z7112,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R Z7518 u44 44),(R u65 Z66 65)⟩,⟨Z1079,Z4649,Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R Z5312 u86 86),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),Z6486,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4056 u86 86),Z7722,(R u71 Z333 71)⟩,⟨Z1361,(R (R Z4871 u12 12) u107 107),Z1361,Z1361⟩,⟨Z2336,(R Z5429 u91 91),Z2336,Z2336⟩,⟨(R Z3233 u64 64),Z6725,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z580,(R Z4199 u86 86),Z580,Z580⟩,⟨Z1637,(R (R (R (R Z5058 u20 20) u84 84) u86 86) u91 91),Z1637,Z1637⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5719 u107 107),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3445,(R Z6955 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),(R Z4387 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1856 100),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u117 Z2757 117),Z6030,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3620,(R Z7168 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3880,(R Z7590 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1139 7),(R (R (R Z4733 u12 12) u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2057 100),(R Z5334 u90 90),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3019 57),Z6530,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4118,(R Z7752 u28 28),(R u71 Z367 71)⟩,⟨(R Z1471 u30 30),(R (R Z4920 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2403,(R (R Z5471 u91 91) u106 106),Z2403,Z2403⟩,⟨(R u126 Z3293 126),(R Z6845 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z623,(R Z4248 u86 86),Z623,Z623⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z5767 u106 106),Z2602,Z2602⟩,⟨Z3491,Z7001,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z825 1),Z4446,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1894 u53 53),(R (R Z5182 u20 20) u84 84),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6122,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3674,Z7259,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,Z7337,(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4567 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1952,(R (R Z5220 u86 86) u91 91),Z1952,Z1952⟩,⟨(R u56 Z2879 56),Z6286,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z286,(R (R Z3988 u12 12) u90 90),Z7631,Z286⟩,⟨Z1196,(R (R (R Z4767 u12 12) u20 20) u84 84),Z1196,Z1196⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5380 u90 90) u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3114,(R Z6615 u44 44),Z3114,Z3114⟩⟩,⟨⟨Z450,(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7791 u44 44),Z450⟩,⟨Z1558,(R (R Z4957 u91 91) u107 107),Z1558,Z1558⟩,⟨(R Z2448 u107 107),(R Z5543 u106 106),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3352,(R Z6891 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4306 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1751 100),(R (R Z5104 u20 20) u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2646,Z5818,Z2646,Z2646⟩,⟨Z3547,Z7047,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,Z7386,(R u1 Z37 1)⟩,⟨Z1023,(R Z4604 u107 107),Z1023,Z1023⟩,⟨Z1977,(R (R Z5269 u86 86) u106 106),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6406,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4018 u12 12),(R Z7694 u28 28),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),(R (R Z4812 u12 12) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z5403 u90 90),Z2295,Z2295⟩,⟨(R u126 Z3202 126),(R Z6674 u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z512,(R (R Z4183 u20 20) u84 84),(R Z7851 u44 44),Z512⟩,⟨Z1595,(R Z5016 u106 106),Z1595,Z1595⟩,⟨(R Z2503 u80 80),(R Z5609 u106 106),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3390,Z6920,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4338 u91 91),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1817 u107 107),(R (R (R Z5139 u20 20) u84 84) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2668,Z5986,Z2668,Z2668⟩,⟨Z3595,(R Z7131 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R (R Z7527 u28 28) u44 44),(R u65 Z70 65)⟩,⟨Z1086,Z4668,Z1086,Z1086⟩,⟨(R u71 Z2018 71),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6502,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4068,(R Z7729 u44 44),(R u7 Z337 7)⟩,⟨Z1439,(R (R (R Z4904 u20 20) u84 84) u86 86),Z1439,Z1439⟩,⟨(R Z2345 u125 125),(R Z5435 u91 91),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3246,Z6757,Z3246,Z3246⟩⟩,⟨⟨Z588,(R Z4212 u86 86),Z588,Z588⟩,⟨(R Z1653 u80 80),(R (R (R (R Z5063 u20 20) u84 84) u86 86) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5738,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3452,Z6965,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z768 16),Z4402,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u100 Z1860 100),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6058,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3635,Z7222,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3884,(R Z7595 u28 28),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u7 Z1146 7),(R Z4746 u12 12),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),(R (R Z5342 u90 90) u106 106),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3029 57),(R Z6547 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4123 u20 20) u84 84) u86 86),(R Z7756 u28 28),(R u1 Z389 1)⟩,⟨Z1485,(R (R Z4927 u86 86) u106 106),Z1485,Z1485⟩,⟨Z2408,(R Z5488 u91 91),Z2408,Z2408⟩,⟨(R u126 Z3306 126),Z6853,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z631,(R (R Z4256 u90 90) u91 91),Z631,Z631⟩,⟨(R u65 Z1698 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,(R Z5778 u106 106),Z2610,Z2610⟩,⟨Z3501,Z7006,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),Z4466,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),(R (R (R Z5193 u86 86) u90 90) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2830 56),(R Z6154 u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3691,Z7275,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,Z7282,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4529,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R (R Z5201 u86 86) u90 90),Z1924,Z1924⟩,⟨Z2842,Z6199,Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3911 u90 90),Z7606,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z4753 u12 12) u20 20) u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z5350 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),(R Z6559 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R Z7763 u28 28) u44 44),(R u65 Z415 65)⟩,⟨(R Z1497 u125 125),(R Z4936 u86 86),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2415,(R Z5498 u91 91),Z2415,Z2415⟩,⟨Z3322,(R Z6870 u44 44),Z3322,Z3322⟩⟩,⟨⟨Z644,(R Z4272 u90 90),Z644,Z644⟩,⟨Z1706,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1706,Z1706⟩,⟨Z2620,(R Z5790 u107 107),Z2620,Z2620⟩,⟨Z3521,Z7021,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,Z7348,(R u65 Z25 65)⟩,⟨Z935,(R Z4586 u106 106),Z935,Z935⟩,⟨Z1960,(R Z5228 u86 86),Z1960,Z1960⟩,⟨(R u56 Z2888 56),(R Z6363 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z296 u86 86),(R Z3998 u12 12),Z7661,(R Z296 u86 86)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z4794 u12 12) u90 90),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2202,(R (R Z5385 u90 90) u107 107),Z2202,Z2202⟩,⟨Z3119,(R Z6638 u44 44),Z3119,Z3119⟩⟩,⟨⟨Z467,(R (R Z4159 u20 20) u84 84),(R Z7827 u44 44),Z467⟩,⟨Z1574,(R Z4964 u91 91),Z1574,Z1574⟩,⟨(R Z2453 u107 107),(R Z5553 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3372,Z6896,Z3372,Z3372⟩⟩,⟨⟨Z695,(R Z4314 u91 91),Z695,Z695⟩,⟨Z1776,(R (R Z5114 u20 20) u84 84),Z1776,Z1776⟩,⟨Z2657,Z5837,Z2657,Z2657⟩,⟨Z3568,Z7084,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R Z7393 u44 44),(R u1 Z42 1)⟩,⟨(R Z1047 u53 53),Z4624,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1990 7),(R (R Z5283 u86 86) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6434 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4030 u12 12),Z7703,(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4849 u12 12) u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2318 u46 46),(R Z5417 u90 90),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3207 126),(R Z6690 u44 44),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4191 u86 86) u90 90),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1604 u91 91),Z5036,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u57 Z2509 57),Z5626,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3424,Z6926,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),(R Z4350 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1849 100),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u100 Z2700 100),Z6007,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3611,Z7152,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R Z7548 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1100 u30 30),Z4688,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,(R (R Z5325 u90 90) u91 91),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6513,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4088 u107 107),(R Z7738 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u126 Z2384 126),(R Z5457 u91 91),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3257,Z6812,Z3257,Z3257⟩⟩,⟨⟨(R Z597 u80 80),(R Z4223 u86 86),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R Z1658 u80 80),(R (R (R Z5068 u20 20) u84 84) u86 86),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2579,(R (R Z5755 u106 106) u107 107),Z2579,Z2579⟩,⟨Z3469,Z6976,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R Z780 u12 12) 16),(R Z4430 u106 106),(R u16 (R Z780 u12 12) 16),(R u16 (R Z780 u12 12) 16)⟩,⟨(R u100 Z1865 100),(R (R Z5171 u20 20) u84 84),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2772,(R Z6086 u44 44),Z2772,Z2772⟩,⟨Z3649,Z7242,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,Z7314,(R u1 Z13 1)⟩,⟨Z864,Z4548,Z864,Z864⟩,⟨Z1931,(R (R Z5207 u86 86) u90 90),Z1931,Z1931⟩,⟨(R u117 Z2863 117),Z6231,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3974 u12 12),(R Z7619 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z4758 u12 12) u20 20) u84 84) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),(R Z5367 u90 90),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z6578,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4136 u20 20) u84 84),(R Z7768 u28 28),(R u65 Z424 65)⟩,⟨(R u126 Z1536 126),(R (R Z4942 u90 90) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2429,(R Z5511 u106 106),Z2429,Z2429⟩,⟨Z3328,Z6882,Z3328,Z3328⟩⟩,⟨⟨Z650,(R (R Z4278 u90 90) u107 107),Z650,Z650⟩,⟨Z1729,(R (R (R Z5094 u20 20) u84 84) u91 91),Z1729,Z1729⟩,⟨Z2632,(R Z5797 u107 107),Z2632,Z2632⟩,⟨Z3528,Z7026,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R Z7359 u28 28),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R Z4592 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1969,(R Z5241 u86 86),Z1969,Z1969⟩,⟨(R u56 Z2897 56),Z6379,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4008 u12 12),Z7675,(R u7 Z306 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R Z4800 u12 12) u91 91),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R Z2212 u44 44),(R Z5391 u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6653,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4166 u20 20) u84 84),(R Z7837 u44 44),(R (R Z489 u90 90) u106 106)⟩,⟨Z1579,Z4977,Z1579,Z1579⟩,⟨Z2481,Z5572,Z2481,Z2481⟩,⟨Z3378,Z6900,Z3378,Z3378⟩⟩,⟨⟨(R Z701 u80 80),(R Z4319 u91 91),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1787 u36 36),(R (R Z5119 u20 20) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2661,Z5856,Z2661,Z2661⟩,⟨Z3574,Z7100,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R Z7512 u28 28),(R u65 Z62 65)⟩,⟨(R u117 Z1067 117),Z4646,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1996 7),(R Z5298 u86 86),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z6469,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4051 u20 20) u84 84),Z7718,(R u71 Z330 71)⟩,⟨Z1355,(R (R Z4863 u12 12) u106 106),Z1355,Z1355⟩,⟨Z2325,(R (R Z5422 u91 91) u107 107),Z2325,Z2325⟩,⟨Z3211,Z6710,Z3211,Z3211⟩⟩,⟨⟨Z574,(R (R Z4196 u86 86) u91 91),Z574,Z574⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5046,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5711 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3430,Z6930,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),Z4370,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1853 100),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u117 Z2748 117),Z6022,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3616,Z7161,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,Z7572,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z4704,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),(R (R Z5330 u90 90) u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6519 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4100,(R Z7743 u28 28),(R u71 Z363 71)⟩,⟨Z1464,(R (R Z4915 u20 20) u84 84),Z1464,Z1464⟩,⟨(R Z2396 u106 106),(R Z5463 u91 91),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R Z3261 u125 125),(R Z6839 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z615,(R Z4231 u86 86),Z615,Z615⟩,⟨(R u1 Z1672 1),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2586,(R Z5762 u106 106),Z2586,Z2586⟩,⟨Z3475,Z6989,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z814 1),Z4438,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1869 100),(R (R Z5177 u20 20) u84 84),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u62 Z2789 62),Z6097,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3670,(R (R Z7253 u28 28) u44 44),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,Z7332,(R u1 Z17 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4559 u106 106),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1949 u46 46),(R (R (R Z5213 u86 86) u91 91) u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2868,Z6271,Z2868,Z2868⟩⟩,⟨⟨Z267,(R (R Z3983 u12 12) u86 86),Z7626,Z267⟩,⟨Z1182,(R (R (R Z4762 u12 12) u20 20) u84 84),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R (R Z5375 u90 90) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6594,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4146 u20 20) u84 84),Z7782,(R u65 Z431 65)⟩,⟨Z1554,(R Z4950 u90 90),Z1554,Z1554⟩,⟨Z2437,(R Z5532 u106 106),Z2437,Z2437⟩,⟨Z3339,Z6888,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z654 16),(R Z4284 u90 90),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u100 Z1741 100),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2642,(R Z5810 u107 107),Z2642,Z2642⟩,⟨Z3534,Z7034,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,Z7377,(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4599 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1974,(R Z5262 u86 86),Z1974,Z1974⟩,⟨(R (R u56 Z2904 56) u64 64),Z6390,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4014 u12 12) u107 107),(R Z7691 u28 28),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R Z4805 u12 12) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2287,(R Z5397 u90 90),Z2287,Z2287⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6661,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4171 u20 20) u84 84),(R Z7844 u44 44),Z493⟩,⟨Z1588,Z5010,Z1588,Z1588⟩,⟨Z2488,Z5603,Z2488,Z2488⟩,⟨Z3385,Z6911,Z3385,Z3385⟩⟩,⟨⟨Z705,(R (R Z4334 u91 91) u107 107),Z705,Z705⟩,⟨(R u100 Z1792 100),(R (R Z5125 u20 20) u84 84),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2665,Z5963,Z2665,Z2665⟩,⟨Z3591,Z7113,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,Z7519,(R u65 Z67 65)⟩,⟨Z1080,Z4651,Z1080,Z1080⟩,⟨(R u71 Z2012 71),(R (R Z5313 u90 90) u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R Z6493 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4058 u90 90),(R Z7723 u44 44),Z334⟩,⟨(R Z1363 u28 28),(R Z4877 u12 12),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R Z5432 u91 91),Z2339,Z2339⟩,⟨(R Z3234 u64 64),Z6742,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z582,(R Z4203 u86 86),Z582,Z582⟩,⟨Z1639,(R (R (R Z5059 u20 20) u84 84) u86 86),Z1639,Z1639⟩,⟨(R u121 Z2547 121),(R Z5723 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3446,Z6959,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),Z4394,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1857 100),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u117 Z2758 117),Z6031,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3627,Z7182,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3881,(R Z7591 u28 28),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z1141 7),(R (R Z4736 u12 12) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z5335 u90 90),Z2058,Z2058⟩,⟨(R u57 Z3020 57),(R Z6538 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4120,(R Z7753 u28 28),(R u71 Z370 71)⟩,⟨(R Z1472 u30 30),(R (R Z4921 u86 86) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2404,(R (R Z5472 u91 91) u106 106),Z2404,Z2404⟩,⟨(R u126 Z3294 126),(R Z6846 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z625,(R Z4251 u86 86),Z625,Z625⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R Z5768 u106 106),Z2605,Z2605⟩,⟨Z3495,Z7002,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z827 1),Z4447,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1895 u53 53),(R (R Z5185 u20 20) u84 84),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6126,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3675,(R Z7261 u44 44),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,Z7338,(R u65 Z21 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4570 u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1954,(R (R Z5221 u86 86) u91 91),Z1954,Z1954⟩,⟨(R u56 Z2881 56),Z6350,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z288,(R (R Z3990 u12 12) u91 91),Z7637,Z288⟩,⟨(R u56 Z1197 56),(R (R (R Z4774 u12 12) u86 86) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5381 u90 90) u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3115,Z6622,Z3115,Z3115⟩⟩,⟨⟨Z459,(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7792 u44 44),Z459⟩,⟨Z1560,(R Z4958 u91 91),Z1560,Z1560⟩,⟨(R Z2449 u107 107),(R Z5544 u106 106),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3353,Z6892,Z3353,Z3353⟩⟩,⟨⟨Z683,(R Z4308 u90 90),Z683,Z683⟩,⟨(R u100 Z1754 100),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2649,Z5821,Z2649,Z2649⟩,⟨Z3550,Z7056,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7388 u44 44),(R u1 Z38 1)⟩,⟨Z1025,(R Z4614 u107 107),Z1025,Z1025⟩,⟨(R u7 Z1981 7),(R (R Z5271 u86 86) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6422,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4019 u12 12),(R Z7695 u28 28),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R Z4813 u12 12),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2306,(R Z5406 u90 90),Z2306,Z2306⟩,⟨(R u126 Z3203 126),(R Z6675 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4184 u20 20) u84 84),Z7852,(R Z514 u12 12)⟩,⟨(R Z1600 u91 91),(R Z5021 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2504 u80 80),(R Z5611 u106 106),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3412,Z6921,Z3412,Z3412⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4340 u91 91),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u100 Z1845 100),(R (R Z5140 u20 20) u84 84),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u56 Z2671 56),(R Z5990 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3596,Z7139,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R Z7529 u28 28),(R u65 Z71 65)⟩,⟨Z1088,Z4670,Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R (R Z5319 u90 90) u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6506,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4070,(R Z7734 u28 28),(R u7 Z338 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2346 u125 125),(R Z5437 u91 91),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3247,Z6758,Z3247,Z3247⟩⟩,⟨⟨Z592,(R (R Z4215 u86 86) u106 106),Z592,Z592⟩,⟨Z1654,(R (R (R (R Z5064 u20 20) u84 84) u86 86) u107 107),Z1654,Z1654⟩,⟨Z2560,Z5741,Z2560,Z2560⟩,⟨Z3454,Z6968,Z3454,Z3454⟩⟩,⟨⟨(R u16 Z773 16),Z4414,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u100 Z1861 100),(R (R Z5165 u20 20) u84 84),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6077,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3642,(R Z7223 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3885,(R Z7596 u28 28),(R u100 Z185 100)⟩,⟨(R u7 Z1148 7),(R Z4749 u12 12),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R (R Z5343 u90 90) u107 107),Z2071,Z2071⟩,⟨(R u57 Z3030 57),(R Z6550 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7757 u28 28),(R u1 Z392 1)⟩,⟨Z1487,(R Z4929 u86 86),Z1487,Z1487⟩,⟨Z2409,(R Z5492 u91 91),Z2409,Z2409⟩,⟨Z3317,Z6857,Z3317,Z3317⟩⟩,⟨⟨Z632,(R Z4258 u90 90),Z632,Z632⟩,⟨(R u65 Z1700 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z5781 u106 106),Z2611,Z2611⟩,⟨Z3503,Z7010,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),Z4467,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),(R (R Z5195 u86 86) u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2831 56),Z6162,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3692,Z7278,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R Z7287 u44 44),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4531,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,(R (R Z5202 u86 86) u90 90),Z1925,Z1925⟩,⟨Z2843,Z6213,Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3919,Z7612,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z4754 u12 12) u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z5351 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z6562 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R Z7764 u28 28) u44 44),(R u65 Z418 65)⟩,⟨(R Z1498 u125 125),(R (R Z4937 u90 90) u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2418,(R Z5502 u91 91),Z2418,Z2418⟩,⟨Z3323,Z6871,Z3323,Z3323⟩⟩,⟨⟨Z646,(R (R Z4274 u90 90) u106 106),Z646,Z646⟩,⟨Z1712,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1712,Z1712⟩,⟨Z2623,(R Z5791 u107 107),Z2623,Z2623⟩,⟨Z3522,(R Z7023 u44 44),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,Z7350,(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R Z4587 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1963,(R Z5229 u86 86),Z1963,Z1963⟩,⟨(R u56 Z2890 56),Z6370,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R Z297 u86 86),(R Z3999 u12 12),Z7667,(R Z297 u86 86)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z4797 u12 12) u90 90),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2204,(R (R Z5388 u90 90) u107 107),Z2204,Z2204⟩,⟨Z3120,Z6641,Z3120,Z3120⟩⟩,⟨⟨Z477,(R (R Z4160 u20 20) u84 84),Z7830,Z477⟩,⟨Z1576,(R Z4965 u91 91),Z1576,Z1576⟩,⟨Z2454,(R Z5557 u107 107),Z2454,Z2454⟩,⟨Z3373,(R Z6897 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z696,(R Z4315 u91 91),Z696,Z696⟩,⟨Z1777,(R (R Z5116 u20 20) u84 84),Z1777,Z1777⟩,⟨Z2658,Z5838,Z2658,Z2658⟩,⟨Z3569,(R Z7085 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,Z7396,(R u1 Z43 1)⟩,⟨(R Z1049 u53 53),Z4627,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1992 7),(R Z5287 u86 86),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6442,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4042 u12 12),Z7706,(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),(R Z4853 u12 12),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2319 u46 46),(R Z5418 u91 91),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3208 126),(R Z6694 u44 44),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4192 u86 86) u90 90),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1605 u91 91),Z5037,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u57 Z2521 57),Z5636,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3425,Z6927,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R Z4362 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1850 100),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2706 100),Z6010,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3613,Z7155,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R Z7553 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u30 30),Z4690,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2032,(R (R Z5326 u90 90) u91 91),Z2032,Z2032⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6514,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4090,(R Z7739 u28 28),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R Z5458 u91 91),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3258 u125 125),Z6815,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z598 u80 80),(R Z4224 u86 86),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1659,(R (R (R Z5071 u20 20) u84 84) u86 86),Z1659,Z1659⟩,⟨Z2581,(R (R Z5756 u106 106) u107 107),Z2581,Z2581⟩,⟨Z3470,Z6980,Z3470,Z3470⟩⟩,⟨⟨(R u16 Z782 16),(R Z4431 u106 106),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u100 Z1866 100),(R (R Z5172 u20 20) u84 84),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6087 u44 44),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3651,(R Z7244 u44 44),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,Z7320,(R u1 Z14 1)⟩,⟨Z882,Z4551,Z882,Z882⟩,⟨Z1937,(R (R Z5208 u86 86) u91 91),Z1937,Z1937⟩,⟨(R u117 Z2864 117),Z6247,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3975 u12 12),Z7620,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z4759 u12 12) u20 20) u84 84) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),(R Z5368 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6579,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4138 u20 20) u84 84),Z7770,(R u65 Z427 65)⟩,⟨(R u126 Z1542 126),(R Z4944 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2430,Z5513,Z2430,Z2430⟩,⟨Z3333,Z6884,Z3333,Z3333⟩⟩,⟨⟨Z651,(R Z4281 u90 90),Z651,Z651⟩,⟨(R Z1735 u36 36),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2634,(R Z5800 u107 107),Z2634,Z2634⟩,⟨Z3530,Z7028,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,Z7364,(R u65 Z31 65)⟩,⟨Z943,(R Z4595 u107 107),Z943,Z943⟩,⟨Z1971,(R Z5245 u86 86),Z1971,Z1971⟩,⟨(R (R u56 Z2899 56) u64 64),Z6382,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4010 u12 12) u106 106),Z7677,(R u7 Z314 7)⟩,⟨Z1235,(R (R Z4802 u12 12) u91 91),Z1235,Z1235⟩,⟨(R Z2213 u44 44),(R Z5392 u90 90),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6654,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4167 u20 20) u84 84),(R Z7838 u44 44),(R (R Z490 u90 90) u106 106)⟩,⟨Z1581,Z4985,Z1581,Z1581⟩,⟨Z2482,Z5586,Z2482,Z2482⟩,⟨Z3380,Z6901,Z3380,Z3380⟩⟩,⟨⟨(R Z702 u80 80),(R Z4326 u91 91),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1788 u36 36),(R (R Z5120 u20 20) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2662,Z5899,Z2662,Z2662⟩,⟨Z3575,Z7101,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,Z7513,(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),Z4647,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1997 7),(R Z5301 u86 86),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6471,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4052 u20 20) u84 84),(R Z7719 u44 44),(R u71 Z331 71)⟩,⟨Z1358,(R (R Z4866 u12 12) u106 106),Z1358,Z1358⟩,⟨Z2332,(R Z5423 u91 91),Z2332,Z2332⟩,⟨Z3231,Z6713,Z3231,Z3231⟩⟩,⟨⟨Z575,(R Z4197 u86 86),Z575,Z575⟩,⟨Z1633,Z5050,Z1633,Z1633⟩,⟨(R u121 Z2541 121),(R Z5712 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3441,Z6931,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),Z4371,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1854 100),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u117 Z2749 117),Z6026,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3617,Z7162,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,Z7582,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z4730,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2050 56),(R Z5332 u90 90),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6521,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4114,(R Z7748 u28 28),(R u71 Z364 71)⟩,⟨(R Z1469 u30 30),(R (R Z4916 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,(R (R Z5467 u91 91) u106 106),Z2401,Z2401⟩,⟨(R Z3263 u125 125),(R Z6842 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z620,(R Z4232 u86 86),Z620,Z620⟩,⟨(R u1 Z1675 1),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2590,(R Z5763 u106 106),Z2590,Z2590⟩,⟨Z3488,(R Z6995 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z817 1),Z4439,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1870 100),(R (R Z5178 u20 20) u84 84),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u62 Z2790 62),Z6099,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3671,(R Z7254 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,Z7334,(R u1 Z18 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4563 u106 106),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z1950 u46 46),(R (R Z5214 u86 86) u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2869,Z6273,Z2869,Z2869⟩⟩,⟨⟨Z268,(R (R Z3984 u12 12) u86 86),(R Z7627 u44 44),Z268⟩,⟨Z1184,(R (R (R Z4763 u12 12) u20 20) u84 84),Z1184,Z1184⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5376 u90 90) u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3103,Z6610,Z3103,Z3103⟩⟩,⟨⟨Z436,(R (R Z4147 u20 20) u84 84),(R Z7783 u44 44),Z436⟩,⟨Z1555,(R Z4952 u91 91),Z1555,Z1555⟩,⟨Z2441,Z5536,Z2441,Z2441⟩,⟨Z3341,Z6889,Z3341,Z3341⟩⟩,⟨⟨Z657,(R Z4288 u90 90),Z657,Z657⟩,⟨Z1744,(R (R (R Z5101 u20 20) u84 84) u91 91),Z1744,Z1744⟩,⟨Z2643,(R Z5816 u107 107),Z2643,Z2643⟩,⟨Z3545,Z7035,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3784,Z7383,Z35⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4600 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1975,(R Z5266 u86 86),Z1975,Z1975⟩,⟨(R u57 Z2938 57),Z6394,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4015 u12 12) u107 107),(R Z7692 u28 28),(R u71 Z318 71)⟩,⟨(R u57 Z1250 57),(R (R Z4806 u12 12) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u100 Z2288 100),(R Z5398 u90 90),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3200 126),Z6665,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z506,(R (R Z4172 u20 20) u84 84),(R Z7845 u44 44),Z506⟩,⟨Z1589,(R (R Z5012 u106 106) u107 107),Z1589,Z1589⟩,⟨Z2501,Z5606,Z2501,Z2501⟩,⟨Z3386,Z6918,Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4335 u91 91) u107 107),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u100 Z1794 100),(R (R Z5126 u20 20) u84 84),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2666,Z5974,Z2666,Z2666⟩,⟨Z3593,(R Z7118 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,Z7520,(R u65 Z68 65)⟩,⟨Z1082,Z4665,Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R (R Z5314 u90 90) u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R Z6494 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4060 u90 90),(R Z7727 u44 44),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R Z4884 u12 12),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u125 125),(R (R Z5433 u91 91) u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3242,Z6745,Z3242,Z3242⟩⟩,⟨⟨Z586,(R Z4204 u86 86),Z586,Z586⟩,⟨Z1643,(R (R (R Z5060 u20 20) u84 84) u86 86),Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z5726,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3447,(R Z6961 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z754 u80 80),Z4398,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1858 100),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u117 Z2761 117),Z6046,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3632,Z7209,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3882,(R (R Z7593 u28 28) u44 44),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1143 7),(R Z4737 u12 12),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2061 100),(R Z5339 u90 90),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3021 57),(R Z6542 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z4121 u20 20) u84 84) u86 86),(R Z7754 u28 28),(R Z386 u80 80)⟩,⟨Z1475,(R (R Z4922 u86 86) u91 91),Z1475,Z1475⟩,⟨Z2406,(R (R Z5475 u91 91) u107 107),Z2406,Z2406⟩,⟨(R u126 Z3302 126),Z6850,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z628,(R (R Z4254 u90 90) u91 91),Z628,Z628⟩,⟨(R u65 Z1694 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,(R Z5774 u106 106),Z2607,Z2607⟩,⟨Z3498,Z7003,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z830 1),Z4448,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1897 u53 53),(R (R Z5186 u20 20) u84 84),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 Z2815 126),Z6145,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3677,Z7262,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7340,(R u65 Z22 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z4582 u106 106),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1955,(R Z5224 u86 86),Z1955,Z1955⟩,⟨(R u56 Z2882 56),Z6354,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z291,(R Z3994 u12 12),(R Z7646 u28 28),Z291⟩,⟨(R u56 Z1202 56),(R (R Z4776 u12 12) u86 86),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2161 u46 46),(R (R Z5382 u90 90) u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3116,Z6626,Z3116,Z3116⟩⟩,⟨⟨Z460,(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7804 u44 44),Z460⟩,⟨Z1566,(R Z4959 u91 91),Z1566,Z1566⟩,⟨(R Z2450 u107 107),(R Z5546 u106 106),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3355,Z6893,Z3355,Z3355⟩⟩,⟨⟨Z684,(R Z4310 u90 90),Z684,Z684⟩,⟨Z1757,(R (R Z5108 u20 20) u84 84),Z1757,Z1757⟩,⟨Z2651,Z5823,Z2651,Z2651⟩,⟨Z3563,Z7059,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,Z7389,(R u1 Z39 1)⟩,⟨Z1028,(R Z4618 u107 107),Z1028,Z1028⟩,⟨(R u7 Z1984 7),(R (R Z5275 u86 86) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),Z6425,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4020 u12 12),(R Z7696 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4825 u12 12),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2308,(R Z5407 u90 90),Z2308,Z2308⟩,⟨(R u126 Z3204 126),Z6677,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4186 u20 20) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1601 u91 91),(R Z5023 u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2505 u80 80),(R Z5616 u106 106),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3413,(R Z6922 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R Z4343 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1846 100),(R (R Z5142 u20 20) u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u56 Z2677 56),Z5998,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3606,Z7146,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z7533,Z88⟩,⟨Z1092,Z4671,Z1092,Z1092⟩,⟨(R u71 Z2021 71),(R (R Z5320 u90 90) u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z6509,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4071,(R Z7735 u28 28),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z4906 u20 20) u84 84) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2347 u125 125),(R Z5441 u91 91),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3254,Z6773,Z3254,Z3254⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4216 u86 86) u106 106),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z5065 u20 20) u84 84) u86 86),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2567,Z5752,Z2567,Z2567⟩,⟨Z3455,Z6969,Z3455,Z3455⟩⟩,⟨⟨(R u16 Z774 16),Z4418,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u100 Z1862 100),(R (R Z5166 u20 20) u84 84),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6079,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3644,Z7224,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3886,Z7599,(R Z188 u84 84)⟩,⟨(R u7 Z1149 7),(R Z4750 u12 12),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2074 100),(R Z5344 u90 90),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3031 57),(R (R Z6554 u28 28) u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7759 u28 28) u44 44),(R u1 Z396 1)⟩,⟨Z1490,(R Z4931 u86 86),Z1490,Z1490⟩,⟨Z2411,(R Z5493 u91 91),Z2411,Z2411⟩,⟨Z3318,Z6863,Z3318,Z3318⟩⟩,⟨⟨Z635,(R Z4262 u90 90),Z635,Z635⟩,⟨(R u65 Z1701 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z5782 u106 106),Z2613,Z2613⟩,⟨Z3505,Z7016,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),(R Z4516 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1911 117),(R (R (R Z5198 u86 86) u90 90) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2832 56),Z6183,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3696,(R Z7279 u44 44),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z7308,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z4532,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R (R Z5203 u86 86) u90 90),Z1928,Z1928⟩,⟨(R Z2851 u53 53),(R Z6218 u44 44),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3939 u107 107),Z7615,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z4755 u12 12) u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),(R (R Z5363 u90 90) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3055 121),(R Z6563 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4134 u20 20) u84 84),(R (R Z7765 u28 28) u44 44),(R u65 Z421 65)⟩,⟨(R Z1499 u125 125),(R Z4938 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2426,(R Z5508 u91 91),Z2426,Z2426⟩,⟨Z3325,Z6873,Z3325,Z3325⟩⟩,⟨⟨Z647,(R (R Z4275 u90 90) u106 106),Z647,Z647⟩,⟨Z1717,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z1717,Z1717⟩,⟨Z2625,(R Z5794 u107 107),Z2625,Z2625⟩,⟨Z3524,Z7024,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7356 u28 28),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z4590 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1965,(R Z5230 u86 86),Z1965,Z1965⟩,⟨(R u56 Z2891 56),Z6374,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4000 u12 12),Z7673,(R Z298 u86 86)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z4798 u12 12) u90 90),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2207,(R (R Z5389 u90 90) u107 107),Z2207,Z2207⟩,⟨Z3121,Z6646,Z3121,Z3121⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4162 u20 20) u84 84),Z7831,(R Z487 u90 90)⟩,⟨Z1577,Z4971,Z1577,Z1577⟩,⟨(R u16 Z2463 16),Z5560,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3375,Z6898,Z3375,Z3375⟩⟩,⟨⟨(R Z699 u80 80),(R Z4316 u91 91),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1779,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1779,Z1779⟩,⟨Z2659,Z5842,Z2659,Z2659⟩,⟨Z3570,Z7089,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,Z7495,(R u1 Z44 1)⟩,⟨(R u117 Z1062 117),Z4642,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1993 7),(R Z5291 u86 86),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6446,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4046 u12 12),Z7712,(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4854 u12 12),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2320 u46 46),(R Z5420 u91 91),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3209 126),(R Z6698 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4194 u86 86) u91 91),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1606,Z5041,Z1606,Z1606⟩,⟨(R u57 Z2522 57),Z5642,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3427,(R Z6928 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),(R Z4366 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1851 100),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6014 u44 44),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3614,Z7158,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R Z7557 u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1102 u30 30),Z4691,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 Z2033 56),(R Z5327 u90 90),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6515,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4093,(R Z7740 u28 28),(R u7 Z344 7)⟩,⟨Z1447,(R (R Z4913 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u126 Z2390 126),(R Z5459 u91 91),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3259 u125 125),Z6823,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z599,(R Z4227 u86 86),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R (R Z5072 u20 20) u84 84) u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R (R Z5759 u106 106) u107 107),Z2582,Z2582⟩,⟨Z3471,Z6986,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R Z783 u12 12) 16),(R Z4434 u107 107),(R u16 (R Z783 u12 12) 16),(R u16 (R Z783 u12 12) 16)⟩,⟨(R u100 Z1867 100),(R (R Z5173 u20 20) u84 84),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6089,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3663,(R Z7248 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,Z7326,(R u1 Z15 1)⟩,⟨(R Z885 u20 20),(R (R Z4554 u106 106) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1945 u46 46),(R (R Z5211 u86 86) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2865 117),Z6269,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3976 u12 12),Z7621,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z4760 u12 12) u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),(R Z5371 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6581,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4139 u20 20) u84 84),Z7776,(R u65 Z428 65)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z4946 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2431,Z5515,Z2431,Z2431⟩,⟨Z3335,Z6885,Z3335,Z3335⟩⟩,⟨⟨Z652,(R Z4282 u90 90),Z652,Z652⟩,⟨(R Z1736 u36 36),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2635,(R Z5802 u107 107),Z2635,Z2635⟩,⟨Z3531,Z7030,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,Z7367,(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4596 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1972,(R (R Z5258 u86 86) u106 106),Z1972,Z1972⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6386 u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4011 u12 12) u106 106),(R Z7683 u44 44),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z4803 u12 12) u91 91) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2285 100),(R Z5395 u90 90),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6655,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4168 u20 20) u84 84),(R Z7839 u44 44),(R (R Z491 u90 90) u106 106)⟩,⟨Z1582,Z5006,Z1582,Z1582⟩,⟨Z2485,(R Z5598 u106 106),Z2485,Z2485⟩,⟨Z3382,(R Z6907 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z703,(R (R Z4330 u91 91) u106 106),Z703,Z703⟩,⟨(R Z1790 u36 36),(R (R Z5121 u20 20) u84 84),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2663,(R Z5939 u44 44),Z2663,Z2663⟩,⟨Z3579,Z7104,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z7516,(R u65 Z64 65)⟩,⟨Z1077,Z4648,Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z5305 u86 86),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),(R Z6478 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4055 u86 86),Z7720,(R u71 Z332 71)⟩,⟨Z1360,(R (R Z4867 u12 12) u106 106),Z1360,Z1360⟩,⟨Z2334,(R Z5425 u91 91),Z2334,Z2334⟩,⟨(R Z3232 u64 64),Z6723,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z576,(R Z4198 u86 86),Z576,Z576⟩,⟨Z1634,(R (R (R (R Z5057 u20 20) u84 84) u86 86) u90 90),Z1634,Z1634⟩,⟨(R u121 Z2542 121),(R Z5715 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),(R Z4386 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1855 100),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u117 Z2755 117),Z6029,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3619,(R Z7167 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R Z7588 u28 28),Z141⟩,⟨(R u7 Z1137 7),Z4732,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u36 36),(R Z5333 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3018,Z6526,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),Z4116,(R Z7751 u28 28),(R u71 Z366 71)⟩,⟨(R Z1470 u30 30),(R (R Z4919 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2402,(R (R Z5468 u91 91) u106 106),Z2402,Z2402⟩,⟨(R u126 Z3291 126),(R (R Z6844 u28 28) u44 44),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z621,(R Z4247 u86 86),Z621,Z621⟩,⟨Z1680,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1680,Z1680⟩,⟨Z2599,(R Z5766 u106 106),Z2599,Z2599⟩,⟨Z3489,(R (R Z6997 u28 28) u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),Z4443,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R (R Z5181 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u62 Z2792 62),Z6107,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3672,(R Z7255 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,Z7336,(R u65 Z19 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4566 u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1951,(R (R Z5216 u86 86) u91 91),Z1951,Z1951⟩,⟨(R Z2876 u120 120),(R Z6278 u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z269,(R (R Z3986 u12 12) u90 90),Z7630,Z269⟩,⟨(R u56 Z1191 56),(R (R (R Z4766 u12 12) u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2145,(R (R Z5377 u90 90) u106 106),Z2145,Z2145⟩,⟨Z3106,(R Z6614 u44 44),Z3106,Z3106⟩⟩,⟨⟨Z440,(R (R (R Z4150 u20 20) u84 84) u106 106),Z7785,Z440⟩,⟨Z1557,(R Z4955 u91 91),Z1557,Z1557⟩,⟨Z2443,Z5540,Z2443,Z2443⟩,⟨Z3351,Z6890,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z663 16),(R Z4305 u90 90),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u100 Z1750 100),(R (R Z5102 u20 20) u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2645,Z5817,Z2645,Z2645⟩,⟨Z3546,Z7036,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,(R Z7384 u44 44),(R u1 Z36 1)⟩,⟨(R Z969 u91 91),(R Z4602 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1976,(R (R (R Z5268 u86 86) u106 106) u107 107),Z1976,Z1976⟩,⟨(R u57 Z2939 57),Z6398,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4016 u12 12) u107 107),(R (R Z7693 u28 28) u44 44),(R u71 Z319 71)⟩,⟨(R u57 Z1251 57),(R (R Z4808 u12 12) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5402 u90 90),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨(R u126 Z3201 126),Z6667,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z509,(R (R Z4182 u20 20) u84 84),Z7848,Z509⟩,⟨Z1594,(R Z5013 u106 106),Z1594,Z1594⟩,⟨(R Z2502 u80 80),(R (R Z5608 u106 106) u107 107),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3388,Z6919,Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4336 u91 91) u107 107),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u100 Z1797 100),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u56 Z2667 56),Z5978,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3594,Z7122,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R Z7522 u28 28),(R u65 Z69 65)⟩,⟨Z1083,Z4667,Z1083,Z1083⟩,⟨(R u71 Z2016 71),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R Z6495 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4062 u91 91),(R Z7728 u44 44),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1365 u28 28),(R Z4897 u12 12),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u125 125),(R (R Z5434 u91 91) u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3245,Z6751,Z3245,Z3245⟩⟩,⟨⟨Z587,(R Z4211 u86 86),Z587,Z587⟩,⟨Z1650,(R (R (R Z5062 u20 20) u84 84) u86 86),Z1650,Z1650⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5736,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3449,Z6964,Z3449,Z3449⟩⟩,⟨⟨(R u16 Z762 16),Z4399,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u100 Z1859 100),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u117 Z2764 117),Z6054,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3633,Z7221,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3883,(R Z7594 u28 28),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u7 Z1145 7),(R Z4745 u12 12),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2067 100),(R Z5341 u90 90),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3022 57),(R Z6545 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R (R (R Z4122 u20 20) u84 84) u86 86),(R (R Z7755 u28 28) u44 44),Z387⟩,⟨Z1484,(R Z4926 u86 86),Z1484,Z1484⟩,⟨Z2407,(R (R Z5480 u91 91) u107 107),Z2407,Z2407⟩,⟨(R u126 Z3303 126),(R Z6852 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z629,(R (R Z4255 u90 90) u91 91),Z629,Z629⟩,⟨(R u65 Z1695 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2608,(R Z5777 u106 106),Z2608,Z2608⟩,⟨Z3500,Z7004,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),Z4462,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1900 117),(R (R Z5192 u20 20) u84 84),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2825,Z6150,Z2825,Z2825⟩,⟨Z3679,Z7266,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,Z7342,(R u65 Z23 65)⟩,⟨Z917,(R Z4583 u106 106),Z917,Z917⟩,⟨Z1957,(R (R Z5225 u86 86) u106 106),Z1957,Z1957⟩,⟨(R u56 Z2884 56),Z6358,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3995 u12 12),Z7654,(R Z294 u86 86)⟩,⟨(R Z1203 u20 20),(R (R (R Z4784 u12 12) u90 90) u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5383 u90 90) u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3117,Z6633,Z3117,Z3117⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7812 u44 44),(R Z461 u12 12)⟩,⟨Z1571,(R Z4960 u91 91),Z1571,Z1571⟩,⟨Z2451,(R Z5549 u106 106),Z2451,Z2451⟩,⟨Z3357,Z6894,Z3357,Z3357⟩⟩,⟨⟨Z686,(R Z4311 u90 90),Z686,Z686⟩,⟨(R Z1763 u106 106),(R (R Z5109 u20 20) u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2652,Z5826,Z2652,Z2652⟩,⟨Z3564,Z7062,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,Z7390,(R u1 Z40 1)⟩,⟨Z1044,(R Z4619 u107 107),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R (R Z5276 u86 86) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z6427,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4023 u12 12),Z7699,(R u71 Z324 71)⟩,⟨Z1296,(R Z4832 u12 12),Z1296,Z1296⟩,⟨Z2310,(R Z5410 u90 90),Z2310,Z2310⟩,⟨(R u126 Z3205 126),Z6682,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z519,(R (R Z4187 u20 20) u84 84),Z519,Z519⟩,⟨(R Z1602 u91 91),(R Z5024 u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2506 u80 80),(R Z5617 u107 107),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3415,Z6923,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),(R Z4346 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1847 100),(R (R Z5146 u20 20) u84 84),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2694,Z6005,Z2694,Z2694⟩,⟨Z3608,Z7147,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,Z7540,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1095,Z4672,Z1095,Z1095⟩,⟨(R u71 Z2022 71),(R (R Z5321 u90 90) u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6510,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4078,(R Z7736 u28 28),(R u7 Z340 7)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z4908 u20 20) u84 84),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u126 Z2377 126),(R (R Z5454 u91 91) u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3255,Z6800,Z3255,Z3255⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4219 u86 86) u107 107),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R Z1656 u80 80),(R (R (R Z5066 u20 20) u84 84) u86 86),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2570,(R (R Z5753 u106 106) u107 107),Z2570,Z2570⟩,⟨Z3456,Z6970,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z778 16),Z4419,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u100 Z1863 100),(R (R Z5167 u20 20) u84 84),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6082,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3645,Z7225,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3899,(R Z7601 u44 44),Z194⟩,⟨(R u71 Z1158 71),(R (R (R (R Z4751 u12 12) u20 20) u84 84) u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),(R Z5346 u90 90),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3032 57),(R (R Z6555 u28 28) u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7761 u28 28),(R u1 Z398 1)⟩,⟨(R Z1495 u125 125),(R Z4932 u86 86),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2412,(R Z5494 u91 91),Z2412,Z2412⟩,⟨Z3319,Z6866,Z3319,Z3319⟩⟩,⟨⟨Z638,(R Z4263 u90 90),Z638,Z638⟩,⟨(R u65 Z1703 65),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2616,(R Z5788 u106 106),Z2616,Z2616⟩,⟨Z3517,Z7019,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z849 65),(R Z4518 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2833 56),Z6190,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3708,Z7280,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33276 ok33276)
