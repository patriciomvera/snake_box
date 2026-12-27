import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s33489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 136351925076026) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1103473177297993736) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 101164197134344) (lf 679987) (lf 679987))) (node (node (lf 900799099506311300) (lf 94567328546860) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135802102669479) (lf 7822320301741961707564) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716375) (lf 1130488178931875862) (lf 16577716375) (lf 16577716375)) (node (lf 2007229) (lf 936830091722571796) (lf 2007229) (lf 2007229))) (node (node (lf 1812111379) (lf 1008918476045942860) (lf 1812111379) (lf 1812111379)) (node (lf 12953575601) (lf 7527136373262611120182) (lf 12953575601) (lf 12953575601)) (node (lf 141302345490641) (lf 1130525563401519142) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277083) (lf 936838888352776228) (lf 3277083) (lf 3277083))) (node (node (lf 1843345) (lf 1053947873035026456) (lf 1843345) (lf 1843345)) (node (lf 48933703852041) (lf 9150503904843137646664) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407546245347) (lf 1103496271069052996) (lf 131407546245347) (lf 131407546245347)) (node (lf 3490125) (lf 1044949475108126800) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138823) (lf 9328558104) (lf 1138823) (lf 1138823)) (node (lf 7449468971) (lf 128656283091016) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1130517864806744072) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 1044909887320686600) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 1053936880133685292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16644513974) (lf 1008900881242652716) (lf 16644513974) (lf 16644513974)) (node (lf 66526426767385) (lf 137999044395034) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162371) (lf 738672806958759958) (lf 3162371) (lf 3162371))) (node (node (lf 46732801155093) (lf 1053962168901124186) (lf 46732801155093) (lf 46732801155093)) (node (lf 14161584323) (lf 8265123229802647207990) (lf 14161584323) (lf 14161584323)) (node (lf 1053968771877191842) (lf 134705744511018) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3375405) (lf 882796792335859750) (lf 3375405) (lf 3375405))) (node (node (lf 55528894275619) (lf 1117015860944044056) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 8265123241897275113548) (lf 58829979623499) (lf 58829979623499)) (node (lf 892973) (lf 134705744511046) (lf 892973) (lf 892973)) (node (lf 3490139) (lf 1071967769371164742) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 11543863340) (lf 1409392645) (lf 1409392645)) (node (lf 106114751783085) (lf 126458467762266) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322158224) (lf 1103478675124649996) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 8781316788803793485836) (lf 16712130791) (lf 16712130791))) (node (node (lf 647199) (lf 954863185889493046) (lf 647199) (lf 647199)) (node (lf 12685107373) (lf 918844280247222324) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 1103478676735262756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 8781587010278994346006) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 11543085080) (lf 48929945329673) (lf 48929945329673)) (node (lf 112713432342661) (lf 8043681238323460374586) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526567) (lf 138000521166896) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408183) (lf 855785096081817648) (lf 3408183) (lf 3408183))) (node (node (lf 88859811120685952352403462) (lf 128654404042796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 1053958868151599188) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927759) (lf 134705744511064) (lf 7449927759) (lf 7449927759)) (lf 3359079))) (node (node (node (lf 1105927) (lf 14630871130) (lf 1105927) (lf 1105927)) (node (lf 12550824083) (lf 981879282806980652) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 1103472078591655956) (lf 48933972369429) (lf 48933972369429)) (node (lf 1121531563521933496) (lf 7010555458514021908492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5435957261) (lf 102263910334522) (lf 5435957261) (lf 5435957261)) (node (lf 105015911309487) (lf 1053962166686400564) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338127) (lf 1103478676869480486) (lf 6510338127) (lf 6510338127)) (node (lf 3326223) (lf 828759099465662500) (lf 3326223) (lf 3326223))) (node (node (lf 1548443) (lf 954857684640038936) (lf 1548443) (lf 1548443)) (node (lf 44535120453701) (lf 918839883811356736) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 134705745166440) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522881) (lf 1044931877553242160) (lf 3522881) (lf 3522881))) (node (node (lf 90067113590792198824411146) (lf 109963377180726) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 9150639029324633423974) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315726385) (lf 7674521149379438624776) (lf 7315726385) (lf 7315726385)) (lf 3424627)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 1062952877965025444) (lf 119859653066816) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6375989323) (lf 1130500272620437512) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 855758701897170952) (lf 2007267) (lf 2007267))) (node (node (lf 106507) (lf 837764092583575563) (lf 106507) (lf 106507)) (node (lf 105015642742935) (lf 918828888695078956) (lf 105015642742935) (lf 105015642742935)) (node (lf 16510501014) (lf 138001058545686) (lf 16510501014) (lf 16510501014)) (node (lf 9445858999802391134396) (lf 936849887495585812) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10134659219) (lf 1117004867103031372) (lf 10134659219) (lf 10134659219)) (node (lf 12953526449) (lf 900819987743703094) (lf 12953526449) (lf 12953526449)) (node (lf 17248821457) (lf 138000520839210) (lf 17248821457) (lf 17248821457)) (node (lf 3227941) (lf 7674638259462424887334) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 109957874253848) (lf 2617548835) (lf 2617548835)) (node (lf 114912455598217) (lf 8265123239698251857992) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234498250) (lf 1130525565414785092) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3375445) (lf 882809986475393086) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 109960491499544) (lf 1204363) (lf 1204363)) (node (lf 11879702695) (lf 123158993305676) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 1130525561388253192) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958565) (lf 6124985642184786214924) (lf 958565) (lf 958565))) (node (node (lf 13758472325) (lf 100059182432267) (lf 13758472325) (lf 13758472325)) (node (lf 34638576050203) (lf 1053936877919043628) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 1130507970409906202) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227907) (lf 936831191234199574) (lf 3227907) (lf 3227907))) (node (node (lf 14295408773) (lf 123154631262304) (lf 14295408773) (lf 14295408773)) (node (lf 1017928978064244931) (lf 1008906378800791606) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 107598678076771388835266596) (lf 138001058758704) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506477) (lf 999890383050162214) (lf 3506477) (lf 3506477))) (node (node (lf 10773348923200854310916) (lf 1053968763756265496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291179273090748661770) (lf 9150593979034708475980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 1130517869235929162) (lf 15906726093) (lf 15906726093)) (node (lf 3318163) (lf 122052099637318) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 4630683653) (lf 4630683653)) (node (lf 97318457409680) (lf 126458870415456) (lf 97318457409680) (lf 97318457409680)) (node (lf 5704933395) (lf 1130507969470382092) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 7453178237092054122508) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 1008906381418037302) (lf 1187975) (lf 1187975)) (node (lf 1548461) (lf 1117002666804314164) (lf 1548461) (lf 1548461)) (node (lf 15101305051) (lf 1130507971080994852) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 792718201510559770) (lf 3326217) (lf 3326217))) (node (node (lf 50031738707987) (lf 12885426200) (lf 50031738707987) (lf 50031738707987)) (node (lf 7822338331541218279556) (lf 8043699252721969889338) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071984270166999206) (lf 1130534360165761072) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391803) (lf 101166881636400) (lf 3391803) (lf 3391803))) (node (node (lf 127005875364007) (lf 12885426228) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 9150593986731289870426) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 1130534363252768862) (lf 131407344877742) (lf 131407344877742)) (lf 3457387))) (node (node (node (lf 581639) (lf 1106020) (lf 581639) (lf 581639)) (node (lf 11363716796102272647188) (lf 7084369473998944649260) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308436063486623764) (lf 1130500273425743892) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056379) (lf 936849886958714892) (lf 2056379) (lf 2056379))) (node (node (lf 9731940489) (lf 1116994971498381370) (lf 9731940489) (lf 9731940489)) (node (lf 105565935550638) (lf 1053965465221333044) (lf 105565935550638) (lf 105565935550638)) (node (lf 12913153249393756454942) (lf 138001058676774) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326229) (lf 7674638258362913259556) (lf 3326229) (lf 3326229))) (node (node (lf 1810581) (lf 1053936877918584856) (lf 1810581) (lf 1810581)) (node (lf 48933703852103) (lf 954868680830386240) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080093896) (lf 134702925660222) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342661) (lf 104465953390654) (lf 3342661) (lf 3342661))) (node (node (lf 1417261) (lf 12214632502) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 138003608412254) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260479536) (lf 828753600028393480) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 8707709976289488437388) (lf 128655746220096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 1130507969201946632) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 8560172030501967134728) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 954857684640038923) (lf 1155211) (lf 1155211)) (node (lf 9076653869361651925142) (lf 8265096202707324796972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 1103496267982045206) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014640652382) (lf 936830091722801172) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10403111059) (lf 116557561495636) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 918834386253217846) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 134703328297002) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 101166210400294) (lf 3227943) (lf 3227943))) (node (node (lf 6644129827) (lf 1008922871206674456) (lf 6644129827) (lf 6644129827)) (node (lf 114362699776136) (lf 1008916274405441608) (lf 114362699776136) (lf 114362699776136)) (node (lf 1126030764498763978) (lf 134703730999366) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3490133) (lf 999906875724578884) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 123154362794008) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 136353133035596) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 1130534357481406472) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007253) (lf 7010429357724455305228) (lf 2007253) (lf 2007253))) (node (node (lf 253969) (lf 105562444922932) (lf 253969) (lf 253969)) (node (lf 1414162721943142426) (lf 1035927976698888244) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 1130514567479771162) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3318163) (lf 936849887629803542) (lf 3318163) (lf 3318163))) (node (node (lf 10256524826167014998022) (lf 1117015862219309152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55531042054213) (lf 1053942375477182518) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 134701986136112) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244337) (lf 8560226090190170095654) (lf 3244337) (lf 3244337))) (node (node (lf 11074289796) (lf 105564659515436) (lf 11074289796) (lf 11074289796)) (node (lf 120410416455883) (lf 9150621000632472748108) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 1103509465611436106) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 1044949469739286608) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 13422878792) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 15704342628) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 1130514566540247052) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 828753600296828940) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695883) (lf 1116992772475125814) (lf 1695883) (lf 1695883)) (node (lf 4362592315) (lf 1117004865827602484) (lf 4362592315) (lf 4362592315)) (node (lf 15101305045) (lf 1103496268921569316) (lf 15101305045) (lf 15101305045)) (node (lf 3260685) (lf 101165405241370) (lf 3260685) (lf 3260685))) (node (node (lf 10404369013426299748362) (lf 14630469656) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 954875284611965060) (lf 1053944574500438074) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1908841) (lf 16443179078) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 936845484885590064) (lf 3522875) (lf 3522875))) (node (node (lf 1035927981531652230) (lf 14630469684) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162629) (lf 9150639022727563657306) (lf 59928820162629) (lf 59928820162629)) (node (lf 1076488969238724782) (lf 828743704423596040) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3375473))) (node (node (node (lf 1122313) (lf 15435874315) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578662) (lf 7527109346167288709164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112149942421) (lf 134700107087892) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 936825693676290060) (lf 2056413) (lf 2056413))) (node (node (lf 1187977) (lf 105562176782400) (lf 1187977) (lf 1187977)) (node (lf 21475369022) (lf 136347495727156) (lf 21475369022) (lf 21475369022)) (node (lf 123160269373646) (lf 134701315047462) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277079) (lf 8781442902787499622436) (lf 3277079) (lf 3277079))) (node (node (lf 990895282450497676) (lf 123151745187864) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 48933166964745) (lf 9150566950839874437184) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930564976683) (lf 1130517868430622782) (lf 59930564976683) (lf 59930564976683)) (node (lf 3260743) (lf 936856486981271620) (lf 3260743) (lf 3260743))) (node (node (lf 59926403964965) (lf 105565599039546) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323533) (lf 1103463281693196296) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 7231916385199915925512) (lf 974965) (lf 974965)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 1105944) (lf 1138821) (lf 1138821)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 137997836664840) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 936823495189987336) (lf 2056403) (lf 2056403))) (node (node (lf 42334217707533) (lf 1008900883591462956) (lf 42334217707533) (lf 42334217707533)) (node (lf 136902151184567) (lf 8265123224305089069100) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865689) (lf 1130534358420930582) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018081) (lf 936830092259754004) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 8265096208204882935862) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 138002265882666) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 999900283486847014) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 119853479051288) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249731208) (lf 9150639012831959007304) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742797) (lf 16442392646) (lf 7315742797) (lf 7315742797)) (node (lf 3359067) (lf 8560226106682844512324) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 136348502523928) (lf 872488965) (lf 872488965)) (node (lf 4362477615) (lf 126458065109076) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322191048) (lf 1103472078054785036) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147447) (lf 7674512144379207122956) (lf 8121147447) (lf 8121147447))) (node (node (lf 253963) (lf 136348770959412) (lf 253963) (lf 253963)) (node (lf 1126004373065261210) (lf 105559827677236) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066955) (lf 1130534358689366042) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 82469278236694) (lf 3514795) (lf 3514795))) (node (node (lf 100065692762246) (lf 136348770959460) (lf 100065692762246) (lf 100065692762246)) (node (lf 97926681115941660810297348) (lf 8043645209526441345082) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65427854647335) (lf 936845487368699952) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424565) (lf 111063023042602) (lf 3424565) (lf 3424565))) (node (node (lf 10846928735012479320070) (lf 119858310889516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314800843) (lf 9150566961834990714964) (lf 129207314800843) (lf 129207314800843)) (node (lf 909415) (lf 1130525566220091472) (lf 909415) (lf 909415)) (lf 3424613))) (node (node (node (lf 13221601413) (lf 14227767303) (lf 13221601413) (lf 13221601413)) (node (lf 12550856883) (lf 136355146301546) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 1130525561656688652) (lf 1728659) (lf 1728659)) (node (lf 141303956185273) (lf 101164465340428) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 927837190414745734) (lf 981886982408585274) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 96111964126363120197550110) (lf 1035944469373550644) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810645) (lf 1103512761596231716) (lf 1810645) (lf 1810645)) (node (lf 3211535) (lf 7674593222366639472676) (lf 3211535) (lf 3211535))) (node (node (lf 14698373275) (lf 15704342552) (lf 14698373275) (lf 14698373275)) (node (lf 12027736542807803314182) (lf 8486403099391829803072) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274569) (lf 138002669437008) (lf 7047274569) (lf 7047274569)) (node (lf 3408193) (lf 8781560002974881234992) (lf 3408193) (lf 3408193))) (node (node (lf 32438613270563) (lf 15704342580) (lf 32438613270563) (lf 32438613270563)) (node (lf 12249124496039062568972) (lf 9150639026026098540640) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449944145) (lf 666607517547266056) (lf 7449944145) (lf 7449944145)) (lf 3482023))) (node (node (node (lf 9740205143286557491204) (lf 16644104312) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101717107957911) (lf 7822284272944942678060) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098995421161226388) (lf 1130517865612050452) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105565) (lf 828744804740546580) (lf 2105565) (lf 2105565))) (node (node (lf 1712273) (lf 1117002667811340360) (lf 1712273) (lf 1712273)) (node (lf 12953575613) (lf 7527109351664846848054) (lf 12953575613) (lf 12953575613)) (node (lf 193520556818520) (lf 1103496269055787046) (lf 193520556818520) (lf 193520556818520)) (node (lf 3424537) (lf 1044936279626416164) (lf 3424537) (lf 3424537))) (node (node (lf 4228112407) (lf 1116992771199516696) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 1035933474257403968) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164705535475786) (lf 1130531062570352702) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3195211) (lf 127555697705030) (lf 3195211) (lf 3195211))) (node (node (lf 11068532859376786292748) (lf 123157785346106) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854107422429315212) (lf 1103466580228128776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 792708307113869320) (lf 974931) (lf 974931)) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 130304007577765) (lf 109964048269376) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 1130494775062216712) (lf 6376005711) (lf 6376005711)) (node (lf 13651122103079349665842) (lf 936849886690279432) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 109960827576454) (lf 819749693805658123) (lf 109960827576454) (lf 109960827576454)) (node (lf 135802102669463) (lf 900814490185564204) (lf 135802102669463) (lf 135802102669463)) (node (lf 16510599378) (lf 1130494776001740822) (lf 16510599378) (lf 16510599378)) (node (lf 1941725) (lf 7453277320681902964756) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 112156897542155) (lf 1812127763) (lf 1812127763)) (node (lf 141300197744817) (lf 8043645207327418089526) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321425) (lf 1103509463195516966) (lf 15101321425) (lf 15101321425)) (node (lf 3293467) (lf 8560226089090658467876) (lf 3293467) (lf 3293467))) (node (node (lf 1843393) (lf 1116998268757737496) (lf 1843393) (lf 1843393)) (node (lf 57729796874249) (lf 8265096218100487585864) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407546245323) (lf 1130517868833275972) (lf 131407546245323) (lf 131407546245323)) (node (lf 3178833) (lf 127555697705048) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204359) (lf 100064618266648) (lf 1204359) (lf 1204359)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 134699301928968) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056518695862450) (lf 5534689831825006821388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11611021453) (lf 1116987274648551468) (lf 11611021453) (lf 11611021453)) (node (lf 136352328261814) (lf 8486511174787770613804) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691792317210304249880) (lf 1130500273828397082) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3187075) (lf 7674584207470803320854) (lf 3187075) (lf 3187075))) (node (node (lf 10182981044251920580612) (lf 1117012563684425818) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15235326147) (lf 981884781036519478) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 138004279394346) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 909818389160575014) (lf 3391789) (lf 3391789))) (node (node (lf 55528894341157) (lf 126450683117592) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 981896875664425036) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693645) (lf 134706147213382) (lf 7315693645) (lf 7315693645)) (node (lf 3162463) (lf 114355115524166) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483134469) (lf 1105972) (lf 2483134469) (lf 2483134469)) (node (lf 106114751766673) (lf 128657491050586) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 1130500272888872972) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2040055) (lf 675616912738271244) (lf 2040055) (lf 2040055))) (node (node (lf 647215) (lf 981884783653765174) (lf 647215) (lf 647215)) (node (lf 1548475) (lf 954873077803057204) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029609626) (lf 1130500274499485732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 828752501724708890) (lf 3227913) (lf 3227913))) (node (node (lf 1261056275853262868) (lf 426008) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 117111478853765) (lf 900822186766958650) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941351) (lf 1130525564072607792) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424567) (lf 101166881488944) (lf 3424567) (lf 3424567))) (node (node (lf 100617059360931) (lf 136350985551916) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478226456714) (lf 1117009263874310228) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994831) (lf 134706147213400) (lf 131407411994831) (lf 131407411994831)) (lf 3457383))) (node (node (node (lf 73735) (lf 15033491552) (lf 73735) (lf 73735)) (node (lf 837769598262853778) (lf 94564711301164) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 46734814781461) (lf 1103473178103300116) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410180968632) (lf 792710504929165324) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3288473609) (lf 1053944574500093959) (lf 3288473609) (lf 3288473609)) (node (lf 864796144299327662) (lf 1117012562409111604) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510338079) (lf 1130500274633703462) (lf 6510338079) (lf 6510338079)) (node (lf 3178773) (lf 7010555471708161441828) (lf 3178773) (lf 3178773))) (node (node (lf 10403094669) (lf 981879282806915096) (lf 10403094669) (lf 10403094669)) (node (lf 48933166964805) (lf 8633995066380284166208) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093896) (lf 134706147819630) (lf 136355080093896) (lf 136355080093896)) (node (lf 3547567) (lf 1071953475720118320) (lf 3547567) (lf 3547567))) (node (node (lf 90068884478223274941366282) (lf 112162400469046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 16845283398) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315529777) (lf 675614716802023432) (lf 7315529777) (lf 7315529777)) (lf 3506547)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 1062946280693858444) (lf 123158187999296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 134702523547656) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 882780298453483528) (lf 2007251) (lf 2007251))) (node (node (lf 221195) (lf 864785695515344940) (lf 221195) (lf 221195)) (node (lf 135802505322647) (lf 8633995055385167888428) (lf 135802505322647) (lf 135802505322647)) (node (lf 16510599318) (lf 1130507970141470742) (lf 16510599318) (lf 16510599318)) (node (lf 7986864191) (lf 101165002588180) (lf 7986864191) (lf 7986864191))) (node (node (lf 10403094675) (lf 1008922873824018516) (lf 10403094675) (lf 10403094675)) (node (lf 17248559289) (lf 8633977046484216512566) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564942032) (lf 16443179050) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309861) (lf 8191147093527231856678) (lf 3309861) (lf 3309861))) (node (node (lf 2885984291) (lf 1117002666804314136) (lf 2885984291) (lf 2885984291)) (node (lf 128106595131529) (lf 981894676641169480) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126030764565946594) (lf 1103509465208782916) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3391829) (lf 936853182003937342) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 112159514787864) (lf 1335435) (lf 1335435)) (node (lf 12819243183) (lf 13691027532) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 1103509461182251016) (lf 114912858317001) (lf 114912858317001)) (node (lf 958549) (lf 666609713483513868) (lf 958549) (lf 958549))) (node (node (lf 13758734477) (lf 100064886702132) (lf 13758734477) (lf 13758734477)) (node (lf 1414164371814629418) (lf 1116987273641754668) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 1130511268944838682) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 7674638250666331865110) (lf 3252619) (lf 3252619))) (node (node (lf 116558232961156) (lf 1053965465221333003) (lf 116558232961156) (lf 116558232961156)) (node (lf 1613893) (lf 8634085132875273601078) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304034852) (lf 1130507971886301232) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522861) (lf 8560199068592405823526) (lf 3522861) (lf 3522861))) (node (node (lf 94569074278532) (lf 11543150636) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385855918090) (lf 1035940071327170636) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726061) (lf 134703731114058) (lf 15906726061) (lf 15906726061)) (node (lf 3375457) (lf 127550328864838) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 12483387450) (lf 4630814725) (lf 4630814725)) (node (lf 105564995960976) (lf 128657893703776) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107586579) (lf 134699570216972) (lf 6107586579) (lf 6107586579)) (node (lf 2023607) (lf 738667307521572876) (lf 2023607) (lf 2023607))) (node (node (lf 1433745) (lf 100064887078966) (lf 1433745) (lf 1433745)) (node (lf 1564735) (lf 1008918473160097844) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 1103489671851704356) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 792718202718519322) (lf 3178765) (lf 3178765))) (node (node (lf 10404224882845061103626) (lf 13422362648) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 918844288368394372) (lf 8043735281518988918842) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1108013067185963174) (lf 134702926594110) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440955) (lf 882802288686039088) (lf 3440955) (lf 3440955))) (node (node (lf 819750800901554310) (lf 13422362676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 1053962166686482522) (lf 44535388921925) (lf 44535388921925)) (node (lf 1076488969238724782) (lf 1103512766159634536) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3506539))) (node (node (node (lf 1122439) (lf 819211) (lf 1122439) (lf 1122439)) (node (lf 1387172460461588500) (lf 8043600165833586163756) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 102762974708232082422267924) (lf 134702523645972) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 25502318700) (lf 101164465717260) (lf 25502318700) (lf 25502318700))) (node (node (lf 1187981) (lf 918839882200645643) (lf 1187981) (lf 1187981)) (node (lf 105015844192430) (lf 1117015860944044084) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101321435) (lf 1130507971215212582) (lf 15101321435) (lf 15101321435)) (node (lf 3162391) (lf 792723700276658212) (lf 3162391) (lf 3162391))) (node (node (lf 1548429) (lf 1116987273641295896) (lf 1548429) (lf 1548429)) (node (lf 57729796874311) (lf 8634031095177303195712) (lf 57729796874311) (lf 57729796874311)) (node (lf 16644907208) (lf 138001460543550) (lf 16644907208) (lf 16644907208)) (node (lf 3162439) (lf 999903583229689918) (lf 3162439) (lf 3162439))) (node (node (lf 26941055131685) (lf 126456051843126) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 138004682154094) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657385143260282928) (lf 747672309632122888) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1103489669972656136) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 936823494653034504) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 954857688331354156) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 954857685714108460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 1130517865746268182) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014640652350) (lf 81369766608916) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12013723795) (lf 1053958868151468043) (lf 12013723795) (lf 12013723795)) (node (lf 4765294659) (lf 8633995060882726027318) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 138001863180330) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 116554944118808) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249731208) (lf 9150593976835685220424) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 138002265882694) (lf 1941613) (lf 1941613)) (node (lf 3539285) (lf 1044942872669372484) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597603) (lf 123154631229464) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 119860995244116) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 1103463281961631756) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 112155286732811) (lf 385041) (lf 385041)) (node (lf 105015911276699) (lf 1116992771199516724) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224209946) (lf 1130517866014703642) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 101165136805910) (lf 3350935) (lf 3350935))) (node (node (lf 10256632912558071889926) (lf 126453166162020) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 55531042086981) (lf 1116992771199893558) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 138000521019440) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 101166881308714) (lf 3309873) (lf 3309873))) (node (node (lf 94569074278532) (lf 109962706092076) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206509478091) (lf 9150639015030982262860) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960551) (lf 1103512764146368586) (lf 7449960551) (lf 7449960551)) (node (lf 3514795) (lf 1071971067906162768) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 13422911560) (lf 13221568645) (lf 13221568645)) (node (lf 3959857203) (lf 16643981412) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 1103496267310956556) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 747674508655378444) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433735) (lf 864793387331960843) (lf 1433735) (lf 1433735)) (node (lf 4362592311) (lf 981901273039798324) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1130517866685792292) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 936833390794637338) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 15033171992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630151028807) (lf 8634112156672061128762) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274597) (lf 16845832262) (lf 7047274597) (lf 7047274597)) (node (lf 3277119) (lf 96762929397808) (lf 3277119) (lf 3277119))) (node (node (lf 8486322024707295297670) (lf 15033172020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 1035951066443448416) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976937) (lf 7231790284410349322248) (lf 7449976937) (lf 7449976937)) (lf 3408241))) (node (node (node (lf 9739988966106397196292) (lf 15436177510) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11437512784544503578646) (lf 8043618180232095678508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 137998641971220) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056381) (lf 76971720097804) (lf 2056381) (lf 2056381))) (node (node (lf 11879456905) (lf 105559827677195) (lf 11879456905) (lf 11879456905)) (node (lf 21475369008) (lf 1117019159478976564) (lf 21475369008) (lf 21475369008)) (node (lf 1843297) (lf 137999849930790) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 909828290805055524) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 128649974415384) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 1008911876358930496) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801099) (lf 138001460691006) (lf 61030076801099) (lf 61030076801099)) (node (lf 3293511) (lf 107764488273988) (lf 3293511) (lf 3293511))) (node (node (lf 26941055082509) (lf 109963645616186) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1130484879457419272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 792708305905909768) (lf 958563) (lf 958563)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 196619) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 123158724870216) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1103492968507588616) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 8191291192222633558024) (lf 2056371) (lf 2056371))) (node (node (lf 42334217674757) (lf 1008900880973791243) (lf 42334217674757) (lf 42334217674757)) (node (lf 12886417590) (lf 981879283478380588) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769417) (lf 1130493676758532122) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018049) (lf 8191291198819703324692) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 1008926169741606923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5570617411) (lf 954863183272247350) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 138002668585002) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 1044936279760633894) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 1053962166686400536) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 8265096220299510841420) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 16845045830) (lf 7315742765) (lf 7315742765)) (node (lf 3391835) (lf 999906875724726340) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 11543085063) (lf 1409359877) (lf 1409359877)) (node (lf 4362477613) (lf 128657088397396) (lf 4362477613) (lf 4362477613)) (node (lf 8265082710607389065360) (lf 1130493675819008012) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974951) (lf 666609716570521612) (lf 974951) (lf 974951))) (node (node (lf 385035) (lf 837769595309211702) (lf 385035) (lf 385035)) (node (lf 1126003273486450842) (lf 1035933474257109044) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122610245001371) (lf 1103473179177041956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 999881586957139990) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 1117019160485757030) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111478853827) (lf 864793389747929146) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798886) (lf 1103496269726875696) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 12348751914) (lf 3473717) (lf 3473717))) (node (node (lf 10847144907794593103878) (lf 123156845821996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314768067) (lf 1008922871475208276) (lf 129207314768067) (lf 129207314768067)) (node (lf 909391) (lf 1103509466014089296) (lf 909391) (lf 909391)) (lf 3457381))) (node (node (node (lf 11074183301) (lf 14227767307) (lf 11074183301) (lf 11074183301)) (node (lf 12282388643) (lf 864785690750517292) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1103509461450686476) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284712) (lf 855760899175432204) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1187857) (lf 981886979388424203) (lf 1187857) (lf 1187857)) (node (lf 106115691405495) (lf 1117009263874179124) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810637) (lf 1130534359360454692) (lf 1810637) (lf 1810637)) (node (lf 3244303) (lf 101166075953188) (lf 3244303) (lf 3244303))) (node (node (lf 981886983751221386) (lf 16643981336) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12027736546106405347334) (lf 8633977051981774651456) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032805) (lf 16443179096) (lf 8121032805) (lf 8121032805)) (node (lf 3440961) (lf 936845485422542896) (lf 3440961) (lf 3440961))) (node (node (lf 58827831877675) (lf 16643981364) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124497688531337228) (lf 1053968763756265572) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449944113) (lf 828744803935240200) (lf 7449944113) (lf 7449944113)) (lf 3539313))) (node (node (node (lf 9740205143287027277830) (lf 16643981323) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 105015777091751) (lf 8043645201829859950636) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1103509461987557396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105533) (lf 7674584206371291693076) (lf 2105533) (lf 2105533))) (node (node (lf 14027202705) (lf 954875280517398604) (lf 14027202705) (lf 14027202705)) (node (lf 106115691389105) (lf 8043618185729653817398) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818512) (lf 1130517866820010022) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162395) (lf 7674728330355460833316) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 102261292744728) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 1053947873035321408) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164705535475754) (lf 1130534361105285182) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3244363) (lf 130854232637510) (lf 3244363) (lf 3244363))) (node (node (lf 11068532857727317475340) (lf 12483067962) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898083468) (lf 1130488177992351752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 8191147077034557440008) (lf 974899) (lf 974899)) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 130304007577741) (lf 112163071557696) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 137997836435464) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 101164197281800) (lf 2023669) (lf 2023669))) (node (node (lf 109960827576452) (lf 819749699509993516) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015642841239) (lf 8043699245025388494892) (lf 105015642841239) (lf 105015642841239)) (node (lf 14899888278) (lf 137998775959574) (lf 14899888278) (lf 14899888278)) (node (lf 1941693) (lf 7674638249566820237332) (lf 1941693) (lf 1941693))) (node (node (lf 3422773267) (lf 112159514984524) (lf 3422773267) (lf 3422773267)) (node (lf 17248559295) (lf 864791190724673590) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 1130534359494672422) (lf 17248821471) (lf 17248821471)) (node (lf 3178789) (lf 101166210170918) (lf 3178789) (lf 3178789))) (node (node (lf 15033958544) (lf 954873077803057176) (lf 15033958544) (lf 15033958544)) (node (lf 57730333745161) (lf 954873078876897352) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307900334283) (lf 134703328460868) (lf 130307900334283) (lf 130307900334283)) (node (lf 3244369) (lf 130854232637528) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 100064886702104) (lf 1335431) (lf 1335431)) (node (lf 7449468967) (lf 116561923440716) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 137997836812296) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 5682263784414951669772) (lf 2007157) (lf 2007157))) (node (node (lf 112711552868493) (lf 1116987274916986924) (lf 112711552868493) (lf 112711552868493)) (node (lf 16644571321) (lf 8634085127377715462188) (lf 16644571321) (lf 16644571321)) (node (lf 12691900403601361141784) (lf 134702523695130) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139))) (node (node (lf 83418980840614172431630340) (lf 123154362826848) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 14161633475) (lf 8634058111277509328950) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 138004682096682) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 936839987327451174) (lf 3440941) (lf 3440941))) (node (node (lf 55528894275589) (lf 128649974808600) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979607107) (lf 9150566957436944203852) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693613) (lf 138004682096710) (lf 7315693613) (lf 7315693613)) (node (lf 3211615) (lf 999913472794427462) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630618117) (lf 425995) (lf 4630618117) (lf 4630618117)) (node (lf 864788446912544912) (lf 136354072559706) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 134702523580428) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 675616914617319436) (lf 16712130743) (lf 16712130743))) (node (node (lf 81605370723245044590002182) (lf 1008906381149601846) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953559213) (lf 1008916274136809524) (lf 12953559213) (lf 12953559213)) (node (lf 9224362949183415074970) (lf 134702523777060) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 828753601236353050) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 12214255640) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 8486403096093294919738) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787996386) (lf 1103509463866605616) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3522871) (lf 909828291610361904) (lf 3522871) (lf 3522871))) (node (node (lf 127005338427555) (lf 12214255668) (lf 127005338427555) (lf 127005338427555)) (node (lf 8634058123378647646346) (lf 9150639019429028773972) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994799) (lf 138004682096728) (lf 131407411994799) (lf 131407411994799)) (lf 3359083))) (node (node (node (lf 188423) (lf 15033171979) (lf 188423) (lf 188423)) (node (lf 1387172460461703204) (lf 1035922479140732972) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48933972254741) (lf 137998641741844) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056427) (lf 8191147079233580695564) (lf 2056427) (lf 2056427))) (node (node (lf 5435957257) (lf 1053944574500093963) (lf 5435957257) (lf 5435957257)) (node (lf 105565935583414) (lf 123152013983796) (lf 105565935583414) (lf 105565935583414)) (node (lf 6376087631) (lf 101166210785318) (lf 6376087631) (lf 6376087631)) (node (lf 3195157) (lf 792723699068698660) (lf 3195157) (lf 3195157))) (node (node (lf 1220749) (lf 1008900880973791256) (lf 1220749) (lf 1220749)) (node (lf 57729259987013) (lf 9150503900445091135552) (lf 57729259987013) (lf 57729259987013)) (node (lf 16644907238) (lf 138004682702958) (lf 16644907238) (lf 16644907238)) (node (lf 3178821) (lf 104465953243198) (lf 3178821) (lf 3178821))) (node (node (lf 90068884532267570048622602) (lf 116560447045686) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849541) (lf 138002266234954) (lf 121509793849541) (lf 121509793849541)) (node (lf 7047094321) (lf 6493947543058389352456) (lf 7047094321) (lf 7047094321)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 3441023) (lf 286731) (lf 286731)) (node (lf 1062952877965025420) (lf 12885721152) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989319) (lf 138001058430984) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 7674728314962298044424) (lf 2007219) (lf 2007219))) (node (node (lf 352267) (lf 864785690750451723) (lf 352267) (lf 352267)) (node (lf 7010591510958326464662) (lf 9150503889449974857772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254830104726) (lf 137998776188950) (lf 135254830104726) (lf 135254830104726)) (node (lf 7986733119) (lf 7674728321559367811092) (lf 7986733119) (lf 7986733119))) (node (node (lf 12013707411) (lf 1008922871206674443) (lf 12013707411) (lf 12013707411)) (node (lf 17248559281) (lf 9150485880549023481910) (lf 17248559281) (lf 17248559281)) (node (lf 1859683) (lf 16845832234) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 112156897542168) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035209) (lf 8486484168583169130568) (lf 128107132035209) (lf 128107132035209)) (node (lf 1126030764565946570) (lf 1103512763743715396) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3424597) (lf 936856480001867844) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 116557292929048) (lf 1597579) (lf 1597579)) (node (lf 16040468655) (lf 126457528238156) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 1130531058946473992) (lf 123709085573325) (lf 123709085573325)) (node (lf 958517) (lf 6493920523659648335884) (lf 958517) (lf 958517))) (node (node (lf 7527046280383705464964) (lf 102263909990452) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1414164371814629402) (lf 9150638997438796218412) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 50033349713947) (lf 137999044624410) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 792716003695263766) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1053965467436007520) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 9150593966940080570422) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1103489672657010736) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 8781559997477323096102) (lf 3178801) (lf 3178801))) (node (node (lf 11544076450) (lf 100067101294636) (lf 11544076450) (lf 11544076450)) (node (lf 99740291233317385788735498) (lf 1053954470105088076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 138002265997386) (lf 15906480301) (lf 15906480301)) (node (lf 3408225) (lf 8781695125257353756746) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 12886007872) (lf 9463472261) (lf 9463472261)) (node (lf 105564995944592) (lf 136354475212896) (lf 105564995944592) (lf 105564995944592)) (node (lf 1745107) (lf 137998105100300) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 828752500785184780) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 1053942375476805643) (lf 1695889) (lf 1695889)) (node (lf 35738356244535) (lf 112156897542196) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 134701180829732) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 909828290133966874) (lf 3195149) (lf 3195149))) (node (node (lf 10404368998033136959498) (lf 13690830872) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 954873085387358340) (lf 8486484160886587736122) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108016365787996326) (lf 138001461477438) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473723) (lf 7674728336952530599984) (lf 3473723) (lf 3473723))) (node (node (lf 1035923583015338118) (lf 13690830900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 1117012562409193562) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344681134) (lf 5460866824533992112136) (lf 131407344681134) (lf 131407344681134)) (lf 3539307))) (node (node (node (lf 1237127) (lf 1138788) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 8633895976193365557292) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 138001058529300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105595) (lf 7674728317161321299980) (lf 2105595) (lf 2105595))) (node (node (lf 11879456909) (lf 981890277923356683) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 126450683117620) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 1103489671985922086) (lf 15101321423) (lf 15101321423)) (node (lf 3211543) (lf 8191147092427720228900) (lf 3211543) (lf 3211543))) (node (node (lf 1810573) (lf 109955995041816) (lf 1810573) (lf 1810573)) (node (lf 44535120453641) (lf 981890278594658368) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 1130514569895690302) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 1071961177267748926) (lf 3211591) (lf 3211591))) (node (node (lf 26941055131661) (lf 128655075131446) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 1103458883646619656) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385142991847472) (lf 7674593206973476683784) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959367) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719403) (lf 112163608428616) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 1130511267736879112) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 74772696842248) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 981879282806915083) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651826838) (lf 8634031084182186917932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 1130525562327777302) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014640521278) (lf 999880487445512212) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14161207443) (lf 1117009263874179079) (lf 14161207443) (lf 14161207443)) (node (lf 5033730115) (lf 9150503894947532996662) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 16442245162) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 1117009263874179096) (lf 12013838499) (lf 12013838499)) (node (lf 127556839309448) (lf 1117002666804543560) (lf 127556839309448) (lf 127556839309448)) (node (lf 893035) (lf 134704133701702) (lf 893035) (lf 893035)) (node (lf 3277145) (lf 909834882774548548) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 9328951320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176731410598) (lf 123159530176596) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 123709085556881) (lf 1130484879725854732) (lf 123709085556881) (lf 123709085556881)) (node (lf 991351) (lf 666609715362562060) (lf 991351) (lf 991351))) (node (node (lf 647185) (lf 123154631229492) (lf 647185) (lf 647185)) (node (lf 1126004373065261234) (lf 900825483422728244) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1558295504352788506) (lf 137999044771866) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3449251) (lf 882787995034877974) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856606773254) (lf 128649974808587) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97926090784102505085681668) (lf 8634112154473037873206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 56631493189671) (lf 1103492971191943216) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375413) (lf 855780690384781354) (lf 3375413) (lf 3375413))) (node (node (lf 11544076420) (lf 112161729380396) (lf 11544076420) (lf 11544076420)) (node (lf 129206375243971) (lf 8265123246295321624660) (lf 129206375243971) (lf 129206375243971)) (node (lf 909419) (lf 1130534361910591562) (lf 909419) (lf 909419)) (node (lf 3375461) (lf 1071984262045827160) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 13690830855) (lf 10000375941) (lf 10000375941)) (node (lf 3557187619) (lf 128658296356966) (lf 3557187619) (lf 3557187619)) (node (lf 1794259) (lf 1130517865075179532) (lf 1794259) (lf 1794259)) (node (lf 1693419988130267224) (lf 7674593209172499939340) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695879) (lf 918836583665713163) (lf 1695879) (lf 1695879)) (node (lf 4362592287) (lf 1008922871206674484) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 134701180977188) (lf 1843421) (lf 1843421)) (node (lf 3326221) (lf 828753601907441700) (lf 3326221) (lf 3326221))) (node (node (lf 12550627475) (lf 819224) (lf 12550627475) (lf 12550627475)) (node (lf 12027628456416746422278) (lf 8043681241621995257920) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755045) (lf 138002266783818) (lf 66527500755045) (lf 66527500755045)) (node (lf 3350935) (lf 999895880608301104) (lf 3350935) (lf 3350935))) (node (node (lf 32438747504683) (lf 819252) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551661581) (lf 1053965465221365856) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976913) (lf 666607516339306504) (lf 7449976913) (lf 7449976913)) (lf 3441009))) (node (node (node (lf 79791760533807327459983364) (lf 15704580202) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11437512780695877238806) (lf 8633913990591875072044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653364932) (lf 1130514567077117972) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105589) (lf 999876089399001100) (lf 2105589) (lf 2105589))) (node (node (lf 14026940553) (lf 1053947873035026443) (lf 14026940553) (lf 14026940553)) (node (lf 106115691421881) (lf 1117021358502264884) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690018385) (lf 1103492970520854566) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326231) (lf 936849888569327652) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 981884780365135896) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852101) (lf 8634085138372831739968) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 1130525565012131902) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342663) (lf 114361557975110) (lf 3342663) (lf 3342663))) (node (node (lf 59926403915789) (lf 116560715481146) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 1103464381204840456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 7453277314084833198088) (lf 958547) (lf 958547)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 1138712) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 13422592072) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1130514566271811592) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 8560226073697495678984) (lf 1859795) (lf 1859795))) (node (node (lf 9887652990688889487364) (lf 1008900883859898412) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 136352328261814) (lf 8634058105779951190060) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287234073) (lf 1130494776270176282) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 8781587009179482718228) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 1008926172627337306) (lf 1220629) (lf 1220629)) (node (lf 6644359235) (lf 8634031089679745056822) (lf 6644359235) (lf 6644359235)) (node (lf 15772442819) (lf 16845045802) (lf 15772442819) (lf 15772442819)) (node (lf 3244331) (lf 1071957877524906022) (lf 3244331) (lf 3244331))) (node (node (lf 1017911383462019235) (lf 1117012562409111576) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 50033081294923) (lf 954875277900152908) (lf 50033081294923) (lf 50033081294923)) (node (lf 893029) (lf 134705073340486) (lf 893029) (lf 893029)) (node (lf 3440987) (lf 1071964470836396100) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 11543830572) (lf 2483101701) (lf 2483101701)) (node (lf 4362477585) (lf 136353669906516) (lf 4362477585) (lf 4362477585)) (node (lf 941365585509941392) (lf 1130494775330652172) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974903) (lf 8191020978444014092300) (lf 974903) (lf 974903))) (node (node (lf 253959) (lf 837769595577647158) (lf 253959) (lf 253959)) (node (lf 1126004372998078618) (lf 1053947873035026484) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 120410684874907) (lf 134701180600356) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 936831191771381782) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346069) (lf 1117019160754192486) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747289283) (lf 8633941019886220738618) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643239) (lf 1130517867491098672) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506485) (lf 1071967769371164714) (lf 3506485) (lf 3506485))) (node (node (lf 10847144912192639614982) (lf 11543543852) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478226456770) (lf 9150593983432754987092) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 909359) (lf 1103512764549021776) (lf 909359) (lf 909359)) (lf 3506533))) (node (node (node (lf 13221666949) (lf 14228217940) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 918828887084269612) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1103512759985618956) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360888) (lf 909804095509184524) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1140957193) (lf 981886982677020730) (lf 1140957193) (lf 1140957193)) (node (lf 106115691405487) (lf 1008926169741606964) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 134701314818086) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 855774093314965540) (lf 3260687) (lf 3260687))) (node (node (lf 1269909) (lf 864785690750451736) (lf 1269909) (lf 1269909)) (node (lf 12027736546106338197510) (lf 9150485886046581620800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047258185) (lf 134705074077790) (lf 7047258185) (lf 7047258185)) (node (lf 3473729) (lf 8560226095687728234544) (lf 3473729) (lf 3473729))) (node (node (lf 58827831894059) (lf 102266795671606) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 1117019159478976612) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449747505) (lf 7231799291609604079624) (lf 7449747505) (lf 7449747505)) (lf 3359091))) (node (node (node (lf 79174032212100) (lf 16644137080) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015777091735) (lf 8633941012189639344172) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653250196) (lf 1130531059751780372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007277) (lf 828753600833699860) (lf 2007277) (lf 2007277))) (node (node (lf 1204243) (lf 981896874993221643) (lf 1204243) (lf 1204243)) (node (lf 12953575609) (lf 8633913996089433210934) (lf 12953575609) (lf 12953575609)) (node (lf 193520556769360) (lf 134701315194918) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195163) (lf 936838887815823396) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 981890277923356696) (lf 6375858207) (lf 6375858207)) (node (lf 57729259970569) (lf 8634112159970596012096) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164705535279146) (lf 134703328313412) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3375437) (lf 111063023157322) (lf 3375437) (lf 3375437))) (node (node (lf 11068532859376786243596) (lf 126456320278586) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 1103472077786349576) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 855785093397463048) (lf 811091) (lf 811091)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 846773498580074636) (lf 116561118134336) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302214727) (lf 1103478674856214536) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 1044936277747367944) (lf 2056437) (lf 2056437))) (node (node (lf 1138699) (lf 837764092583575559) (lf 1138699) (lf 1138699)) (node (lf 100617327796375) (lf 8265060173910305767468) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254830104726) (lf 1130500273559961622) (lf 135254830104726) (lf 135254830104726)) (node (lf 1810621) (lf 792714904183635988) (lf 1810621) (lf 1810621))) (node (node (lf 5570256915) (lf 1053954470104891403) (lf 5570256915) (lf 5570256915)) (node (lf 12953559217) (lf 9150449851752004452406) (lf 12953559217) (lf 12953559217)) (node (lf 15101305041) (lf 134701985955882) (lf 15101305041) (lf 15101305041)) (node (lf 3195173) (lf 828759099599880230) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 1008916274136809496) (lf 1335331) (lf 1335331)) (node (lf 128107132035269) (lf 9150539933640156676168) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411962059) (lf 138001863344196) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342673) (lf 1071984267011932264) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 102263909990424) (lf 1597575) (lf 1597575)) (node (lf 7449600047) (lf 119860458373196) (lf 7449600047) (lf 7449600047)) (node (lf 6510223433) (lf 1103503963624030216) (lf 6510223433) (lf 6510223433)) (node (lf 991349) (lf 6051198665889813790732) (lf 991349) (lf 991349))) (node (node (lf 11610988677) (lf 100064618266676) (lf 11610988677) (lf 11610988677)) (node (lf 1531963) (lf 9150593961442522431532) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 138001058578458) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 7674593214670058078230) (lf 3219847) (lf 3219847))) (node (node (lf 14295408787) (lf 123152013983755) (lf 14295408787) (lf 14295408787)) (node (lf 15235375299) (lf 9150566945342316298294) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 101166881873968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 91265371258918) (lf 3457325) (lf 3457325))) (node (node (lf 10773132750418740527108) (lf 136347495727128) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99739700883462732043010058) (lf 1008918473428697164) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 1103496271471706186) (lf 7315497005) (lf 7315497005)) (node (lf 3277151) (lf 1044949469739221062) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 1138740) (lf 2483200005) (lf 2483200005)) (node (lf 105564995961004) (lf 15033204832) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 138001058463756) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 693631311247785996) (lf 2023655) (lf 2023655))) (node (node (lf 1187979) (lf 1008906378532012043) (lf 1187979) (lf 1187979)) (node (lf 1581245) (lf 109957874253876) (lf 1581245) (lf 1581245)) (node (lf 9224371956382669815962) (lf 138001058660388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 936833390257455130) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 12482723864) (lf 50031738740763) (lf 50031738740763)) (node (lf 954875284611965122) (lf 9150485882748046737466) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9076870068535266394278) (lf 1103512762401538096) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 936849889374634032) (lf 3359035) (lf 3359035))) (node (node (lf 127005875298467) (lf 12482723892) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 8486511200076538052698) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407344877774) (lf 1103509466953613406) (lf 131407344877774) (lf 131407344877774)) (lf 3391851))) (node (node (node (lf 319495) (lf 15033524320) (lf 319495) (lf 319495)) (node (lf 1387172460461703188) (lf 1116987273641361452) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308436063486623812) (lf 1103478675661520916) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056411) (lf 909828289194442764) (lf 2056411) (lf 2056411))) (node (node (lf 5436219409) (lf 1053944576715079738) (lf 5436219409) (lf 5436219409)) (node (lf 105565935583406) (lf 1035951066443415604) (lf 105565935583406) (lf 105565935583406)) (node (lf 6376087583) (lf 134702523793446) (lf 6376087583) (lf 6376087583)) (node (lf 3227925) (lf 7453277329477995986980) (lf 3227925) (lf 3227925))) (node (node (lf 1548437) (lf 94564711235608) (lf 1548437) (lf 1548437)) (node (lf 40136939708425) (lf 8043735284817523802176) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638249672) (lf 1130511271360757822) (lf 15638249672) (lf 15638249672)) (node (lf 3195205) (lf 909831590682116158) (lf 3195205) (lf 3195205))) (node (node (lf 90068884532267569981440010) (lf 123157516910646) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 138002668888144) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657385143260479568) (lf 6493992579054663139336) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 1062952877763625100) (lf 126456722931776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 1103486371437723656) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 882780299661443080) (lf 2056439) (lf 2056439))) (node (node (lf 614411) (lf 918828887084204043) (lf 614411) (lf 614411)) (node (lf 9076653869361651925158) (lf 8043735273822407524396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 1130514567211335702) (lf 53332287332425) (lf 53332287332425)) (node (lf 7449862207) (lf 882786896731209748) (lf 7449862207) (lf 7449862207))) (node (node (lf 14161191059) (lf 1008922874092453972) (lf 14161191059) (lf 14161191059)) (node (lf 9445602264933595545776) (lf 8265060179407863906358) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 138001460477994) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 882806693175001126) (lf 3211559) (lf 3211559))) (node (node (lf 3422904355) (lf 1117004865827602456) (lf 3422904355) (lf 3422904355)) (node (lf 127557309112516) (lf 9150566955237920948296) (lf 127557309112516) (lf 127557309112516)) (node (lf 1126029664987136202) (lf 1130534361507938372) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 3473749) (lf 107758045675588) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 116557561364504) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 128656551526476) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 1103512759717183496) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040053) (lf 828743704692031500) (lf 2040053) (lf 2040053))) (node (node (lf 139275) (lf 105557411659787) (lf 139275) (lf 139275)) (node (lf 1414164371814563866) (lf 1008906378532012084) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275530) (lf 909811794976522266) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3285391) (lf 855785094336987158) (lf 3285391) (lf 3285391))) (node (node (lf 84022336846697872777953286) (lf 1117015861950873696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55530505183301) (lf 1035927976699265078) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 1130511270421233712) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211569) (lf 936839987864404006) (lf 3211569) (lf 3211569))) (node (node (lf 94569074278532) (lf 102266124582956) (lf 94569074278532) (lf 94569074278532)) (node (lf 113813212455107) (lf 1117004865827799116) (lf 113813212455107) (lf 113813212455107)) (node (lf 130307833036972) (lf 1130525565817438282) (lf 130307833036972) (lf 130307833036972)) (node (lf 3440993) (lf 999913472794493008) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 12885426187) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 15435874404) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 1103492968776024076) (lf 14698586323) (lf 14698586323)) (node (lf 13872496543863466164312) (lf 7010501415318493364236) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433739) (lf 1116992772206690358) (lf 1433739) (lf 1433739)) (node (lf 35738356244511) (lf 1053954470104891444) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810651) (lf 1103492970386636836) (lf 1810651) (lf 1810651)) (node (lf 3244301) (lf 936849887898239002) (lf 3244301) (lf 3244301))) (node (node (lf 10404369013426501148682) (lf 14227767320) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 954875284410613892) (lf 8634058113476532584506) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365720846502) (lf 134703329247300) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506491) (lf 882802289893998640) (lf 3506491) (lf 3506491))) (node (node (lf 1035927981061849222) (lf 14227767348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 8634112174264247173210) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 630578717441228808) (lf 131407076245678) (lf 131407076245678)) (lf 3285391))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (node (lf 34638307581975) (lf 9150404810258172526636) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308436063486509076) (lf 1130507970007253012) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056429) (lf 909804095509413900) (lf 2056429) (lf 2056429))) (node (node (lf 14026940557) (lf 1008911876090232843) (lf 14026940557) (lf 14026940557)) (node (lf 175926223028272) (lf 128649974808628) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 1130511269750145062) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 8560081973902582349860) (lf 3227927) (lf 3227927))) (node (node (lf 14832279693) (lf 116553870114840) (lf 14832279693) (lf 14832279693)) (node (lf 57730333745223) (lf 8634058116775067467840) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030211084331) (lf 1103496270666399806) (lf 61030211084331) (lf 61030211084331)) (node (lf 3227975) (lf 107764488126532) (lf 3227975) (lf 3227975))) (node (node (lf 24741897609229) (lf 136351656640566) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1130480481410842632) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657384043480219696) (lf 747672310840082440) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 196615) (lf 1106053) (lf 1106053)) (node (lf 3288719399) (lf 116561655005256) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 134699301781512) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 1044909887320539144) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 981879286095626284) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 9150539918246993887276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 1103509462121775126) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014103650366) (lf 7674755343157132083220) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12013756563) (lf 1117009264881107028) (lf 12013756563) (lf 12013756563)) (node (lf 5570601027) (lf 8043735279319965663286) (lf 5570601027) (lf 5570601027)) (node (lf 15772475619) (lf 16844898346) (lf 15772475619) (lf 15772475619)) (node (lf 3326247) (lf 101166210547750) (lf 3326247) (lf 3326247))) (node (node (lf 15235063971) (lf 1008926169741606936) (lf 15235063971) (lf 15235063971)) (node (lf 127557309112456) (lf 8634112164368642523208) (lf 127557309112456) (lf 127557309112456)) (node (lf 7315742821) (lf 138002668585030) (lf 7315742821) (lf 7315742821)) (node (lf 3342681) (lf 936856480538820676) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1089541) (lf 126452897726488) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 14227898452) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 1130488178260787212) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147495) (lf 7453151215494289850380) (lf 8121147495) (lf 8121147495))) (node (node (lf 90119) (lf 136348502523956) (lf 90119) (lf 90119)) (node (lf 9224227824150620029082) (lf 981890277923356724) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350219) (lf 1130525562596212762) (lf 122610379350219) (lf 122610379350219)) (node (lf 3482023) (lf 936831191234428950) (lf 3482023) (lf 3482023))) (node (node (lf 12282159251) (lf 128652189450340) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 9150639002936354357302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 1130514568956166192) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391797) (lf 96761721258026) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 981901273710936148) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960527) (lf 134704133767248) (lf 7449960527) (lf 7449960527)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 13690830859) (lf 11074117765) (lf 11074117765)) (node (lf 3959873587) (lf 136354877866086) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 137998105247756) (lf 1728707) (lf 1728707)) (node (lf 136905775456441) (lf 792710503452721164) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695919) (lf 954865384912748602) (lf 1695919) (lf 1695919)) (node (lf 4228341815) (lf 116554944118836) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 1103509463061299236) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 747687702794911780) (lf 3162383) (lf 3162383))) (node (node (lf 14698111123) (lf 15435874328) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 900825485301841984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 134704134553680) (lf 8121032807) (lf 8121032807)) (node (lf 3375425) (lf 909823887658270768) (lf 3375425) (lf 3375425))) (node (node (lf 58827026571307) (lf 15435874356) (lf 58827026571307) (lf 58827026571307)) (node (lf 12249124497688531386380) (lf 1117015860944076896) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449976881) (lf 7674512142180183867400) (lf 7449976881) (lf 7449976881)) (lf 3457393))) (node (node (node (lf 9740205138888510980100) (lf 15704612970) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101717107957927) (lf 7379562415175108132908) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364884) (lf 936830094205911060) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105581) (lf 8560226075896518934540) (lf 2105581) (lf 2105581))) (node (node (lf 1450129) (lf 918844280247222283) (lf 1450129) (lf 1450129)) (node (lf 106115691421873) (lf 7379535399074901999670) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457315920) (lf 1130514568285077542) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408153) (lf 101166076330020) (lf 3408153) (lf 3408153))) (node (node (lf 6375596059) (lf 1053942375476805656) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874309) (lf 9150593972437638709312) (lf 57729796874309) (lf 57729796874309)) (node (lf 58830516477995) (lf 1103509464806129726) (lf 58830516477995) (lf 58830516477995)) (node (lf 3162443) (lf 12348751942) (lf 3162443) (lf 3162443))) (node (node (lf 11068532859376786292772) (lf 119859250413626) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898132620) (lf 1130485978969063432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 7674638242969750470664) (lf 974947) (lf 974947)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 94567328481304) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 126457259802696) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 1103496267042521096) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 8781587002582412951560) (lf 1859763) (lf 1859763))) (node (node (lf 9887797105876965343236) (lf 94564711235595) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 136352328261814) (lf 9150566939844758159404) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769369) (lf 84670247419930) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303889002688) (lf 1044916484390453268) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 46732801122323) (lf 1053962166686400523) (lf 46732801122323) (lf 46732801122323)) (node (lf 13624713411) (lf 9150539923744552026166) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 138003608223786) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 7674728331454972461094) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 123152013983768) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 9150539935839179931724) (lf 50032947060803) (lf 50032947060803)) (node (lf 893005) (lf 138003608223814) (lf 893005) (lf 893005)) (node (lf 3473755) (lf 1044946171204288582) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 11543085067) (lf 4630585349) (lf 4630585349)) (node (lf 11215908654132681342992) (lf 14630551642) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322190992) (lf 137998104870924) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798647) (lf 8559955859918876213260) (lf 7986798647) (lf 7986798647))) (node (node (lf 385055) (lf 918834384642424843) (lf 385055) (lf 385055)) (node (lf 12953559227) (lf 1116998268757737524) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029675210) (lf 137999715483684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 8191291199919214952470) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 1117021359777448042) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747322053) (lf 9150449853951027707962) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777063) (lf 134701986283568) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522869) (lf 114355115524138) (lf 3522869) (lf 3522869))) (node (node (lf 10847144912193109417990) (lf 126455380754476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043708269824413548682) (lf 1035944469373681748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960551) (lf 1130534362313244752) (lf 7449960551) (lf 7449960551)) (lf 3539301))) (node (node (node (lf 13221798021) (lf 14630469643) (lf 13221798021) (lf 13221798021)) (node (lf 12550824099) (lf 954857684640104492) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 1130534357749841932) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 828759097855049740) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3288473613) (lf 1008908580441292858) (lf 3288473613) (lf 3288473613)) (node (lf 106115691372719) (lf 119853479051316) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338139) (lf 137999849701414) (lf 6510338139) (lf 6510338139)) (node (lf 3293455) (lf 90164651442212) (lf 3293455) (lf 3293455))) (node (node (lf 1269901) (lf 900814488306286616) (lf 1269901) (lf 1269901)) (node (lf 1646665) (lf 8043699256020504772672) (lf 1646665) (lf 1646665)) (node (lf 8121032777) (lf 138003608961118) (lf 8121032777) (lf 8121032777)) (node (lf 3506497) (lf 999895880608448560) (lf 3506497) (lf 3506497))) (node (node (lf 58827831861283) (lf 105565330604086) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510062301387) (lf 1117021358502264932) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315726417) (lf 675614715594063880) (lf 7315726417) (lf 7315726417)) (lf 3391859))) (node (node (node (lf 900799099506311300) (lf 94561490010123) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107859607) (lf 9150449846254446313516) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005335) (lf 1130534358286712852) (lf 14967005335) (lf 14967005335)) (node (lf 2007261) (lf 7674593213570546450452) (lf 2007261) (lf 2007261))) (node (node (lf 1543675923) (lf 1008918473160097803) (lf 1543675923) (lf 1543675923)) (node (lf 141300197744825) (lf 9150422830154240180278) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025212113) (lf 137999850078246) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244315) (lf 90165859631140) (lf 3244315) (lf 3244315))) (node (node (lf 1581201) (lf 105559827677208) (lf 1581201) (lf 1581201)) (node (lf 57730333810761) (lf 9150639008433912496192) (lf 57730333810761) (lf 57730333810761)) (node (lf 13355929156955920744490) (lf 138001863196740) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457357) (lf 114361558040656) (lf 3457357) (lf 3457357))) (node (node (lf 103915728511141) (lf 128655343566906) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465227) (lf 1130493675550572552) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 882806691161735176) (lf 811059) (lf 811059)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p33489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37c0f68221011a433486780d907fa42da867c0f90bba3562866c665012a22842ba8d54998f0bb46539057003600bc0d58cc701be010c865c09d047e1b34397c7f70e5d34a68618d28a193013c03e50c7812a431620980d8a18708bc84150bba1760312860c7e50ddd42fe37790bd8fca1b6a85dc6dd217340440974329a1460ca285bc0c50db61aac3778134a16b177461047338d621cca859c5dd196542c68578cb702f63202857c17302ee3252856c00706ad42ae045808d194142760c99036865308bc048806f036a19cc33786690c361864104909d05ce0bac176827b051203ac06c815f02ca046c8558d0d191234a4653822102e6022c1fe80910c32185c032872d01ce038c6ac8c0d009a104c056900f07de0ca2855cd29198e07ac68650a98fea1baa832d0650d7d4296117806f04f6072a380c7cf0e014276339866f041206d484e827b038e429485490a71a1942a633285b914a9429e33481db0b7e27f2852c665138216fc4df509d845e19a417550778cd20bec6b2c27b05c906d60da90851a9106d66b281b50ce619bc11b8208a0df41dc3864d65a14e09b484e81b5040235248528c3101c6018c69282150cd241bc173822f02ca341463f905300761c3435186bf00e6359409d827d1931429e334906f05c9429684e80571fed428e02b90a1832606c284fc7f50e1942760da909ba10a425a84cc7f70df9425e339866f0419425612180eb0419424e3fa876aa12310040348177211f031436d908d8d56422e3b78354a1131bf4843c7f70db14216334822b06020b9a0dac1b51ac9418630d860f00da01bc1499060836b06d4841c66905fa0b9a840c0c50db61aac37781308d5f03a403e41b58cd206d4357507d821204e20dacd25036a08ac6a481eb19b607b462f822f1a0a09b413e8c9900ae06ac017905702ca41f283fc6f10f9e1c4a83eccb9020605cc0338c7f1fee30c409d803b01c641ee097807320f31bac83bc7f50d7d41ce3fb86e4a00b0f8c1e141df812a40120eec6b10e2906d633289c10cd226bc69281dd03be26f42cb8511107620f441f8667137206d4165906f05ca0b9c13680cb045e08ac6828d4903721c4435586db20e6031406f80e318be30c483ac04d00f941ce83183a30d2e15e4838c80b0ffa1f1a837c2fd1ac941b613e8138a0cf1c5406286b10dbd1a9e334866720cd06d63538cb902e632648358d64835b06b400e81b4a0d719a413e86af85fa0b92353c0b9016205740af8c7f18be010404e86cd0d4e1cbc05f80b10cd21abc17382ed060208fc6a450698126419a05ec0bf017a414e0c681b88d5f02fc05e86690cce033c06b822f20d234146928dc9031a13c40c182e504da06e438986af0de2414c65c815b01fa04440858c9918fe04cc09e8dc4a0a705cc8298c98a0d319a4333817b02ee326465c90678222056a396c23f018a1cb4832c7f50dad418e2068da4a0c319a406982eaa0bf064c0e5505d80de08bc0c981cc8faf17a435bc6b70fad416e0298fde900f1a4c35ec8070d7a1fe63fc866aa0b303c403e50578cd2199c82ac09302b53f2631a8fc8a0a709f46b247458c620cfc26b84748d771aec3a2502da05a1d1a828c6310cbd413e0cc819b0c45413631785610cb51ae623487910ca61ae43f8504b8fce1af440390498c6a1a52823c7e90e6f1ff439b5045846e0bba821c2e72083032c0c247398cd613ec39c87faa07f1914317869b0532197a81ec5f90d2940ee16582f0a073065401a503780ae06ba81ac6bd100e40ce31e8694a06313dc817c78b0e731ff43d646b58e720bc435a875aa05b202439a502b84ce401e33590070e7140a631386528fc31f84301478d8fda1e32813c7a10f661d3a812c7890f3320243cc47438d6a1d0c13942b98cd20ae23e0c7ed0e71112e1638688862f19ac3fc87ff0d7a1ad43cc87c10f7212bc29285270bf20c5c025853b0312111c2258335002a1d943fa86a0a0471a442f3880710121f42810c4f708871fac3f687ae887310e40668442a03f01ac079807c97572eac2a9855b17612eae5d785571755407680e8e1906d6385280ec37f1c3a0dbc70942bb8cd20b0415d501b8cd20aea80cc6430cc1405e162868886ff0dfc1b48e16a02b01ac078807e8003001c001800108020da41aa813120271dc4808c7cf0de1403e06880d5006940362ce900b8c5214ac804c66b0f72401e3f687fe832b06540cb8622a00b10641e350038c86196a800c41d01b13ffe26983f69ffb184430e84868cc71a6c3314ffb8c8219827fcc4df09f53fde0788ff580d601f23d1c7f50f453fce26983fa9fe301ac1c680809fdf140c7f6c41508813fae035838b01013fa607b830904953f9e214876b0fea1e0a245c22d0b9d1216245861309093f9628485070d113f8e60e84ab18513f7604a831f1fb93f86281841509e13f7e03580f5071201fa7eec3dd08260efa7edc66b05de1fec3fe87589fb318e424f86529faf136c16486889fab136c3444fd3895e19ac3cc8fd190121fe27e7c6270ca2149c3f487b78ffa1eda7e6c66b0e4e1f644004fcb874212d221bc42f086e03627e4c6511f8f1a4c7e2c7e71f8720244034fc18c3a184c2a585450462072a7dfc6270c72194a229c45108a600d27dec5a1047617ba7ddc257059a0aaa7dcc23b0b4207da327c6270c9d3ede21184271751) (ReplayFast.packedGroup 6 0xcc031836720f60d5a8e1c26d039547061e38d18a37f41dc6af41918322063c2d387dca37b087c15480110026054c1d281e6a3770dcc86ec06321b946e6358835aa36f0d541b38d8ea2c30c4418f916106a9331e3f28cc68d671acc6d284071b6946d636b80c4a36740146b651b1a336086468751afa15632848d6c18d20cd46ae2068caca35310346b551a7a34e08941138ceaa34f34141118d7aa34b1a3c68750cd8a6e4332833d0670375468e2ba8d0e8fbf1ff43ef8602a3430b444ee5197831a0aa40f481e096730b4c8cb4b038cce19a458182d71671467e031803d00e5467630786190919466e10f82151a5546661138d24a19b0d9c1ab507b8a5a0732831c06320c61ea438a81b9001e001483d506380c61b1c37990cc8823104483151978cce19a41688afaa32b0bb40f48244a32719a411582eaa10f005406290870d49464636f81e10e3f1ea438f518f99720aa4692518d821241b23bac7550ee9462e17d824aa31308b42e650e9a1d203128c3c6d9018946161549089818a42240a551839a120aa46954d658cd235928c0d16305e542960c990a4a2fb018c06e917ca2ff04ec636517d813a01d48bdc6c30d9d45e615481e0a2eb03dc8ba51778cd245da82fc06f20bd45de11582e6a2eb1a9c30d860f210a45a414b5173811a07828abc62722ad45c618491688e931ff43a4516f80b606c2850c05b214145b6184828ea2d703dc12546d38e3e1ea436951698452092a8b3d085194545960288ff6a2c71fac3ad516186ce32aa8afc22903954576328915b8cd61fa43fe87faa0cb03148328074a2b301ac0279058a0fb01b483e46b98c4e111c24c86b8a0bf08a482f4443888613e28abc6350ca144f6842905702be00bc00d9097035540f6017801b0361320e6418ce28f37202c3a3c7fd0f35194e334866513fe194c50882d105e244f43ac46538ca61d1c65482fd194d1d1e32987470cce1994521887510ee19a40ad801b0216060c0bf8959149601f426f903d09f204fc09e8bf2a07b137c3d687b10ffa1ecc3cd8811207a12c2329c747025a199433489ff0cce290c30d860f05960b5c4f682910532256452c86270c6a060c52584df093e13e422186528fd71fb43f551558dbe03123a3c6650e8e276289fcca90d4e322a3a3c6650cd227fc129862d0e8e099c08e86710c0e18644ac812108ee28ea3a3cc890cca19a44ff82530e6a20243a382ad05a2284489f89ed0e7e1d8c3f9862d053229644ac86350ca6127c0c18a4a991332248a9c6a7194d1e2e3fe878aa27b1ff43a4913ca2a318b41298266a27b1994334913d13fd453e65c868f196d453617d8ca6a297079c38e87e50e22452686891478a5a171a8a2c25304c9450e2aa8fcea28300e401d8c4902c631ba89fc25705ae0ab289ec2ad04a6276289dc665046642e620b85cc8dcb1b943fb86c09077199441d90b8a26f189c12982ad0e8e20243f38650a24f32842ba8cb09fc73f8c5fd483b8c1e186c119866905d6449c89b82930d4e42ac89982e705da199c33289af137220ec2e683fd0836105c20e91390e5a039c6dc8da9095632ca89cc14709ce32da89bc66904660bac144860f0c321234332841d0b9944d620b80d8a267085410b8cde988f019468f8c4702f604d2898c66904fa0baa897c233225b19942e6512b8216415a836c06d20d9449e8938233210544a600d9058a24f199485cc9c10b6a06d22e0d0b900ce1b7438980c50b820702892c08d0b6a16ec891c1e3018a421c38d4cbf8fea1c6261dccbf187630fa890c5dd1b511aae033821b018a1b6c35587110b72434288fc5b514a944762ba8a42a237199c33283c3220e0f2401c809ea233063429b81c0a17b42f482951118fca1c42887cc8518ca3014884c13b025d440607180df17dd32fe0f981ed197d1b0e3f286c2a0d7019c8804c83a0d60ca4888910f036a199c641910902f634047f091178bba33ea888c08d19bd443e06d80e3180601ac88751098652320c88481b52222086c33482fd05ca09b485b511580ca04c2889c57519ed44462078cf2a16f019485b510f81c6037c60190751879442607e81032211443607380c4a21720243a35109a0ae3272883c6670cca02541e18c4d07c6365a882c62d04ca411c3284c3b83d630ea881c04f2029440601d8072a1ff19a430d860f21060a4c17550fd99ee14dc6c950fb8fee1b3287cc26d20a53f4664e853719591f76301866b1fa21f7287bc6bd0d2943d631386bd20911ed67e187b4a1e70234033818d21a2078c878c70f21df1fdc38d50bda17a1c42876c06721a143ae062809f21d31b5c3fa86caa1cf19a433285b516a543963398671215b01340278170a00b104c80246b38816103c6c946b18eea031435986e08d471c3438a86a30d621afc3b990aca1c71aac870c6db0189437e2ee8d1aa1bb031436b86db0d461aac35f876f215b42b403b50db818a0d5c36d90d98fca1dba86bc7150f521dca86ac21b0bba33ec6cb90d1081e1c54358877306b5434e8358d5ea1a306340dd50058122199c3329004a19f0c641ae50c380ce414c6844d29830613c2353c0930d4d0ca686183291a19331e377812e988f03f4081905719410ca669481b50652430c84b822f0cd20b9c175826d0512331c62350cd80e6000c0974cc7991207b4110808d00de331c0b9810300ca)) (q (ReplayFast.packedGroup 6 0x320e6418ce8a44735ec67986ab1a65485e0108411011605dc62391e91af6088403180c50db61f9438891ad2382488c04581770442018c0629217244948a633491dd244f35ac17382fb1aa5488e90c8d96a42f488c90b52258cd2438e67590e305cd488e36d87e50ede14dc8ff522184da0baa8e0c0950cce19948e052198442018c3348cfb1ae2063429b82eb04da070290bd0851ad547a601091ad188e05dc04582a90d1e47a2902c31f01da0fea8f4d1e901ba03948ef51e99a0a063410f86650cce02542088063018a1b5c36c86db0fea1fdc3f286bf0f061c6c3b781e123d2352490c81ed063e317c1f483c4a3d319943338da5012a10448ee8dbf2383104c07d91c1078d4776031836d012a199c33284df06aa10a418883c90789311e30786690c32485c6238d0f045e44c617582890919438e17d8ce89af706d46bd4c47a42e008420881770116018c6928cdf1a1e089489891dd21c6311a898c0211a4a337c1128d17235a0254333866501ae0f1c188831f23d24812623c6ef0cd20bac1368c47190a44c4686521f835e30ea90ec0e301ca486e90390051a7948660318da51b1e00fc1b38076a3bb037407291dca42f00848eb5211807202828eac53721b946b62558021082205dc0458db5235a346490b8d6d045e08ac8ea9210a42f12ac0109088a35b00842558db5082205dc04580631a3208843478d6d23aa031436d87e50e22483c8d651d581c6475290ac0f901b1484e066824aa42333dc3558d36a41f4214194520d8bba34da8d6c2210cd233dc3478d6d05d609b48a5c06320a542263478db48043022c03186670cca0084844914b012a106c1e38d9f1a3e0c7c6c4803f06ce46b46dc900518b203748f88213045a08c46a18d0103da06340f0807724031b0c38e51f1883644b28d6c08b00c60394200912d042608cc6ba817523c9452e84480210116018c3328daf235a105c9008213045a08c41198d431a0235d468f80e3031a05d48f883a3229547c620b80630cca47c2900d2012359482e0718407237546b68448daf0116018c3328db901ca0ffc8d680d7042608c41198d011aea347c0c6817523e147e61ff8063063247e28fec06323f30db41ab51ada11236bc6dc8d9f23f235d468f91ad23fa42ba8fdd05321221a8a8d6c36d211236bc18c83ff00c619948fd91aca4130bec6af51fb9b5e0ffc072808b00c61dbc3f286db018a08548fd51f9a112367c1b6831907fe039404580630cca05d468f821f018a1b6c3f2876f235b0d5c848c52d0b914226848841f211208c4116821301ae033c25581770116199c33291f9078640141ee83c70622481490380630cca171c2968cef235a33ca677c063081a438c677520781c603746214cef80c61dbc388835706ce4344677520582ee022c03191dd1a2e344c06e8039081a48128fcc231045a084c06b80631a3234dc67b80e3235b063433285c70a5a13948335091a11208cc10980d7019e12ac3338665212235ac6b68d71078e0c448f45091a11208c4116821301ae033c25581770116199c332909123f20f1c188831f228e46b2902c36723cb479406251ad82ee022c8d68d3d1b2e360c071840d06ce43728d6c1770116018c072840323d246b467951f980c619946d48cf701ca100c0c691f1a28e419a848d08901a64242844c6650b9a4224255860f0c32106c8f8848ca3ab421469b50898cca42e433291f7240a087c8fc84ab02ee0084045806323aa36a408180e508064222902c4ab0cce199468c9091012a106c01383c6a3f3199485c806d00421994848821f23ee47e2901c40323ff018c1b6835aa3f3022c2558da901ca05dc0318403018a1b6c3f2876f0db21fdc37e8d9306da052c8f3c01106a942468f38d1680430084848823323f235d2848d1f91aea420c6af4021828e022c03180212122107c8ff8213045a08cc8d98d0f235234ac06e803903da43a404e5201882e44b28e0c02701b14246010808b0ce2199c33786652382025420d83c3078e0c4418f83fb012e47fc1098233236642446b551ff8cca47dc8e051ed83d620ea8e0c021095635b411990831aa9008625586670cca0aa48f68021004e03548e051fda262357a8fdd0851a8547e61548d1ea3ef106c2e651f19ada08cc8f851f5846617328f9c0eb01b147c68988d54a3db0aa48f68d16a3df14b483351ed855212ac0a3808b00c6199c332840d23ce107c07c84171a32477404a83c301ba00e406c83c9013e084c87451e7895619c4333866f0cca346404a841b07860f1c188831f07f6479c8f48d1aa3d7084c2e651e981164246072836d2121479e109821901b203b468451e58db61b0c03b51e38d1e347a8f0cc59200a36e28efcc5f200a36fa8d9cd751ae2312425591b2a3bb347c61f8d1b0956401468c4be999322fa46bd51db9a1e476668f91d78d1e34925f4c1030dc30aa40a9468b8dc20312256c68f1b5d06461548575095612b48de81e503ce0ea45f4868b0321475664a84ab191d474e6d291d18d1e367a8e7d1991a1e08846bd507b878e41ec18f8d66a39b0f241e151cb827604c216cc1d1048a09b417682d8a32b018c06286dd0f9e1d4c36d87e50ede1b643fb871b06ce0c4c1ab852d039a07440c3826d03c2465416c51c98ca6449c65c51c78aea0eb28ccc21f2331471626e919ca0f71b6c3f2876f0622) (ReplayFast.packedGroup 6 0x4782350c23501ca008420a92191b52346c15485750cca19a44ff43378dfa1c6c8c443178c2e183c3328669235a33ea11ac0212366087c154823508323f4c35083172436199420292031b490c5e04a86670cca008420c83c7063e35fc5f1831107860f241cd84dd011633cc6c185b1242e063401f806306f201dc35f86c10fea1fdc38687190ece06ec0f381e1066e14542cd8553062d360e3338da5080a485a350cfd3004208d420c91b30cca103c200920f24060254333866508320f1c18f83110062009c7f0821f0116018c67d8d83031a00fc1b380770d7e1fd4350870d002a414c081826d0272324a907c667241e008288dc0950cce19941e3831f004e0f0c3378229238203640768ff29fa708d404a86670cca008420c83c7063e13c41e183c9062246cc10f808b02ea018c06286d70fea1e0c36d87e50ede3f4c36584f32236366c1c084289fa7018c1aa8d8786e20d9c6c34235804208d47e98d93004208d47e983ff2437199c90b4fd38cce101c200921a846b46cc10f81750116018c06286d90fee1bf438d82351fa646246c94fd3846a008418d8da51fa648763329202a3df08a48964fd380420c6c8d9821f011605d43328cf3031a36946d6c5c7188f018c8f74be582ea022c623431b883a369211ad1b3043e022c0ba8063018a1b6c3f2876f0db21fdc38d86fd0552008426e823523122f942b7831b06a915be1b88dac86371c6c04580130636079c2b78fd2a3130aa410f8175011615d40f3800f029514e687e90e6846b008433282350a7236d420e92028a7346cc10f808b02ea018c06286db0fca1dbc36c87f70e361bf48de92230462487211ad1892366087c045817500c6031436d87e50e221b643fb871b0552008426e823519ee06340f381e121a2166c28a85790a721f1e3e387fd10161a4211ad1b3043e022c0ba8063018a1b6c3f2876f0db21fdc38d86fd0596008433291bd237e48646e28235228e0d72911d1b3043e022c0ba8063018a1b6c3f2876f0db21fdc38d86fd004246f48df8dc4a313008433292231b6a10748c45223a366087c045817500c6031436d87e50ede1b643fb871b0dfa00848de91bf1b8a08b490ed20906a93716031866524320d541ae83710a5a17446e25219882a10746df51bf80c648628d9c1750042022c8df91b323e3199c68b840123c33f8468d51b38cce106404a8665078e0c440318d1723661dbc3f286db018a084c8f89198a37f008433391e1237e1014205921b9fc236a28dfd1e1044e46fa8d9c063236548661b68354a42f3f846cb4cef8116018c06286db0fca1dbc18c8cef06aa0dc467f4cef8632018c06286db0fca1dbc677521581ee03628f0c02123c23492907cfe11b7d48261b88dc4a3c3199420e91e1240708c42e651e1a1a647748f091bea3d309bc83151e19a2e101c68c51dd8432088c67151bf82ea022c03180c50db61f943b78d17236f018c68c831923670d541b88d1ca1a710746c4c6652311311e081819184de42da010c021188e06446cf8d892366357c6ba913921a642ba89ccdc922720884207808b00c6063429b90669abf46cc04581750552357a8d9c0dd01ca47826afcdc9044219943338d9f081e025403180c50dae1fd43658d5f1a8617746dc90050826433462c4d5f9abe37246cf840f0442018c06286db0fca1dbc8d9806f0db21fdc38d8229238236e48db91fd0a5a07340c385bf03cd46de11080130b6a079a8d9cdc91b3e103c0318d010a6e0d6a6c4cc471a3d357e3338d9f06ce0db46c48fdd1b7106460108c471b92022c6d7819101c6350c8428d751a3e15d415491b304523fa46af51b39a3e02cc6e48d01031a079c38e87e50e2216e4059806321a146b62a78d678a6e2d4a0c8c021188e37246d7840b032235d468f85751ace44e668091bf0651359e0108c471b92347c04581450cca19a46b38d430d5644e44ff4d678cd208ac90482e6832300846238dc90816022c0318175044e031436c87f70dfa1c6c3bc81911a3d15ce2b987dc99df14dc1ae4c47804246b46238cef1ace46dc06e80e5241e46ca8dbcc47004246b46778d671af6088404a841102ee022c03186670cca031436b87f50d9647741948d2b0bba35c48db91b2a19b07b486651dd804210440458177188e46b46778d671af6088403180c50dae1fd43c186db0fca1dbc11491c1245247368428d709acf05dc0458d67045248746b382292399359e901821f1ace47363478411043e018c06286db0fca1dbc36b87f50f061b2c6d28d4923ba0254333866523be36fc8dbc1ed082643368e692109acf1a3c8e0841100c6031436d87e50ede1b5c3fa87831b4a47746df4cefa35a00848f491b719de038c06e80e5236608ac90d4cef804246b462391e9236e35ec04a86670cca035c1e3831f0622084c20881770116018c06286db0fca1dbc6b3822b244633bc29b8c829acf00846bd80631ad633ac8668d66a36f0254333866501ae0f1c18f8311042610440bb808b00c646dc062920381ba039434791dea36f1a3c36d87e50ede104403191b71b4947a68d691e92406038c06e80e52366421490d5203988e00848f48d7b0442199433391ad012a10440bb808b00c6031436d87e50e22485c91192032432104c1e380272429480e208808b02ee35ec1108063018a1b6c3f2876f245614dc901522b99d6))) (q (q (ReplayFast.packedGroup 6 0x36a467d8d970632088c06286db0fca1dbc1ae866521210eae6aa83ab19d6438c01091971b1235ec6b592278cce185c3078665244b14dc2a791e78b6a2f3a8cbc0210116107420c8d6b1af635b429b831923f2485c6cdc76d1aff1fdc3bc43ab875635561fe8401080a36246d243aba1c60eac6c491a70cce3624045817500c6031436d87e50ede355436c87f70ef21b5c3fa87830d7e13c427986651b4a366c1c08429079235fc6c990fd812a0f0a6bfc021011643f48e38d169aab018c1b690e6875705d4871808b00c6107420c91a7018a1b6c3f2876f075633cc6aa8cf68757022c0ba8063018a1b643fb87790e361064010919706da0c6c6c98d7f075615d468b5197811605d403180c50db21fdc3bc871b0dae1fd435f841d083200848cb8d931afe43f41d35197811605d403180c50db61f943b786d90fee1bf40109197055247568f38152a32f022c0ba91d51a49438e87191971ad5488e2018d9ea32f465c8718d8923a5488603180c50dae1fd435f8077000a419a8cbd0e3232e35aa90bd1c71a1d465e87180630042465c8e951bd9a0246e63478d04a32f05d41fe808b0836364c6798223018a1b643fb86fd0e361de46bf83a7237a345a6bfc223019a034404583c907960f346bf8c4d00b2345c8cb80aca1fb018c0038076a1c7022c031840106da438c6c491a7237235d40bb90fca373438c6c491a706da1004045806302ea43f606286db0fca1dbc873c35506b60c4418c91e121fa36d2871c36d0802022c03190e31aea33ac0bb90e71af6469c29b91b8a1cf035c200808b00c6199420d8d6d21ce42448fc50e78ede1f9436d80c5043a343a871c4010116018c0ba90e3234e031436d87e50ede1b643fb86fd02ea0db420080210116018c1aa80110299438e20d817506da10040458063077a03146c1c21f0b7b088c66f43bd80c61b6436d87f70fca1bf43b78355046b05d4010808b00220c640a982a91a3100860108235077a038c072908d210a360a1dec5bd077a199c90b8020968b44bc6bd45bd877a08d42de8d7b168a42148714b45877a08d46b545bd846a2d141de912f1ad50ef60108b45046a16f41de90e7243a0ca484651ad800e0d52873c3bd0b7a2d1411a80210116018c33391ad1af6103c67f90df0ede1f9436d80c5028e3f8430786170a9e33ec29b90e6a11b199c84651eb8cca47aa8d6c3bd168a08d40108667225a08cc846cfe11ae10ef62de8b45046a0ef490e908d1af50ef61b684010b7a199c0108b4509e213cc11a808b00c6483c6bd90df235a051c0629077077946b630786170a9e46b2907c36d0802018c89682130466343c675818d23be0d54188831923c235b28efc6650ee61ea438a9147037516f601082350b7a4732677c28905d5239e30786690c32343c1758289091116f6677866700422d14278911b046a477c11a8063168a008433384f109e633bc114836d225a35ec200808b0cca19a418c83550ed61dbc3fa87e50f061b6c21483a10b7a03140a388e7241b03dc8c4520381da4622677c235004233bc8e6c6671fc2473267fc40f00c633fc188831923c243f42b7835aa3c3199c33291bf812a0f1a830d06101b133fe207806306aa0d741b8853719fd33be11a8b451b1235ec6778537210a33aa677c063168a008433384f109e608d46c48d7b06da46fc1de840f0c1e185c2a7808b19de439a1dec40f0cce199436b86db0fea1f943c1876f08520d541ad83c906220ef487e51bf86da08d45a28d891af6103c30786170a9e022c031831906aa1dbc3f286db21aa33be0a380c5042608949124b45846a008420e8d7b168a1a8467790e38bba34ca677c0d70cd208d49138b45846a008420e8d7b082a185c3078665168a35c4677832919f6153c29b911e99df035c3348235004210545a28d7105ce0bec6ac4b45846a008420e8d7b19de2d14846c3290bba34aa5a2c021083a105467782351af62d14110836d08320ff404580630c2e183c2a7908d20ee03140a390d58b72439a846c0631a6e43f486a50778db61f943b78d5586da018c8714cef846a008420c8cef211a35b483b8d54a11b46fc6778235004210746bd8b4504420db41fe80cd01ae03540458063063215d48f081cd030e079c846871ca3c314b48fc876d04921fdc0f4871b03c946fe0108419046a46fc8efd0851ad946fe1fe808b046a008420e8d7b168a088403181472367031436d87e50ede0db4871c31906a933be11a8021168a106406b866919de438c6b682e705f63552871c021083a183c30b854f046a35ec06b86650cd215d45a9853721c533be11a8021083a35ec5a2822108320ff406b808b00c619a40a380c50db61f943b78711244a063429b91f9038248846b64b458042107411a8b4519de0ca46874cef804210745a282351af610641fe86170c1e153c6778147235b439c29b85dd19c533be86f8cef2419437e10d822519c53f4e86f8d08968b08d48428d0e862f00e418c83cd013e1b3c3f2876f237d08d60108667046a039418b92168d4310546cb4317804208d406e80e51fa602440718d830e320aa406d80710cce185c30786650cd21a848c48d89062e477c2a79005078633ec1f485371b0e0e445a2518980de08a406c46a1804210643504fd38cce3f8462a43178cce36247f08da91b7e15d418b4d838cce3f8469e47198cce) (ReplayFast.packedGroup 6 0x239c06b808b00c619a4062876b0db61f94388853905d606d41369119190514e608283bd11ce1dac0458063018a183c30b854f06da2f9c4908d0119d6341420c82a920ee14e25f3c10511ce24848dc8cea9243022c03180c50db21fdc37e86d70fea1afc0108145244201dc29b80031af6463c0a948e7a34e437c0da476b820a107c1de8fd31a490ef606b836d00c61994334841d077a02fc0bb91711a020bac13691fb1a3d0ef608283bd0ed644cc10e8ce28ed70ef406b866905b20bac136841b0116018c06286db0fca1c443b5914b19ed1dae045806323650ef606b836d020a022c1de46e180ee1a8635f87f50ed60d52208c0d70cd20bac13690c319c50ef63328d0919be085c848922087570aa44fb42d986da0b6420d80d7020a022c03186652336355406242d98836041404580631a12343c10c83bd018904161d58229020a0ff416c86a1225a104490d8d9e8d430b641fe8229080e10342bb91c11b121aca2bbc6671b7236a488d84f085b30ff4333840107fe488c278911b1b25041616c810502ea42148e69170820b421408282d9075608a403780210d1a44b437091e70aee1a82370cd711af603ec8e0892101b115de33386690aed1a868d28d248d1b1a8434691d11ad51a366d2856f882e365a082c3ab0452022c334810505960bac136856f1b1206d4346810311ce088485b456f820a0eac114866905d60a2416c80210116018c08381b5238a353420a84191a3636a4110856e8d1b04141d582290cd20bac14482d90042022c0318c93190a47041108c8f0adf031489c8d7f0db1041e30786191a19041616c83ab0452008404580630cce041489691cf018a1b6436d87f70fca1de43b781070d1a1b846af84f1223646dc2b7831922723712346c3ab04520b64082912d00de0084333866923ae15de15488dd0d1e036407d8dbe820b0b640458063020a15c48e780c50aee35c420a8d748aef1b643fb877905b215c4010808b23a6357c20a8419243244e46d44571883a105c6dc410585b20eac11480210116018c2b891cf018a1b643fb8779020a041e6878d711af6470489c8d6c820b022c03180c50db21fdc38d86fd019a0b641d5822900de008433386650cd2475c1548b4f232a054c347868d1b1e003c083810517d636fc7ee81e12112166c2bb87dc8ae3022c33386650cd2106c20b8da91ae22f9c8718d1a862f0aa42b842d9875608a4037808b05b241ec0ba908501ee036404880951ad6312418b8d6ca0f7421416c83ab20f6468c90e91e71ad524864908d6ca3cf008433386650cd2367c2788da52236345c1548b4f238f15d46c951a3a0f6471c8f38d6aa0f70b641d580210116018c333836d20f6468c8e780c50db21fdc3bc86e11a1e35ec6ba913909e2446c6b646e18db61f943b786d90fee1de437e83ab0042022c03186671abe13c488d8355236e00443704d5f8042022c6e48d1f1abe44e46d7507b85b20eac114806f0042022c03186670cca471c8e780c50db21fdc3bc91e71a1e35ec89c8d6d012a41ea8f3c2d9075608a40378021028a199c33480f701b22374347918ea38f0b648d1d1ef07550b6684282d8a2730c648e34d4da272347a686c41d0919322e0ba8d6a85b30b646b58d0d05b2008433386650cd2369468b82a90ea716d45a742d99a1a0eac010808b00c60db416c817502e645c46bd8c8b083235b418c92170ef61f943b78d4c85b334348e780210116018c06291a30db21fdc3bc82d91aea35ec20c8d6d0632485a16cc3ab1a1a473c0458063018a1b743e787530db61f943b786d90fee1c6c37e91a3019a08a4037802123a60aa40a98011001e47f40f0852d03d20b628e9cd1f083246de36d87e50ede46da8d1c36d1a1a0eac0458063018a1b6c3f2876f23a647146a6d1a31a99474e0458063018a1b643fb86fd0042475c8dec2a9029d468e114806f04fe0744296835a9a1b008404580630cce1994334841d083645c46868d6b17c6345c6cf8d9321c70aa410f8571969e03142b885770d1a1b643fb86fd21c6054a8b8c17502ee35d2686c08b00c6468c06291711a1a087c6a64d0da2e234328d1d17108360db41de8d4ca2e303348b883aa9aab424436d87e50ede1b643fb86fd23f247f411a8d6c875742141d54cff843a414a29ad08d1ae90eae29a80210756362467f8d6a9243199c33291a3124133fe6bd922719d50eae1d585351ae233ac01086670c2e183c33284171ad6153c5a0d1971af514d61d5853507fa33fc6c4921b0cce0ff42788021028a1994334840f0d6636fc04a83c31fba10c46c3918f168133fe67f84111b92103c8e94cff87fa362229ac535075635540ba808b00c636248d380c50db61f943b790e719fe486a873c0631b4a48248734d558042199c30b860f0cca105420e92190d42489467d45359aaa36248de81750116018c6aa8d89234e03148d380210cce185c30786650a9e474c29a91978a6e479a29ac6d90fee1c6c37e81750042022c33386650cd237245f58d25055206345a7815303c22d343468107020a166c29a87dc9aab0eac6aa91a723a6185c307854f237a00843338669232e14dc5a682a923c5465e0ba808b00c6031436c87f70dfa008433386650cd237245f58dbf1a4a104c84482a9169e054c2b885770d1a438e08381050fb9355606b81750756022c031841b082e)) (q (ReplayFast.packedGroup 6 0x14b48fc81050ee2087c3e78c8518ca1bc48e5414f8042107411a83fd07561a841168ca1043e053a2b8c021083a08d420d83fd01a20eac35086670cd21b7c67b8d191962088c04685708dbf008420e823507fa360c18c808f06da0eac3508063211d1ac6049815b00464852350c02101ba039462a815f19651a368e58c788aef008403186670cd232b4353815b191a00bc07e810b18e604ec097826d22bd15c6353815b191e03f40c843a5804232843538c850cce19a4049815b0216319409d803b0ca6018c20d8d191a2e0e942b7c36d0d4201d229cd0930d7d0eae20b8d88846b05e40be8c950d4e32da0a7c66521220416031808f0d6247e2010c021020a036c07180e5029e08d49038d3d012214e416cc233082e420c8304235a10a053e16c8021020a038c06e80e5029e08d43338665075631246bd9005223a35b229acceb1af6199c30b860f0cca153c6b58537179d10463ed87630ec20bca1d5c6690cce00841d582d9820a03940a78d250e32478c68742358cce185c30786650cd234f46b88dbf1a360aa43478b4f1b7215d42df8da9169a10642bb854e829f053c20b8d89020a038c3348667004234241d58d2a829f041407280210cce19a46b883ab1a350416010814f046a053c08283fd225d053e08282d9029e46a429a414f829e0aa433480210cce27da1dec1ed14e50c5e59c8b02829f041468b840d23e2347a082c021020a053c11ac1b50cce19942da8a42829f1994082823305b219a41758317029e085411a90b904da022c67d82891926040c0b990b6846b0c5c0a78215020a19a411982eb04da0b6404580630cca414c38a87a90dbe03140bb85710b99053e16c81052276346a082c31705b20414010808b00c610448d880c50db21fdc37e8235029e35ac20883bc829f08d40a782d90822022c0318317020a46c406286d90fee1de436b87f50d96008433386650ade35c46bd91391ada02548028413219a31222b7c23505b210440458063062e04148d8876a846b345c16c8d1b1a1e053c69284110116018c18b81052362031436c87f70ef2199c7f0868f1abd053e16c84110116018c18b8105029e46c406286d90fee1bf43328231046a15bc6b884170ba214b429f8d6b237635e22b7c021077b022c8de42358462199468d84170ba214b429f8d172376348a0a7c2d908220c5c0458063046a469c06286d90db61fdc3f286fd0e361c440a783bd1ad6008416c868d234e104404586670cca19a41548b4f02a6003c0f081ed220e15bc3a9d1131a0915be16c841101160084154815301fa19a433388d900c6414c868826d0b7204e45f443bd9a2e053e16c84110116018c11a91a7018a1b6c3f287110db21fdc37e83bd029e0aa46758d7b0a6e43420a7c0210116053a1dec60f046a185c2a780210cce19941de8b4119d50ef666f82d9046a10448d383bd0c1e185c2a780210cce19948cb808b00c6031436d87e50ede439a1dec02105b208d41de84110116018c8d380c50db21fdc3bc84151a4a46946af43bd8c1e185c2a786670cca33ec8cb8dbe846b0b6420881050116199411a856f0ea6466c47383bd19d5239e04580630ed7031436c87f70dfa00848de475385b2104411a8d16882305d48469170846b08d42088105233600840458063018a1b643fb86fd0ea646f467547538db61f94388841700c619948a4441185b200843338669075635c211ac0210116018c33386650822105c8f58d0f02ea03143a986d906be0d9c3fb8d130dfa1de47ee82350b9a346406583a7079210f2208c2d91a350c5e0828021062e104429ccd330652338c9138d4888230c5c16582d9020a34f42d8841716890c5e0828d33020a34ac0ba8d0911ce0dc46a042d985b20ff420084051b4a44bc20092230042199c3348d6b075647c216cc411062e0b642ee8da48823041416c8d32862f0b64334831704660bac208827b1aa510460828d33225e19a411982eb04da022c031841d19e6367c10b8177018a42f468b431785b20414010808b00c6199c3328669082214e490e91b1083a106c8b88be31b26367c6b583171a2d14e616c8c8b05b2104429c808b0cca1dac6758217077a343a3b5c08b00c60b642088219018a1b643fb86fd0a72008433285c70ed60aa40a9800f188e33ca3b5c2d91a2d14e604580630cca035c20e917119e635ac11180c50db61f94388909119e6018c8688d168823041469943bd831a36b216cc1050042199c30b860f0cca0b641de8329036a153c2ee919719c50ef608282d9004214e43b582d90042041420842d985b219948fa82d9243a0ef40ba920e877b0db4082808b00c60ef48cd8921818a1b5c36d87f50fca1afc3b791ad00ed239e0458063020a466c06286db0fca1dbc36c87f70dfa00848c191d4877b04141de88e723ba085c67548e785b20db43a9c08b0cca337c8a39220877b041468442d9820a00841de82d9065214e43a9876b82ea1daa3a9c021020a0ef416c8329082314e48e7836d0116018c06286d70db21fd43fb86bf0dfa10443a982a90ed717746bd47538042022c0318153000601da29cc6670cca19a48c187531a91104668485dd1a490b661de80d70cd2107416c917119de42ba16cc41d077a035c30786690c3244c416c43bd86da04141de88e70a7205d46bd85dd1a56018c67184110a6e1a8a29cc105077a) (q (ReplayFast.packedGroup 6 0x19a411582e705d60bec8a982928217008403186670cca19a40a783c3195234ac89f80930d4e056c378803101fa042c0988d6d078e0ff420d84130832343c8e78d7b1aea02340bd868d018904c601083c3227e32a433386690126056c0858c6f027603f4011802f029e1bc4329808f026233ac68786a10aea35ec11886eb0aee05ec6ba870d883a48722bbc0630aee0312375c4071ad515de03186db0fca1bbc8e1812e8263023c01083c3227e32a433386690126056c0858c6f0276053c378914120d61b043fb86cd026205ec6ba908d02be31241e6809e8263053c1e18021227e32a433386690126056c0858c6f02761bc483586bf0fea1bac07e806302610f0e0a780210cce0f0c2bb86a10dc21c3411a841909e21dac3538ca31972140c859470d8cca199c04a80210c1e19a430c870d0ea632b2386c6650cce025430786690c32239c38687da8d1b018c36d87e50dde17743468c928fb7008403187da91cf008403186a70fb7328c8558cb901c6103c06286db0fca1dbc3ed916123c11f6e0108cb91946104c85946e1883648722bbc3c30042018c2bb80b1018208d420c91e10ed60c4418f86a7195632b46c3803f0dc115de0a791dd0cce0f0c04a80210cd215dc6998cad19e6038c353815b02161f6a2bbc14f0786199433380950c1e19a430c85770ea71a9c386c15b00620f1c20c848c8aef4774359802100c632e46518c9d1fa2103c071857723c20c7c655836724421a8c00681ba8d671994010806308364784018831f20ae32ac6518cad193a328401f836701c601dc35f87f50e1a45221e1c3c3029e008432985c10d4e1bc447391990b82199c334809302b6042c07e86a70d66008432980631672023c06286db0fca1bbc3a98b4d0aea472c63f4b4d80c6472c63247538ea6326259cc0631a32323c63a808d0276420236fcd371a1215d46a443c387862ce436f4b4193620b444d747db991a1f6c63943c387862ce6353876a8fb709bc09d90628ed7183c30c84888de3057c90345718cce19a4049815b02161a9c6328c850ae2337a1e1c3c3004232c490e8319080e053c0108ca304323274650818d196a018c1b886b1a3be0d52350d19b236234222b8c13b20d50f0e0a7841d0fb6008420e8235082e1a841fe8063194632c46598cad0432023c8d9431b8632423a0a7c0210ca6018c33386650cd2053c18d8ca9227e35ec049815b228200c40858c6f02760f0c04682210aea35b41e38d6b07fa104c20c86a11ae235d41b6817b20c90f0e687831b829e19c4333866f0cca0c6c35882290ae21dac2e0841f012a0f0c1e3920523111ac618d80210cce199433486b10de202541e38cad0062056a378c6b1029e469c01086530cce19a436f80930d4e056c07e810b0de2471c3538d19190a05e45a046f180c632646928d0502f209bc59c86f10f9e1c4c8294b418cce19a4049815b021603f435380210ca6018c047840b0aea337c6328c85027609bc09786f10f9e1b7406280dd11b3057c61f46b1829e469c18d802100c6199c33286b1012a0f1c018831120ae32e464e8fd1081e0d743b987a90e2a008403190d119411ac60a7860f0c32170435384888ae3199c33486b086370c6c2b880d701aa053c3b586a70cce19a4068815b005e186c307915f11b20a42581c08d216d236606b8fe88ed700843298cb3197247048934571863615c40108653082a486420c8da90aea346a2b8c60f0636035c01086190ed647042b8476b804208d40a791a701a2194c33386690b821a9c0ad80fd0216236406e91d90ed615d40af8c508b8300848e4431b87fa0354068814f0042018c333866901ca170418d82351606466436f86a702b600bc07e810b1a2e3234639808d027603148af86db04da331a581c0210b820c6c11a814f234e2c0a18dc0210ca60c6c20c91c71a2d2c0e07283fd01a2018c33386690dbe1a9c0ad80fd0216345c6798c8d18e60234137813b217523661fe80210ca6018c581808d018a1b6c3f286ef167215d467b8c8f11b231d259cc063193231fc46c8d0496070ff403180711a32337c642808f04de031485f910e8dbf008465645c181ae0354068814f0042194c33386690dbe1a9c0ad802f021646642e081cd0a5a2c0c20c88e706da03941fe8063020a34646478c75011a00ec09d90649607053c3ed86de8b8319a4068866702b6042c07e86a70042194c3ed84190b82239e0bc8c99191e1d4e2ba8c848b83466407283fd0042194c03185c10e32023406286db0fca1bbc3a980630a6e326463f88d984de44222e0c0e507fa018c0828db519ee34646478c75031a02342e047db8d4e46723b5c15f18bd1706137813b0b811c66692853719bd1b7e0108cb90ca6449c2bbc4190042453a2b7c0c50db61f943b791fe829f00843338669045a0eac350814f195235c4049815b00464854010913f1952199c334809302b6042c637813b2282018c1fe841b1ada35ac18c856e829f199411685cd075600843078619083a15dc0a785718ae232ca2bbc021083a08d41fe80d501a20eac35080630cce19a468b8cad011a087c353815b018a323407e810b0db631cc3f2813b0dde04bc2bb826f19e5053e010841d0836183c30c814f196215c6353848c829f15c4010841d046a0ff406a80d107561a8411680630cce19a40a786a702b600bc07e810b039a) (ReplayFast.packedGroup 6 0x177462a814f19a50e9601090b48747185c30791830a9e435216cc2ed0cce3f840108c311a9236fc8b283ff01ce336c2bb81eb1a4901fe1de807f095a36d20a7c1f301be1cb2098c02105b101fe05f802100fe300c09885c080ff02fc1de807f0b7a102c0a7868d0749053e03380bf00fe0ef48ee817501160e8c61f80df029e03122dec0210ce6199c3378669186234948c78dc922ca12ac1048cdb03d629ca03fc0211812342403f85c08aef3414033872c866f477433286690dbe338c68491831a92238c59e82d3066e1fdc38791191a650ef605f91dd02ea022c01083bd183a33dc68c8067031a0aa43468d191a6e19cc333866f0cd2083462881ed01be29cc0f0871b0fee1b6406284e51b5e3f846d484011b250ef605f86670aee3f8436b807f07461a341de41318cce3f8409843bd8cce3f840108fe30552199c33489f687470aa405f91dd02ea022c33986670cde1994334820d077a16f40f680df14e6221c53a84ab07463404062818d23210ef601086670cd23f8c1de8bee80ff0aa407c86671fc20084339866f0cd218646048d4300d612ac46e91650412330c53981ef18860134056816500fe3f7c3a28c691a5e35042328b4a8daf008460286b3a1ca3fda350c6dd018915de05f85770d42337c154868d19c6337c67d86730ce219bc334820d07ee30f41e681ed14e11a8605f85770b821a3435046ab87fe4432350c41d0cce13c4279806723ba19cc338866f0cca19a410683f70d560aa43508d3d18aa07b453a8a73074229c2350c06702ea022c1ff86b31886315c07380c50db61f943508c4c8d670ffc15480f100ce01ac0ba808b0cd203841e680c514e21b5c0f681ef0fea330c3c1805108520d7c03f46aba3ba05d40458d09187e346c68e80df07fe031436d8d170fca1a8618c8369211517062e0868d809a01ac35745c18ce619c4333866f0cd208341fb85c1055216f43468d3d1b7207b42558a728b7b19cc337820d0cce19a46218c59095616f4539468d8cce19a41e68a71169207b42558d428b8319cc337820d0cce342461f8d1f1a3612ac1e68a850b7b459461d4577a3ba05d40458021180630846028c0900ce039c1ff82a9031a031436c87f70dfa1c6c0f081ed17de05945f985718202052a29ac6670cca19a457e8afb07422be21e3c0fb0787105406c43a5804230c416cc68f185106d687480a0817f185c30786650cd202fc0da91c902ea35b46758d0f1af615d42a78d6b0a6a14dc0a38b52836b06d465490d3046906d68699170817f1dac05f81b523920b6403681068653439403e42d98042185c30786650cd2300c6088c1d18620aa42ba854f1ace30620dac1b51b11075e8948138836b1074098c60f0c32120a083d0e520b102fe03680bf215600843338c051a32337c03381071a4a102c0a780c50262476a0a7cd191a4a102c66f80670db61f943b7814e82633f840988d1a829f345c18c871906b902160298084820f01b46c48d190756346c1ff8cdf00ce008460280bf2156107408380c50263038461f810b809a1aba083cd191a2e0c646508d1f09560ffc0108c0521561b643fb8779074e0f2c1e68d13187e014c35740bf817e087c10e8cea817f16f468740bd845a092a010c10b210a02f401082d9021502f608580bd0d42057c84b80bf107644f461d40bf8042042c3508329017a024c117806f0cd20b9c175817f01b210741448107190e05ec6a140bd82160084334822f05d60a2408390b10e1a1702010c10b0cce199433480bd012a0084353815b00620f1c06b90fe8043008465081310042327405e8cad020e030405880bf0216194c03186170c1e053c0da854f1fa2429c4df90d1212e1a8c802836d1965053e0858665046647da05ec6670cd202f4049815b003600bc098810b0042194c0a786df02be425c90f883a829f042c353823321fd02f60108c9d004232c4083810b0cca19a42e08ca104660bac13680bd0e2a17342e487a9082e14b43b98cb323f232b2083c10b020e053c0eb86a105b31b84194414f829e042a0ebc107012a199c332866903ae056c01883c701ae0f0a0ebc1070262042c0108063193a32b465182170d6606d42078537235d041e0858107029f15dc84286f0820f042c0a78669045e0bac14482e700de199c2b880c3020e024c89586a10652057c0bf80d905b21a340eb821518ca346c1d2813b12a1075e05d80210ca631a46848c431a6634f401d813b03ae0db48be468d990e085464241078cca170408385cc8ae3042c0a78669045e0b9c03780630cce1a34049815b225603f40bf80d907fa1aac2b880c48d57042c334822f05d609ec13680630db61f9437786ab22fe04ba355c10b0cd208bc175827b00423222350d08502151a36085814f0cd208bc175827b0042329a0a7c10b0c36183c0a785770d4e1bc48bb919305f60a4a2bbc0e3021600848b3414f8216053c10985770d4e43fa2bbc6690216084c1738021193a085c8a68ca2829f053c08580210ca615dc2db81b48aef053c1fe912f0215053e0a78571811a023c68c414f8042194c098810b029e0f0c11986df036a018c06286d70fea1afc2b885750d5633da1e1c6a721fe042a0a7c10b059600846588c9d029e0ff42058b44829f0084658808f0216018c33480c50db6170465087e504661c4487c82ea8263042c010861b0c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2402c5ab0419200e13e829a9003480403b47ff8cd61ff63b082f086430c8c19086228ff708cc17447f7a15244523fac7090e391fb635e86908fcb1c443f1c77f09ed1f6610b80df008607cc3ec47e18ed61c42389c713202204d2256c441095a10f214ac64b051d0a36146861505291f6e86b83568fb3022486541b5811206d23e7c06720cd1f2631c91368f8b023c9054105880e0412351c0690d451f0e04691788f77023c89c47b984462f923d9c409219d1ec6044917c8f5318bc80c47a78aa240723d0c40123f91e5e04492108f2b0874879437f87020dfa03bc06300ed01ce031807280f3018c03c407580c601d203dc06300f514a631485288297022c0a541b980ce06e2050c0890141078e04681e2829b022c0a641538116054a1acc06906b10d5e0348356813b022404e43a9811e0ea21aac06906a90d76034835c86b701a41ad41bd80ce06f20e0c067038106ee03381ba837f019c0df413580ca04d2099c065026504be032812e874f023c1d3409f8112027a134c62d04d1099e316826684d718b4135446b8c5611aa237c62b08dd11b6315846c88d318ac23442658c5a09920f3c08d03cd0eb604783ac8ca3189c32846558c4e1952233c62b08cd079604681e482a3022c0a8452b8c5214aa292c6290a49149e31485268f2318bc801478780da43223c1c7ed0fc11be63f686f88f031fb43dc470d8ffa1c32391c7fd0e451aa63f286a88e131f9438446e78fca1b9a3bbc7f523691d8e3fa87768ec31d8c3b047518ec61d4239fc7630e7d1cae3b1872a8eff1ecc3d847798f661e823b7c7b30f211dae3d987808ed31f643e447678fb21f0a3aac7d90efd1d4e3ec87ba8e5f20243e2472d8eaa1e5a393c7550f0d1c6e3aa87688e171ea438547198f9e1e52352c7f70d491c563fb87668e0f1fdc383466b900a19aa388c8030cd51c363fd866a8dfb200433546ad8ffe19aa301c7e30c05005635680148d531aa400a46a58d4a005237dc06719fd1bc631691448ddf190482646eb8c864142370c62f1ff5198e31786628dbf03e47f743bf812a0efa056c0910159072e03781ca878302541e043c5812a0f122c5c6650b15074e03781d2839f01bc0e741cd80de07320e8c06f03a10ade33482b68cb718bc32d44778c6211da260c6670981163e332858e8987199c26144c58cce131225fc667097d020e035808288fb18c423e44798c6211e223ac63108e911ee318847a8b1b19942c645918cca16422c4c6650b11020603580808cbb18bc32e46618c5e198232fc62f0cbd0af633482bc856b19a415a44c78cce131a0adc39b02b51b760108c248db7008461046d98042307236bc02118311b360108c148d67008460446b180423012357c02117fd1aae0108bf28d4f00845f7468780423042329c0211859170611991348b7b06540d941ab83d206aa2bbc51d006915c63ec87268a6b038c83544ad87e23f9209cc06d0271075e03681d687ff013403686ae87571cbc38d433789e21154262432981f210f218bc6790d0e0c3a0add08500f903163fa86fa80ff022406f81f30086027203ec07d00fe024c01086670cd2056c011801b20b23074608808f02ba057c35380210cce30245fb910117de2fcc10c806502f2010416c809d0d9a1fdc36c86ab018a30842048fe118510b6601081ed180901f603e806f00fe1a9c04986670c36183c334815b005e457c148830922e908d610780ed81da092a083c031069d01f6333866900fe024c0ad801b004603dc353861b0c1e0a5c010810700fa3042083c6670cd2024c0ad801b004603dc0af81450ca61a9c083807d02170084606410781ee0c2403e8317004219c43378c03183a2fdc602826f074215d40838c3107560fda083c2d9160101fe03f8107196232b403484070216328c6548ca700422fec0788ca1043e42ac037916500fa326c00d8037009a014c0f58131186e32ac64080df079e05e40da4107820e01fc0108c1101e208d2083c10701e201fc11ac06f065104c6037827f0271041e08382a9021601fc3338669026227dc010870d1fc504c60108c090cce30c419b8130820f01fc0378021020e3012085c07f00de19cc33780f7046a0e9408580f70452092211ac0f7045208d412543bd80660d3a1d2c06f00a2416211ac021061230320a7c0c50dba1f3c3d384e8821741d410740bf80a2407a03fc0bf00fe32c408591c9193a32a48ee8667083a32d47f08cb307fe00845fd806722ca326c0c483bd1959042e03f8cb1011e02fc6548c9d23ba042c651802117f619cc337866922ca326c650820903d62d02085cca9046a328c0338cb7235600845fd806b05da459464d814f021630da03fc0bf00fe35b469584ad1af60e942ee908c895b33ac695802118220e948468d73095a459466444ad883a0ffc10b8067031235ac1dec31906d21ac21d2cd750956008460891651a56332433986670cde343c10481eb13710e8e31e87dc83c301ac028808080ff02fc33383bd00fe3f840f08d37224236d219bcfe107490b66168853483c302fc1de807f05b20cdc3338fe103c21acc1d241e1a3ba05d40458d491a0a36fc03383ff01ce031436c87f70dfa1c6c0ba808b1a4a463c0c681e103da317c0b2857118fd0b66045817523ba0b643338fe10746445c3338fe1074a4594035840b05da05d4045810b00ce) (ReplayFast.packedGroup 6 0x1222455c4d11991209631388cb115620948669084873f1f04378439d873a0e7c84348c183de07ac73048bda00e1bc2433c7e90e6e1bc2430ce4f03da3b8a413c827054120be313882f1182243c8ad8fd89057169448248278d360b1c17e8183117a211c04a82c705fa01f40c183090d3618bc0488093104e13643448171023a094413387c10b2618b43564827812200a400c8093025605c434184db099e083443082511056209c46b88df10bb048413390bf219d20ae42e882b10cd21768a8885d02422072415c62d0e7e4344415812111f6434c449482b8e7e20ac40f90d38b4e19aa868c81d0e7a1dbc42e90cf8926230e2238468917b02440148019012622f441288ab119218b412990cd04ce1cf439f876f219e04ac46081710926133c23484471185433e04a807d0c5e136434485930cd543360488093023a04840b884d91181432e3218488a17b025404984cb2179432623490c384ce42fe39f8792a17b113c26250bb8496081a85ac62d117142be34d90aea1671bf435b85e6a16306c410747d78fae1bf2857c2d711a1429e37e87530a49424606780c70495320e2038c82a11b006401581b0a117326c2bd45eb8dfa1adc2f54c5f812a225c62f889c926f16742ca89368e871d0c40650898b3e1c42830c73f20c1232e2d288caa10b094c815508389be12c2840c455098941ee01c807522f61e5a83bc09101261a0c342907d02e141d60148138a0d7190c32f50678f062032832c6b70df932ce65986aca0c7340423350618fe6194282cc2292031415e02c80aca0a728dc512832f142d41462cd81db0ff2442c155501f8e8e1eb427c501d811a08548aa501983260732684c2c91a114016203831906ba366c1d6500388160c6429b835ca00314dc1ad4ffb811e10243bb4ff38312069a7f8c63b0d253fbe18482469a5716746954feb888e12c27f1c06d09093f7e28885289fa7024c80d4dc59b8a0a8a7e8c23b1fb53ab62f486b70fdd37163218dc49b9338ec09f8e229b8b06146dfc6991b5d36e609d81411d5936d634c86431b5f0a6c32f4dad81f203ac71c4da988020db463fcc7f06b5369601c83cd013d367e25583a69b2707b46c94d9780b604aa6c9c09d0da645ca6c7c1730206052a6c4c77f0e212c060248b009b0f16a42c54d83845e072a6bdc37b1af3119425146e586f6119437280749aeb08ac17446e58dca048a6b9c11720a935c603290809adb017c0d84d6b80be00d26b3c5190c92188a6afc0cd01961732052c243058a16b4052820c8757085411f83ab22e5355610a818b03d6078a6a9c40f0a5e0d5a6a6c2cb056935263bc88110f3e1da42da85790bee1a42126c2e7056630a2123c24d0196091a6a1c7c10eb5350616d8d3d84b20ad269bc9db0ab62752699c41d091534be7e186909a57143c2934d2589f21dfc4084d238d361a2268fc4d108e934762da86929a37113c3a24d198c561bf268bc0ef087d344e2b3865a9a1f09a42ff852886a318b437e4347868e007c1a84d0d8dfa1adc2f74d0981de02b2682c2510e7e0992680c76f0e2133fe26f84f899f7132c227847699ef17fc292457d8b2a15f2157c2d1055d33ce044808d03f133ae2cf86ac99c7167c6474cdf8c961232148c64b0521336e226847899a71bf43b4857e9993113423b474b8e961f048a8457d8b6a15f2663c2cb056d330e26683b7097d32de2678cb699731cbc3be4cb782b2130265ac4df096532ce3c68468996318d48144cad884a167c1eb4cab825211ea654c159194f11542604ca385821a22650d16305e132760c080d883f308ec0fc4c9b8ed21bf264cc77909690ac63fc825322160ac264ac2530561323e0478089191d324e8ad9028991f10941eb4c8d888e12d2645c09123e5322626684c4990f43f48df831f1fe5321687d876c99070c641b98c8186ae31fe29c8076878703e41e147b380ca1ecc80981348b13145c2c44c75822204e2639c4ef08aa12fa637c5170b9931a60298fea98cb05e4137812e98bf115426484eb097d3166070804507a6028262bc3010309315601e80768aef147c2bb4c5189b21a22626c77506a93126046821f2309311e0b68c47060f0c341838688988f05ac7f2824b049a035c055843e87e3113423a4205840a0fc2122c22b01ee0c041224c4381f6092a61fc503030930f601c837907a630ee03a8c37a2f6027a618c5a90b1d30b600d8ff498530b9c17482c3180530961168248984301b406c4c1d86023066115916a982b08848704c1181ee10f2606c4d70d113026154821f018a32fc602800f03cd301615481750295300e12c901a97ff08ac1e347f58316078c3fa81a897f7173c2e68bf78a2e163a5f9c44d0e892fbe18983548b8301b42e04beb86420d3257ec41d15f92fa613681be97cf0a2c142862297cb08cc8004be3818a05325e7c25305552d4e1e9809e969f03d47f84b4d871640525a5c03303612d2613287370eb20bba00ad11520220052256c0eb09590bfe17f8688968b442c3fc4b4180660d2a59cc1bb0e2e1dd41ac4b0188ca048a57ec2330b9d2bee0c6909f197e06e40f3826d054e0b8a57cc07720de1bea542c6c300ed29d60dc826d053529c6189835693ef0bf414d43f187e202b2473c5ab0411082e0b981032229081e1058685040d238e2ce870c91bb16a43444887a01214a2404c0ef07de)) (q (ReplayFast.packedGroup 6 0x24ee4188e950a064502418c63310c60d7c418836706e222ac8988e8e906301ac418911b1bb20d8c8a38dd2906318cc035893b06c6374c8a38831094224ba8a3c35f224f22ac898493b80d63762319c4f30c66109c1af80d5019201ac49d84411c25443e1b28e0c927718cc1af80d50192110449d4ded8c3a1844244493b884e446c06a80d300de01ac6f68e190936454c49d85370b9e387a467c4bb09e118ce8a58551084e18cc1b89147223621e2319d11b22be453424d848f1276245c89388b70c66192c4678905221e1cd28a6c42706be45328afc42706be446c8a691538936123c48b914f8c8e449a8a6c0d50192453a8a5c42706be0354064914b229a0e148a7c4411f4545361af80d5019211047d3514b86e20dcc213835f01aa03242208fb08a9b1cdc13545498a9a18442a4514989ae33228a3d0210ca945161b88f78a2830d7c873513f8c6a1a4289ec5ad01560fea1d3c319074d44e639b8264918b109c4625137802600146404eb586f23ad2899c6bf21260d52642cc85013d44c60138017069944be322829903a92d261288b489bd701bc0358369070237aa896cd2b2257237c13251298c86449e0369121889a122288ecc431ebd31be2a58c6f0a99446e7f180d500da13c4321845509111c4e38981c0a233008c00b812aa22f0324889c2c7030934be31d91128f5734bc3d547e38fc61a52889c4f70f56443e7e1910d8b721a423f1c7e31021442617791078ec2204a880c73704cd43e634484d909b60d22879c0d30192092a874c017004a06c2873c0d501921102858c681216143967fa801d0395438e362877106da0d540038074a1bf085c3e746a38d4606ea86ac31306c60d52869c18921a308940dd50cd8256432626c8474a17f0d5c06181ba950b10a4542878497ef01345fb50b58a2e1642857c0cd030933be1178ceea0a30fa480bc31f077d3f66080814c9b27086c06f90e08da3413c0e5414b855207b4368814b0006003c6c946d18e061c0438f86d10f86001404e4fd585863f527b8c4ab02a5364e10a8d929d8701940bd91549a83115c19386229a270324063831f00ba00d2687c21d038133de02e83970695317e0bc813497f713341d88c7297ef03a404044378a163f8c21b493f8836161c19383c0927b1bf43b4857892631da43cf492d857e3502491c06f039a00ac06c491d8fd21edc29249198cd20afc344490f889a2426325862292031a7480b478f8c8a344a235c3310f1e11ac2fe86010a52237c133478f8f1e1e4c3a9873f1a1d23462888524919317e42fd90c88f8f165426f88c90bfa17e43e385789193137c2ca8d49095d118e2fe84630a510f6e37e875507b522f6325848290e71f043c08cf704cd12be26f84ae8a2b16cc28a857890970b242d680ab0419041e00d810690670b4c178481f812a2fda40ac2370bd11f5631688bc8cbf37a478783671e210e76413839d0cbe190c1ce465f8d36197a1cec565073919767828f130aea3c721cec39d01320b144138095012219742d5858f10da0834107858d0a1a167411b819f0b6217a430185268cbb21cc06880cf10ee172c2d98f868c071e043ea439d904e15441ce860303aa197443e4603873a180c32ec55710e5180e321887c873b0e7432083f710f90e761ce83f78ab621b21cec8270aa2075443e41d98c82075634d865c82931ab404dc7c104c9026642581830c0620cc413881f04ae23241fb8909217a248c4528815012a024404380190056024c49c88b90366068c7618e4d1de63b6c0a38149013602640ea81d907390fde06880c7012a024426b88d1127e16a41fb48d1914a42d42cd81db0dfa41442b882cb215e0b1c1878237117224e40d181f69193180c41988a5103e095c48c862b119224042d0890f11a224fa488c63f0a2a1f72487c0950b52163c28685170fba18fc49e4901812a024c22284471912248a468c62b04ae0b5c82848c981a2031c21f88c8919707cc72c48c9904e180c4198931121224640168019084a24e41a783331ee122d604a858d01a2033c04a8bfa90670b1c419489d8846179a419c69b104e033c06382eb04920c3a40fc603104e207c468482f9b1213e240fc69b20d51cf668090ce8c07209c83a873d103e180a410cfc30d25180e0c188c91042060c48788c904ae18e4313809510661264417868309b6133c480891d088e180c49681db07423ce2301c0950b1e24a428683330c0620d63b78466905f0b1c415c09100520064049812b02e120963b78602904318e40c182c70122024c26c8171023a22d48a8873f0fe620d240fc73d104a207c27986270122024c16384d902e20474415866b0e1a1cfc3f48fd922a22082415c4d901a2031c04a80910b26169c41583f787f242fc1fb481f904a13cc4178491103d20be41785a51221207e31380950122207c3bf84fd083e3efc3f4870d0b26169c415889389b60fda412c2c7104922162d88692903f189c3f887111f7e232a39ec8850e7a221426c881f0c4e024404982c7030605c444e811d1fb222043f4873722a11cf6440881f04ae189c44984990242099c39e873f0ede1fcc2348fd9088e317a85fc33f08813b8e1338e618e7e1fcc8144e4f8122006401590b09267149c46fc7530e7520d681486510ab6155c41a89330932237c488490584a2099a47dc11d02e1237e22688d78c8e) (ReplayFast.packedGroup 6 0x38aa44fc89f0e4316ac49a44b592061a0c2c9808f0112023449585ab1136249c0d181fb0e4a1c8439487c10f321dac1ec832b0666243425a847b023a09aa25ac08b011e111422784b512353b7e047808d1dbe15f2793c19303953b7e2c9862d19350f5e3aa83d692073b7c3168593120616a449a8c9b011e02342be4edf9dbe20fc2d688569dbf164c0468089034607ec395862d0cd53ae612c828e9d6f22f483e4eb5889e347a750c7eb22ad3a5611481d09d270b0c15a4e7584ee073a739c193039d39c62ce85249cdf038c3514e638c420a4a6e2c2fd1b89391618983588d4744dc3514d0f831a343a710c78b08d137861998fde97bb16542cf859d1759157e2ae8de08ab315742ac855f17b938261b6837c9bdf16e42da8b968f4f288c2ab8a1e88e711cc3d3486381e6092a1bfc4731c3a0dfc710447388e6218a6f1ca1d1bc3157c5294a1586660cc450a4ddd889e13026e9c623064236e628d80349b3b0bac17482bf2035362608c84bd20a9233e20c88ce9a130444836493b803e0c7c866492f821209e409c45c98c8e15122e3c5c701ae17223c2c37507a601140708401062643543b690d90e2a1e1419a849308512476045810302e6421a36cd0d906a914062d1852487d718dc287891d0ca1018629b90d0804b01b41f5802500c214041b8836d0db23af2280c06d00d604746f1836906c637846ee8f270a01242e26b847a918b111c233482d8d223f1481448198312437a29ac56d0ba112b66c484fc887745cc38f901c80c3018488c83ea80c300941f5811d00d601841b4836308763834256850186be03540368027002e1214280834919f613c2256c02500c20d8c1b4806b087612b4706443b87d6018408e8f2706be0354064843b0a03452488d890b091e1254497430b85e613f43bf875e80c301ac012835f0192018470783611c320c2c79381848617060c873406180d60fac611806f1bde1b74280811d06be0324013801700c238642568185222e0c2c17e8e0904de43e41af806f00da1a0c8988477118a184c31082968a030fac03588190a0204ec09e8e048a030094036806b1bb60dc475944ad87d60d7c08e9126870b03fc88a41af82f64452012c82d004a0d7c28080619e4e439a012c82d07d604741af80d5019201b4013801721e63ad40128db91ea60e047a88d9d00d61b5c2568e6301ba0f2403086c1233e43a4772406181ba00ec87d80a121d23b940f78f36804b0d7c75a8e9507d620b403586d7004a04ec03081af095a374c10b85350d7e427c874893b031206ec2968566835f01ac36b835f01aa032400b910f10c60e1421d8d091fc90186012813b01c600ec1af80611ba614d436090fb21d206bc73883811ce506be0138017035e0f241a54061823a03540648027002e01846cec43b11560d22030c3dd079204ec071803b00e61afc36090fb21d2367410b81af0dbe01820d7c0a11eea07b476f406180c239d4737817b1ff50096071803b00d61b5c1af806d002e009475c838102823adc03986c121f612b47228e93079202840f481f3035e3a82256ce9501aa005c25683ef1a113ad641683eb0db23ad488cc13b10313e4e11d82f29d6b01b475a8eb68db33c9c8a0437d8db20de41be8fa68db33e341c18f92870b0d7c43186d9070943ce18490f2a21f218c1f78384a1db05ac3444faf86fa35f26efc59d0cd520b641683ea8d4b02340c686a4905b01ac70a882d08be01ac2328e0b06be44c2416c06b00da377c09e811d105a245e26c8cc89217242c24d89169f5701040914fa980de191c2a54fa586d6443a7c8c64709193dd60f980a09eab06240dc4f298e7e09aa77fc8ab08810fae1f584dd1fc520c6328904704cd140628083710c670db47bf45019eee13fe1c08f74870b13fc7c783851f2513fe1bd837d1f5511ce1b8836d06e63ec21f5c35f106218cc88c83eb06da0d9c1b8850108e63e6c27f8f968a0320c4319911907d6059c2804efd831a1f3a76bc8df0a5514061af836706e23bfc2808efd1dad3bfe74a8d849dfb0dc41b3802106be1a2436c85031f353b5e1b8837306ce0db41af8fb11dfe3e5a1f5c83122320fac431835f1df93aee10e90ec9d270354064843c8db3035406486d887d7446431988310a060faa729c23b10993676071806f1dae394c01e81f30f2e45ec03943eb8a0200841af80d501923ea46ce837b07023e447d283eb02ce3a4a280c0d30d3a3aec7948faf0a02310c7aa4fafa1e63d441c08f529e531a74069836d06e23ca428090f31eb53ca688e8fae9d773aec1b683710a0a14247d74ebb80de3aec79485011ba53aee10b8ebb01c6451c1c2813f229605e48f4514b8d32412c43c4ebb80da3ae475d83810a023ada8a3c5051f514466418835f00d6451c3d391191dfa385a88cc06b0f4e0d7c88c8efd1c41446603587a706be0da477e8e1ca097412c8ab4efd9dfa4462239c027002e11cc2698348a28f18cc793c5031fc53c962268d1e9dff44c477ed14f2252158a74ac027002e18c41a643eb804e005c1f5847306913a4e34486d987da10f2358d1ed0d61056e0ad86d89d1f056412c82b69cc339848a84deb89ae0fc26ecc5fb04cd375639b89049ba701bc7938deb1e4924ee77f83811df9218e431838107063eaa431cfa3070a3e9a319c63310c520c6418806b1baa24ec74883811d25))) (q (q (ReplayFast.packedGroup 6 0x420a928c491092a12644c3524f9342124c24b8b92a49b2f242238bbc934326844c5848f1329492e04980cf24930ba415c4ac1884a109c5605247884a179a7efc6271fbd491604982b8a487031c0c2524182aa406a91fc25f04c200d2815c62d205548f60b880eb030948ee11d8aaca4731fe43cc8fcaa46f0c7c1e052358c6a3b8a919c3a1095d48c61d087c6a45f12742564ff18b7e35347f8522d8bf20b2c8de84b0a45716545d64eb98c963ae2914c24f04c944268848692a44f16d41d0921d0af20b2c2fe82b9028a3f2a912c3a10dfa1fe43b48fc3056a0b2c90e52239d5a455a910c4d907e147ce8a682d3221112be3fc879909be32d425781450bf247cc87b521f8eb60bca90ec5b50af217dc349521b84760b0c3ad9193056923ee316921683f718b435686fd0f8215c413481fb012e23ea90cc6392309485e386875905e54846334803504be374a7e7d139154a2f540d1855b0c6a3f3a907c31f078944e62d0859d15512d2611d81a316913f3e8ab8fcf0fd217fc89c520b8ef2168c388520989be43da8f7c66923dd477e0d191dea40f068c4dd51b7834646da902ca9f235a2c9a900cb2705a62dc28fec1a31a0947ee324851b0c4547de0d189c29927189c6495101823a44028f9c2cb057147c630f82b48887110c81451ef84b2243a8efc6ad0f821e0413491df0a5147b618f91eb80ba0d2a482c11d1209479e3138ff2a36f46dc48951e38c8e374a8efc32b023a11ea499c93304d5477612c91db85c20ad2824c05f00b611ea663d049028a331a682c62d1a0941c61698fda8a2b16fc28a90711fe14766317866904b2191431151d78f82334a8add15b0905475611b82f2a3a71694386483591a220d43de51d1834626c28e7d00911a1473609084689fab19a47ea51cb8b7e18ec34851c9849e35328e3c44720c5471623187dca38712448da51c18eda43528dec145057146ee2488b28a373068c8c050c38c0a18242a24f7181e63dc2235c49708d511be861846ea32b46543de51438a1e18dc8a15045859641128dbc8df04d546d631a9184a367115445e44bd897a188a831c62b20c546c66a1826aa35f191c241518f8c6e463a8d6c1a319a7094413243d98666166431587110d5a334c3b5878107b207bc6f04f299e5219aa8d5c6fd0ed214528d4c2bf1a4546762cb919c9a0b341433551a7883603628d2c2bf04b20b6c15b4bad975a16942d18a8a975b2aa42d38baca347068c6f0519d8b361664544519b8836153a8ccc2d30ffd44de1699136a32f16642cb8baea32b1dbc237519385960bba8c8c19f04c9463e2aa865087d7168c1f551858c5a324a680cd0108dd460e33482591acd1ff63fe8812a30314442cb917fa012149a49ec5110b2e24f28bec6470c45328e3348ca29d6f3adc24245d58d22175427b51798936127c4c44cab89ae0d146555177858a348a8bac6270c522bc247cc02511f143362ce90cca2e300c400f812aa2cf09441344433886603628b0c12104cd457e31786990d11456e30e8544a2a7115c01a514fa30240a235cc1210d71453631e82d30d25452e323854ea05b40b45e750858c5a4212823d151208e455a750cea11019451e30e8611090545063008468a27b03e422051378d6a24126ecc70d0d5a1fa43e08dd90ca144c66a091bea25b143c2a9859d214d449e680846ca23b1f4c2f35119884e179a886c63b2219445e3e0826aa21f0c94018862f0cd2190c2468d4104b204e2812c139091911ce22c862286ff11cc1bf4467888e32348128466a1ff044424650f98c3a04dc08d50f39a860bca874cfc311e5439e00f81b0a1cb090c1084d238c5e348a64acc95205a1bc2871c4fd0bc60bca86fc4310a1543467e19086a19b156c7ef434186820fea858c57d0b6a1da44078692a10f16e47f8501d8ab6400638687e922ad326e2be859519353fee31a8fce99a7165c2888cd29fe718d46494fe98b3a2f7a7efd15b0ca93f362a9912c950b0394542414b8432052a624c17518910fae2aa83ea9f9319f48584fab81ca438a460c0f10105218646088609b2702246c94da981ca36a23d9c17b0f65041607281049bc3165c6f04e09883e382262bc0f718ad3e960808faa9eeb010c7ba46a580ce1a927b8c22921c93d461b98fa48f8f16d43e34edf82ee3dc2487c631121d35262ca8d489d6b00f47f94e75881e40025a9c0e116a534ae1159214987b038461e47c3843e1f0a3ddc4070f751ec601c87b099e7189c7e44199833239d2654c4db2279323e1168fe89227165c7ef49038aa634aa479c2d32065227e2678ca8840b03bc102479781ba1e5a44ac66501a601b4013866701aa46fc03790ff00f9224634c906a8fc343f41e0844f063e11ea390c5370d4512d621284f687af211431685930fc221141eb87211dbe240c2c98c8f030612d2390cedf09ba240c31685930116023c04488910b561c8437e87f90eaa1e6464783d9096612d41958333123e3ad4489489191e63b7c26e89030c5a164c045808f01123d44679889f0dfa1fe43aa8799191e0f6425984b506560ccc44a8eb511213d4631685931f9923ce76f862d0b2623d42d58fcd11e50f5e1eb884491e70224046888d124e23ca1ebc9030c5a164c04780891ea21bf41eb8edf096a1a0c33b841f0a153d4648185931e6f323c3aa8350924f068c0fd490d811a) (ReplayFast.packedGroup 6 0x24664ae8ad4906b165c3149225145111ae42e809b058629ec496891913761a6c2cb846b106a1a6c31491b90aa21e4241ac5110b2e18a45578ad512e218f422387f90fba20d47e1824f158a3fc43c8856115cd11ae56e8b2108d6068c12887911f9a15845e3446b95ba265c5c48bb5034604842354a7b813626ec26d809b141629e40d189d294f316d4536c5970c5207f449e48358b2e15741988497106929a6161924092bb2a448d68b1890bb0b0c0ac84552036096453e45eb8f02240a04dc5eb125a026c4ae8aef166226941288a8312322f2c42e8bc094870474815495d813617ac496869b0c5e29ec545891912ba275248cc92d0d3618bc26c91291232290c2d7495d8c5a1c3440582c312ba137c330926716352576591899924b22eda04dc5eb125a1a6c3178a8b1552026c53c86290c8624b434d86ad0f821e345368a6912ba13641f8865b19920cac2a8811d10e529a692d929a92bb2c748d68a948137165c314869b058625743568a770f8229a404d81a314d6258c4bac25122c1026e3e0809b04d60944090897494d32a3c5348b16955327642cb8a8b058629dc4e84a8b8bd62a0e49682c302b2115480d8a7d84c204e48654a7b8b263f548ce4a798b263f545d64a6d964a46b454e4a698346475a521c4db0c5e3f543218bf3089a0fc4655865b19920cf42b38127242241dc24449a98926273a301cd250d2917ae16192490c0648ac2f589a9148629a49188a5094d3137c566862d0e1a1fe4405879911e62c4412c88fa948748ac54d8bcb17462b7c316926093530b0c5bd8b6116da48cc3168ab892bb190c31484d907e2196c1958551239d0f661d083d88e7b124c27c45eb8c52180c91582c30bd6137c53b873d1516109439c473d8c5219ac3fc873f0f321cf40d1922911f7137c15a901b0596051487b88f18bf212c239ec70d0f5a2b3c2128ff88bd74924301873d245626e452186290b6a17ac2128a268e7b48ac39e84df0c520b0c53b928f0e711cf6314922b16be2dbc55b8a7b03464a9437e85510ea6244c6f0879106562d9c33c83f0895b109425646618b6a1caa301c60309b644e492492430e7a19845778aa90c5a26a2330d2490586136c89c860324861cf447885b50cc2298c316872b15062fcc54946618586136c89c88f10b6a137c88d86430c5e08ec39588fb17e611341f88cc9024e04a419e923f242249ac7de8489056a154409c827d0cc123ee47d8ad691e32a6c56f88a1847623ea39ec6430c5e0b0c5bd8b6d11e22ae426f85b50c5a1c34395880b16d2499c886844d07e233240938129160a2de48c192108e5718ac55a46038c5244e4301872b09be446c5348a7911421c343fc880b0f3223cc8868a6d04b2257439e8a9494f31cac161913914ef18a438687f910161e6434b4a698c06296e31489a9847625f689c921692bb190c26d862f17e611341f88cc9024e04a419e9211135248bc5cb469789be16d434b922d0d211cae924872b1371222e24981210d5a40ac3c691408e57180c31482c309b644e4924872b15c2068c6828b250fbf096415a82cb1fa11cae31485b5127a07f40d189d08c0718a489c92492486180c4ae8a7b14fa296c26f85110e5629e409087df219e29a43c482590f321cf693f929e8e5716d444584db05862fcc1f88cc9025229dc19e872b247e49aa301d2430c52136c89c92490c06137c88d897d16b22af44c081210e792d6692482c309b644e4921860309be446c4be86290b6a2ad626f870d0ff2202c3cc869721060b2c8de47df888e137c31e926710161d1c3ef9083049e051494f497d89b644e44be8abd16d6068c5f983f116b60cac2ae900a92fb18a432184db0c5e0b0c2da8a0717e611341f88cc9024e04a419e923f242249ac3958ab516b2154c8dc46038c522dbc4be8ab70b6a068c3018b6716ab0484794460397e60fc45aa832b0aba1cac30188d08e57157488c41fd873608ec314866b0e5607f404b8fb90dfa1d4c489857506564aa42f552b58c524ace38692b18eb23e4a89cc595227114a619585288f571eac27c41fb834607ea957c5110af54ab631690f70bf640aa924c1590586406c12c904124912a0e541922f12cd104620885eea557180c2f752a9883e0fca917c427245d4a9e198855d088e20d2952c62d14f646e45b652a385e2350e6a18266a5432f2c54e852b0f02486a94fc2c3203510ce2158432926332344988578a53b068c0a4529b92d246b44bb525982424962233c3a10666119c0a2901aa533109468652978c5246e294ac62923014a4e31590091bc1015602a812a8da308c4368529184a22172947c42516c53f1e7e39028a51b12745c3475d8d6e1d72945c49715894a2607c8184a50f08ec50348859f862212942c23b14114a0e20c90fca503115c31152238b6a488a93fc145210549f6839876c8bd708ec2f5527b8f3212c293cc01d005e04aa93bc05902e13ef611d8fbd0bd2109c6f75275847617a2939ca87244e2a62938c9bb0476282a937c121205549b65da9227173549ae3e88fc324d3353434b52678b6a18f434852658c7a16d43f652638e1a202c34b5261847610942da85eaa4bf10641e0525d89ba227a3f7c7ef0ece14ea92dc121219d4966128902aa0434084814525782e203ac0564eb985b63ae27e5c4471f9549562da85e6a4a711fc3115083888e)) (q (ReplayFast.packedGroup 6 0x26e4942921e91f723ec5b749679b6a026a494ca3b01361a6432189138cb61544489492581361a6416184d51fa6142c7f191db03f5244e4db86292372273a488ca6d20c6148c39748fb953a44e495081a315c1226688386928fbf190434c904c8ae70b4c294c6bd210d110e35e914c886b0b0c8c982b684eb154c2d9872e83f710d421680d88137110c29481fb17aa2a842cd809b17ae15cc310824f0c2a187c12c8ae5165240ac08e827517761d0626c847684eb18e4313870d0fd219442a8874108c224445e9854b091206dc09682748ae714a40fd8bd51542166c04d8bd70c4e249449482c30cd229a42b9863109b22b943ef870d1652202c7f88bd30c92113466484750252374a3efc59b09b209a622682688ae7110c29481fb01362f5c5dd8499133d110e29481fb17aa2a842cd809b23ce2f5a0fdc529013607ec5ef8443093e2692221c52903f6026c2218bde83f722640fd44438c6a44e464941fb83f614a41618573154a1f7c2cd8a9b12ce18d426f849f08851f7e31391e7093e45e44cc8bf3246626322b9c1fb0a520b0c55285730b362a4c54d8491088e18d426f89128ae7479c248849f132509a612887de83f714a404d8aab15e218b42cd88fb0c42093c12c8b3303f62f3426f926483f714a404d81fb09b20b0c0ac8cb704d21314277880b220215ca47dc52901362aac578862d0b360b0c5528bcd0ff21e6447d4963a5064092294c5291133188412c82610c2a1f8609c84888fbf290c23b47dd8c52477a2b9c4d908f605c41f487e08a53026c2b987dd0a523f3c5ec452992c614443ef91390fba15cc53482c31fa6481c2948ffb1132113426c86310cd2155455186470c46332423a8519025248424b1c57301362a9c294c7df22721f7426c844d0a51228e3238623106b14646dc47df8ae6292c3ef87dd0ae628d44dd85970c52068c35687c10f0220d23efc7dd03f6165c8da47dd8ae6274a34bc33d08f515ce16185730d2e228c3ee849f0fbe137c4b486350c5216940d190f70d5a1c4416587c10ef20adc13281450c0212c2257c11d095d244e81488b78fd21f9c3a38fc3198e12c2451c5730fba127c4b987df8b2e1a5c1618a768fbb15cc395c62921991a5e2b98aa50d2e1364226872b0fba127c664847512c6266c08e832b236d1f762b98aa50c521f7454e85a51fe51f762b986290b2e3fca395caa513a11a5e2b98aa50e561a5c3ee849114651f762d287d18c523fca395c62914c22b4c2d284911fe51a5e54e8a8f0b2e470a330d12b122515ce04d8a9503f6136422689db138614a631481a30d5a09ae3c087c104d6099408e85ff0a5211ea257c32b08f907f602f85bc83f7026c16181fb17ae2aac5e18bdf0b3618ac0fe8621049e0964599863d0e1a202c1348bcd088e12bc2b9872a84d32ccc5ef8cb709ba499a0fec1fb01362f5c5e18bdf1556166c1618aa50cc22f320fdc09b152a07ec5538aeb03fa068c12c8d05165907f60fe809b03f62bac5ec8511152a18a4552924d0d5a1e0c4968b2c83fb026c0fd8aa715d6068c5ec8a950fbe18a41618b77154a2f243e887f909b61e640fe901a83f7026c3ef8629058607ec1348a67155a14443ee862104b229bc4518a9f088e1e0c34b48a381360b0c0ac8cb709de0ae445288a305ba11aa3eec09b05862a9454f844709be22dc0a290830fba1e723c1c2510c7a1e0a45bd1a5056e29bc16582510c7a419c819426983f61f7c1348259049e188404d8a950c524a7404d862905862bd455985110c7a22dc57184470f061a5e3ce880d0d2d22de04d8159196e13bc45b88b9058605fc53ec0d9132f0b7415c426983f61f7c04d8a950c520b0c552826917a2137c38687f910161e648418145234a0adc59b82cb206509a6496851101362a5431482c3132e068c33587f90dfa1cfc3cc875311f62c9c128863d238a09a24cbc09b05862acc57184df2036051484187791022499a0fdc7df01362a54314924903f6299c54f86ad0fbb1e3492d896a83f7492404d87df152a18a4335873f155e093c12c8a8314fa18a43fc879921060514223866b0e7e0b0c28889970fba136c257872b0c7a15d40fd8ab2955f0b0c04d87df152a492431487f90e1a1e643ac929f028a420c5b8903b05692aa694981a315c5265e53e83d9132d07f60a281fd19192a960ac929e952b16942cb8aac8f13137c81a87888fbf026c5e287df177a0b0c54a8a7717712a5604d8adb0586056454b81a30fbe34146018b1e9517187c2e44a8395ea46b459b4a7d8b4a18a45719007240929ee57a8b7f16922cda4cbcad1235a2c5248cc7630d951cbe2d286290e1a1fe48c087d30e5e17a40f592ae90bb063421dc215087520d6489882188ca09aa3efc5a50b2e2a523e8cbd917922a9c1ec8ba888d705fc06c414990421f4204dc09b148e026c2358ae90fbe24b45958aa503461694128862902911f7e04d846b16ea2a9457482c3034616943148d050fbe2caa235c46b10ba18a404d82c3106a246454c8a8712bb0e842da893c923313641f8832b0b2e18a416187f90dfa3f0c3cc872f0ea6244c0d18add244e2b2a41ac5970c521fe47e187990e5e49cc31485970dfa1d4c3fc872f0f323f0c48c825912ba20d456e91a3174125762cb926c9233165c31486fd0d5a1d4c3e0891912ba37841ec81a315b9257656591ad161d) (q (ReplayFast.packedGroup 6 0x3eaa1d1c4cf074523462cb88d091cf0b0447346a781be3dd2264c4c90d4d24ee3169174864b0c9449d425f84be3a4a571c0ef188d0fd610e8afa87e70fd434183f295c3011c1b783130a46119419c41bf8a6e400c86b81be8fb714dc3ed806095bf0de401f807495bb43cc8a84adb8c52474a56bc62b1a010906121824101b12b4e0278080869301741a44ad199421942567c22d24292b2e6a1845c957f3a2c702813b1d652af626f9032956f028c8724ab580a64052559c091012a0fe2557c093012a1312556c1371bd92aa609b8488954b04dc149499b931a266a08dc6130c2a046a551c2c30126033c614924481d303a4056414b81be052a2a1c5430c452a7e223846c953b19242a54a95a13601f2541c64b25012a0624f8b9a83ef076c0fb46a789d6329a16cc6b305b21a9a53fc1eb05dd11ce323847294ef29dc7c448cb9e66232c76d4a7b9e763d240f68e6a90c3218479a8e5b03e63b72534c09514d12426333890894f30b441564a779f361a3c7ce428f854a0a3a484c98d08aa242219bc337098529be116858a90773bdc73581f31e910b6616c883a94db01145a94a69863e00d2530c57503c5296e8f0807c94870c941df46b58d6a09923eec22f0399174611985d088bb0b441784157899e11740ab87dd13e3497c26247dd899e1f7426083c102ae403a4efc03d1b51257e324898d0c452316462895e934b00ec03a4983930646844ef49a19e923bdc0f58f3a933b09e4244499b8c9611ca4c6c25b13191dbe03780d30edd202602c8808931b097401a498385a60b5c4f84979804a21424b9c231039925a64b48985093e2e0a4b4c4990922261a4b3c6351f8d20b631a882c92c70a94085495f967e0b5c583495da49e26849468bbc820b3dfc7be8f171ed23ddc7028f851da2089429b8175020924ce1e18484925313642298035024e11da449c0ab1125249645e89138c96188414742b18c5a0ac2488c263064123e602e812a918b0b4c1688afe904313548af410d821a043c31147e58c561f923eec4cf097d1f4616890d10e6912a621084a88f7b34e4686476f80da0b9c146472f85a2271a254c32d091e3e5a234cea1227d0b7616e80d8867f0b2484a4027802e009c035834f07210a7e04d8183067e0a7c16182590952026a14fc469138244e4221809b053e0cfc89c864b08d228ec52d8629157a2dfc0d186990cb61544356900b0f822082234d13908860cfc325913908d2026c397876f1386192c12c86990cb6154431482c3137216d437e8711239e1adc3bc832b0bce107c492901a8edf2a5c34c89128e5f0cfc89c864b01361cbc95a8a128e5f18a434c865b0aa246e495989c8892b068c499446984b22a921d7cfff190e0ebc0ef433f867e44e4221c629203910d621a84950932257a21aca810942258219fd1390c52259c21a833f14fe110c537433f886a144404d84d50ede0cfc234872f04a211343ee472f8e5e2c323b7c4350a2218a404d84d512d223143b781a312e6111c356878314f22c1a3b7cabf1566110e2da844287c30f84344433f9a360cfa3a2c331239d151e32385468e573b5c132429f925244e43e8829e867f135419f84310e8a11f4228872b0cee05941fd472b89aa142c0b281df07e50e8e0ac84c4853f0e8c04d82c3053e0964254c8ab02ba406a14fc4a90746026c16184350e5622ac2268969024e0a7c3b7861512c63df451883a112e62b8a3b7c435227218a43b7897312ba28c23b7cae3244a2b42395c4350c62026c26a82c30cd21cac7e98a69115611345f9812908ea0a7c47c91e30b8e16d47c2472b8586188423a874519560cf447c924b247d12a604d86990952185412c8dae8953026c1d1929f02ba22aa21acb3716fe0b4c21a446994ce1cbc564443594f62ab21d1c72b07450f6616982ee874710d43de8a9504b21834127862901361354161866908d216bc344869d0ede12a41ec8973088e471c1998bb3162a14441d143d995a22bd453383d915c51dbe04d86210a0a32da234c09b030611a2254ca950c522f1458f8bb90a220e8c2da86290e1a24f440584a924cd11a604d8969152a096431484d5118a24444b984470e221dbc2348121130646644bc497396e22a7c59392011691244654a8abf15ea299c4888ae2918b2a5454b8adb23fa2c7a3dec09b04b2060c30a8dbe88cf068c4db44358c52026c21a87bd12d225cc2338bb317a20ccc462878d24561ab2233c4350f7a25cc04d896924560b0c4c684671461263654f8aa9174925ce21a87bd013648ac5e28b9f12d22ee431482c3244925a6275889e8f7b026c26a82c30cd216bc8af44358f7a10d4494c183013523ee3db911c886b2a54314809b154a28f447d8b7f17a21c343fc91c70eb21e641958331173210c4492923b0869249626a8145191a0e6c0af83f291f7270c5528a3d152a026c26a88fb124a244622385b51221249651e8aa515c6068c571899d2436048488b48fb8c522dc455f88fb088e10c48dc90630aa20cac1c748fb96e24a9c5ae472f8aba16d439747bd8136060c552892912ce1ef4492809b0d32190c32d85510cd20b0c26a91390c5e142c276901b2262057c1f9832b238e23ea3dec09b0d32190c32d8551227218bc3de89258136140c49247bd8136135416186690a1613b4898901b02be0fcc19588d10f7a1e043b788c51412) (ReplayFast.packedGroup 6 0xe3404140199c8203c46348e0f1c5a02fc7fb8e3b1c4e006486890df81ae45ac86bc3091c5d43468c48d1aa19f179471650cd81ca01da865c55101e2107c862838f010543160298ff6a16b0da471d509b84fe38ba84ac40f06b541ee13d8e2e9dfb023477e50778bb638fa833c537081e4364888835700260182830c0e7044a0db435e4c8787ba321a826c17d02ea38f425d8e249a133424717503b9c4637248f45035960e38ba6e2d0d906b52c1e09c8111160e389471681751c620bf46e287fb1b5a383e2ee8e40960f31d471281751c6203dc6e249918a6e0c4c207835c834f062c0f581a722e61d2e3a58b0692d325a4707836d1f2d25a61b083671c3125764ae896924a2128424d89909777126424f8bba954f0b444fa496592ca2a9a5eccbd91d2e0f3c71c4bd987a60f2c71b4bc597b2124c5e2502998263ccc60d5001a002356a80ec0dd20f53cce02c8631063e3cca804c62f054a31aa800c18118d53fee0c08c709fe7308c0c08bf09fe341641074fe78c5e0a746b04fdb80220d527ebc4f1066e03624c2c46506c626127e9c9c923a22832708c36d06c238421f2c3e5096e32827e8c34d00662ef27e7c59924713f36226917c9f93189c7ed486185a2218249bc42509f90fde2c9881f126d07561fb81d49b5f18d440348f39b5e23ca19bc66701a2025404983369f8f16ac40f493d8c5224f27dec5ad1fad2b2e04a90b490fb16847e8482784a62b2a1bec55106e60df20eac87d03aa154406381d9977206120eac551225e075441381d9073907560678551225e024c7d08d9d0c2a0bf40ea4fb98362081a7d6c0931f57096415d486181222182291ce270a4638ca7d0c093057e0ae244cc2d1113211727cfc2d1161f2c3c22e4f999856353c6dd4e6f81e207826a7c36d1b4131162ad855715d902663068681005600640488fd31f9202625a5c0e501c634ea099c0ff026506f60c481bc95d718e48308cd2933f14e41ad499980be2d2c1a6497fa40e291a4bdc5ff04c91896317856488c318bc2b5418188c239bc3128499093e05044bd897f01e2020c346862f030606041528d61188a0e346ab87851aa125fe3188a3492f7118473786250932127c0a0862f0c62302c15288b7830628d2312c1410c5e18c43128aeb1479189631786310302119451e41818c5e060c1528d611a9e302c0c08c6888c31184317895a88c339bc23086251f311186737860d0d0218c44c984610922267c8ab8f9b09ba13ac8258999116e25ec168818312fd3e6e302860b09053e6631a859d22b93e2629c8b58886f19fc33a843701b13df60c48f79842e06ea7bac53900f13cee84987649e6b3f9c5ac4f3387d20d3a642c0e116b20f346424f2ba1f6027a791c17907093b762ce8edb8a1e429a56fc0e515bd3b5e2cb91ce95a318e45684ed18932156c4c44ea18ab62e12575c62f09260484575443789da10da5dfcbbf0932156c2ab89a2977f18c42ab855b177d39be7378ea10932156c4aa4ea18c5e39bc4ed812112b53a4e31789389cdf18bc3188a370ab628f259fc049167d396e28b858a98a318c41648c50968300745a04db99b7233224cdc99b00692b3e20e8ace9bc3107420c85889bbb11545214dd589be44fa5dac4d9176903a602680e894b7296c18f807c9b7f22ac2688db980ba11d225ec669097a406a478c41d23e91c862dc863b20451af620787208be7037403b45f18b2a17c43b48579243a17cc35e45f1901e1bf42f886928d23137c7e1879911e21a426d7d1071065350e07c850a9a7318ac3864d259a4a3cac7cf85371f5934966928f230a5e3cb2692c5330a623e8268dce331c5238d4207818906260d8c3ed4d1786c60c4c0c6840f0fb524e649c8a530aa6295a682ca531a0347dc4ed49398ab6155c52748a5927222940d188b8998f00e404e4cb7832a45ba655c1030299328620c901699270c642038356991300e403a4c87882648da61dc01b18750ab612b82ac988f02340458e46987700c41a54911806600c44884c0380a206c25e8c2c90b562082220c0f5071a11045fb843908260fe25e5c0cb1fe9013e027812a979303c40c247cf80261f3a5e3c22d2426122a5e1c31f24bd16ee1db8c8889c316ec270869094fb08c40e843bd857e1304262841914f906ce02f83bd03652ef602f81b297731a643c845198a32152a193c61d09821314193925e8d2b419c34a4a9188320efa4b2ca9112ca12444b04aa7952e2a9c249896a9523127c24c8a908f4b13a40a690990f492ede33285a91a452ed622984748ecf1d9c4074bb388b212223dad0870f6a240a5d6c62720012e960ef84829747017c5344b9b87c6345a5cbc6990cb52e2629b85311ef12e0e10b8e6e8e8718f43a1903296ff168c5d94b798786120a5b8c09301f243125b7c16d21d92db603191e496d3413c0e748418122081c4204b6782f60e125afc40d21a92d7620090d4824b1bb4839812496b3101c18c835496a70dec1e78c3a8dcb00ec37242f9860a0be43444b4982f604d259fc31306c6119419a4b0f961e1d62593c4cb1bb92c9678b826f1ed12c8e07180769643145c5774b199baa202a58bc0e705e52c3e3a48b0784a60ab2582c3671f312bfe26b84748c234024280429380de01b430f861105252bee16082b495eb47c4577c5ab0b152ba6310848895cf134c86f4ae58802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38a403381111c4a08cc7188e2b055206341168e2d2306074c06b808b018603f4018870f222243bc84c90e103ce054c203856d0515045618d870f034e045471682291c5238ac0c680611c690c6e0888e25034e0454716822b1c6238ac15482291c5206340e980d7018603f401890ef2132079c0a9856d0aea0a2e25391bf1c6d045671a828b1c52460c18d8dcd1c5e04447128113022a030c017827f0a82073a18dc1a7019630b2145cd1b2306006c1458dcd0bb6177471f8b4f1c710a2e0e980670222389404580c321c238d4898906683a7069c06581111c4a030c0118029016205dc0ba8e3d1c622f9400c822f1c8237347148e3522621af20d3c02900460c6c06c8dad03a639040d3911683a70c6c2e78c33186a044408981150a8638c4217828b1c6e14b40e98e348517161c1458622885f0c6c2e641d38052008c18d80d901b6074c71480c3080e00646d690b50d463732145c28b1b390c6e71a84c71c72074c714842f1c560ff403381111c4a022c061868b1c82107420d8e3d1c6e05dc85a831a8d1706341fe81111c4a030c00d80610a6e1c5c77e877502ee1a8471e8319083238da263c42f1c560ff406685431c62074c71481111c4a030c01485c1082a38d47208e3d0a6e05dc77e442f8a8638c40e98e290222389408a91a30f9e38e47208415082638d471e84c71c6e14dc25580191b9a038c7168e3b06e21a2c5c6842f18ad1a861fe80cd06ae1e846e6835f0101150e0888e2501fa150c350870119de107420d8e3d1c6e3b7c1548e2a99df1a8438085430f9e044471281d31c5233bc2968e351c5605d406180fd006206341548efd1d76054c203870f094e38dc87791bf0ada079a677c5cf0a851a862a187cf022238940ba81d31c52019c04580c30d4233bc2008e3499df150c0888e2502ea022c06181d31c52019c3e786a10052008c1fe8dad01b11f3e011802901b6468c06c84171c71150e01180291c821f3c06d91a301b238e420a85428f9f39040888e2502ea074c71480670116030c68d90e121b238d429b87cf06b9150e3478e3c83a7426c0e94541986630d42a08e41081e14b404586470c4614f471f8373206a437210fc02f0399074e01781ca818744a4109802f039644a40618e41044e41ea061d129042603f40178543082e107420d8e391c6a38f471b80c303a609b485a821f1c462d248098b58843f00bc89482130186074c1448fef1c61030e2a18e35083638dc18c841d1c7a105c71c9129018603f4018801b004600a461a8c330a5a14fc71f836b06ae1db484c821f054e48fc76f85410232389210fc5430a5a106c71b841d1c7a38d4894821301fa38ac10f8e3105d633bc13687b31c45150e8948213004600a401780d91c56087c71881cd22ea42922a0c5410a8544a68948e289a1305ec0bb817d1c4638946848e30a1e7159449c8e3e9fdf087c7154d17880a089c8704b079c6205f471e80f71c6205e471181751c4a0444583830904f206140b082b509d6415260cc22d22691a2e2d88e290a5a38bc7f781e9164238ac3ca8d170aea38cc6438e368adf1c5c84f87750d7e0d5c00380788a47148c0be8e3121e63062098c1311c5d148e1b691a3081e01a4110808d0eee1afc291856f0a6e38a482c8c551c4d15be0468221081e01a48d1856e8a4701a48d1868b0eea148a530c22114c134ce2968d331c5208a474a824b0aca0a647174d338a5a14dc6998e4081eb03d404151a583ba343a8d1c0e521d9468601f8e32a33b0d845f7519387ba10f28c1c0e321db00646e6507ba0f638c2865ce2b1c4e38b410381eb135d346e2078e34967309b40e549338a5e0dcc7ba835a923b03945b6471383aa38ac10a82211c5a390407d84172311148e29691fe834f03dc6104019834e006471f81d500d6432c71c8e2f1fee007400d81310a4624740e6897304521c4c720491d839224ca291c0191c7e432c71c905b22ca148c0d38f7112391c4e2ed8e2c86df1c5c3ba8e44834f03c40d38e4106de38b405f8ff51c4e014c68d8e3a86df006483b41a79c52069c7168e35003238fc71d90cb1c72416c719831306de14cc10b91651c4e062459c41a7845a03c486b824a803338d400c8e410e2638ec0d3840d080238f471c838d0dbd069e0788c691c6643b4714911921aa069c3b98e2303ba075c13691651eaa389a389ce2f191e38b20e0c17900ca09bc00690e1216e444400781c0801b002c0068712a303081c0f589b2a2fb388c1448e30a2eb14fc71f80cd0196031c8ba8dcd01ea44fc8678e38a2eb062c0cf8e350a7e38fc29680db019a00f41b9807719061afc3608e37197e03dc3838e2d03d635540d4856d0a46179418f8e3907ba0f02837d06f00ed45be0bd81771c4631d471250a59c5e429471351618022004c88a907f037545063b887732022077488a800f037544fe03580f301b144c61b88e3aa257023410f90e0a25308747154d6b864235aa88ec1791c5e09fc7115119842a38aa88bc5dd1c59441e0788dad1b9a42d4880c03d219943ce17d8e2e923b38ac7138e2d040e07ac4de41a7a1da38a410b80f100d231a471d8e33062645947fb80831c4e00dc1c681891c7210040738b5d123a1db43b990ef0e0e07740dc826f034e38aa876c0191c8208c429f81cd21cb00747fb40198b620062868c5dd1c71006607880191c72) (ReplayFast.packedGroup 6 0x14b40018e3f1c5604647208e35003237342918d331c7904661148c2504960b147f885ab0b8d000e00c8dcd03aa000c29681911c52483482c868b1c4e00f471a852f06e6390403b841b0d7e046471b4191800614cc71a4153837a046e01e906e800738bc08d800301a6462a001c0191b9a01bc714806d000638c4111828a8237069c2a8811b0a92046c0d38e4103aa154400c8dcd001a46241fe8e3515161a8471c8413082a1c4c71b8e3d0322417c71381530272000a0c8c0191b9a023c1b9835321ba000c14481908d4300646e6837303aa003461a8c332346054c713905f032619246b58e33098e00fc3ba86c92199046e0ea811b1c52483482c8e270d16054c71a468b8032373400681310005077682781cc82a700646e68373007a0ff463f411b834e39040ea80191b9a089408d80d902a638d420781dc8237089400c8dcd01ae0ff408d8e3503bb0dcc351411b80323734006800302361dcc0ee8be90271173618082e88b0f014c7fa40f5871a03d22a1c41b045a44fa2a0c0531699131e200836114e106ae71a8e29042e01a48d183fd0bba390420d841d1c6e38f40478319216a423c006817b1c4600646e68b590ee61dd40ee86c905c606aa1face41083638dc20e8e3d216a0c64047806923460ff47158215211e0f1e8b7835382f605f48be431b807a036c03b42fb842e460c00686c3222201ec0e98dc905c709b409c428b9c4605e481d4283807a460c03b86bf197e3554715421f811e38da0e0c1a71c5a38fc7178e3b2306105c1418e2b0d7e32fc10f8e2904620702141c0191b9a03e420b800d186a30cc145807b00ee372401b803f027238cc1418279070e3bfc5f5428b86e238d210fc00d213e3aec37d852d04da04e4711826f1c6208cc17e85cb0ada0fd20e0c53f2032172c7158e270ada35520d3cc8f1c5d06463478e308007372471181d5230638b48d18e3900e2054c71a8373016a02c405980031c7a0f1c0378e290a6645848a0835680073724711807102a638d41b980b50006046c1ad806f0a6638a2001c3730ee21dd480886c9035e000c03c41539b9a460c716822d045239047148e2b0a623aec38b87751c6a0dcc73a411b81b6468c71c81d5230638b460c8e4101b238d420980c3063238da08cd09316b1030e1b98d5280cf03ec60c400d9c6a046c712800d081a101c2008e3d1c6e38e425d8fe0801b008c014800d1c7a054c0c88e41083a03646d68e35023238a485a802900460644720800d1c7a2b3c71680191b9a2e0c29680671c46030c0328153034e2434490817915fa38c20c8c153001a38f40c88e2d00ce388c08c8e29034e030c71a853705f5064671a81191c52003471e8153004600a400c83c31b9a418471c4153823238a471a80671c46030c0a9821f0322390429b81c11c6208ac7168e2b0bba3aec71c87170eea400c4c88e371fba38ca10fc0d7023238a40068e3d1c6a019c71180fd0162468c8c18e391c5a0a2c11681351c8238ac37985372349064608c8e2900ce388c06180fd046638c4715817904de2c0a0a9c1191c52003471e811b1c4a019c71180c301fa12ec71b808f02a6087c72082331c6205e40c8421f823638940068e3d097638dc25381191c5238d429b90050aea38aa0a9c0d7001a38f40338e2301fa02c48d191831c7238b4145822d026a390471586ed1afe0b8a08cc0191b9a054c29680671c46019410f82291c5a460c0618e2b011a08bc718817921c2436408d8e250232045c71a8c3518660d6c323837306350b8e08d8e251c6a129c25d87bb1c6d054e10f82291c5a460c0338e23045e38c40bc8e2b011a054a10fc2e31c6a019c71180fd005e00646e6836d043e14b41ad87712022072c1368c5f20f50c6e311853d1c7d0b8e0068e3d004600a41e18e38834f008c01480db2346036420a8e38801b00bc0068e29034e08bc59c800d1c52069c11780671c4605ec06180fd05c6243485b42e3805e0c6a0d3c00d1c5200bc0d382e3230638b4114831b86a614b40e642e39c6203f40338e23034e2d24860817b00ca44ac71541a7801a38a4136806709ba046c7128119005e3e440e7400d80ce388c006826f063638c2006c4c71c5a38d41718e410a6e069c0338e2302f6030c07e8353001a42da18dc4c71c5a38d41718e410a6e069c136831b1c5d069e0338e2301fa08ac7158e3104de069c5a442fb838238c471782fb22d50b8e2638e2d00ce388c0bd811b1c4a030c07e822d0f9e243485b826d04de38c4180815505c5131e8769183121a019c71180c302f603f46e48d70885f10046d6411b80ce051408d8bb286a738d40338e2301fa008c01480db2346036471c8415082638f43d98e3686370bec174428b80ce388c011802917fe03ec718918904de38a20d5c1ab00ed074e59181ab800a06e20d3d07f1a1d054e06180fd005e42dc13681ce822b09bc0dc40679c6a069c08a8e41046238a4715818d003608b40888e25046638c41548113057a074c07e802f2196019c0a987030e3e06aa033c01b034e032c08a8e41046238a41168e2d1c560a2c0c680c303763fd46e680672306074c0888e250116129c18d86c1230e101c20083531c6e38e45918fdd23410c6e0d381151c8208b4119811302220af47128e311c560aa400d82311c52432c0c6802f21de06ae0d587c28517069c08a8e410462)) (q (ReplayFast.packedGroup 6 0xc4191831f091241b409c892f00fa243a3b9c7730eee26dc3d089b30ac226fa3dcc5a91fa91ece31c87ab8c4e45723d0c5510f4226f23d3c45519851e862ce862b0b72238c3e9880b0bce13d4886477789e625923b9c48f093a25823a2c62d0dfa19ac3a9873f12f6149a2ddc1150c3a16ea395d15111be2342389c49f19611c2e386875908b91c0e3168b548e03219c65846f38c5a222a372c2530e551a8e2cb87448d4314fc53e45898aaa18dc882432d8b120cb4515468b80ba45c41a645d1812e07b446545b786662b0a196d0530b120cb450e4589942a414a2bac413077d148e08086e48a030d9c0d344b38812367a258c119080244ca217c10f22a50fd626f87aa878f137c80f84b0875b163c107841b20a10de62ac87a6817b181430780bc868b16ac160820e86370ccc28042fd868a242a17dc67907f50b8e3ae85e8859f02540378231234d0b1620983e321f90a0604a841901b109de7588e890276380a10fcabf043e39e40a08dda843f04fc09e8dd083a725cc2c541c592d20de470a41c18742352425941bb8d961afc3cb84230be5051e2d58b21041216c440a41318b56163a08ac3b7186101ee2d485ad013500662d68892801f08cc06c400d8b8e173c20d858e800f0ecc2d485888007001c00180f7223238b2003c0071c6a10bc0014007800e38a40068e2f04f627da003c007003237346e4800d001e0bf4717400f828e38b40068003003237346d6800f0d7e427c71a90611c821fec13686fb1c55003e0018dad01b600646e6807b216a38d2006c00301b600646e68063000e388c7188179121a438488890c1001a38a41378115001e317a006c00d000e388c718817900323734031800301b624343bb86bf01963c9c0dd8e26801b38c4098800d1c5106ee0e08002825f04bc83c919e801b24340038e2302f2000c06d80191b9a018c3bb86bf037600340e28e32837736b4001400d800e388c0bc80191b9a018c00180db0eee1afc06480c7001a30d46198e2f04ee0a040dd8e270383441c71a41bb832635aa0a3c0f7000504c600180071c4606dc718817901b6003432587b9052e3894310825920aa00646e680031b5a001c06d8e3519be0db416784bb043d001e00180f71c6a38b40988e29042e001c35f9093213e1a2c0e081470376004c1ac41c1800e1afc849868b1c5a04c47148217213e003471c840106aa004c17181b8800f003409c80191b9a38b40988e290006036c06480c7001a30d4619826d0c96001c71e847f1c760dc418d80771c4e00fc0e081951ad638ca003c21700323734001840d1b5a42d408c81d3000e313438b4131801a04c2001c0031c69071601f837921990706006813904f238ba0d5c4130de5051e29b853303823902001c0191b9a44c40a38e39000607147148217003237348c186bd1c8207042998e2b1d761c5c84f87750d7e0d640038b22828f38ac0e28e290032373400182170802460c1b686a30a5a418472081ab031a0b147188233078e0fd47118c21012602547128e370632174417d856d0e3a1dec0f3814707590fd60bd8afd1c790f1e0e28e29011a100400c8dcd06da000c10b9183059f018c49042c5838a38a40c6808d080200646e6836d0006085c8c180631242100400c8dcd06da000c0e28e29042e0b140dc8717213e1afc591800718990b160bc8522838b000c16282311c8243441628003038a0d7c1188e41230600646e685db1c7e0e1c71a8e33081e0c4c01f913300ed0a0e0468063007a07ac0c580770d7e1b1c65f87331aaa45cc11f82cf0b6e1dda0e2c2c50462390400190771c6a0b14715808d045e38c41188e410426000c8c180191b9a018c20781c5050638dc643831f07ba3f742b6834b209a017c8aa8e270e3e3552141c2c51c5608c47208575038a000c00c8dcd06a6389c345828286a7064c6b641c5803237347198367038a38ac001823706a639cc8c08e2686a700646e68e3306ce00fc16282311c82103c715808d045e38c41098003230600646e6911d16d9071616282311c82103c06b8003230600646e6852d0a7a07141a98e370de638cc01f831306ce32021a9ce411c5608dc00c8dcd073615d42c88a2106ce38cc6b68e27040e07ac4e042c580de0b1471c90c71c6e38d41628e3900de000c00c8dcd06a638f420a80d91c5607540e08e410aea0f1c1af82831c4e40645658876878f00646e6913110a50d4e00c8dcd2262101c04782c51c7201bc0019183003237341a981c11c82086c1e390dd16da14b401e90191c4d0d4e00180191b9a075406c84171c8214bc10d8d090f890b160018237058a433c71f42c580060b1429f8e0e858b38d40018237222e0fd449140039c5a435c00140bd8b5a2402001c353000638fc16290df1c6a00646e680bd1c6e1bcc71983671c6a000c71f90df058a02f471b86f31c660c4c0e086a11c811bce1c39192817b38d400182c50382390420780bd06321a2c1ab876d21de091c0f48e2b031a2982350c40f0fb60634715468b803244c46e6452384da40d47114353a2d238a2162ce351c72100400c8dcd06da468c05e806321ae38ac1258e2f045638c45838dc522550a2e82f820e82330db486640bda1ae02f472081191c5214dc71a4223807a069e7c480768323062401e90cd03521c2c36341198a5a08a474a81191c72310c81f90f28233) (ReplayFast.packedGroup 6 0x21d600b898c8867005c219486f802e48fa434c0171ba5214600b9214909b005c6954849802e322a421c01719390f0e00b83c2907b005c5f240d9802e036201ac0170069114e00b84529073005c7e04837874224f2411c29915dd1ee644987b9053d1f0e177876f846e212a3aec5ad22ed1b4e16384db176d1af62ad8b428c2316b4055820e8bcf1674158457785822faa222d1f1026110461618159057104562d483b7022a163428b8afc86eb0a6431142cd899642f41938299802e15da125cf930eba2ffa097c5ab0d1103ee19e8afe80db038c097406b808607bc0c5809d0da61f0a012c0fb2311005e1668017049601b44488bb90c860a647f18489004a1374222806b108621244378869221a143c3c1880c859b446c125426f86260cd2125c87910d2076631a824a81ab048473040c985863a3a013c40106a9005e0138025002e21bc137887900d715844284017802e009e01380c903b1009e1378878802f09bc43c89790aa2005c44a862f0cb221a4287806b107a3ef4013406b8b3a21340358e53059a10443ac841f0f6e0e441958e70804f25e443480170cb215441ba88750b56225406a80c9177a10fc628802686eb1674314806b0b661c343e985e7083e2afc1c842cd9f262132149c2cd14fe3eea137c0170c9a0a92125c59d0ab61eaa10fc2511a11034e16480ab0b5a0842037c0b100e9008e2d1850f0c21005e00b824b109a01bc03688391fc637b426e8921106e155c82582cb05a60a344114017802e034c037806d004609b4174821f164a3aca10fc0d3004609b4174806b109a01bc1ba813f1bfa09bc6f4402380da01ac10f815d02ce04744268023114e209c45d8ac32035008e14991ef0edd005e036806b0046005c095821e86eb01b41698eae849701bc036824b06ea0a4c8ec876e849725e4424884d0f52158406982e901aa173c064824b06be0b4c037806b1e823db47b28dfd1e1a08e411e86bc8fdf143c3f7492180de3ea48a585511241374602e927697d70aec15c861f04b21fec5774b058c5244b2545cbeb1c3a2c147d346d18c3e185430d86210a961b445454beb9c122fac70b4225844a099c3009126913b167c44e410d8c6204342388b069b9b25fc4e94dc98bb217947b14c47988e157c5114dc583d639326dfc2c9042136b6044808f1c91266e25c8419148517c62da85f08c33192c2448ded0c3218844cd4d9f8626367a4cdca8313352f5e5eb8bdf0f8e2f326cfc069081e436a19cc46500920ce2509cf850bba3d224e1c9c30476284a6cec6990a15366e098841b15dd35c602b81b0843b063410e81e29ad716ac28f858a97070b0440245479ffa151a2bcc36d17050f461e883cb0af130363188c0c9a930afc15a4b899f7e3f148a64b0f80a60d3a342c455090d16ee1bc85631f0516167c38b891e350cde0a2806b01e20cdc2dd86090b0a133c33382f9028a13245e445bb828a01ac0788337099e2c3c04a800f0b761a142c54d339f66176c7ad459185ca48fc80d4337899e2c3c262861d0b2208cc0078337030630a2587c0d10772130c2628be50c3a1642342c6850b5642b48ac925695d3404c1054ad5811a085487043a7874e366c5ac4ac38c2a2ba2546c333232a0c6a3fec7fd210d25c64b88baf0b4e2aaa4b8c5a50b462a324b7c145161d25b64b68ac325162b524b6c96d12e2123c4b748e38c52238a561c49d09262b0a68dc6291dad343e8138cb49a1318e44184cef8c4e3762185c5e10615110682d8440998f263401a851f121d330e2ca8fde996713744794ca388360efa644c2cd15a132061668257254531fe8b19156989b048441348e98b6a165485948e191d231342ce88e0989b07545d64c478ab6378a621c61f21f12d865b085a314092d862cf8b608feb16742ca87f4829f022c2558409029d30d61af807698670b443fc90f7221617ec53c4c2d84a649ba612c62b0c5a273a540c499150130662ce8a2a855b057426442ab855a0aac105907f1d752ffe2d0927493231ee44c84beb86d638420fbc6311f99055e2cd81f6805f00bc0ab4ab7858e2ada0a5c17502950e9e20383a697d30e0c88040bd89a602f25f0c4012339150e04a85428d2f135c34b42d9a12e0b625e8c09124052ef63328bd09737065c5de4b8d81ba32222f9c0390be51466323851896cf104c5cd4b55827a2d9a573c69915cd2d3e0448c46969b11346df42258c56401a0dfc225037d055e00d81568f0718b43c149278b4a249a5a4c0e319052ce612d91fa960f016c81c4b0383da331a4b4c059063e0fa41a543038826464a17bc2f706061a22309c4bb03bd0dd63098e62838b07144b4837106d20d8c70641c5838a2c0c1bd83751c252c0e7c683811c1507160e28f8e959704a40938834957f0cac76e4a7d845e0742538c6270d59285626f873893ef1ddc3754991813625ee2d68fd492cb16e4859496189be1f8a0a4c5b90291248e1188f26924316c4234490d8b3e491a485c1c703392406756865091f7191c8ad48df8c8e113424148d18bae0bba449c5ad194507160e28fa29117350c21e850a90ef16d42dc8be090cf1c3c87d807e902b0a5409c47db8b3a16d447d88d0829305242f347cf811a448a3e2c4eb1d6d1eee07b81848ecf122408487e08a7716e484387670a7512b62cf84ac8f4318ac6594777889a332423a805d0696))) (q (q (ReplayFast.packedGroup 6 0x145c2e44b7fa32e2dfa5bec6291db52b5e5cc8b8107422e3a555c5a10b3a2aaa2c0c51f0b022b421ddc159099e116c1dd84c48a3b035c17444638dfa2b5c831875308c50ed628e83b48b9f032c06685ce8b03171c14c8581019e2d6a2b9c59f0ae5288e7db8a2296eb2eec7b44b6b8b3e16745d748dd8cca23725b1c62922fd052631d814896b71474568900f0b9d0ed61da8c30966b0ee46394a898b42167c2ce8a88965715ac5954b318b8e37bc7c348358c8e20d42a743a7879e0e9a595cc470ca510f620a843c80631f840188ba493e327c452c47c988e61f2401a412581fe04941c241f78cca145c0fb4435886a2a5c24b896a869b00c41a64b27884e108c5144b1b9636256258ec5c51cb5288e5c08425172518ce5d68a2289ff13fc3194b0b961637a258dc953129a48c44a84b139e2e04fc7524533962614c42998f7a96273c442978f1c8c673ddc3198e0496173c441b68f14801b00342c54b0795a2122c006851d201d2b462c5858d012a0a62546ced51ca207bc7824a8b807600e4001437786ee2a2a508d1451c0d27fe120820689ff13fc70183691c0113fe1b884fe920b24147da8f610bba3ec24f8ca3107422912175c0d705d51a8e31486a293db18ac37e8753066214942fe90629303154c2878a8c92ef113c1f5831f0989257e6b3883512bd25d64c491ee913b46ec58d46518ca21fac55747498122083a327c0e500e912862da889c87d7113c4f88b2685270a4c327874912ee128424c849f16162c745958bf31e4a2e54589832b166a0fac59847498c9e09a431c874913da26023a4c64f052609a424c89750526127c250863904d21d244f6c6510fe61d8441947498c9e2d6c5ba8bf3172a3c945b18b7d06561d224bacb6b0f670b4c568474987d62dea327c2690b2a2eb2149cc8913da32244ac8b07142209a431c864f0fe61d843f487490e6e32244ec897505261ecc51d429399a6270414989fe8f6709a431c864f0fd21cdc64489d9160e1ecc04d4b0799122c1c4ec4c8b8b3a2942583ca1104d218e432787e90e6e1fcc3b08b0717ba3f7a508ca11191309a46614b539952229c00c490981ae24225a3c0dd16a51ee626d87b896070374581447188e22d1a222c2c1088930fe07c8c3e805f00c40174c51811636b234bc4510d2d19ce339866f041d0eb61d6858a955f18a435643bd955e0ef2192c031064927de32189f69267103c4994283842a0a0a484c0d112112d4e0228b528f4b05dc3d244b186da12c2280c03f0a01174611b85d08a4705042914c0d8706353a5a6c32100ba0d3a57bc647089a1f82482cdc91a6509a6134855b01aa27a2134c90509b203545a68bf3176a2f741348c44920b303457b855b0c4e2944482870d101616d48a68183141930362ad864d1a6e241490c4bff8cee19ec1044beba50e26da57bc55b15ed2e562688b9497cb14e46494bbb9d5e04fc6fe4bb785a62712597c6390c6e2cba368c60d0da12ed626c8b958c8e2e46226876719912e2e01884570fc12e1e24891e6970b16c46ea437d8b5a30321bbc37d1ea2382c1bb8e128d2718d434942d985b2296a5bcc63904a2048424c8ee2969b19346234aa988b22aa2225c4d50d3a112a5a3c10f11f12d0e0e6822904110bfe06580d7087d0bd617a82fe961b03e421f4297826e0a5a554c64b155116662cc83a1235521e619d88789613113475b8cc895ef2eec4aa4af58c62188c3388476959f18c4333844f0c452b266dc8034958f33dc1c94ac385c2036254ec68d13170b24107498989b2187453f847692cf08246b8820c8d732d341a58f2481ab156c06a45df8cca2b0a06ac64d1272193462380d503aa15444aa84d50d7228dc1f88cc9169a0cec53f85df10f11ae631a80d512ce28fc32686b892cf13ac8d9490d825a050a35cc6b91a6d035606a8a468bbf071c54e40d58c9a177c4fd8d3712aa127c1298635246a243406a811d147e33ec51b45df8bbe0b6c0648967147d243631a84df1219259e4aa863509be127c486c82d0bb240822efca0d12aa127c31a87130bbe453c3f382cb0bb63f0c0648dd5147d177e65887f30ec2259c2ed82ee8617177c18549058b2a2942451c2c115e91f2622b88a28bc316d448645d38bc2174c8f947b3920a22aa06ac49901a904365118c47021a1ecc4f98ba316122b1c16b91570f92412c3f8814509ba1dfc593818317162d1c67f8b908f672e8c567410d821a2b245868b95170e167492c898a821b04345c28ea117450436086855b174604360868b09158e0b5c4c48b790f6526265639047024226223d9d2190ba6259a086cb4315ee04342ce87b2974716745d64b799da23a822e2c5c30b8a03625b8c629214d2d5e2298476968f2e548bc8b90964b41540b84b0799a6067c57fd1d501a518461648610959f2d0c5ca8b5719122c2211ac23504112b2e0ca8d6c8d7b31d491e410d8d7a2d1a00bc0170219186600b86189587005c6634abf802e2c1a2c8c0170b2129fe00b8aca8503005c140442f802e10ba41ac0171069228e00b88a294d3005c863498d802e2e8a033c01700cd003e00b800e886f005c21b446b802e11aa4afc01712bd25e600b8fd69253005c5da4241802e09021dec0170779248600b8b709213005c5bc48bb802e2b3a453c01714d1225600b890885bb005c16e4879802e24a20fdc01703f5) (ReplayFast.packedGroup 6 0x31ea0f6c1bb018e033406588511e0e03c46f4836118f606ec06380cd0026032c42880f11bd23c5c07c8f1519ce33a458981411cfa0424240847f06422afc08c8f108377031c06680cb10a23c1c07c8f151a260f2400980f91e2a0f3478983d31e1e0c7c2b78ec5178615b41f280c7019a032c4288f0701e237a42c18f05042a07b411981e5197e06ea119cce719d20a9c1548f0d05f208ca0e9c6cf21b22f8208ccf071daa04648bd86a682f7424c5f04013802603e478a8425019603344248e5101ee3c1c61d80cb019a212472880f11bd20d84359879680273c6478880eb1ca203c40098daf1e25004e0788de9007231f407c8f1508060d8454280f71e0e03c4044806901f23c54201836101b603340638ce707920f4c49f8f0f1e0a0c7c80b8215078215b4009871d21de1c7c36191871d8604640bb8ea500be3b140888894802707b410a806903c635540c380131daa263436c81d302ee05ec76281111d4938ce86c9094823337a408c8ed49b5f37a401c80f91e2a100c1b083cd1509344e2ee8f1c98fb31f407b8f0698fb3c7407c85dd1e290d861af80f91e2a2c2c7888361156a3c3a63dd01d187707b47824b89919e3b12392cc7d18f61a2231fc63f05a616e4884439f82ae0e7c3924b5385020f0c00c496f82b215da14ac875052917c61d085f08f8718b43ff4433886604748a887370eb21f0a219c4db01560b244b78170844b18ac11243418b5a10cc1a08b52955f165c5574af38c7a0b5c9044ac18c5a422c2ff902a923311346d78cde8ba703544f482d30ba63f242ed8ac086070f747ee830316820d1c61d8d1319f5207e40f85c48fdf0b4c4f046378906121422c813887b32e242eb83d88adf12ec54844b3862a0f3c2598919013d14de5798af080c318dc3f7918e800b103c29b856f00c2004c0028f7506ad30560468c148f4b12ac3d24bb1a21a2ec2680c1d91a0127c644e89f09c6340b48a84e2f89b227da3c5c7370f16099c30091cc9c5b0b2c6d64e2b888a24da714c59504d2488a661ccc31419225644a8138822f188c0ca81171319389e034808f080e4382712c2171ea9219e36790d9098e14b42b241b98312219c10b81b885f719dc17d4e238312219c7bc4e1d93d24a4451f427181aa09c22f5c59d0bd5385e94a8e15833e1842709c2bb1c23187c09843a3876e0e8c30e8c309ae718b47944ad58c8e1d9a0e9c0df15a9070e0e181d2943f0acc6b943e1a152424c2068fdb035d0f7e1ef83e08b9f173c0c242038406091a3fec0d724250d3650187fd143d006e00d834c9c1f16e41254d419a820efa387d0af2279114e2298478837b06f406e8f2b0e1d3836788840d1e31330e11d89bc97af330c5eb4e0b928208ec4a448c3883213c23aec4df2062230a266c667099a1d72703ce0719fd38262dc863b09ba408a703d02f11852a963258aa48b6716cc859453b8c7614ea358c6b10d5d2c1e5378b06878f111c1e34dfda0c617f45b844638c52118a6f7c62104b636e443c4ded93b2068c4e04de3929a0ccc4a74d879b0e25026f0c4391f2d2a9612e8aa49bb710e474c4dd99a820f126eacdc910f1374e26c81291ba211e26e4c129068611e2011c629004536be09b85de95e7154c5794dad84b22bea6c3c1a3128535c62e28d869a9f16d44ec400f95a2163c20d800e84df3cec1374d4989b21924664812914fe152c0e3887892530244106412f8cca04ba43cc879125134ce28b85c50b910d0626d80a906811ace8bd85f28d631ac43594635888a2afa1d9c63517050b761d982dc87470edc1d14d2b85423582222c03321cd0cfe19f82dc822b0edc08a8444971f0ccc236465195f6411447345f78c4e19442fb90a692ef31d4653490b899625da1f5c4cb07d51fd628d890a81f7114407d414f82ee053a0ddc0390375045608a87a68af310042bc41f183e21fd2141c0e305052e1e2d58fc71bc209024eec25104a627725a1cb2f0f55227644e855b113a060c13480d50aa2193449c8b43148e2d8e51b8c19170d2b162d588e7068a2adc04880a70c6a0b746cd861f0532055415d49378262366c1df489d98322eb2368cbdd0f55195624f86550fe21dfc49b4635888a228c20d82408a8f16ac2a3427196c61eaa12bc25701aa09c212bcac504e2156c13485511686060c31a82690aa2189c5448b8f0da216c440391e7059622746a4825713f52d0e36881f6966b156c4de4ac58c9a24e413842ab85562d0a485c25b12152b063138dae8387070c0064a878c96494c14846bb870e142a2a3c4cf05922cd4120820881e703cc108453188462b0456244998b3e168454342ab838608d2139c64b0c46122413e807c84e318d454487aa84af189c33587510d76479c31a82d721ea201c26e85b10aa2095c1388273036e14c409682ab0a8e126451c43758cca0dd2684ca4d12b6124c51e4cf788660fea645c59519150fce34680f507e5334e04880c7019e42ea016c02b005a148205fc68d017e083237dc6fb21e20872663c4251299330e5d78bcd07422f7a5d3c59f174d263e5d48b9f0926263a60cc59f183132762d0859d1379008e1998022991308ec4d74c73886215d25c9c59d172507ee0fd8ffe977716547f44b999a820fe22f5c5eb0d5908ce11982e6910f18a44434b9596820c842904119807a04625b1c5f716c52e4e2d08aa0971f)) (q (ReplayFast.packedGroup 6 0xb32032cb5d16be3c542818f18803700a4009801b06be036c0328f0f01d604641e483e31ca2011409e8de90f0e3c44752806b013e1b3c36590c107c2082c5c48f1880d7006c06d802906be04641e480eb07c639440328f0f008a04f46f48f111e2e004c3c38ea5016a01ac86a413d971a037461b411981b606ec075c01302321e1c6f48f1300360d7c0148f1102ca03aa08ccea51e26006c1af80291e222d64035c2cd0ee1019606d801b06be00a41c48de91e22019475281191e2601ac5ac8e510ee240440b18168823337a47888f17029e06ea075c06b1ca10196032813c81b703ac7878f1500ca04f475280db023104f602e810902550466788811902e60a3208ccf171e2a006c1af80290002004435f91590c9e37a2008d09321520d54008911481d70a3478a80eb1d4a00a408c8f1081d7004c3c380eb1bd104665748be081d700a40b28184803700a4009801b1e1e2b4c6f4811901d63c5208cc11900363c3c0098ad31bd23c4409e86bf21262fbc36f8e0c827b00a409e411980262b4c08c4185987a394208cc65f0037006c08c414f80520fbc1ee8e5101063c4a00dc0650035046647c80659e22019478b814f1e2a117c0148369089a0b7c084818509ea3c64881816520fa12046f48e51105209bc01c808302523c3c1548f1310ea0be408c42df829e3c540328ea505be440c6f442df80522b94166d01104160a360ae8ec4830b3c5c0a78f1506d20194014898680cb019478b814f1e2a00a40098ce717e63c440948127244231a419d8de915ca40440b2815d1ca23b14041820b1e263a9404a8185059a2252137cbe1008a0f4c1374065829e0e5c0a78065071d06161e28a910bbe41f4242416f8aa6155c4d3414f829e10e40c2828d1e260d7c787831508be0fc40b78e51008a0f3c19a876521262d64788428d829e06ee00981ba830b053c00981bb030a0e246f48f111e2e3c4c01480830199061621c814f9e2237ac78b802907de0f747288f1320b6053a0b4c20b1d89053e0418de8827b2e34066c1651ca1020e1b8806b8632101c8998b8c8053004c0148f15010637a478b8b13028239f483e864b00d603340c2903f12ba1134484913c819b33a40148f15010637a45898f17028239f483e864b00d604240b38ce71fca045c0ae84c90a063c642848ec5019a394401c80dd22e223e478784b31e260f7c2ba41178a0e14242818f25089a0fb4484888a80d7020c6f48f17028239f40ae806b1e0e020c6f480291e2a045c78282150a063c642798f17028239f40668e5101ba018c76284c9029e3c4c1928c72822f033472880831bd23c5c0a08e7d00d63c1c0ae8ec5022e3c340a58f04822f020c6f48f17028239f40098b1302ba3b140b4818520fa04240668e51007203740148f1505be29a48408f131fc23c6458484b311f23c3a035c06b183a00a478a8503010637a45898f17028239f4492907c80d7020c6f48b131e2e050473e907d0c9604240668e5101ba00a478a8c5702ba3c344898ec512122c347828bf300d6365c76a408380523c5408b85031e323c5c82d8f0f01060e3478d8f1116be1db438a915922ca39f45708ed4822f045c8ac8e7c822f00a478a905b1e1e004c08e8cdb022e19e426d813d1e2606ee17f8a68827b3c5c0668e51079e2a04835898e822f00a478a905b023a3c5c09e8ea519b6004c8898bc91e1e03347288171022231d475c903f164a2574253845506be22f478888cf074e3c4a066c68d1bd23c5c0a081651cf900a601481651cfa1014346802880cb004c2c3402980523a940dd81171e1e3944009828d1e2e2c4c09e8de91cfa31a48818f1b06be0194786822b0b99019678881d5019a0194070808902f20d8478c88bb1e3a14cc7198d1686c33c4407084f506c2150c78983cd1e690d862ec8f1c851b307414640299ca20d840dd8139005203340708f1100d231d4762813901fa0dac7868c491e090dae09c80290602147442643618376307423f8e51022e3c3c0dd83611cfa0104552881504b63c6c0ea80131e220dac6428f13114e014c6f48da90a6612c6116841b184111fe08b8f0f06c239f40098c69080b37a40a08f1686c306ec08b8f0f1ca2004c1b08c6907820be404a8f131bd2038420f8da50d9e43647888b0b16b10f066f48039083e0c7c7898f11161632121b0c1171e1e017455281bb1ca23c6c0ea80d505f200cc18f8f131e2223e41e6836b0f5221e419e8b8085f3017460e829485530c94119cf13190a3c4208cc0951e2201746738ce909062afc1ba811907922f0a0f6d08d0c6906ee00981171e1e161c20f8b0b1ca2004c08b8f0f0b0e37a478385f30d8243ec5818f04822f045c728417b82f61d9208bc2331e2d033620284031e3a22ec78c40838106004e066801281d72b7c35f909317c23c42066c0f1019a3c3c07c8f151bd23c4401f83130961033607c8f15019a036e2008f10819b03340dd86150c4212240dd86150c420a1408987e0819b06ec30f86150c420d8407c8f15019a032c0638ce719d23c340758e5101e221446f48f0704323c5c06d81751d8a3c440f68b8d0d7e424c0138b5906223c4c2b78117079204620f6c14102ba39f206dcde9007202241b080db16d906ee0dd80eb1ca106ee78b80f91e2a07b478781bb04671e1478841bb8376031c06680cb10a23c1c0788de906c2) (q (ReplayFast.packedGroup 6 0xdc478b40019d4a009c7898f1100023c3c1e780111ca100563b8877520221b2403783848023006c73e80ff004e3c4c203802902be3b1478b817306c62c0400886e280033a940008f1507923c4400980151ca201046f48389087a1212020c0271e2600a40418f16802b3a940008f15004e3c4c7888407003639f40148ce719d2057c7628173002a3c1c82d8de90076038c78b837100ea004435f401580b2081457140018792006c73e80ff004e3c4c788831900d2023c0148013079a0f2c7288f0f20ae057c76281730082039c78382011e2e3c1476a800103160052020c173003639f407f8f11004e3c4c02086ed21824264713814d042612ac78c8849083a3c741108f04808305cc00d8e7d00520e12017c4a7237d009e0178f191e2e3c4400d8e7d00823b1408080271ca200a403280db1e1d00be00d80271ca200bc1f48f0f1cfa01047628101079200a478b8b010dd21c6c59f8f10805f106400d8e7d00823b1408080271ca23c5c014801300e63c3c01780ad01d2007c6f48b010a460efc37180b1094e2f8a017c01b1cfa01cc787804900823b14080808b004e394400981e9005e007c026805724be37a476a856d00c60a041098f050316078c38e86a906263c42017c0731e1e266c0228419003639f40208ec50202009c7288f170052339c6748b010dc603140b6809f21fa00bc19384a7029a05cc0ba8ea51e1a2f9c09c409f8b5615b41648ec5012a006c0098ce7025e3c146048f0d107a0c142c58ad118860b92039c02701b63942022c041004e394478b801b1cfa004c02284b9096e02d40398465013d02d602284b7097201040138e51003639f40098049013f3c3c1f4905717860ef42bb4073803639f40208ec5020200a403986ff0dce048a042c86f057501ce02284a7054e006c73e80411d8a04040a840458832009c7288f17003639f400990511e1e0a0402282c521fa3c4478a83c902f62cfa022c56d003639f478b80271ca210648288f0f08ca012415380411d8a040401482131e0a048c3718cbf008a07940c3818b03d240dc76a40458ada084c15381e71e090106013815f1ca1009e78b8095003639f401480411bd203747888371171a009c7628523008a002405a8f0e804f01046f480291e2e3c441b88b8d0d8a1c6436087150d7e424c1cd80271e32006c73e84bb00123f7478784650626435472284a50672103c2aa806080833c44020806b9e2e006c73e8029002602040298f0f19b62612020cf111e2e006c73e802906be002420f806b071a3c3c78d846500823a940398f1916be1db43b890730e323e942528ec501aa31d2039cc3f0cc6336c4ca81d9132501067888313003639f42328069008202240148ce501fe01cc04290d51c8a03041c28125002a1bb437a82551e0a1c54396818b06721624252408588ca01043b687710e2a1c6419a84a307aa1ce2039cb5520262d7a013cde901ba3c5c789801b1cfa37a401d802900e63c541c084f500ea1afc3628719010a009c6bc8f0e810b424c789841b1e223c742dc9094804f3c5c0398f1509ea37a41c084030052006c73e803b00ea1b2439384290792405c2538cfb068e37a478b8f150702006c73e8029007601d435f87a3212613d42018f11072e1544013835b09d20c740be853a80e73c5c6f48013082601cc21f801b1cfa00ec01483c907c60f747288f0f06f604f2039c4f31e2e006c73e8de9007600a403986bf0d8a42a43d1871916aa3a940428d7b1e1d02162798de91fba129c26e8095003639f401d8029002606ac78d8f111c1a24cc2748f1d02fa1704786400980123c1c04f8de900522c2c61d87b08013027c585809f019a07a46f480eb003639f404281011d8a024c07f8ea500123c5407080410052004c09e8b8d07920f343618f13063e15bc78c8f05080612c41228f1d1e1a05f460a409f81d6027c02f8ff6813f03ac862809f019b37a40148b0b0f61021600d8e7d008200a478a80eb1e2e04640428de9171a1b04839812308be1ec40f4813d079206cc04fc0971519021678a80eb1e2e021408c801b1cfa0104014809f0792033409186e30dd20314396814f1e3213d4251414f863e006c73e856f1942497c76284a71fb205d419b8f0c819b0214075831f013e0f2422f8b0e813f3c54788840101d63c5c042811901c2006c73e80410026027c36786d521b21c9c21484f51e320d6c14080cd07163c6c2f28533045a3c1a08cc3691e21021678b80eb1e2a006c73e80410052004c78983cd023237a40a7835f0109053e00d8e7d008208cc78a4119870204f2075cf151e1e3c440e98a6c81b7006c48b83e9063e01641a740cd80260212022c01b1cfa040435f86c1018a43ec0a6817702ea3c647868419109a011205ac4a71fb901ae18f8fdd07ba33ec587406596be49f4580401b80360332022cf0516063c1a00dd1591bd200e40228f0f00ba006c014815d1d8a0194752810920fa13240358f1507822c2c09e83c9079a3c4c04a83c519422464095406b80523f7478b8f1301063c42032c02902e601942818f1904161bb484c8cab094e12ac7ee8f1280cb040c0b980290fee3c546f480290d7e2e341c08f16808b3c5c00980651d4a01ac022801b00520dec09e8c3d168e0f2478a8f130826140c83e864b1bba120a035c7871bd1019600d806b0ee20194788406b8052) (ReplayFast.packedGroup 6 0x124c13a86dd1f7a26aa089c11308e5013e26d868d009e08845c581710c2618da087c6ef1c5e0d1c21c896d0a62043c2db8f96821f1bbc1e4832f1c5e10e41a38f96809f013c0878766853f230436e428da07a365a137c3ed087109ae88180f105fa020212acb0514ad05be0b789a30ab6295a129c44d0ecd08b60908224834b1bc44fc415192762ebc5e6859917bd04be164812e828f16542d9411f89be498a008c95502a225342d180110886256a008c955028e05440088de31a3625644a7894d0b46250c314881b102e402c5b881a5013e06841128513023e1aa45de86cf12a6331c94c807f07b5051e4aa85510aba190c0a782330cb61a6c5e49289072d00464aa8151129a168c4a184d90022256c2ad8cef095e17da008c011013e067c4aa8151129a168c314881d045a255c129894923321c344a287d3028e15442ae8d49029d051e16489550b4609544a985e1028e256212ac7df177a053c250895884a725540a8894d045a255c34d86ef1c5d004626c895502a225342d189430c52207412985510ab615742a9895b029e255c32086ef0fbe1b844c4867b0d361f5414d86ad128e37bc3e0826b159e004422889371635094e4aa8151129a168c3a28942848b09144ad4205999219e43754151840a25244a1895504a605444a04253840a25244aa86290b3a1ffc8cc82cb05a225146d689468023250c4aa8629013e00448e48264848b07644aa420592aa081436981d912b508164a1895512b2165c102809f053e1f544a34205840a060c4a9420592aa256470b85ad12aa25642cb84db0c521544134895b225e1334102894512a22bcc4a342338aa22e5a116c5530b4618a4226896516fa10941958d1f12a500a61648028844f15b4714420f8b56083a110c54107e5082e07c843c840b19a48d4420182e632aa003c5c3000d07e628b8b5a833b146c0ce41e7956633da0f2c5ab075907862d081f88377145c2c041b386be10d20d7c05f1fa106ae70a87d4829f06ac50181af029e0b2c16889f3058634f20d5c1af207e06aa0d7c9e1035e06cc4d941af835e280c4f0814f03561a6c0dd894b1396094431688530c7a0b5c4f98a1d1c5e0cb450b812103ca286454f81e10f26144439f8a2122ce067c56241e5913e13bc0ac804d08d507862238825153d06ee0d5862f12f60b5c4f941b3929616844e582512056496408e8917142d06be3f7814f929606ac4e58853035e053c50b84d9089a11dc81f811d14064a8c12989f312ea0d320a7c1af139606cc50d8121092606ec50c84cf029e137446486028377272c0d5925b0f2640fc3b082f11405053e0a789ca835f272c0d98a1b13c207840d78a17024206ec50c84cf029f227c653814f13e506be0d98a1b1396278412881ab0c8613642268487025a31d43a18ca7035d07864e589e103c2285c09084dd13962c6481941e18356074e32184d9172106ee3c4925a836706cc0c18a028367252c0d982c313e6272c0b388ab189a285a0d9c1ab118206cc34388210b261f0c4e541b385da06ac448829b139609f40d9811d0376074c41389f283a7272c26a81ab0d32214c3348ac31042350c2c984dd255906ee2768484836706ac46089cb0c5a22ac50b81210d561ffc2c98820835f137c50c41ab943a311c2ce8632831f03548ab4185927a42cc1e58b7082f711346ea41778b3a2e9a0b4c66b0ea230cc53c82af09ca18040c78fcf0f9d055e31685a10e2105462d288a08093068c288859b04a6076c3788c950cc21cec39a80490ae21da4885892702ae15ec2bf8bcf01be0f3c113840b02ea43aa0a7c1450e9505362d087bc827b3e1c05a911e824b1ff460841239a362cec2da82e305e5046659e8b5110e6487a080c5b50bd103ae22784cb098a0f9c48540e9985636841b38d8a81c325ac5338121152d036e48891ea819b277481540c189a6224a05ac5330b0902c64e289ad034627a2056cd051989027e6c389548107341477c40758d12183415a407381f62b22037c64717662bda035c5c51641019658b84fc809b0afc4cb40479c2a1c02022cc450a6d01060718d55007a2002014c0a70419009e014801b004e2e8a014c01b004e091c66181ad054a3b847e98c7f05e5009e00d855b141a156c2e9401b848e06b44e18d05054a3b8200ac5b9223d00464a0887d1291002608087a48003009c789801b1cfa00a4788840700020024008905b1e1e3c5c0358cdb08ca43541c6876d1e361ea4839899516020354009c0fd027100467888de90022006c73e803b004e3c4c78880291eea2d62004c013001239440b5816d02be0d7c58590ad2029004e0048e511e2a000400a80e5002500560138f131e222d643ba86c900123944000801b1cfa00a44d2801387fe37a2000cf11004e3c4c18c84071d4a0004020835d00261bb46bf83a90ada005429685c6802b3c440138f130632101c752800100820d7400986ed1afe0ea42df8f1c8027009c7898f111d4a00040208b5906be0c642038015003639f407f8069011e00a400981af04163c8c78c8ec51e1a078476a8047008a0ea43bd86a903163c12022c013012620f4013865c8083006c73e80ff004e3c4c18c84070052004c3b687711afe40441d481af04163c8c78c8ec51e1a024c41e865c802b3a9478880271e26006c73e80291bd200ec020801516b101066f48f110023))))) (q (q (q (ReplayFast.packedGroup 6 0x235c46f81370102185c3338af52506048c07887868103014c2268631167205ec46f80d1217a34a2029c44d02a211e4040811902a222ac080864b089a056c029889d188e288c244843904fe3e02029c05302b6071c1648151089a16b417e86970e922aa401a415b80a604640408ab50a5a040416480f502a222ac325844d0c6214640ad84d70b5a0bf43a4817102162a944344171859216b43a4864b16560bd414b886882b722741a580590872311c51181711e623c0c7ae8e231ced02060a8844d01021a0c23b408182a2336c26c82c90e92014c07a81010c961134318808104222fdc02c815b0cda2aa4434415b92c61a22040c2c90c62262c5fb89690102056c344408180a6016407a844d0c6219b46b380ab0695014e08085690c22054408080f501e6192c226863106f2014c4878b9508f1014e164844d0cde19c4329847b00a602020a8c10101ea03cc325844d0c62054433785ad121e06ac82781ed0ac614841908f2503ad07b60d580f502a219bc48785ad089a18c46b3853d23d61ae40ebd10303ad06ae0a885ad0cde03d4079844d0c6207b46b391eb0d7210e408c85491abe2b4c0d541ed81e6054432581010b5a0de42b186830eee04f62e3813c816b171c52b80b51a4a27c4152415182a2192c8904151859203d4079864b089a18c409b922100ba02040a583210c220d2a0a5c66702460c7c5d24123821641b403e41198ad60406226922101ea03cc32581010cda185c33386eb02320cf40558ba5152904662268631241e09ca080c44d0c62192c26c8cc9196e04040b28206820303d422686310c96488426c8db91992052c0248cb719a618440a886770cb612248c68afb121e451c26e855101e62f74093895f0a1a047419582370202271c091811882032f7484289d903da203c12d85250f6e1f4c080425ba3962bb20f6c6b70201054616484d90c6211343258cc9196e01248af87bb0411052e07a864b0c624884190890f199211346dc82c9024e012444886eb0296490c33b819703360a54104898b0456058c614411782a2295a07ac0f5089a13646dc40f584ba096c30d80f30c960b24226863104de0df40f6803504ea22ac15684d1064a37bc0ae816522061a244fb81170eee122424184ff0b260a1c1428a1d058a20d445d820701ea067c1388ad6858b0de42b18b3084eb09d4820825b04ea07b4857884910a23ee213ac2c5207e07b430d82c904de0df412d817b087222742b58c4704e90b1612d81ed0c360b24137837d0c960c24162868302f61dda162c25b0592259a0f6c1ed217a034422684f1117907b6455818304ba186c325844d0c6207b4669426f889a09bc28288bc84df19e422684770c6219e433b861b04de0c1c16482bf82ca0832137c677059209bc0b2814884df19e433b82c9247a057c0a4c7bb041903ce079814904ba096c13788a7244109be708814881e704a4079826f00be336a137c0f304de016466d42a98b16328c2c7426f8592083a079c14904ba096c30f85ab04de229c2c7408197ee03cc040426f8292096c16485ab04de1d24229427594463e02137c14904b606c20a4c149122d075e21c81ab86ee053a0b8c89d144610e41848f808297490c01a41498292192c33285ab0592113431881ed0e9204a41ba41498cca2ab448740f59e723d9c7a28e6702963b32070c0e1218a06ac7b88149058e1a3407881d71fea00746c1830f05f603d441c88d681c345640a48f7101c243940e58d83019e0c5c0b840e1a1ca01241d28f71029245643468207113a03841638d83061e1a74684422198d631b434440e19d16268407041ab839e074400e8bca82e311f40298b5682930124150410f90ce3162066ce950411013e18d85fd171d01260278049019a0044087903f0306279c514859f24b1043e81f81d3116d0336024804f0d36190c32d85510c5e1b4c06688b724424524195811d0306291c4c88a4b0e5627e2066c6d3002240fc0c18c8b24b2279a024c04f0d36190c32d8551002240fc31784f30092074c06686d31322322c4ee926f146e28ec4fa9297035626da066d03f0d36190c32d81d30dde15440088c19019a124c5128425147218b44b240cd983240fc0e98011019a1094512925913c5033634d8c19207e1bbc00880cd0242043c4f58a4f145a0944199846e821f0044321903f0fca137408784cf12ee1a12087c121021e260470e410f8292278a066c69b0c86196c60c903f03a61bbc316855112ca28e2024c10f009200440a7849d09e61a6c7178347065a28942108de08093043c008814f093a0a7c279804f0d3640fc31786d309b626447de9139019a04746648859147628dc42d89f5009226da087c011029e127414f84f3009e1a6c81f862f0242043c36989911f7a44e4066410f821e0044090845f029e127481f89e304a20cb42374149a522289a087c0110242117c0a7849d09e6190c81f83c908422e2c08783491bb5043e0a783c909e610e4254404f809e40fc34d86430cb627340c189d3138a15442cf8425021e275c31e85b90292408c16b84dd09be271c44f89d0821f273408789d4809f060c317869b1322271c4e986d313b2136c16386430cb61544008903f13aa013c4eb86ef029e2304213849d0dba3ef469189ab03b61a8c4e7922104de3cfa027c9d513a62764321865b002218bc0e989cf009e) (ReplayFast.packedGroup 6 0x215c31685a70ffd0116029800f01360e8c0428087016a011451a889b118e18ac24c823b20e10116057887f111e18b402240b582b20eec161844f0822374c2c840af811e022404680af0b420784394876b195a0d4445940af811202340754085801e014c04d888d11de021447683a311d6169c79b88ae810b23bc007888d115e022c047808182ae1de465a4053801e022c427805311123e7c43f4053a5620224046872303c1003e02980af001e02046289069010a190c246845920a9020604280af00a6003c0408b4e810b014c00788c3010902be05787bb109502be057866900a6003c31780b5169e287c85790fd1a822e0c3228d74816b003c02980af016a02dc88783c4816f0d14451893f1c5502d60458089011a233c72340858112023c0468e5c80a7003c0298159169d014e05a8053001e3094042808f011202341db8e5c810b0214045808d126a23942f389d8810b023c0468c9a80a7003c0458089011a391c05a8085016e014c07a40b78116023447f89f9146a167c157862b168902be044808f011a003c72e4053801e16ac1648148808b014c671400f815607a405780b7017202ec045808f011a011400780fb11de23fc48d89f90b3e0abc0b4874f0bea326207dc08b011e0224046810d0efa32b408b88ea801f0b240af80450146029c055808b011e023407d891b001e0404495400f8146029c1648087001d03ee04380fb001f0aec2d5861f04c2003c15c40fb811e03ec47e87c7120d01160af84cf023204f405180a70156022c0468045010a052c76380870116023c0468427084a23dc46a82af0e9a1d443b488130afa421c48388710ac234ca0a5c0ab0296109416888d48297022c0468ec6827b2d9c84040858116023447588d30b3e0ac44574045899e021c4b7889f064e1374042845b23b204f4475804511e904f6047808d027a241c45f863d05a642c209ecce3008a1df487488cc8233133c0af80a70156023c04688ef11fe167c08c813d12de227c193892b133616d42be91d90ed2231c407914c827b23bc045808d13f20abc3a8808b011a327c335411991de021c045808f195e1314261845b09ba021461989f8822f235447e8d0f055d0436045808d2216043447682af11b504363cc808b011e32d2085c1bb026104062be87cb0ef2323405a8a3481f703ec022891e81f7022c0478cb50f3e1d546714081a0d2190c6c4848c80d7028c05380ab12de0554473806b010206ec58340f581ea022c0478089011a32b43be910b008a239415788f481eb022c047808d11d6241c2be87c70f9a23f43a88159055e2352079c089011a03cc46c90aa81e70f5c41086990c5e022c044808d16de058472340eb8ae2078206dcd9b01a316ac19f40bd809221ea029c76b211101160478089011a32b465c857c806314fc4b940098812002200bc44d0e8202d40168017054203aa00bc02d01a218c40158053016a00c4164844d1ba6440c86480bd0b56049c0dd80db01e6191c0228911002e151a075c02d005602d488180d1021a15642dd85631421011601682c9089a18c432381f7008a098a06dc98305ca0a8c06d8010817b03440159103016a00b405e82a30526004417288c501b741f45ba40bd81a21134864802b220600c405a802d0c6202f407d89110c8e04342b1837f030610e205ec02d01a203cc22690c90062049c0158631017a2afc30880da817b00ac07580bd0d7103ae016907d089a0b24029802d01a203cc86480f507d62fec07580ab0482083207ac485089a0b240298dd3024e00b406880f3006a05fc864802b03be3fb400c8b4081e7113483a88d707390346226812700a600b416487e10c2a406a018c02d089a199c30786650cd200c403e907d05ca0bac694848680a7057448b4045832a147c0f2402b805a2ed4910832b016a00ac0ec8254805748841a1833b17e60b2422680450b561d04093802b037605ec6b5858f0836122c15f4045816a2fcc0168bdd008a014c67d8bd704d22d0a029c045016a2fcc068805317ad03469108bf302ba242a029c02d165e09a45f986d0808b060c05a8bf3005a113402288ab01a2014c14987c5022d034605a81d901a1014e16485ab115648841a1833b17e6049c0dd802b02f635ac029858f0836122c26481631009011602281d9008a02d4068d22106560952022c0b517e600b4226804515e22dac599825101e640aa022c04501ea03445978b2917a609442ab80f31061034659780d081eb2eac588821f01e704743a040d18b3e461424f816f0f5501164a189d3008a195456640b5805a074a040c03300a716ac28f82a8805716ac01580cf217a07e4154402d889a03cc016922100a6192c244805f0c9604dc7fb814a80a700b431892210c961134565402d81ea03cc325844d0c6202d40298091005a19cc311405380a6488419d844d1b92245c09380810202192c318803501a2413c152866f153a042a068c0f3016a020408082a50aca24e409e40b580a6488419d844d1b92245c09380f5016a00d40e3819c816b334c040c44d0e8203cc04080f501a2243c016805317e6136405a8327228e058c27789fe816b18c407980d10c96014c5f980f51bb20204487802d02f6066c080856517e6227405a40d181ea03cc325844d0cde185c3388af508ea049c55b84890f0e052a040c05317e603d4079864b089a)) (q (ReplayFast.packedGroup 6 0x446296862481ab18143058908816f010c3178c2b0aca182c7f988d7231a302a02fc0050c5e15ac6158cd70266370202ac00d1a623df4678404380be14b4002804306be01545fe8cd7199a0e1c0258ccb01aa01a60068b231981015605b804318560e1c609805f182e0034603835f0a5a0154600836f1ef9015660b838718260c4c0348c0f06be14b4302860b0a7e30bc207835721b2120c0068c070c16105402a8d9317da21247f981c915a9015620a867f0c6219f40bc817517ea2fe407c8fe10a06044425d843f1fe601541fc40b780860d7c02f852d001a00f405b8d311b4235a407180770d7e427c7be8cf10a7e368c1418d14816f00f402f804301fa0d7c296800d0c12181409c83871a8a35dc2a590c301c608641188077016e03e435f8dc721260a046498db0827300f402f804301fa0d7c296800d072a04e469680e300ee1afc849909f1efa33b429f90951b1902de0be80b682730c4c09c813d807a0d7c296800d00f21afc849909f06ae037c2078ce10a7e351a03cc35f001a01dc03c80b1028205946334139862600f41af852d01c601dc35f909306b103f61af852d001a37046118d3f1b320e1c01e80e31b0a01dc18986bf2126427c1ab840f1b8614fc67e80df831242fa021c0050c5e053c07e80430ad63702021c14f000a00343188133180e303c60b821900d20d8c609834707ba0fbc1e48c1b17da101c02180df03e606d40be86df184d04ce0a7800d0d0218bc318867d06f60dc46be8d31068e0fbc1088c4b03e606ca07ecbfd199a0dc466a40fb83021c9202fc05f000a18946e38d7702fa30ac66b803d001a351410c80e31b8202dc6d040418082348205bc371081a02da020c56d008103de00680e3016205940c08c66818f1acc35340b1801a038c06e8c4080bf19fc3408631082a017c06380cf01f625e202fc415000a003402f804b0c4a362c6158d4519ae038c07c86df0a0610fc1af83c900ee1b0487d86a718b62d9c6d885011b41012e0588c1300962ff202fc62f00be0e1c2b1405f800a00346158d4519ae038c01e86df0786140c1af82ff00ee0f241f786c118b643ec353400580be00142a886090c0a03dc07f854a81ef3a4c00240758a963a4a009c52d1271001603a835f001a19fc34086750cfa03dc09c8d451b16368401f831301fa1c940028c9701fe004c3608b2281ff0034340867d0326259c0d64013801a35140718d031a422be4352826d002503f60068d450c6242846818d97164603f436086a51a4100160068d4501c604ec4d286bf215200141368132800b368409e80051ce6340a002c13b001a351407189a50d7e0f846e390a901fe00146328dcb15fa35da09ec6090c0a430c491854a827318bc2b281ad001a19fc340867d0c1608348d785031fc22d9c0af908081ef308c3188181051a2fc203ac14f08c201d2076c62f188d03a6318831f07ba0d3a02fc05f001a1a04318867d035a11141a783ef0419035635f90931c8902c601f803d199501d607480751f5e305a03ac36506e6304a033c4ff029d006e1998462801b006c302860d00ea0034033916c815b079c44e40678602006a006c0750036183405680750c6209fc09b800d198a365c800400d80ce18bc0cf856b00ea0a24340801b04fe03dc00680670a7e358c6a581370022071c114862f0c6219f41248749086e1a3c1a08d5d113a2e1c6ad85b5178902b618483010521019e00d8309001a01d400d867f0c121a0433a862f0c6219f46b081d501aa02641218d37188e28f42e4895b024208848b882cf00ce00648ac8ac6813318bc0d680ac80eb04f404c83fd001a01d41af801b0a5a18bc30582a11aa20d6c3b690990602352c46b8c750272329407e8c051a15026600d8099048101d6317856b188e34aa00dc075003602c433e8681001a182411580ed05161fec8a54075803619f4304807514de45aa03ac62f053a352c33f86810c0e19d433e829300ea2312058c62f053a06b46628fd3016235d41698d4a80371814306862f22d608ac114828e801b18bc2b2862f127200341848d60801b18bc49c800d003618245e38aef0c5e171c43b8dca801b18240ab867d14de00320abc2690b8e372c2dc82690b8e372c0ec81518b6a2f6a0a5cd0518c105267cc814e827b18bc0d686310542331468280b1013e076451b8b7913a9046631d8806810b19a4042809a814f14440c240a38146029c6d6825915860aec6cd81550531045e3169198821b037c0f9823e8203025461840fb89aa20aa07ac4d5025d03ce593814e80db232c0368dc51cbd020e0d6808281d744e438640cd9b9a06944e940c9882e0ca205ec321173102ee81586010f41002e0058d9e8173002c48e40b780162db205ac00b103102be00590b6811f185c52d919b00f9023673980cc8117396c52b40898b4a1d12042c2c310410206090878a80db232c2e881ef1dc1014e1af906e808b18ac335400b80160764435400f8c52377a005c87b017a03cc432800f010a0114005885f00a6022c0478883010222a2029c2d30116023c65a879b1579002e02982590586406c0ae800f035a014c1618259056a02bc13e901b04da002c05c8089011a057c0018e431c961eec5e48e571b9e04ec03640af84b20b0c80d8089011a057c72c4087824228d2022c053001e026c1d18085008a0324165883f108a) (q (ReplayFast.packedGroup 6 0x18c4025805505da016403b803b0256318c2bc8c7080b31afc363909f0e663de411f821519b90156025862f0cfa003434081ad12ce061c00e903d0a5a010c35f909f1ef20a94000404b8c5e0d7c2b58c0c808718c403b803b02564022020c67d001a1a0401c81ad12ce061c106862f002614b40058005183e30042f28f7918561c5c2b5877506be012a01cc62f0016004c2968005001a1a0433e80410086307c60085e51efa30ac38b856b00721dd41af82110097305c64984c72051010e009862f001601042968005001a1a0433e8b4b008633e42f28d030ad600e41af821119e2315435f909323f2131c67a8f3319d9010e009862f008200f42968f7d213e1afc591855f00a90106296800b000a2ff465d804319a100e6009852d0c5e15ac1af80390aa2002c002800d193a01046038cc119c22d2c0a98c551a0a18e435f8901213e434a020c5510a5a17740208bfd1976010e2bc8ccc8083039c3178d0519e611a410c840302fa02d4600803d017100e60058005001a307c67c8d3b19a22d2c08d8f7c8027002c002862f0aca24e46158d0302920d7c31789390aca36ec0068d450bba372c2f18b4b0cfe1a0433a86310cfa3484009818d0072067c0208a5714a6240c3df873f008609b457c803b051a1c92021c62f13b600346a28fe705da1bc41d540418c5e159449c8d210026171c2b687950df6450c57589d48073004c00686810c5e19f466b82091a020642005c005001a1a04317867d036e002c2b289391a8a36ec00980ff19ae082468289bf137a1774030401383d206b40068d4519ae07ac690400b8072004c0028043002601540208039000a012c0054055800a18bc1af856b1f31012e0d6852d009614fc6dd8da113be335a025c62f004e0bb40d6852d0096177466c803d1b52368a025cdbd1b2a334410d803d16461afc36390930e66324c0868da71e66314a005c62f008206b401c80130a5a001402a853f0ad6012c1af800b1b2901567cc8393029d012e025852d0c12181431785450ad60d7c2ee8da300b23632020c039002600140208043985614fc61785dd183d010601c8013000a01046ca8da10a7e17746d140418072004c2968005001a1a0433e80430a7e36ec7cc814f07260d4c1088cd71e6600f459180411b61010e01c852d000a1824302862f0a8a15ac1af8043001601546c6803f00b3131c3ba86c9164501562ee8038801700345a5862f1b7a360410d800b1aae0a8413d827f1ade05e46484043801a1a0433e835304223ccc0218cd11b4e00f45f28b228087177466c8db3007a2c8c020c53923f100e600680050a5a004c6038d451a6214fc6a38d3b0082310401c8cc1000a003469d8c071a620db40a783911a7e3ccc69a8319027901060068d451a76039401c8cc1007a0db4340862f0cfa025c10880271a0a22741e4804103ea2eb2020c0a11c661b3a01cc00d0c5e0d4c85181ad1a5a31040f4810e802700340098c07000a34ec1c1814f0aa214b46988393070600341a98cc117d210044cf40138aa214b400280130bca36541b9814f07260d4c0068b4b0d0218bc33e8cd1007a320c6d38f3318a608440f98b351a09004e00285e5183d00160348005008215441ca40058082010c02f801300f236ac0098c23001a34fc0028cd5007a36640208b490a5a0152009c07500b2004c07b80ac8027001402086310072041c02c8075016200f40098ffb0c6223e2058c631199a004c01d88f918c1004e3178013169102b60028041001a18bc6988cc1007a004c641403980b201d4002804100d2010c02f835f001a0f2421583ef016200e46988223198100e605880ad199a30e401c81a6815b00f459186bf0d821d8c87d86a718962d2420383190a5a14bc1d4853518b9016603a806906be0014006805907920f741f78ccf1a6a031c627405980ea001402080690086017c1af81d5001a18c405b80ef1e6601646c88ccf1a6a0d3c01e8b2306221afc84980c31b66105c05640b780ea001402080690086017c1af80b1001a01e46678d35189e31548bd807e80f319fc340807880eb0104021805f0cfe1a0403a8c1b00f303a44908dd080bf154430486050462017a03ac075008203540ea807901de02b6421843e80f301a460b800517fa0034603835f008218bc5f6807f0d9e43640098c9280eb01a460b8319080e03540028bfd001a301c021835f00820f241f78bed0d4e1b3c36590d90ec6354c64983a9185e14b42b682310b9501a6076804080bf18bc2a2893880ab3a4c020404380821544304860500e90106302860b1212017c002862f0082370466a80fd0ac9010605b805f06be00140888041070e012c02180550d7e0d7c591807880ab0034849909f015a015403440ad99763aec65e40699a623384696831301bd01567be80551c8a33b2021c00500be010c05b811100820e1c025822f070e0d7c00686810cfa082409986bf00d219fc317867d10923414056802682670034340867d04120e1c1af9093027204cc6888e451a2904e61af8ccd1c8a332a099d09306be00340998d311c8a34b2099c35f0c5e038c10a81eb00ee1b1c399823f05da009a020c35f001a351466b83951b42038c01e80770d7e424c6498db10082321a088c0b700be0d7c002800d0cfe1a0433a867d0222351466b83951b42038c01e8181034e1c946d8805d01d1) (ReplayFast.packedGroup 6 0x5c51a404d809a05fc0ee817d0019057e06a830d109503660ac804d02fe2d4c06c81ef02bd00a60148822818f16ac33480ab09b60354425869f018e071208cc62d0231079e161901b049a0ae20bec1e712f1057e0ac81e103ed045e0be811702bd03de07b85ae83e739a47a381f31de9089e2a88939172e19144f5855313d1053e1b4814e84470d9c0a7422186da053a10fc371029d086e1bd814e8433125c0a74215884e053a108c363029d08361c0814e8413123c0a74207894e13c20fec4a721f907e62539054801b130400641f7898600320fac4c5001907be1d8800c83db0ee400641e789de00320f2c4eb001905660ac800c83c3133c00641df899600320eec4550019028e2ca925480f33eb403c40918122028a047c60f011d07665f9826a83af025403e8669019e0b9c33280490261074e2ce8dfc837b00f40de41c98c5217aa039c4d700e507167d083b2837716740d940a589ba02920dccd4d1a3906de2ae814e81432fdc6df401f803e02820dac1b9000105c60d38886825f1ffc0b8401b82c6055c0a485a30035002e005812e8367002c529405980160162041c00b010506ae0058a56834f002c68241a580162ec20cec00b16fd066e0058b6a832b002c5554191801625c20c7c00b10ed061600588a48303002c45c417d80162dda0bdc00b173d05d60058b1482e3002c5b2416f80162ea20b4c00b163d058e0058a4c82bf002c596415b801628020abc00b1461054e00589da82a3002c4f74149801628f209ec00b1229006e249801a8263002c52c411580162eea077c5b902a1030e3348259014102f626980ee814b137c05e404b8a2e04040658d70808f19940508d9b0262290c16080c30261010601680268017012c023800b19621fc43bf8041001a497427c4041809632c43f8877f03b20104515800b09be12d2025c00b03b2127c4aa4041814a32c43f58a71014a32c405281d90fe61d840258a0d008e076464e83d9008227a2052c00b03b2126c248813d029d012e3f38fc303b221b4023800b1916327408a80a5170a0032023c00b03b2012c4fd8149146e12448f38153008e32720a9c1d902922d8c0054149809607644fd81490fd21cdc8a8811d122d052600581d90e26255205ec7a7001901060c78e2d0081002e005818f0fd60764326862713aa05245068027017a33ac51540bd831e1fcc3b087e90e6e076405e80ab13f6052c528876f044d052e5c190451b59002e005814983b2060c523400b83b2002c4f4413d97e628da09cc4bf001904ce201843a825f2cdc9188b14814b228c2d5858d014a0b72095c7610089049626f92090ff217e493d410b82aa042c098858d0052145c5e3411b8c5a1fe2089c2c123ba08d2088c125009215aa087c1c50722053a05ece150de1001600280bc81eb001407a410d800a07f2083c005022503fe002812e81fb00140ee40fb800a2a1a07bc00506e903c60028b4c81df001446e40ed800a1f22074c0050895039600287b881c3001430c40df800a2f9a06ac0051321031e00282f68187001425e40c1800a32da05fc0051f7902e60028b68816f001454140b5800a2ce2058c00510d102b6002868881430014311409988ce28da00fc01d003e1482045c0050c9626743114077800a41242de404b83b22752006c00d0092282402589d080c3167408b404b947e012c7c98adb0eb1012e00880610096005c51f8077146a04842ce88e3045a35cc3ac8333033e2bfc5d040778096005c0088077146501e6051834480ef1674379407584a20b4c35a4069893a053a025c005001a190c0308a99112e004402586f3151e1364664844d2442047402e8127226e209c5358a73013609641ba40619372004451f8061000a053c164800d0d3213545dc80170aa228cc24b829f0d12164c4f6406180c228fc00686450fbe01a45cb8551002e28cc5138023148101a6002869901ea02ac2d68ae708620eba030c00d05da36d2006c00d1489017e161825915860ad202cc5b10b72022a02ac423029d012e2ce85a11535010e198814e8083189c3f487e70fe61c347e1876111a21a4a01dc595017500e600280c0802702043d6400d83b228fa005c1d9141a23cc3d9883305a618e43ab888509ba154432688fb1271001600286050c161222002c0050c12002c01c803b0c0a18bc006867d071a15942a783a5002619fc340868d07f6084401380e104ae09fc04c403b8076002c002867f0d0219d4317867d22b2430c49c80fa802700e40058005001a18bc1c58389218624e4009403b8c5e00ec0208c471b810106230803b8016370c0068d3f000a00ec1c685dd1b6d00ee0058dc3001a34fc2ed8dc08027372c6a285dd1b75002e002867d0d02002c05f81ac8017002c0c08013000a0034340862f0cfa3354682868d0421002e00291590cfa0034340800b0422004c317814a8073230400240139f36001407885b10cfa1374416846904d2207c5df400b8d1a00160058005001a18bc009852d0072301c6838ce116963aec84f86bf00760d7c2af856b1a8900ee006863118aa01dc6608037007640f40958c66807318bc009852d0016001400686810cfa00e40d6903d03d2259c00e818700822d2c0258cf9042e3de4888909f0e621afc11f82ed00860d7c2af856b1b75012e0068b4b0cfa1a040d68967030e00740f4903d0a5a)))) (q (q (ReplayFast.packedGroup 6 0xb2c22e82d313f236b44f340418f5a17e4710402d9c0a3dcc1118f76800b001c002815280531bf435687530f1a013a002c00503760524014815a805711b413385ff07a100a6616824480371b7430b85610c821b5c0a786db060601f46b2913b0a9d00664b3819317fd005e0ac800c80170cac11240078016006c62380170016006c003856b0031006e00d8007089a2b54005802b17e606440d581b31272143c00581b30c52069c8bf401b9992077c338844d19b600ac5f9800b000e006c037864715ee237c086810707ca145c15081a702623bcc1d08156804f08346f3400b8016190c003825280170124003829b0409001e26c800b10da002c664800707e2049c02e8049023a00b422680270aa2012c5dc8a7f17360a6401482471986171c0778ef100b22752013c00b13aa002c664800707e2049c02e8049023a00b42268027005201041238cc300b206b477740419992001c1f8844d005a017409380270052002c024811d008206b42a080590d5d0106013804d0c96113401680771992001c1f8805d024e00a4020800b009204741238cc300b23b8432c808b015a29fc023405999863f4c56e89fa809b11340168cc9000e0fc4020800b0c5a012408e867b0dd6022c53f856717e62a246618d7312fa3f4a013ccc9000e0fc4093805d004e185c53f829902ce192c5cb802d1042011e2b38bf30b5d009e0168007035a0fc444890c50c96002c6648049023a1134061804114a2022c3578fd3004e209c4d7402793f6076c71882d11fa6330c1cf400b9992001c1f8832b023a00b4226800b0a1a17fc288804b008e2244026804113b2099c39d8753004d01360eb808a808f113400383f11992002c286804b0a22011c4ec88470081012e32585510f52196c336808a808f002c2ff8cc9023a099c39d87530016144400383f106560124664802d24860104013d1391bda14aa005c00b089a00b4664800700920fc4195805d035a009c09380290082167431480eb110e1d647e982f308ba3222020c12700ba177c14c83b5064a0cec2c786771c5d00a68ec82990135009e123811d03aa211c2ce80268017332400383f100ba012408e864b005a113434c8b97112215442a08127035a002c3bb81650d76091c544815d02ce13b424482d9231a24bc05682b901ee009c014400b805a001c34c81ad1992049c1f8864b172e15042a8805d009204742268bf301ca1e3c123800b0126033c614802907ee009a014c881116221844564027892a2102005c33d00e621d405881c70d62023a003c041244200146648127005a065409481b30656001c005833b0bbe04c428881708017009c6648005005a06540938183001605741958007048a04a408e864b089a47ac5a091ed0eee082c881832301c207d409180b701be081c1278287083a40ac082806913a5009e6648005005a0654093818300160cac0038245089a2fcc039816303b201a436e80b506f2158c36f82151f61002e22688bc800f06cc0ea88e1030a1b940c04005801600144968007003724e42b280198542020a003c027000a006c03d80190136012c003846a803724b41508005005224b45da8005004e06cc0d3801b048900a649c85650105009e0028183004d00663348aa301d222d404d400b804e00160058183003205540238005026200a4170809122d62e0a014c5ab154635d43fd8028800b00640058183008e05640a281b30ada001428e82e91aea47d4117884b03fa005c288859703d20a9c0ab85b5074207044988f591e7a3cb427384e5140e04f411e885c800b15b400c80470566002c0c181590cd22a8c170864b009a13540c185ad0156212c00281fb0ffa00ba026c047059600640ac85f10016060c0d98597008e0b2c314812e808f005c57d801902b2002c0c181b304b2054c0238447140e01840b440478016006412c8159028a060c0d980470f3a203455781310b56042c451839b0b623234503914d02d1011e0a9801904b2093c0ac8145036618a43e08047026214441328fcf033e18443c18174808f1f040058153049e00640c191910b562a8c035834480330b0c15c800b030600642bb811511e20b2c1618fab20360ba430a861f045e054c2a7804680333eac00c82c3203618541309024808f06ac0c781188033188415d400b8586002c00c85ad01aa1a7c186892901b1006600581e102b20134005815905860ae40d98019033a002c165813103c20564161901b0c42185430f825903ea0e6c0f387fb0a2a08bc2a781aa8033002c0f081590586384c07f82b9012a07b4068869e8017002c06a815f0d3d002e00c81b3008e04c42da800b106e05ba005c1310366144431482c32462005c0bd844709be0ae480d82cb049e096434a863d0015011e0d9859d003218a416185ab057622d415c80590c3e096416580db02a6047c08b401982c6051402380c70262046c26f801924ce054200cc80b10221d1c3bf8cb50736006420f8ff8823704c426f800b2462499c4058747002e3fac0bd40c782a60514063819b024a228c2d8811a824b031c0cd8145036618a41658124808f06cc023817d0c52482a0bec047028a32d40be839b026216ac496810a808f005c12c81450586011c06a869f05b62bea023c25909be05ec7f5877910220694324817f0262145c023417f8b6a49a208dc691023505f61d08cb51f96) (ReplayFast.packedGroup 6 0x1b84002409d8cb60012045c659000901fe34c800480e3195c00240638c8a0012030c6430009017e320800480af01245bd405380922832028c049140d01360248a04807f0124173403d80922aea01bc049157100d62b080048063012412340218092282a00fc049141d007602489b0801700c4002800b0006016c2b0801d0116007c13f80350042004201ac22900c20732010cf5b027e3aaa00fc0050092016c04585610cae00847848f2f2122091c01b80c1002204fc00382c91d4e45c493c8165021209e401a820f003d00de0388471021d007600285610aa2002c00e80370a9a1f4c2f785ed0b3a031a01bc9d713aa16749558902803b012402d803d031200743828707213e1b0461a80b314e900760248189007a1544005801d035207a4123814c803b1544005859d0c523432005c00b006e0074136808a806f001c001801100e20a34780813f1d46042447c810e80671e44002401d81c600f40298e248017001c0028003003a0cac00582370042016c01886570ac200cc0cc80f100ba005c00880d3193a08b2019c0e31db200f4019403180e20e5a00ec07107320014005801d01c6000c2b080311e3e3b6401f8033986a1b0487d807f02ca3952018c05b01c6018c01887dd039a073c06780cb01ae084c13f805d002e00cc75e8f8b1e023cfc7d98179031607ac8924033802204fc7518ea91d8200f40f885b9185a017c4fe401da4f2000a005c28d000702c405b81e901860314742800b003a375c07181b1006e015c0018c350d8243ec04e401d8016300c061400b8186002c8b28dd68017030c74081931cfe00cc00e80511d2e031474280b703d202c40058551000e31dc0688e8d069e0f241f4800315161e5c8bd804c80a300140628e85018602dc0f480b1001615842a8800718ee0e6c0288dd7088a035400e8197032639fc74080d11d1a0d3c61885c7002a3a72068c0e3007e034461a40d58162030c0288dd7018a3a14071839b016e07a40d88d6d006e015c746800317b21e5c36786c318690146061805103620014058800b1d22101c06a90ef018a3a1406183a51cfe085c05b81e90ac2061c74081e314c215b42e38e9c81ab02c40058e9107163a348e08e9881a3063435f8cbf213e08740a38f78818b012400280c3016e07fc1018c7910421eea061c0050092031474280b1001615845e380c31d3a031e2dc8a4e818b08dc0028049000e017405b80b1001615840618a0d149e16e474e85c711ce27ec3e8915081870014058800b000e005c05b85610aa231dc2ce802900e6184451640b780920014058800b0ac23a642a8800718ee091c7428cc3035a39ec7e9859d17d608ec01489bf13561dcc4da92071c122b9a005c00b016e00145dc8a46816f002c0038a37016a3a62005c0070162167402e801700160e3a05ac493002102c60038e99002e02ae10c8010814701246614017800a028c00b8a350d32135405585950b422a4c07f8bc081571674051c005002e28d402e805b00ea191404ac0050d321354119862d20ca01242f780a317d603fc51d407580920a6a00bc049002e0174503862d13ca01d41699199033e21f42ce859f152618445ce40178092281c02e80950596005c1784095812a017204dc665017d02560248a070c5a005c1788aa7146e096416182b70b3a28540ac40178092281c3af877f1ff213ec0ee81e109ba005c00681451f3e27d202ec9cf1286025402e84931f1601244e4805d0116250c249809505a213f43d68747138e096415e81452106056204ac0950092200c02d409580920174279809b012a05648214095809201742798041128642bc04a409b8092010402e84f31286025c04a81e1247a0b0c821409589e6137c1038094812f0124857409580923a6c75f813b1792386a020c943139e017404a82cb135204743ae81e102ba077400684dd09ee01043f1409580ba250c4d4811d00ba02543ae89ce812b250c045815d04da047402e8f8b1da613f43d786f90286040c10086ff2182317a049c049176e272202ec049000a274c4a1808f0126273c10c805d13aa010c3ed89d9177a091c4d5823b1eb5024e002808b04da1a643778227184a275403989d681232ee4002408f80922722046c0050d32134c659850a8117012414d805a810f0124155808c80b70044002805b000e22447bf8069843201a451a405b809200140418e0300b609b4043800711221ea409b90af20821eec7bf856110923d1c0a08e691d1249e46cb81cd036a3bd2043c0831c063ac409f8f7e810701bc03ec0491791016e038806f00fa016c734407d809205b40b2816b0d7a09da02dc05b1d6241f474481411efd016e02487bb208201c46ac812d04ee05749218ecf000e49e40e5800100fa016c002800724f2190c21780c080fb05cc081813b1e8e025c77a81f300fe1f6436786cb21821c2406281351d6a32046c7407b8de6004203bc0490596281c5538dad13c901ce2ce896480df2244002401789ba137c0f0801680d707e422c90fe809301240024061800e49e202ec1b713a9016610a8d2e809f021c4e9404d81ba30d2025c00500922dcc02589f9210a0b440bb84331725012e5b9862b00962e4c9598aa080970b0c12c8b730c56012c33587f9205635cc3b08fc30bf6067c0dc865117a9012e5b9859502ee2f5405580790296067c8d8404785e2)) (q (ReplayFast.packedGroup 6 0x9401882f2807703440658063007a2ac401d84310119003e0488007003230942ce89d309261ab43d0800f11c61e042fe85f90ec21eb4405852709c2036c24987a108921ab437c82f3105e01943ff81430472138c16980ae8077001c01d823b14be2974532862b0ae500ee00382d30c7e0bbc0958ad880070244003801913a6085407f80028033024400c402182b20aea00cc0070032014401084930176020446487ad101600ec2ce85d500ae0294071402180320082017c007144a015404a40138926004c703808109ba077437b890d19bd00660038091003228d40168041005e1674025402f83d218b43868759005d01064bf8b931ae500be02389ba8033001c316802d005e12b401882f3003208dc083884b144900c63ad875f0df21dfc0a18cff09f204b40ee84dd19bd00be0038493005e1d644718a36805f001c249802d05e60bc408382cb1b5a2a9a00cc6f301020062009c493002613e2013c053113227ea00dc493009d00060458000801301c40004005800e0014004805b006a23041a3810e800b016c01a88c1000a0004003805b006a00bc04580bf035e0cac26d80091182006c0248c9d0062009c08380670432037c8e381e4804f3094013921701b5009e772814f1dd5006e0188103013e006c0138eea805f016c00480351182043a004c00700b600d40048551118204441a38041065a0ca4209843901921b7c20f802f020e035451b87db147500be01a800100ea09b400882191f1e29dc7ca8f9d04f606fc79040098002016c01a86df1182022c02f80050c6e1214241914704fe0774037914b017e323c89c80090082028c083804300e50026000805b006a1b7c02f863700de451c4608005090a09e413f914b2172033c04580bf035a1fd407680a92272120c22b81dd01fe10b40178c8f09a613cc13683c90a5a0cac34583ed015a0584039800900f601fc2558e651bf63c2c0de8eec80ff06b47738e831bea050404f407b9bca087c76440099d0e3d7c7ab80091d9501ce08181070432471a002c001006a1b7400286cd04221b5a037c0f90b52145c0808b1c80db0144083921680d70a34308405b80be027403f805b012e030403f867b0cf201ca034c145078e0562033c2150209016e000805f013a01fc04b8109018209fc6374059a10a27e201fc08f00a2036c381402d80ea0002012c23b1355007e2d08d39256100663d690e2800302cc33b867b0002007c012801901e22f441454025800201bc0038031004a00fc02c820900b600b403689ba805b2fdc01680b5018d016e1d281af01790166000803100b229ec84e89a080b3007401880011e9203bc00f86a11f0a00fc31585d7233226b201fc007136e001c0378a35004a00c40778551042a168406180e4804b02cc336801f0002018405880b903ba01bc0e78a7d04be001c612867701de1a8430e858b22721ab43e080cd09be074406b820701d23daa00fc001016619ec33c866d0cee01bc003806101e6009405880fd039a187431081dd0386007c69e80fb00d649e40624025804a159c0774025804a0004077806f0a7e00fc07f805a807f00c4509814f1ef617747a1402581e60004059867b0cee03bc01f8035004a03741d280a0807f40640434025816619dc33d8e4f000200fc078802500cd00fe01680071332034c1a3401f845e417401f8087010900060418001016201bc003801f183216746458a47146e044c527401f800202c40378007003e292451c807b13ad007e0038c2501de154400f800700de291c51b807b13a9007e4b28b7d083e0cac08740018002007c016c0bd0059007e08680b30cee2fdc000801f1cde36fa00fc1ad000e01bc059867701de19e42208bf705f6159c296801e80032ad4077855100de001c0868999184a0364059867701c2016c1f78dbf11d200040348f491dee20ec73581051382388c052805880d3001c03780690021036606c80b51eed044e052910d10221dfc39e8010821b01bc07b40f380de0422072cd271a1902c601a80b081c303cc21c805a81b3053c1108e04818f202402d40c180c21224242820703b902f605e8e0104363dba05ec211043e37fa039d07d01c10126001801702420172020c041009201cc6fc40b5841a053c700407384463d4a024c211043637ca020cdf11e96087c7a7401f865a03cc7368f4d1e3e388c77d400b904e27ea001c00b00061a2c00f8010806728ac0d189b4803f005c00f82191f2d007e00b832d0432010c654803101463d6a005c05b0092002c04583968017012436d8003016a032c019855109aa142c0b384dd0182164c390801f000e000c0208049001602d40658017184a02442a880bd0b3a00a40398a2d104e03944fe40bd812215446128a4f0b72387c06c85c71bee028c16480bd1832259205ac007002e002c0248c250066031c70c8551016a291c0398a4880934564001401b8206027c77440058092006c002410b8092044a042c085000904260249040820f01245f54105809249c2081c0491c1503fe024870e81ef01243dd40f180921ff2077c7a9000903ae02485ce81d301244c140e380922d82070c0490d79037e6ce800481bb012443140db80923f4a06cc049178d03565de800481a32e5c00240cb8fbe0012063c6ef00090316024923c8187012494340c1a2be001205bcae7000902ce83580048163) (q (ReplayFast.packedGroup 5 0x44e789d5000600144d58009006a02aa004c9d700120b2c0498dad0031002600385b90c7616746128806800b00040018551000900060038003001a0004004800f00223274009800b146d004e0038467008608b2007c007002230942a88035193a003c0d18467137e1bcc31d85b900423732007c0db137a383c5274009800e00040088c25001a000c0048035013200340198a8900061544090801f0b72008c05187d68013001c0008a890022309400580071512000c2a88107144a01546864001800e000c0048001001e004c512859f00aa005c0178438802700440908219183202ea005c121043202ea000c007005a0044612800d000600042a880350016004c00a801b003a009c012863b1c2e2952013c0071c2e28ea012c003001a16b401a8015033e042c00580110de6048402c8021816e13743f6401d800e293c51b86f30c76291c01c80268037001c61285510036004400e81e9003e18ec010804d1456215451781a1210a42cc3eb88070fda2b0407382d5026500860148d19008a1ab481590b314a21da439f878d0c0200aa00fca4f005228b200dc0070035007600381210037289451b80a71475004e003802d0006002c01a801104da30940098121147201dc2944013800e00340cf802d00f2000c0058011000203d484289f5002627e2007ce150019002e0038011001a067c2ce8c8b00a628dc03c8121001500160478005049616e44eb400d800e00340018551001e26dc4e78089146d003e0068011001e023c00e81210b4235ca007c00d0022007c4d58121193a35ca006c0070006154400689cf13aa072480689d7006a010a006c011000600042a8800d1916026c60c400d800e1d143818a3680070044001800d024200b4316800f000e014451b859d0e161ffc71689f4801f001c001800d024218b403685a10b3a2a4a006c02d000e273c006800f00331cbc047400f8122274c249800d0596096403482bc801b001c04889d30032003c00d89610fc601740f081dd09ba003409c81091241006e04889d3083e085403e83968033001c00180910036273a007c63b000a275a001c091000e003c0168005000600640108dad00f20b2c612819f13aa1ed42ce87ff00790086003801913a6003c0168259000a000c6a789cf13ae124c31d83f50041003e00c806101a2003c00389a913a5003e00c806101a2274c0078003004a00c400389ce806318ac4e3830b0e1500960038e9f000a03dc04b80eb00d62c34482400f8032023a001c00700323094007859d000601449598a5e801f00dc53185a10476001c01b8c25242d000e00380190006167400785530076274c249802d007e) (ReplayFast.packedGroup 0 0xe000c00080051356273c2a889d5001200d402181d3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33489 : (runProg 6 (evenMask 217) (s33489,get4 s33489 0) p33489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h78 h79 h80 h84 h85 h90 h99 h107 h108 h114 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R (R Z5113 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z5978,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4192 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1376,Z5248,Z1376,Z1376⟩,⟨(R u107 Z2234 107),Z6172,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3206 126),(R Z7113 u85 85),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4528,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u80 Z1640 80),Z5432,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2488,Z6440,Z2488,Z2488⟩,⟨Z3446,(R Z7557 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4834 u76 76),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1836,Z5661,Z1836,Z1836⟩,⟨Z2746,Z6610,Z2746,Z2746⟩,⟨Z3677,(R Z7761 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3988 u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1145 7),(R (R Z5134 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z6012,Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R Z6879 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z270,Z4240,Z270,Z270⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5292 u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2262,(R Z6248 u85 85),Z2262,Z2262⟩,⟨Z3317,(R Z7208 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z456,Z4636,Z456,Z456⟩,⟨(R u65 Z1694 65),Z5481,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u114 114),(R Z6486 u85 85),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3527,(R Z7608 u108 108),Z3527,Z3527⟩⟩,⟨⟨Z873,(R Z4887 u76 76),Z873,Z873⟩,⟨Z1879,Z5725,Z1879,Z1879⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6646 u99 99),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3739,(R Z7822 u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4124 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1210,(R (R Z5167 u20 20) u84 84),Z1210,Z1210⟩,⟨(R Z2081 u120 120),Z6058,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3046 121),Z6900,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4332,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u126 Z1535 126),(R Z5352 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2344,Z6358,Z2344,Z2344⟩,⟨Z3352,Z7286,Z3352,Z3352⟩⟩,⟨⟨Z561,(R (R (R Z4751 u20 20) u76 76) u84 84),Z561,Z561⟩,⟨Z1751,Z5524,Z1751,Z1751⟩,⟨Z2652,(R Z6520 u108 108),Z2652,Z2652⟩,⟨Z3574,(R Z7688 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z943,(R (R Z5069 u20 20) u84 84),Z943,Z943⟩,⟨Z1920,(R Z5775 u114 114),Z1920,Z1920⟩,⟨(R u63 Z2842 63),(R Z6694 u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3784⟩⟩,⟨⟨⟨Z88,(R (R Z4160 u20 20) u84 84),Z88,Z88⟩,⟨(R u121 Z1280 121),(R Z5200 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,Z6114,Z2140,Z2140⟩,⟨(R Z3121 u108 108),Z6983,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4400 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1590,(R Z5393 u90 90),Z1590,Z1590⟩,⟨(R u63 Z2409 63),Z6406,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3390,(R Z7512 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z4774 u76 76),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1819,(R Z5602 u114 114),Z1819,Z1819⟩,⟨Z2700,(R Z6562 u28 28),Z2700,Z2700⟩,⟨Z3619,(R Z7728 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z1044,(R (R Z5090 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1953,Z5864,Z1953,Z1953⟩,⟨(R u56 Z2891 56),Z6759,(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1124 u85 85),(R (R Z5119 u20 20) u84 84),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u7 Z1992 7),Z5988,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),(R Z6852 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4199,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1384,(R Z5262 u114 114),Z1384,Z1384⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z6196 u28 28),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨(R u126 Z3210 126),(R Z7132 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4548,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1649 80),(R Z5448 u114 114),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2500 80),(R Z6452 u85 85),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3491,Z7583,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4843 u76 76) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1857,Z5680,Z1857,Z1857⟩,⟨Z2766,Z6620,Z2766,Z2766⟩,⟨Z3707,(R Z7772 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4004 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1161 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z6020,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6888,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4255 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1461,(R Z5299 u114 114),Z1461,Z1461⟩,⟨Z2306,Z6260,Z2306,Z2306⟩,⟨Z3321,(R Z7233 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z484 78),(R Z4652 u114 114),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1706 u99 99),(R Z5488 u114 114),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2585,(R Z6496 u28 28),Z2585,Z2585⟩,⟨Z3533,(R Z7615 u99 99),Z3533,Z3533⟩⟩,⟨⟨(R Z887 u20 20),(R Z4894 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1894,Z5736,Z1894,Z1894⟩,⟨(R u126 Z2806 126),Z6656,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3756,(R (R Z7827 u99 99) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4130 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5173 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),Z6068,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),Z6926,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4344,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5361 u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2377 126),Z6368,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,(R Z7346 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z618,(R (R (R Z4755 u20 20) u76 76) u84 84),Z618,Z618⟩,⟨Z1760,Z5534,Z1760,Z1760⟩,⟨(R Z2662 u99 99),Z6532,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3591,(R (R Z7693 u28 28) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z961,(R (R (R Z5075 u20 20) u84 84) u90 90),Z961,Z961⟩,⟨Z1924,Z5821,Z1924,Z1924⟩,⟨(R (R Z2873 u120 120) u127 127),Z6708,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4166 u20 20) u84 84) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1312 u28 28),Z5209,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2159 u46 46),Z6128,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4416,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5399 u90 90),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2423 u43 43),(R Z6412 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3420,Z7517,Z3420,Z3420⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z4780 u76 76),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1823,(R Z5611 u114 114),Z1823,Z1823⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6574 u99 99),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3641,(R (R Z7737 u28 28) u108 108),Z3641,Z3641⟩⟩,⟨⟨Z1076,(R (R (R Z5096 u20 20) u84 84) u114 114),Z1076,Z1076⟩,⟨Z1957,Z5942,Z1957,Z1957⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6808 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1128,(R (R Z5123 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z5996,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z6861,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4215,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1390,Z5270,Z1390,Z1390⟩,⟨Z2254,Z6214,Z2254,Z2254⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7153 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4568 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,(R Z5458 u114 114),Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z6462 u85 85),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,(R (R Z7590 u28 28) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z830 1),(R Z4861 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5687 u114 114),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2771 u85 85),(R Z6630 u99 99),(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z3713,(R Z7800 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4022 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),(R (R Z5146 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,Z6028,Z2067,Z2067⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6892,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4264 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5322 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6272,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3326,(R Z7252 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z515 u43 43),Z4668,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1726,(R Z5495 u114 114),Z1726,Z1726⟩,⟨Z2620,(R Z6506 u99 99),Z2620,Z2620⟩,⟨Z3547,Z7625,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5060 u20 20) u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1899,Z5745,Z1899,Z1899⟩,⟨Z2825,Z6666,Z2825,Z2825⟩,⟨Z3762,(R Z7844 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4142 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5179 u20 20) u84 84) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z6080,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6961 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4364,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u63 Z1557 63),(R Z5371 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2386 126),Z6382,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3376,(R (R Z7358 u28 28) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z624 u14 14),(R (R (R Z4760 u20 20) u76 76) u84 84),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1764 u114 114),(R Z5573 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2666,(R (R Z6542 u28 28) u99 99),Z2666,Z2666⟩,⟨Z3596,(R Z7713 u99 99),Z3596,Z3596⟩⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1936,Z5833,Z1936,Z1936⟩,⟨(R Z2877 u127 127),(R Z6738 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3826⟩⟩,⟨⟨⟨Z141,(R (R Z4171 u20 20) u84 84),Z141,Z141⟩,⟨(R Z1363 u28 28),Z5224,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2171,(R Z6142 u99 99),Z2171,Z2171⟩,⟨(R u126 Z3198 126),(R Z7017 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4446 u114 114),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5406 u90 90) u114 114),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6422 u99 99),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3427,Z7521,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4792 u76 76) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1827,Z5630,Z1827,Z1827⟩,⟨Z2729,Z6584,Z2729,Z2729⟩,⟨Z3647,(R Z7743 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z1083,(R (R Z5102 u20 20) u84 84),Z1083,Z1083⟩,⟨Z1966,Z5958,Z1966,Z1966⟩,⟨(R u57 Z2933 57),Z6831,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1137 7),(R (R Z5130 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R Z6004 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),(R Z6874 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z263,Z4226,Z263,Z263⟩,⟨Z1427,Z5285,Z1427,Z1427⟩,⟨Z2258,Z6232,Z2258,Z2258⟩,⟨(R u126 Z3302 126),(R Z7163 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4584,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),Z5466,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z6472 u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,(R Z7594 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4877 u76 76) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1870 u108 108),Z5703,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2780 62),(R (R Z6638 u99 99) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3733,Z7810,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4042 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 Z1191 56),(R (R Z5152 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2077 u120 120),Z6046,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3022 57),Z6896,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4308 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1497 u85 85),(R (R Z5346 u90 90) u114 114),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2332,Z6292,Z2332,Z2332⟩,⟨Z3337,(R (R Z7274 u99 99) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4688 u114 114),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1736,Z5513,Z1736,Z1736⟩,⟨Z2633,Z6513,Z2633,Z2633⟩,⟨Z3566,(R (R Z7646 u28 28) u85 85),Z3566,Z3566⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5065 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1911,Z5766,Z1911,Z1911⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6680,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4149 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1274 121),(R (R Z5188 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6092,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3115,(R (R Z6972 u28 28) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4390,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1574,(R Z5377 u90 90),Z1574,Z1574⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6398,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3384,Z7496,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1789 u43 43),Z5593,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2672 56),(R Z6552 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3615,Z7722,Z3615,Z3615⟩⟩,⟨⟨Z1028,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1028,Z1028⟩,⟨(R Z1949 u46 46),Z5848,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2884 56),(R Z6744 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3830⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4182 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1370,Z5237,Z1370,Z1370⟩,⟨(R Z2186 u108 108),Z6152,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3202 126),(R Z7043 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4506,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u80 Z1635 80),Z5420,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6430,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3434,(R Z7529 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z722 7),(R Z4811 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,(R Z5638 u114 114),Z1831,Z1831⟩,⟨(R Z2740 u61 61),Z6596,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3663,(R (R Z7752 u28 28) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R Z1100 u30 30),(R (R Z5108 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1975,Z5966,Z1975,Z1975⟩,⟨(R u57 Z2940 57),(R Z6835 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1115,(R (R Z5115 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u7 Z1986 7),Z5980,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6843 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4195,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1377,(R Z5252 u114 114),Z1377,Z1377⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z6184,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨(R u126 Z3207 126),Z7122,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4531 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1641,Z5435,Z1641,Z1641⟩,⟨(R u80 Z2489 80),Z6442,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3447,Z7559,Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z4836 u76 76),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1837,Z5665,Z1837,Z1837⟩,⟨Z2748,Z6612,Z2748,Z2748⟩,⟨Z3689,(R (R Z7764 u28 28) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3990 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1146 7),(R (R Z5136 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2042 56),(R Z6014 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2964 121),Z6884,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4246,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5293,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2264 u43 43),Z6252,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3318,Z7210,Z3318,Z3318⟩⟩,⟨⟨(R Z462 u14 14),Z4644,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1695 65),(R Z5482 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,(R Z6488 u85 85),Z2576,Z2576⟩,⟨Z3528,(R Z7612 u99 99),Z3528,Z3528⟩⟩,⟨⟨Z882,(R (R Z4889 u76 76) u114 114),Z882,Z882⟩,⟨Z1885,(R Z5726 u114 114),Z1885,Z1885⟩,⟨(R u62 Z2789 62),(R Z6650 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3750,(R (R Z7823 u99 99) u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1222,(R (R Z5168 u20 20) u84 84),Z1222,Z1222⟩,⟨(R Z2082 u120 120),Z6060,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6905 u85 85),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4340,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5353 u90 90),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2345,Z6360,Z2345,Z2345⟩,⟨Z3353,(R Z7310 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1753,(R Z5526 u114 114),Z1753,Z1753⟩,⟨Z2657,Z6524,Z2657,Z2657⟩,⟨Z3575,(R (R Z7690 u28 28) u99 99),Z3575,Z3575⟩⟩,⟨⟨Z954,(R (R Z5071 u20 20) u84 84),Z954,Z954⟩,⟨Z1921,(R Z5777 u114 114),Z1921,Z1921⟩,⟨Z2863,(R Z6698 u108 108),Z2863,Z2863⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4162 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1282 u90 90),(R (R Z5202 u90 90) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2145,Z6118,Z2145,Z2145⟩,⟨(R Z3123 u108 108),(R Z6985 u99 99),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z340 7),Z4405,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1600 u79 79),(R Z5395 u90 90),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u63 Z2411 63),Z6408,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3412,Z7513,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z683 78),(R Z4776 u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1820,Z5604,Z1820,Z1820⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6566 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3620,(R Z7729 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z1046,(R (R Z5091 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1954,(R Z5926 u99 99),Z1954,Z1954⟩,⟨(R u56 Z2894 56),(R Z6760 u108 108),(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1125 u85 85),(R (R Z5120 u20 20) u84 84),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u7 Z1993 7),(R Z5990 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R Z6856 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4202,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1386,Z5264,Z1386,Z1386⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z6200,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨(R u63 Z3229 63),(R (R Z7133 u28 28) u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4562,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u80 Z1651 80),Z5450,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2501 u108 108),(R (R Z6454 u28 28) u85 85),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3495,Z7585,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z817 1),(R Z4847 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1860,(R Z5681 u114 114),Z1860,Z1860⟩,⟨(R Z2767 u85 85),Z6622,(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨Z3708,(R Z7787 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4008 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5142 u20 20) u84 84) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,Z6022,Z2057,Z2057⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6889 u85 85),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4256 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5301 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,Z6264,Z2310,Z2310⟩,⟨Z3322,Z7243,Z3322,Z3322⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4659,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1712,Z5490,Z1712,Z1712⟩,⟨Z2586,Z6500,Z2586,Z2586⟩,⟨Z3534,Z7621,Z3534,Z3534⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1895,(R Z5738 u114 114),Z1895,Z1895⟩,⟨(R u126 Z2807 126),(R Z6658 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3758,(R (R Z7828 u99 99) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4136 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5174 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),(R Z6074 u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6947 u85 85),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4348 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1553,(R Z5366 u90 90),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z6370,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,(R Z7349 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1761 u114 114),Z5543,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2663 u99 99),(R Z6534 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3593,(R Z7705 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1925,(R Z5824 u114 114),Z1925,Z1925⟩,⟨(R Z2874 u120 120),Z6710,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4167 u20 20) u84 84) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5214,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2160,(R Z6130 u28 28),Z2160,Z2160⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z6997 u28 28) u108 108),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4427,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5401 u90 90),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u107 Z2428 107),Z6416,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3422,(R Z7518 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z4782 u76 76),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1824,Z5613,Z1824,Z1824⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6576 u99 99),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3642,(R Z7738 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z1077,(R (R Z5097 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1961,Z5950,Z1961,Z1961⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6811 u99 99),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1129,(R (R Z5125 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z5998,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),(R Z6864 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4216,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1391,(R Z5271 u114 114),Z1391,Z1391⟩,⟨Z2255,Z6216,Z2255,Z2255⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7154 u99 99) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4575,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1663 1),Z5460,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),(R Z6464 u85 85),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4862 u76 76) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1867 u99 99),Z5691,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2772,(R Z6632 u99 99),Z2772,Z2772⟩,⟨Z3715,(R Z7801 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4024 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),(R (R Z5149 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,Z6030,Z2069,Z2069⟩,⟨Z3018,Z6893,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),(R Z4271 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1485,(R Z5325 u90 90),Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u61 61),Z6276,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3328,(R (R Z7253 u28 28) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z517 u43 43),(R Z4676 u114 114),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1729,(R Z5497 u114 114),Z1729,Z1729⟩,⟨Z2623,(R Z6508 u99 99),Z2623,Z2623⟩,⟨Z3550,(R (R Z7633 u28 28) u85 85),Z3550,Z3550⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5061 u20 20) u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1900,Z5748,Z1900,Z1900⟩,⟨(R u56 Z2826 56),Z6670,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3763,(R Z7845 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4144 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5181 u20 20) u84 84) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z6082,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6964 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4371,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u63 Z1560 63),(R Z5374 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2388 126),Z6384,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3378,(R Z7388 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z625,(R (R (R Z4761 u20 20) u76 76) u84 84),Z625,Z625⟩,⟨Z1771,Z5577,Z1771,Z1771⟩,⟨(R u56 Z2667 56),(R (R Z6544 u28 28) u99 99),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3610,(R (R Z7714 u99 99) u108 108),Z3610,Z3610⟩⟩,⟨⟨Z969,(R (R (R Z5081 u20 20) u84 84) u90 90),Z969,Z969⟩,⟨Z1937,(R Z5838 u114 114),Z1937,Z1937⟩,⟨(R u56 Z2879 56),Z6740,(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3827⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4172 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1364 u28 28),Z5227,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2180,(R Z6144 u99 99),Z2180,Z2180⟩,⟨(R u126 Z3199 126),(R (R Z7018 u99 99) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4447 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5410 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6424 u99 99),Z2454,Z2454⟩,⟨Z3428,(R Z7525 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4795 u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,(R Z5632 u114 114),Z1828,Z1828⟩,⟨Z2731,(R Z6588 u108 108),Z2731,Z2731⟩,⟨Z3649,(R (R Z7744 u28 28) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z1088,(R (R Z5103 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1972,Z5960,Z1972,Z1972⟩,⟨(R u57 Z2935 57),(R Z6832 u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),(R (R Z5131 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6006,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),Z6875,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z266,Z4227,Z266,Z266⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5286 u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2259,Z6240,Z2259,Z2259⟩,⟨(R u126 Z3303 126),Z7164,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z436,Z4623,Z436,Z436⟩,⟨(R u1 Z1674 1),(R Z5467 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),(R Z6476 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,(R Z7595 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),(R Z4879 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5710,Z1871,Z1871⟩,⟨(R u62 Z2781 62),(R (R Z6640 u99 99) u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3735,(R Z7812 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4121 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u56 Z1197 56),(R (R Z5153 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2078,Z6048,Z2078,Z2078⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6897 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4314,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1498 u85 85),(R Z5347 u90 90),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2336,Z6350,Z2336,Z2336⟩,⟨Z3339,(R Z7275 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z548,Z4702,Z548,Z548⟩,⟨Z1740,(R Z5515 u114 114),Z1740,Z1740⟩,⟨Z2635,Z6514,Z2635,Z2635⟩,⟨Z3568,(R (R (R Z7648 u28 28) u85 85) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5066 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1914,(R Z5768 u114 114),Z1914,Z1914⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6682,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4151 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1276 121),(R Z5195 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6094,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3118 u108 108),(R Z6973 u85 85),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z334,Z4391,Z334,Z334⟩,⟨Z1580,(R Z5380 u90 90),Z1580,Z1580⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6400,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3385,(R (R Z7502 u28 28) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1790 u43 43),Z5594,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2677 56),(R (R Z6554 u28 28) u108 108),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3616,(R Z7723 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z1032,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1032,Z1032⟩,⟨(R Z1950 u46 46),(R Z5853 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2885 56),(R Z6754 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3832⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4183 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1372,Z5239,Z1372,Z1372⟩,⟨Z2187,Z6162,Z2187,Z2187⟩,⟨(R u126 Z3203 126),Z7090,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4516,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1637,Z5423,Z1637,Z1637⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6432,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3441,Z7541,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4820 u76 76) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,(R Z5639 u114 114),Z1833,Z1833⟩,⟨(R Z2741 u61 61),Z6600,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3665,(R (R Z7753 u28 28) u99 99),Z3665,Z3665⟩⟩,⟨⟨(R Z1101 u30 30),(R (R (R Z5109 u20 20) u84 84) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1976,Z5968,Z1976,Z1976⟩,⟨(R u57 Z2941 57),Z6836,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1118,(R (R Z5116 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z5984 u85 85),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4196,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1379,Z5260,Z1379,Z1379⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z6188 u85 85),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨(R u126 Z3208 126),Z7123,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4532 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u80 Z1642 80),(R Z5437 u114 114),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2490 80),Z6448,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3488,(R (R Z7568 u28 28) u85 85),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R Z4839 u76 76),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1838,(R Z5666 u114 114),Z1838,Z1838⟩,⟨Z2751,(R Z6614 u108 108),Z2751,Z2751⟩,⟨Z3691,(R (R Z7765 u28 28) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3992 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1148 7),(R (R Z5138 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2044 56),(R Z6016 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2965,Z6885,Z2965,Z2965⟩⟩,⟨⟨Z289,Z4248,Z289,Z289⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5294,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2266 u43 43),(R Z6254 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z464,(R Z4650 u114 114),Z464,Z464⟩,⟨(R u65 Z1703 65),Z5484,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,(R Z6492 u85 85),Z2581,Z2581⟩,⟨Z3530,(R Z7613 u99 99),Z3530,Z3530⟩⟩,⟨⟨Z884,(R (R Z4890 u76 76) u114 114),Z884,Z884⟩,⟨Z1888,Z5730,Z1888,Z1888⟩,⟨(R u62 Z2790 62),(R Z6652 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3752,(R Z7824 u99 99),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1229 u84 84),(R (R Z5170 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,(R Z6062 u28 28),Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z6910 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4342,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 Z1541 126),(R Z5356 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2346,(R Z6362 u28 28),Z2346,Z2346⟩,⟨Z3355,(R Z7322 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z599,(R (R (R Z4753 u20 20) u76 76) u84 84),Z599,Z599⟩,⟨Z1756,Z5527,Z1756,Z1756⟩,⟨(R Z2660 u99 99),Z6526,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3579,(R Z7691 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z956,(R (R (R Z5073 u20 20) u84 84) u90 90),Z956,Z956⟩,⟨Z1922,Z5784,Z1922,Z1922⟩,⟨Z2864,(R Z6700 u108 108),Z2864,Z2864⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4163 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5203 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2151,(R Z6124 u85 85),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6989,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4407,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5397 u90 90) u114 114),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u63 Z2415 63),(R Z6409 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3413,(R Z7515 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4777 u76 76),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6568 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3632,(R (R Z7734 u28 28) u99 99),Z3632,Z3632⟩⟩,⟨⟨Z1047,(R (R Z5092 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1955,Z5930,Z1955,Z1955⟩,⟨(R u56 Z2897 56),Z6768,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1126 u85 85),(R (R (R Z5121 u20 20) u84 84) u114 114),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u7 Z1995 7),(R Z5992 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),Z6858,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4203,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6208 u99 99),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u63 Z3230 63),Z7147,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4563,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u80 Z1652 80),Z5452,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2507,(R (R Z6456 u28 28) u85 85),Z2507,Z2507⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4853 u76 76) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1863,Z5682,Z1863,Z1863⟩,⟨(R Z2769 u85 85),Z6626,(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z3710,(R Z7798 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4010 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1165 71),(R (R Z5143 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z6024,Z2058,Z2058⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6890,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z296,(R Z4260 u90 90),Z296,Z296⟩,⟨(R (R Z1470 u30 30) u61 61),Z5308,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2313,(R Z6268 u99 99),Z2313,Z2313⟩,⟨Z3323,(R Z7244 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z493,Z4660,Z493,Z493⟩,⟨Z1723,Z5492,Z1723,Z1723⟩,⟨Z2613,Z6502,Z2613,Z2613⟩,⟨Z3545,Z7622,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5058 u20 20) u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1897,(R Z5739 u114 114),Z1897,Z1897⟩,⟨(R u126 Z2818 126),(R Z6660 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3759,Z7842,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4138 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5176 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6076 u99 99),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3071,(R Z6949 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),Z4355,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1554,(R (R Z5367 u90 90) u114 114),Z1554,Z1554⟩,⟨(R u126 Z2382 126),(R Z6374 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,(R Z7356 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1762 u114 114),Z5561,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2664 u99 99),(R Z6536 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3594,Z7707,Z3594,Z3594⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,(R Z5826 u114 114),Z1928,Z1928⟩,⟨(R (R Z2875 u120 120) u127 127),Z6713,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4168 u20 20) u84 84) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1341,Z5218,Z1341,Z1341⟩,⟨(R Z2161 u46 46),(R Z6132 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3195 126),Z7011,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4439,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1606,(R (R Z5403 u90 90) u114 114),Z1606,Z1606⟩,⟨(R u107 Z2432 107),Z6418,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3424,Z7519,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R (R Z4787 u76 76) u90 90),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1825,(R Z5626 u114 114),Z1825,Z1825⟩,⟨Z2719,Z6580,Z2719,Z2719⟩,⟨Z3644,(R Z7740 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z1079,(R (R Z5098 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1962,Z5954,Z1962,Z1962⟩,⟨(R (R u56 Z2903 56) u64 64),Z6813,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3966,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1132 7),(R (R Z5127 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z6000,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),(R (R Z6865 u99 99) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4223,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1392,Z5273,Z1392,Z1392⟩,⟨Z2256,Z6224,Z2256,Z2256⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7155 u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4581,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1666 1),Z5462,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R (R Z6466 u85 85) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),(R Z4866 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5696 u114 114),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6634 u99 99),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3729,(R Z7804 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4028 u76 76) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1177 u85 85),(R (R Z5150 u20 20) u84 84),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2071,Z6032,Z2071,Z2071⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6894 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4288 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1495 u85 85),(R Z5340 u90 90),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6280 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3333,(R Z7265 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R Z519 u43 43),(R Z4679 u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1734,Z5499,Z1734,Z1734⟩,⟨Z2629,Z6510,Z2629,Z2629⟩,⟨Z3563,(R Z7634 u85 85),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5062 u20 20) u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1903,Z5761,Z1903,Z1903⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6672,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3775,(R Z7851 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4145 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1244 57),(R (R Z5183 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6084,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6966,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4379,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u63 Z1563 63),(R Z5375 u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6386 u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3380,(R Z7491 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1787 u43 43),Z5590,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2668,(R Z6548 u28 28),Z2668,Z2668⟩,⟨Z3613,(R Z7715 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z1025,(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),Z1025,Z1025⟩,⟨Z1943,(R Z5839 u114 114),Z1943,Z1943⟩,⟨(R u56 Z2881 56),(R Z6741 u99 99),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3828⟩⟩,⟨⟨⟨Z163,(R (R Z4174 u20 20) u84 84),Z163,Z163⟩,⟨(R Z1365 u28 28),Z5231,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2183 u108 108),Z6148,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3200 126),(R Z7019 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4455,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1633,(R Z5413 u90 90),Z1633,Z1633⟩,⟨Z2459,Z6426,Z2459,Z2459⟩,⟨Z3430,(R Z7526 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R Z4805 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1829,Z5634,Z1829,Z1829⟩,⟨Z2735,Z6592,Z2735,Z2735⟩,⟨Z3651,(R (R Z7749 u28 28) u99 99),Z3651,Z3651⟩⟩,⟨⟨Z1095,(R (R Z5105 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1973,Z5962,Z1973,Z1973⟩,⟨(R u57 Z2936 57),Z6833,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5132 u20 20) u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6008,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6876,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4228,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5288,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2260,Z6244,Z2260,Z2260⟩,⟨(R u126 Z3306 126),Z7166,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,Z4624,Z440,Z440⟩,⟨(R u1 Z1675 1),Z5469,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2550 121),(R (R Z6480 u85 85) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3521,(R Z7596 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z859 u85 85),(R Z4881 u76 76),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1873,(R Z5711 u114 114),Z1873,Z1873⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6642 u99 99),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3737,(R Z7814 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4122 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 Z1202 56),(R (R Z5155 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2079 u120 120),Z6052,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6898,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z311 7),Z4316,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1499 u85 85),(R Z5348 u90 90),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2339,(R Z6354 u85 85),Z2339,Z2339⟩,⟨Z3341,(R Z7283 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z550,Z4704,Z550,Z550⟩,⟨Z1743,Z5517,Z1743,Z1743⟩,⟨Z2643,Z6516,Z2643,Z2643⟩,⟨Z3569,(R Z7677 u85 85),Z3569,Z3569⟩⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5067 u20 20) u84 84) u114 114),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1918,Z5772,Z1918,Z1918⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6686,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4152 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1277 121),(R Z5197 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6098,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3119,(R Z6976 u85 85),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z335 7),Z4392,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1581,(R Z5390 u90 90),Z1581,Z1581⟩,⟨Z2401,(R Z6402 u85 85),Z2401,Z2401⟩,⟨Z3386,(R Z7503 u85 85),Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4771 u76 76),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R Z1791 u43 43),Z5596,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2678 56),(R Z6558 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3617,Z7725,Z3617,Z3617⟩⟩,⟨⟨Z1038,(R (R Z5088 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1951,(R Z5855 u114 114),Z1951,Z1951⟩,⟨(R u56 Z2888 56),Z6756,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4184 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1373,Z5243,Z1373,Z1373⟩,⟨(R Z2188 u108 108),Z6164,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3204 126),(R Z7097 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z387,Z4523,Z387,Z387⟩,⟨(R u80 Z1638 80),Z5427,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6434 u108 108),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3443,(R Z7547 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R Z4830 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1834,Z5643,Z1834,Z1834⟩,⟨(R Z2743 u61 61),(R Z6602 u99 99),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3671,(R (R Z7755 u28 28) u108 108),Z3671,Z3671⟩⟩,⟨⟨(R Z1102 u30 30),(R (R Z5110 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1977,Z5974,Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z6839 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1123 u85 85),(R (R Z5117 u20 20) u84 84),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u7 Z1990 7),Z5986,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),(R Z6846 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z194,Z4197,Z194,Z194⟩,⟨Z1381,Z5261,Z1381,Z1381⟩,⟨(R (R u107 Z2238 107) u108 108),Z6192,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 Z3209 126),(R Z7124 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4539,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u80 Z1646 80),Z5441,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2495 80),(R Z6450 u85 85),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3489,(R Z7578 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z811,(R Z4842 u76 76),Z811,Z811⟩,⟨Z1856,Z5670,Z1856,Z1856⟩,⟨Z2757,(R Z6616 u108 108),Z2757,Z2757⟩,⟨Z3696,(R Z7768 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3996 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1149 7),(R (R Z5140 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2047 56),Z6018,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6887,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4254 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1447,Z5296,Z1447,Z1447⟩,⟨Z2295,(R Z6256 u28 28),Z2295,Z2295⟩,⟨Z3320,Z7222,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z473 78),(R Z4651 u114 114),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u65 Z1704 65),Z5486,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,(R Z6493 u28 28),Z2582,Z2582⟩,⟨Z3531,(R (R Z7614 u99 99) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4892 u76 76) u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1893,(R Z5732 u114 114),Z1893,Z1893⟩,⟨(R u62 Z2792 62),Z6654,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3754,(R Z7825 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5172 u20 20) u84 84) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R Z6064 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6920 u85 85),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4343,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5357 u90 90) u114 114),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2347,(R Z6364 u28 28),Z2347,Z2347⟩,⟨Z3357,(R Z7338 u85 85),Z3357,Z3357⟩⟩,⟨⟨Z615,(R (R (R Z4754 u20 20) u76 76) u84 84),Z615,Z615⟩,⟨(R Z1759 u114 114),Z5530,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2661,Z6530,Z2661,Z2661⟩,⟨Z3589,(R Z7692 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z958,(R (R (R Z5074 u20 20) u84 84) u90 90),Z958,Z958⟩,⟨Z1923,Z5818,Z1923,Z1923⟩,⟨(R (R Z2872 u120 120) u127 127),Z6702,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4164 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5206 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2157 u46 46),Z6126,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4408,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5398 u90 90),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u63 Z2417 63),(R Z6410 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3415,Z7516,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z4778 u76 76) u114 114),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1822,Z5609,Z1822,Z1822⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6572,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3633,(R Z7735 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z1049,(R (R Z5095 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1956,Z5934,Z1956,Z1956⟩,⟨(R (R u56 Z2899 56) u64 64),Z6795,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1127 u85 85),(R (R Z5122 u20 20) u84 84),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u7 Z1996 7),Z5994,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),(R Z6859 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4211,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1389,Z5269,Z1389,Z1389⟩,⟨Z2253,Z6212,Z2253,Z2253⟩,⟨(R u63 Z3231 63),(R Z7148 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4564,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1654,Z5457,Z1654,Z1654⟩,⟨(R u57 Z2509 57),(R Z6460 u85 85),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,(R Z7589 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z828 1),(R Z4857 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5685,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2770 u85 85),Z6628,(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z3712,(R (R Z7799 u99 99) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4012 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),(R (R Z5144 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,Z6026,Z2061,Z2061⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4263 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5320 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6269,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3324,(R Z7248 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z514,Z4666,Z514,Z514⟩,⟨Z1724,(R Z5494 u114 114),Z1724,Z1724⟩,⟨Z2619,Z6504,Z2619,Z2619⟩,⟨Z3546,(R Z7623 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5059 u20 20) u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1898,(R Z5741 u114 114),Z1898,Z1898⟩,⟨(R (R Z2821 u114 114) u120 120),Z6664,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,⟨Z3760,(R Z7843 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4139 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1235,(R (R (R Z5178 u20 20) u84 84) u114 114),Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z6078,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3092 u64 64),Z6950,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4362,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1556,(R Z5369 u90 90),Z1556,Z1556⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6378,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3375,(R Z7357 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4758 u20 20) u76 76) u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1763 u114 114),Z5562,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2665 u99 99),(R Z6538 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3595,(R Z7708 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5078 u20 20) u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,Z5828,Z1931,Z1931⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6719 u85 85),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4170 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1358,Z5220,Z1358,Z1358⟩,⟨(R Z2162 u46 46),Z6136,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3197 126),(R Z7016 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4443,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5404 u90 90) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),Z6420,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3425,Z7520,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4789 u76 76) u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1826,Z5628,Z1826,Z1826⟩,⟨Z2723,Z6582,Z2723,Z2723⟩,⟨Z3645,(R (R Z7741 u28 28) u99 99),Z3645,Z3645⟩⟩,⟨⟨Z1082,(R (R Z5100 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1963,Z5956,Z1963,Z1963⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6814 u108 108),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3977 u20 20) u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1135 7),(R (R Z5128 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R Z6002 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),(R Z6867 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,Z4224,Z247,Z247⟩,⟨Z1393,Z5275,Z1393,Z1393⟩,⟨Z2257,Z6226,Z2257,Z2257⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7158,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4582,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1668 1),Z5465,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2544 121),(R (R Z6468 u85 85) u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3506,(R (R Z7593 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z847 65),(R Z4876 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5698,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 Z2777 62),(R Z6636 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3732,(R Z7808 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z35,(R Z4030 u76 76),Z35,Z35⟩,⟨Z1182,(R (R (R Z5151 u20 20) u84 84) u114 114),Z1182,Z1182⟩,⟨Z2074,Z6040,Z2074,Z2074⟩,⟨(R u57 Z3020 57),Z6895,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4306 u90 90),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1496,(R Z5344 u90 90),Z1496,Z1496⟩,⟨Z2323,Z6284,Z2323,Z2323⟩,⟨Z3335,(R Z7273 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u107 Z535 107),(R Z4680 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1735,Z5504,Z1735,Z1735⟩,⟨Z2632,Z6512,Z2632,Z2632⟩,⟨Z3564,(R (R Z7636 u85 85) u99 99),Z3564,Z3564⟩⟩,⟨⟨Z917,(R (R Z5063 u20 20) u84 84),Z917,Z917⟩,⟨Z1905,(R Z5762 u114 114),Z1905,Z1905⟩,⟨(R u56 Z2828 56),(R Z6674 u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4147 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1248 57),(R (R Z5185 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6088 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3106,(R Z6971 u85 85),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z332 71),Z4384,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u63 Z1566 63),(R (R Z5376 u90 90) u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2391 126),Z6394,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,(R Z7494 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1788,(R Z5592 u114 114),Z1788,Z1788⟩,⟨(R u56 Z2671 56),(R Z6550 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3614,(R Z7719 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z1027,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1027,Z1027⟩,⟨(R Z1948 u46 46),(R Z5841 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2882 56),Z6743,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3829⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4176 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1369,Z5235,Z1369,Z1369⟩,⟨(R Z2185 u108 108),Z6149,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3201 126),Z7029,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4471,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1634,Z5419,Z1634,Z1634⟩,⟨(R (R Z2475 u46 46) u64 64),Z6428,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3433,(R (R Z7527 u28 28) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z720 7),(R Z4809 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1830,Z5636,Z1830,Z1830⟩,⟨Z2738,Z6594,Z2738,Z2738⟩,⟨Z3661,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R Z1098 u30 30),(R (R Z5107 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1974,Z5964,Z1974,Z1974⟩,⟨(R u57 Z2939 57),Z6834,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3984 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),(R (R Z5133 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z6010,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6877,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4231 u114 114),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5290,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2261,(R Z6245 u85 85),Z2261,Z2261⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7168 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z450,Z4635,Z450,Z450⟩,⟨(R u65 Z1692 65),Z5471,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z6484 u85 85),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,Z7607,Z3524,Z3524⟩⟩,⟨⟨Z864,(R (R Z4883 u76 76) u114 114),Z864,Z864⟩,⟨Z1876,Z5715,Z1876,Z1876⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6644 u99 99),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3738,(R Z7821 u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4123 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1203 u20 20),(R (R (R Z5166 u20 20) u84 84) u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2080 u120 120),(R Z6056 u85 85),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3033 57),Z6899,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4327,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u126 Z1530 126),(R Z5350 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2342,(R Z6356 u85 85),Z2342,Z2342⟩,⟨Z3351,Z7284,Z3351,Z3351⟩⟩,⟨⟨Z555,Z4716,Z555,Z555⟩,⟨Z1749,Z5519,Z1749,Z1749⟩,⟨Z2646,(R Z6518 u108 108),Z2646,Z2646⟩,⟨Z3570,(R (R Z7678 u85 85) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5068 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1919,(R Z5774 u114 114),Z1919,Z1919⟩,⟨(R u63 Z2836 63),Z6688,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4159 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1279 121),(R Z5198 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6100,Z2136,Z2136⟩,⟨(R Z3120 u108 108),(R Z6982 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z337 7),Z4396,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1584,(R (R Z5391 u90 90) u114 114),Z1584,Z1584⟩,⟨(R u63 Z2404 63),(R Z6404 u85 85),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3388,(R (R Z7505 u85 85) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z4772 u76 76),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1818,Z5600,Z1818,Z1818⟩,⟨(R u56 Z2683 56),(R Z6560 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3618,(R Z7727 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z1041,(R (R Z5089 u20 20) u84 84),Z1041,Z1041⟩,⟨Z1952,(R Z5858 u114 114),Z1952,Z1952⟩,⟨(R u56 Z2890 56),(R Z6757 u99 99),(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z3835⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4191 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1375,Z5245,Z1375,Z1375⟩,⟨(R u107 Z2228 107),Z6168,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3205 126),Z7102,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4527,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1639,Z5429,Z1639,Z1639⟩,⟨Z2482,(R Z6436 u108 108),Z2482,Z2482⟩,⟨Z3445,(R (R Z7548 u99 99) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R Z4832 u76 76) u114 114),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1835,Z5648,Z1835,Z1835⟩,⟨(R Z2744 u61 61),(R Z6604 u99 99),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3675,(R (R Z7759 u28 28) u108 108),Z3675,Z3675⟩⟩,⟨⟨Z1113,(R (R Z5111 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u7 Z1981 7),Z5976,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R Z6840 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33489 ok33489)
