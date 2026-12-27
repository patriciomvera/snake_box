import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s18954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123151745450008) (lf 57349) (lf 57349)) (node (lf 7046832165) (lf 1117004865827684428) (lf 7046832165) (lf 7046832165)) (node (lf 48934106505241) (lf 1044957171689521246) (lf 48934106505241) (lf 48934106505241)) (lf 3408153)) (node (node (lf 81000834017453136196747268) (lf 1116978477548617756) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 7010483400919983849484) (lf 1466419) (lf 1466419)) (lf 15101264032) (lf 3244363)) (node (node (lf 10000416900) (lf 109956934729780) (lf 10000416900) (lf 10000416900)) (node (lf 5570617411) (lf 8560181044298291658772) (lf 5570617411) (lf 5570617411)) (lf 109412288176133265261609002) (lf 3416479)) (node (node (lf 12819095707) (lf 17046683732) (lf 12819095707) (lf 12819095707)) (node (lf 981897982156300426) (lf 891813892295540772) (lf 981897982156300426) (lf 981897982156300426)) (lf 7986798679) (lf 1117004865827602439))) (node (node (node (lf 1204363) (lf 1144037459110920216) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1144037459110920278) (lf 26941055082509) (lf 26941055082509)) (lf 16644776136) (lf 3277089)) (node (node (lf 81605370723245044590002182) (lf 1144008871808237612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1531963) (lf 999900281742016524) (lf 1531963) (lf 1531963)) (lf 1044961022799544484) (lf 3227993)) (node (node (lf 48930482233367) (lf 1026943867054456884) (lf 48930482233367) (lf 48930482233367)) (node (lf 112713432342723) (lf 7969786155846221561878) (lf 112713432342723) (lf 112713432342723)) (lf 8523735143) (lf 85765396856843)) (node (node (lf 123705863954589) (lf 139653010145376) (lf 123705863954589) (lf 123705863954589)) (node (lf 778319) (lf 882806693175001126) (lf 778319) (lf 778319)) (lf 1007707) (lf 981870486713761816))) (node (node (node (lf 1613957) (lf 105563585773596) (lf 1613957) (lf 1613957)) (node (lf 4228259887) (lf 101166210785318) (lf 4228259887) (lf 4228259887)) (lf 69825498701915) (lf 3391797)) (node (node (lf 270353) (lf 900814489246040108) (lf 270353) (lf 270353)) (node (lf 1564735) (lf 7305604288900155785236) (lf 1564735) (lf 1564735)) (lf 128108608413863) (lf 3539297)) (node (node (lf 1286173) (lf 109964048269376) (lf 1286173) (lf 1286173)) (node (lf 1035941177416278210) (lf 6272640667264605274138) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 909361) (lf 1144008871808172043)) (node (node (lf 11208532131) (lf 1116994970223034426) (lf 11208532131) (lf 11208532131)) (node (lf 794701) (lf 909828291610361904) (lf 794701) (lf 794701)) (lf 3162371) (lf 125351036878872))) (node (node (node (lf 1138699) (lf 9371810766343270563868) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 8191020978444014092300) (lf 16040452263) (lf 16040452263)) (lf 1008928926708908190) (lf 3506497)) (node (node (lf 10403111059) (lf 13690830900) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 7231871355800711905300) (lf 1581121) (lf 1581121)) (lf 8121032805) (lf 3408241)) (node (node (lf 1302559) (lf 13422641224) (lf 1302559) (lf 1302559)) (node (lf 14564270279) (lf 891813892027105312) (lf 14564270279) (lf 14564270279)) (lf 2023635) (lf 16643981323)) (node (node (lf 94569074278532) (lf 9371981922920320254016) (lf 94569074278532) (lf 94569074278532)) (node (lf 12544308434414017740820) (lf 891817192172601406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211535) (lf 900825483422728216)))) (node (node (node (node (lf 155655) (lf 136347495596056) (lf 155655) (lf 155655)) (node (lf 58827831877675) (lf 9371981929517390020684) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287332377) (lf 8560181067388035842110) (lf 53332287332377) (lf 53332287332377)) (lf 3195163)) (node (node (lf 6346382602072256233604) (lf 8486511165991677591580) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 828752500785184780) (lf 12550824099) (lf 12550824099)) (lf 15504023779) (lf 3244369)) (node (node (lf 47830836387863) (lf 125351037141044) (lf 47830836387863) (lf 47830836387863)) (node (lf 14161600707) (lf 8781623037976501747732) (lf 14161600707) (lf 14161600707)) (lf 7315742821) (lf 3539325)) (node (node (lf 14966841503) (lf 15435874390) (lf 14966841503) (lf 14966841503)) (node (lf 5167996941) (lf 1071957877390688292) (lf 5167996941) (lf 5167996941)) (lf 2039929) (lf 139646433132555))) (node (node (node (lf 1597603) (lf 8412490002516081475612) (lf 1597603) (lf 1597603)) (node (lf 11068262641749675245580) (lf 8412724223781565628506) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 12765696389844703002698) (lf 3309863)) (node (node (lf 1695889) (lf 119858310889516) (lf 1695889) (lf 1695889)) (node (lf 11585104749883086422042) (lf 7305793435686459179020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 61029942616135) (lf 3440987)) (node (node (lf 50031738724379) (lf 1144040757645852724) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311429) (lf 1044936278686892054) (lf 125907840311429) (lf 125907840311429)) (lf 61030076833839) (lf 1008892084880637963)) (node (node (lf 123708011454609) (lf 139653278580836) (lf 123708011454609) (lf 123708011454609)) (node (lf 7449731147) (lf 999900283486847014) (lf 7449731147) (lf 7449731147)) (lf 2089087) (lf 1116978477548142616))) (node (node (node (lf 11074183301) (lf 119857237147676) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 5682263784414951669772) (lf 7449468971) (lf 7449468971)) (lf 105785658228184424664186958) (lf 3522869)) (node (node (lf 11879456909) (lf 1035922479141011500) (lf 11879456909) (lf 11879456909)) (node (lf 11732417495893935505438) (lf 7010483405318030360596) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 9076870068535266394310) (lf 3457381)) (node (node (lf 18143888187405) (lf 119859653066816) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 7305676349792728727578) (lf 1646665) (lf 1646665)) (lf 974965) (lf 5637570571)) (node (node (lf 11476983971) (lf 8412616123096857378880) (lf 11476983971) (lf 11476983971)) (node (lf 5839167571) (lf 1071957878195994672) (lf 5839167571) (lf 5839167571)) (lf 3293443) (lf 13422362648))) (node (node (node (lf 614411) (lf 9150503880653881835548) (lf 614411) (lf 614411)) (node (lf 401455) (lf 828744804203675660) (lf 401455) (lf 401455)) (lf 1144036915530023070) (lf 3195205)) (node (node (lf 14161240211) (lf 15033172020) (lf 14161240211) (lf 14161240211)) (node (lf 175926222913568) (lf 828759098391920660) (lf 175926222913568) (lf 175926222913568)) (lf 991337) (lf 3359091)) (node (node (lf 6375612447) (lf 125358016593996) (lf 6375612447) (lf 6375612447)) (node (lf 15638012101) (lf 1044936279357980704) (lf 15638012101) (lf 15638012101)) (lf 1728691) (lf 102260353220619)) (node (node (lf 125355869642884) (lf 1026930672914825288) (lf 125355869642884) (lf 125355869642884)) (node (lf 48934106488855) (lf 891820490707484740) (lf 48934106488855) (lf 48934106488855)) (lf 3326223) (lf 1116998268757737496)))) (node (node (node (node (lf 286739) (lf 7114244120) (lf 286739) (lf 286739)) (node (lf 6862972516324592599178) (lf 136347495612500) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526963769369) (lf 8560289168072744091736) (lf 66526963769369) (lf 66526963769369)) (lf 3326235)) (node (node (lf 139275) (lf 9372062967922403770396) (lf 139275) (lf 139275)) (node (lf 1387172460461703188) (lf 7010528436916257636364) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1876069) (lf 3391829)) (node (node (lf 10256777031044682629126) (lf 119852807929908) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 8781388851895389683734) (lf 1613893) (lf 1613893)) (lf 893005) (lf 3441023)) (node (node (lf 53328528777241) (lf 123159932829786) (lf 53328528777241) (lf 53328528777241)) (node (lf 112713566560397) (lf 7305793448880598712356) (lf 112713566560397) (lf 112713566560397)) (lf 136904835801273) (lf 1117012562409111563))) (node (node (node (lf 2483134469) (lf 85767678754844) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 1035953265735155812) (lf 97318390292645) (lf 97318390292645)) (lf 122610245066907) (lf 3195179)) (node (node (lf 1695903) (lf 136350985551916) (lf 1695903) (lf 1695903)) (node (lf 855786745484361882) (lf 828744804740546580) (lf 855786745484361882) (lf 855786745484361882)) (lf 65428391780423) (lf 3211615)) (node (node (lf 120407060603027) (lf 12482936890) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 7969903249436533407766) (lf 1630279) (lf 1630279)) (lf 139654017630414) (lf 1144000075715018763)) (node (node (lf 8265006124671624773776) (lf 16643981418) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14966972619) (lf 8191327237512327004198) (lf 14966972619) (lf 14966972619)) (lf 14093884496544902398014) (lf 94563637493784))) (node (node (node (lf 581639) (lf 136349911810076) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 6272559594774731063308) (lf 11879702699) (lf 11879702699)) (lf 123710025195727) (lf 3473723)) (node (node (lf 1204243) (lf 1026915280154820652) (lf 1204243) (lf 1204243)) (node (lf 140200686117023) (lf 8560009907512451268628) (lf 140200686117023) (lf 140200686117023)) (lf 9076870068535266164902) (lf 3424615)) (node (node (lf 1279038238836817932) (lf 12885770304) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7047028807) (lf 828753601639006240) (lf 7047028807) (lf 7047028807)) (lf 974899) (lf 12482723851)) (node (node (lf 15235113123) (lf 1116998268757901376) (lf 15235113123) (lf 15235113123)) (node (lf 6107586579) (lf 8560172052492199690288) (lf 6107586579) (lf 6107586579)) (lf 3514795) (lf 14630469656))) (node (node (node (lf 1663115) (lf 1026906483659014172) (lf 1663115) (lf 1663115)) (node (lf 4362477613) (lf 7010456379322219577356) (lf 4362477613) (lf 4362477613)) (lf 6510338081) (lf 3162439)) (node (node (lf 46731190542357) (lf 16643981364) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691323553) (lf 891813891221798932) (lf 106115691323553) (lf 106115691323553)) (lf 136904835899593) (lf 3424633)) (node (node (lf 4228112407) (lf 139651667968076) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 828753601907441700) (lf 58829979623499) (lf 58829979623499)) (lf 958549) (lf 1144016568389681163)) (node (node (lf 11678310562) (lf 109958277021768) (lf 11678310562) (lf 11678310562)) (node (lf 1777753) (lf 972886383511928902) (lf 1777753) (lf 1777753)) (lf 3277077) (lf 109956934729752)))) (node (node (node (node (lf 1138821) (lf 1117012562409111576) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 1117015860944044116) (lf 1417261) (lf 1417261)) (lf 103972048137830297449857048) (lf 3522845)) (node (node (lf 385035) (lf 981879282806980652) (lf 385035) (lf 385035)) (node (lf 16644571321) (lf 855785093665898508) (lf 16644571321) (lf 16644571321)) (lf 107598678076773038304034852) (lf 3539285)) (node (node (lf 1294487) (lf 139646433148980) (lf 1294487) (lf 1294487)) (node (lf 55531042086981) (lf 7969741119849947774998) (lf 55531042086981) (lf 55531042086981)) (lf 7315497005) (lf 85763786211339)) (node (node (lf 87045020344130017658339344) (lf 136354072559706) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13758922892) (lf 8191327236412815376420) (lf 13758922892) (lf 13758922892)) (lf 1121531562716496056) (lf 1144050653250650123))) (node (node (node (lf 4630814725) (lf 1035913683047710748) (lf 4630814725) (lf 4630814725)) (node (lf 792728653582860428) (lf 1144039658134257764) (lf 792728653582860428) (lf 792728653582860428)) (lf 122060489179290) (lf 3440941)) (node (node (lf 2214731789) (lf 8412580083304722071596) (lf 2214731789) (lf 2214731789)) (node (lf 1581229) (lf 8559964871516177481748) (lf 1581229) (lf 1581229)) (lf 135805726957799) (lf 3342687)) (node (node (lf 6862900449933387776138) (lf 125356808634426) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98531217821735768226848774) (lf 7010483408616565243930) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1144045712428351662) (lf 94563637493771)) (node (node (lf 2617548835) (lf 9150449853951027707962) (lf 2617548835) (lf 2617548835)) (node (lf 16040845519) (lf 7305766430581369323562) (lf 16040845519) (lf 16040845519)) (lf 140204243271902) (lf 426008))) (node (node (node (lf 13422952580) (lf 8043645193033766928412) (lf 13422952580) (lf 13422952580)) (node (lf 11745452199) (lf 7231790286609372577804) (lf 11745452199) (lf 11745452199)) (lf 140202833862815) (lf 3309887)) (node (node (lf 10134659219) (lf 9372062976718496792620) (lf 10134659219) (lf 10134659219)) (node (lf 1144019871287689374) (lf 7305649324896429572116) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 7047274597) (lf 3457387)) (node (node (lf 10805813403) (lf 13422477384) (lf 10805813403) (lf 10805813403)) (node (lf 119310502125765) (lf 7305703374689027883040) (lf 119310502125765) (lf 119310502125765)) (lf 811059) (lf 14630469643)) (node (node (lf 55528894275619) (lf 8412724209487914467392) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734814781461) (lf 8191327243009885143088) (lf 46734814781461) (lf 46734814781461)) (lf 3244301) (lf 868376))) (node (node (node (lf 80999653353768227677749252) (lf 1144000075715477532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318457409680) (lf 7969687071156861091852) (lf 97318457409680) (lf 97318457409680)) (lf 15101313240) (lf 3293511)) (node (node (lf 83418980732527781374738436) (lf 981890277923356724) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1597507) (lf 8560145015501272629268) (lf 1597507) (lf 1597507)) (lf 136355080077512) (lf 3187075)) (node (node (lf 10805829783) (lf 15301640276) (lf 10805829783) (lf 10805829783)) (node (lf 120410416455883) (lf 828759099465662500) (lf 120410416455883) (lf 120410416455883)) (lf 8121147495) (lf 1008911876090232843)) (node (node (lf 126455515504802) (lf 1117004865827668044) (lf 126455515504802) (lf 126455515504802)) (node (lf 48934106603545) (lf 1071967774337515594) (lf 48934106603545) (lf 48934106603545)) (lf 3227927) (lf 1008918473160097816))))) (node (node (node (node (node (lf 155653) (lf 125351037141016) (lf 155653) (lf 155653)) (node (lf 162734700625956) (lf 8412724216084984234060) (lf 162734700625956) (lf 162734700625956)) (node (lf 66526426882073) (lf 1071978769453793374) (lf 66526426882073) (lf 66526426882073)) (lf 3424537)) (node (node (lf 112710479126669) (lf 8412697168098940895260) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959857203) (lf 7231844329804901122060) (lf 3959857203) (lf 3959857203)) (lf 6913040483) (lf 3342667)) (node (node (lf 85771907383428) (lf 112155958018100) (lf 85771907383428) (lf 85771907383428)) (node (lf 13356277955) (lf 7969903248337021779988) (lf 13356277955) (lf 13356277955)) (lf 109412288176133265261412394) (lf 3441021)) (node (node (lf 14966579355) (lf 14630469718) (lf 14966579355) (lf 14966579355)) (node (lf 981897982089117834) (lf 972878685588357156) (lf 981897982089117834) (lf 981897982089117834)) (lf 17114800375) (lf 5772050443))) (node (node (node (lf 1335435) (lf 774704901304713244) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 1035953265466703958) (lf 59926672416805) (lf 59926672416805)) (lf 1794139) (lf 3326241)) (node (node (lf 1187979) (lf 109962706092076) (lf 1187979) (lf 1187979)) (node (lf 34638576050203) (lf 1044936278015803404) (lf 34638576050203) (lf 34638576050203)) (lf 125909249589412) (lf 3342681)) (node (node (lf 48930482233365) (lf 1144037459110920244) (lf 48930482233365) (lf 48930482233365)) (node (lf 125907840311491) (lf 855785094336987158) (lf 125907840311491) (lf 125907840311491)) (lf 7449927727) (lf 10469212171)) (node (node (lf 123708011454623) (lf 126459138850916) (lf 123708011454623) (lf 123708011454623)) (node (lf 909391) (lf 891813892429758502) (lf 909391) (lf 909391)) (lf 1007675) (lf 1026906483658555416))) (node (node (node (lf 10000375941) (lf 109961632350236) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 101166210834470) (lf 7449485359) (lf 7449485359)) (lf 69825498701911) (lf 3424565)) (node (node (lf 401425) (lf 918828889097732140) (lf 401425) (lf 401425)) (node (lf 69823350956091) (lf 7969687075554907602964) (lf 69823350956091) (lf 69823350956091)) (lf 131407143526599) (lf 3375461)) (node (node (lf 18143888236565) (lf 112163071557696) (lf 18143888236565) (lf 18143888236565)) (node (lf 126457260597442) (lf 828753601236353050) (lf 126457260597442) (lf 126457260597442)) (lf 7315726385) (lf 425995)) (node (node (lf 11476967587) (lf 9372062984415078187066) (lf 11476967587) (lf 11476967587)) (node (lf 630801) (lf 972878686393663536) (lf 630801) (lf 630801)) (lf 3195139) (lf 126450682724376))) (node (node (node (lf 106507) (lf 900805693018800156) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 8559955859918876213260) (lf 16040583343) (lf 16040583343)) (lf 1144037465621479582) (lf 3522881)) (node (node (lf 12013723795) (lf 688180) (lf 12013723795) (lf 12013723795)) (node (lf 35738356162593) (lf 7969741118750436147220) (lf 35738356162593) (lf 35738356162593)) (lf 7047258185) (lf 3441009)) (node (node (lf 2214846491) (lf 136352864600136) (lf 2214846491) (lf 2214846491)) (node (lf 15638012103) (lf 909828290536620064) (lf 15638012103) (lf 15638012103)) (lf 2023603) (lf 864793387331960843)) (node (node (lf 125355869642914) (lf 918844280784126024) (lf 125355869642914) (lf 125355869642914)) (node (lf 12544308436063486509076) (lf 972881985465417790) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3244303) (lf 981890277923356696)))) (node (node (node (node (lf 155659) (lf 139646433132568) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 9372062994310682837068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933972287513) (lf 8560262132181328658494) (lf 48933972287513) (lf 48933972287513)) (lf 3244315)) (node (node (lf 7526974222789667537028) (lf 9150593952646429409308) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 7010501415318493364236) (lf 12550824083) (lf 12550824083)) (lf 15369789635) (lf 3260753)) (node (node (lf 10256524826167014998022) (lf 126450682986548) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15235342531) (lf 828750302432985110) (lf 15235342531) (lf 15235342531)) (lf 7315742797) (lf 3359103)) (node (node (lf 1318945) (lf 868438) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 7231979450987862016036) (lf 42336231399437) (lf 42336231399437)) (lf 1693419988264583272) (lf 123151745466379))) (node (node (node (lf 873787397950750852) (lf 9150359765465805717532) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11068532859376786292772) (lf 1117012562409242714) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 12765696389844703002650) (lf 3408169)) (node (node (lf 1433739) (lf 125355869110316) (lf 1433739) (lf 1433739)) (node (lf 105015911276699) (lf 8560172032700990390284) (lf 105015911276699) (lf 105015911276699)) (lf 61029942616103) (lf 3490139)) (node (node (lf 85231410240267290920763402) (lf 1144050653250650164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 918844288368394372) (lf 1071957876451164182) (lf 918844288368394372) (lf 918844288368394372)) (lf 110621361574202983892762670) (lf 85769020735499)) (node (node (lf 864779649745649808) (lf 15435907174) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6375989319) (lf 1044936279760633894) (lf 6375989319) (lf 6375989319)) (lf 69826438225983) (lf 1144000075715018776))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 5903624713299868942348) (lf 4228243495) (lf 4228243495)) (lf 105784551419033653416149022) (lf 3359035)) (node (node (lf 1319057) (lf 1116987273641639980) (lf 1319057) (lf 1319057)) (node (lf 96114251527134608856825886) (lf 7231844334202947633172) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 9076870068535266394278) (lf 3506533)) (node (node (lf 10477894764999764770828) (lf 123158187999296) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4899528773) (lf 7453250302382673575962) (lf 4899528773) (lf 4899528773)) (lf 958563) (lf 5771788299)) (node (node (lf 12013854883) (lf 8265060184905422045248) (lf 12013854883) (lf 12013854883)) (node (lf 6107603027) (lf 7231979457584931782704) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 13690830872))) (node (node (node (lf 1155211) (lf 85767679016988) (lf 1155211) (lf 1155211)) (node (lf 4362477615) (lf 6125012663782550487052) (lf 4362477615) (lf 4362477615)) (lf 1843297) (lf 3227973)) (node (node (lf 7748434236364146507923) (lf 15301640244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575609) (lf 7969786154746709934100) (lf 12953575609) (lf 12953575609)) (lf 860233) (lf 3252619)) (node (node (lf 2080595991) (lf 126457528238156) (lf 2080595991) (lf 2080595991)) (node (lf 15638143177) (lf 8560145022098342395936) (lf 15638143177) (lf 15638143177)) (lf 135255098540210) (lf 981886979388424203)) (node (node (lf 6912532515) (lf 109958277005384) (lf 6912532515) (lf 6912532515)) (node (lf 52232641372183) (lf 909834889216999492) (lf 52232641372183) (lf 52232641372183)) (lf 3178773) (lf 1144019866924613656)))) (node (node (node (node (lf 548883) (lf 136347495612440) (lf 548883) (lf 548883)) (node (lf 783720904639398026) (lf 139646433149012) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526426767385) (lf 8781695132953935151192) (lf 66526426767385) (lf 66526426767385)) (lf 3375389)) (node (node (lf 139271) (lf 11543150636) (lf 139271) (lf 139271)) (node (lf 11363716796102272647188) (lf 7453250294686092181516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 57731139018789) (lf 3424597)) (node (node (lf 10604437650) (lf 123151745466420) (lf 10604437650) (lf 10604437650)) (node (lf 46734412128323) (lf 828753600967917590) (lf 46734412128323) (lf 46734412128323)) (lf 892973) (lf 3473791)) (node (node (lf 35736342732817) (lf 125358956118106) (lf 35736342732817) (lf 35736342732817)) (node (lf 13758972100) (lf 8560172045895129923620) (lf 13758972100) (lf 13758972100)) (lf 136905708339416) (lf 1117015860944044043))) (node (node (node (lf 4630618117) (lf 981870486713958428) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 9150621013826612281444) (lf 97318390292621) (lf 97318390292621)) (lf 122610245001371) (lf 3244331)) (node (node (lf 1695919) (lf 837764095804915756) (lf 1695919) (lf 1695919)) (node (lf 1581243) (lf 7010438369321756573716) (lf 1581243) (lf 1581243)) (lf 61029808136231) (lf 3244383)) (node (node (lf 120409073885339) (lf 12482953274) (lf 120409073885339) (lf 120409073885339)) (node (lf 56630687899719) (lf 8191327228716233981974) (lf 56630687899719) (lf 56630687899719)) (lf 139654017630382) (lf 94561490010123)) (node (node (lf 1008911880453079184) (lf 17046683754) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 16040714443) (lf 828759099868315690) (lf 16040714443) (lf 16040714443)) (lf 14093884496544365527102) (lf 981879282806915096))) (node (node (node (lf 13490069637) (lf 139648446742556) (lf 13490069637) (lf 13490069637)) (node (lf 11879702695) (lf 6493920523659648335884) (lf 11879702695) (lf 11879702695)) (lf 140202833862875) (lf 3506491)) (node (node (lf 1543675923) (lf 9150611975841031946284) (lf 1543675923) (lf 1543675923)) (node (lf 140200551866527) (lf 6272631656766815633428) (lf 140200551866527) (lf 140200551866527)) (lf 9076870067985174806694) (lf 3359083)) (node (node (lf 1279039888305586188) (lf 136352327729216) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5973286981) (lf 7969741125347505913888) (lf 5973286981) (lf 5973286981)) (lf 1007715) (lf 12885426187)) (node (node (lf 8338730055520019054755) (lf 981890277923536960) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698569923) (lf 7969885249331675054128) (lf 14698569923) (lf 14698569923)) (lf 3383707) (lf 15033171992))) (node (node (node (lf 1155085) (lf 1035913683047972892) (lf 1155085) (lf 1155085)) (node (lf 532529) (lf 7231817308207136849932) (lf 532529) (lf 532529)) (lf 6510288929) (lf 3211591)) (node (node (lf 46732801155093) (lf 17046683700) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526433) (lf 999900282278887444) (lf 12953526433) (lf 12953526433)) (lf 136355080093924) (lf 3449251)) (node (node (lf 6375596055) (lf 704596) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 6494019616045590200356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958517) (lf 918839882200645639)) (node (node (lf 126455515504802) (lf 1144024264971305032) (lf 126455515504802) (lf 126455515504802)) (node (lf 53332287348821) (lf 999907981276201030) (lf 53332287348821) (lf 53332287348821)) (lf 3326229) (lf 1008916274136809496)))) (node (node (node (node (lf 1204357) (lf 1026943867054456856) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 1117018059967332436) (lf 26941055131685) (lf 26941055131685)) (lf 136904298930377) (lf 3178785)) (node (node (lf 385055) (lf 1008900880973856812) (lf 385055) (lf 385055)) (node (lf 16644571321) (lf 882806691430170636) (lf 16644571321) (lf 16644571321)) (lf 128108474179749) (lf 3408215)) (node (node (lf 10604437650) (lf 1008926169741606964) (lf 10604437650) (lf 10604437650)) (node (lf 97926090784102505085681668) (lf 828759098526138390) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1957999) (lf 94560952975371)) (node (node (lf 87046200935750735069642768) (lf 139652607492186) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1695823) (lf 828755801064947750) (lf 1695823) (lf 1695823)) (lf 136904768684216) (lf 774704900767711256))) (node (node (node (lf 1155205) (lf 1116978477548339228) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 666609718919331852) (lf 1433647) (lf 1433647)) (lf 120410617757850) (lf 3457325)) (node (node (lf 3288473613) (lf 8486367059599694495788) (lf 3288473613) (lf 3288473613)) (node (lf 1581213) (lf 828747003763834900) (lf 1581213) (lf 1581213)) (lf 131407277777095) (lf 3408225)) (node (node (lf 8043492070650799079562) (lf 126456320278586) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217821735768159698950) (lf 7231844337501482516506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1144045712428351662) (lf 94563771711499)) (node (node (lf 2885984291) (lf 8412616119798322495546) (lf 2885984291) (lf 2885984291)) (node (lf 647245) (lf 855785096081817648) (lf 647245) (lf 647245)) (lf 140204243271870) (lf 109955995041816))) (node (node (node (lf 1638532) (lf 8412580074508629049372) (lf 1638532) (lf 1638532)) (node (lf 12819226795) (lf 7305577262904345001996) (lf 12819226795) (lf 12819226795)) (lf 140202699612367) (lf 3350935)) (node (node (lf 10403094675) (lf 12482723892) (lf 10403094675) (lf 10403094675)) (node (lf 9371810785588751483038) (lf 7969732111551181389844) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8121032807) (lf 3539307)) (node (node (lf 10537361549) (lf 119860189937736) (lf 10537361549) (lf 10537361549)) (node (lf 128106595147973) (lf 7969786161343779700768) (lf 128106595147973) (lf 128106595147973)) (lf 679987) (lf 15033171979)) (node (node (lf 3557138469) (lf 8486511185782886891584) (lf 3557138469) (lf 3557138469)) (node (lf 48933972254741) (lf 8560262124484747264048) (lf 48933972254741) (lf 48933972254741)) (lf 3260685) (lf 16643981336))) (node (node (node (lf 81000833945388945089052676) (lf 981870486714236956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 8781343810401557757964) (lf 864788446912544912) (lf 864788446912544912)) (lf 123709958062240) (lf 3342663)) (node (node (lf 85771907383428) (lf 1116998268757737524) (lf 85771907383428) (lf 85771907383428)) (node (lf 4765294659) (lf 7453367392674450538516) (lf 4765294659) (lf 4765294659)) (lf 61030211084363) (lf 3219847)) (node (node (lf 12819112095) (lf 15435874388) (lf 12819112095) (lf 12819112095)) (node (lf 120410282221763) (lf 7010555471708161441828) (lf 120410282221763) (lf 120410282221763)) (lf 8121147479) (lf 105560230330379)) (node (node (lf 3288653861) (lf 1008918473160179788) (lf 3288653861) (lf 3288653861)) (node (lf 53332287348809) (lf 999917876880851032) (lf 53332287348809) (lf 53332287348809)) (lf 3277079) (lf 1026932871938015256))))) (node (node (node (node (node (lf 286725) (lf 126450682986520) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 8486511192379956658252) (lf 1400875) (lf 1400875)) (node (lf 53332287332425) (lf 1071984267011932264) (lf 53332287332425) (lf 53332287332425)) (lf 3522841)) (node (node (lf 112711552835717) (lf 9150566931048665137180) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187619) (lf 7305631306099873546252) (lf 3557187619) (lf 3557187619)) (lf 7181475939) (lf 3178833)) (node (node (lf 10470203524) (lf 5772050484) (lf 10470203524) (lf 10470203524)) (node (lf 13624713411) (lf 8191327227616722354196) (lf 13624713411) (lf 13624713411)) (lf 109412288167125515646877738) (lf 3473789)) (node (node (lf 12819095703) (lf 15033172054) (lf 12819095703) (lf 12819095703)) (node (lf 1679437) (lf 999900283352629284) (lf 1679437) (lf 1679437)) (lf 16712130791) (lf 7114227723))) (node (node (node (lf 1335443) (lf 7527046286976412385308) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 139646433312854) (lf 59926672416781) (lf 59926672416781)) (lf 52232909840411) (lf 3227943)) (node (node (lf 1302673) (lf 11543412780) (lf 1302673) (lf 1302673)) (node (lf 11585104751532957909018) (lf 7231979437793722482700) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 127558718357668) (lf 3359067)) (node (node (lf 1261056276323049492) (lf 1117018059967332404) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 125907840344261) (lf 891813891356016662) (lf 125907840344261) (lf 125907840344261)) (lf 8523735087) (lf 864776894657298443)) (node (node (lf 123705863938193) (lf 15301689444) (lf 123705863938193) (lf 123705863938193)) (node (lf 5302214727) (lf 909828290939273254) (lf 5302214727) (lf 5302214727)) (lf 1007725) (lf 1035913683047514136))) (node (node (node (lf 11074117765) (lf 10469670940) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 101166881923120) (lf 3154468903) (lf 3154468903)) (lf 69825364451415) (lf 3473717)) (node (node (lf 1187981) (lf 1116987273641623596) (lf 1187981) (lf 1187981)) (node (lf 69823350956079) (lf 6051252713483388846100) (lf 69823350956079) (lf 69823350956079)) (lf 135805726941383) (lf 3391845)) (node (node (lf 18143888236557) (lf 12885590080) (lf 18143888236557) (lf 18143888236557)) (node (lf 126457663258823) (lf 6494019610548032061466) (lf 126457663258823) (lf 126457663258823)) (lf 860209) (lf 102258474123275)) (node (node (lf 12013838499) (lf 7527172407557188288576) (lf 12013838499) (lf 12013838499)) (node (lf 794697) (lf 999900284157935664) (lf 794697) (lf 794697)) (lf 3227907) (lf 136347495333912))) (node (node (node (lf 221195) (lf 900805693153017884) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 8781316788803793485836) (lf 1450033) (lf 1450033)) (lf 9371954918371161129118) (lf 3547567)) (node (node (lf 14161207443) (lf 704564) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028272) (lf 6494019607249497178132) (lf 175926223028272) (lf 175926223028272)) (lf 860261) (lf 3457393)) (node (node (lf 2214846487) (lf 139651399532616) (lf 2214846487) (lf 2214846487)) (node (lf 128107668906181) (lf 972878685319921696) (lf 128107668906181) (lf 128107668906181)) (lf 1859795) (lf 900822184887795723)) (node (node (lf 125355399856260) (lf 109956934828104) (lf 125355399856260) (lf 125355399856260)) (node (lf 52232775721031) (lf 1044939579503476798) (lf 52232775721031) (lf 52232775721031)) (lf 3260687) (lf 1026926274868150296)))) (node (node (node (node (lf 286731) (lf 123151745466392) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 123151745466452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526426865689) (lf 8560289153779092930622) (lf 66526426865689) (lf 66526426865689)) (lf 3277083)) (node (node (lf 7527046280383705464964) (lf 9371954881531346681884) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102266595197074) (lf 828753600296828940) (lf 102266595197074) (lf 102266595197074)) (lf 15369789603) (lf 3342673)) (node (node (lf 84023517438318590189256710) (lf 136347495596084) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161633475) (lf 7010501420816051503126) (lf 14161633475) (lf 14161633475)) (lf 7315742765) (lf 3383707)) (node (node (lf 53328528793625) (lf 16643981398) (lf 53328528793625) (lf 53328528793625)) (node (lf 7315497029) (lf 7305766427282834440228) (lf 7315497029) (lf 7315497029)) (lf 1693419988264583256) (lf 136347495612427))) (node (node (node (lf 1089541) (lf 10469408796) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786292748) (lf 8486529217773582450784) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 12765696388194831515674) (lf 3457321)) (node (node (lf 1695883) (lf 126455380754476) (lf 1695883) (lf 1695883)) (node (lf 105015911211163) (lf 8560181039900245147660) (lf 105015911211163) (lf 105015911211163)) (lf 57731273252903) (lf 3539291)) (node (node (lf 85232590831888008332066826) (lf 109963645616186) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026930679425286276) (lf 7969849206241004863510) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 140203773452495) (lf 1116978477548142599)) (node (node (lf 1008894837821505680) (lf 136354877866086) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449731143) (lf 1071957877524906022) (lf 7449731143) (lf 7449731143)) (lf 14093884496544902529118) (lf 94561490010136))) (node (node (node (lf 188423) (lf 126454307012636) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 6051198665889813790732) (lf 7449468967) (lf 7449468967)) (lf 105785658228184424664121374) (lf 3391803)) (node (node (lf 1450129) (lf 8412724198492798189612) (lf 1450129) (lf 1450129)) (node (lf 140200686117051) (lf 7305631310497920057364) (lf 140200686117051) (lf 140200686117051)) (lf 8781695141208057757862) (lf 3539301)) (node (node (lf 1279039888305635348) (lf 125357211287616) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933166964805) (lf 8191120065332397817882) (lf 48933166964805) (lf 48933166964805)) (lf 974947) (lf 136347495333899)) (node (node (lf 15235080355) (lf 105558888316992) (lf 15235080355) (lf 15235080355)) (node (lf 6107619411) (lf 8560145030894435418160) (lf 6107619411) (lf 6107619411)) (lf 3350935) (lf 688152))) (node (node (node (lf 1269899) (lf 981870486714220572) (lf 1269899) (lf 1269899)) (node (lf 4362477613) (lf 6272586616372495335436) (lf 4362477613) (lf 4362477613)) (lf 6510338137) (lf 3260741)) (node (node (lf 29139004465171) (lf 15435874356) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115691389105) (lf 855785094202769428) (lf 106115691389105) (lf 106115691389105)) (lf 136904835916005) (lf 3375481)) (node (node (lf 4228112411) (lf 13691076684) (lf 4228112411) (lf 4228112411)) (node (lf 1044953874296258756) (lf 7969903254934091546656) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 991349) (lf 102261695397899)) (node (node (lf 6912598055) (lf 1144024264971288648) (lf 6912598055) (lf 6912598055)) (node (lf 103367511432038939215151174) (lf 1044942878038360132) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195157) (lf 918844280247222296)))) (node (node (node (node (lf 548899) (lf 139646433148952) (lf 548899) (lf 548899)) (node (lf 837765199746654346) (lf 1026940568519524436) (lf 837765199746654346) (lf 837765199746654346)) (lf 103971162662587912732344344) (lf 3440925)) (node (node (lf 253969) (lf 94563637559340) (lf 253969) (lf 253969)) (node (lf 1387172460461588500) (lf 828759097855049740) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 107598678076773038304280644) (lf 3473749)) (node (node (lf 10604437650) (lf 125351037157428) (lf 10604437650) (lf 10604437650)) (node (lf 46734412161093) (lf 7010510428015306260502) (lf 46734412161093) (lf 46734412161093)) (lf 7315693645) (lf 3506559)) (node (node (lf 53330676293661) (lf 126458467762266) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713499443340) (lf 7969885242734605287460) (lf 112713499443340) (lf 112713499443340)) (lf 136905708339384) (lf 1144037459110920203))) (node (node (node (lf 2483200005) (lf 1008892084880834588) (lf 2483200005) (lf 2483200005)) (node (lf 11611234445) (lf 9371981942711529554020) (lf 11611234445) (lf 11611234445)) (lf 122060489244874) (lf 3309867)) (node (node (lf 927837191354318986) (lf 864785692227010604) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1532077) (lf 7305586274501646270484) (lf 1532077) (lf 1532077)) (lf 108203214782563847118798918) (lf 3277151)) (node (node (lf 120409073901723) (lf 119859250413626) (lf 120409073901723) (lf 120409073901723)) (node (lf 98530627489893313900199942) (lf 6272613645666841002010) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407076245678) (lf 11543085067)) (node (node (lf 1008911880453062800) (lf 139654620758136) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14966972615) (lf 1044936280029069354) (lf 14966972615) (lf 14966972615)) (lf 140204310257855) (lf 1026915279751708696))) (node (node (node (lf 1179780) (lf 9150422815860589019164) (lf 1179780) (lf 1179780)) (node (lf 12819243183) (lf 828743704692031500) (lf 12819243183) (lf 12819243183)) (lf 123710025195679) (lf 3522875)) (node (node (lf 1812111379) (lf 9371972904725949218860) (lf 1812111379) (lf 1812111379)) (node (lf 864796144299262110) (lf 6493992585651732906004) (lf 864796144299262110) (lf 864796144299262110)) (lf 1908841) (lf 3391851)) (node (node (lf 88521223397525) (lf 139650862661696) (lf 88521223397525) (lf 88521223397525)) (node (lf 7047028805) (lf 828759099197227040) (lf 7047028805) (lf 7047028805)) (lf 1007699) (lf 688139)) (node (node (lf 1351717) (lf 981890278997311552) (lf 1351717) (lf 1351717)) (node (lf 14698569875) (lf 8560181059691454447664) (lf 14698569875) (lf 14698569875)) (lf 3178765) (lf 15301640216))) (node (node (node (lf 42333143932933) (lf 85769021194268) (lf 42333143932933) (lf 42333143932933)) (node (lf 864788446912544912) (lf 7305604284502109274124) (lf 864788446912544912) (lf 864788446912544912)) (lf 1585320401457315872) (lf 3227975)) (node (node (lf 46732801187861) (lf 900822184887795764) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288670369) (lf 1044936278552674324) (lf 106115288670369) (lf 106115288670369)) (lf 128108541542600) (lf 3506553)) (node (node (lf 6375858207) (lf 14630469716) (lf 6375858207) (lf 6375858207)) (node (lf 99740291179273090748661770) (lf 828755800930730020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023543) (lf 105558753935371)) (node (node (lf 15436406946) (lf 9150566955237920948296) (lf 15436406946) (lf 15436406946)) (node (lf 48934106603593) (lf 1044943977549987910) (lf 48934106603593) (lf 48934106603593)) (lf 3162391) (lf 109958276907032)))) (node (node (node (node (lf 1335429) (lf 1035951066443415576) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 1144050653250650196) (lf 26941055131661) (lf 26941055131661)) (lf 15034163400) (lf 3211553)) (node (node (lf 647199) (lf 1035922479140732972) (lf 647199) (lf 647199)) (node (lf 2031801) (lf 891813890684928012) (lf 2031801) (lf 2031801)) (lf 127558718603460) (lf 3490135)) (node (node (lf 18143619768341) (lf 1117012562409111604) (lf 18143619768341) (lf 18143619768341)) (node (lf 97926681079912863791333380) (lf 7231916392896497319958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449960551) (lf 102258473893899)) (node (node (lf 87046201075363972919820304) (lf 125359358771296) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 647243) (lf 828759099599880230) (lf 647243) (lf 647243)) (lf 1040507) (lf 10469212184))) (node (node (node (lf 1220741) (lf 1144000075715215388) (lf 1220741) (lf 1220741)) (node (lf 3288719403) (lf 101165002874900) (lf 3288719403) (lf 3288719403)) (lf 1826911) (lf 3522861)) (node (node (lf 139277) (lf 9150449846254446313516) (lf 139277) (lf 139277)) (node (lf 1417373) (lf 7010456383720266088468) (lf 1417373) (lf 1417373)) (lf 131407277777063) (lf 3490145)) (node (node (lf 8043618172539944263818) (lf 12483117114) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 127007486189767) (lf 7305631313796454940698) (lf 127007486189767) (lf 127007486189767)) (lf 909417) (lf 1008900880973791243)) (node (node (lf 3422855203) (lf 1116994970223018042) (lf 3422855203) (lf 3422855203)) (node (lf 794703) (lf 882806693846089776) (lf 794703) (lf 794703)) (lf 140204243140798) (lf 5771788312))) (node (node (node (lf 1638544) (lf 8486367050803601473564) (lf 1638544) (lf 1638544)) (node (lf 16040452267) (lf 7453151215494289850380) (lf 16040452267) (lf 16040452267)) (lf 140202699612319) (lf 3408193)) (node (node (lf 12013707411) (lf 12885426228) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287591070) (lf 828753600833699860) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 7047274569) (lf 3285391)) (node (node (lf 10805813389) (lf 125357748158536) (lf 10805813389) (lf 10805813389)) (node (lf 13490512069) (lf 855785095008075808) (lf 13490512069) (lf 13490512069)) (lf 111830139851395718072385586) (lf 15435874315)) (node (node (lf 6778363941) (lf 9150593972437638709312) (lf 6778363941) (lf 6778363941)) (node (lf 12544308436063486623812) (lf 8781623053369664536624) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3326221) (lf 17046683672))) (node (node (node (lf 81000834017446539126980612) (lf 1008892084881113116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995960976) (lf 6493974566855176880140) (lf 105564995960976) (lf 105564995960976)) (lf 15101313184) (lf 3162443)) (node (node (lf 85771907383428) (lf 918844280247222324) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033730115) (lf 7969876226739257507860) (lf 5033730115) (lf 5033730115)) (lf 61030076604459) (lf 3375485)) (node (node (lf 14966595743) (lf 868436) (lf 14966595743) (lf 14966595743)) (node (lf 8043708269824413548682) (lf 7969786163542802956324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523800679) (lf 1116998268757737483)) (node (node (lf 7046750245) (lf 1026932871938097228) (lf 7046750245) (lf 7046750245)) (node (lf 66526963769431) (lf 1044953873154637912) (lf 66526963769431) (lf 66526963769431)) (lf 3293463) (lf 5772050456))))) (node (node (node (node (node (lf 548869) (lf 7114227736) (lf 548869) (lf 548869)) (node (lf 58826892337187) (lf 1026932872340865100) (lf 58826892337187) (lf 58826892337187)) (node (lf 66526963769429) (lf 8560172060188781084734) (lf 66526963769429) (lf 66526963769429)) (lf 3162395)) (node (node (lf 112711552966797) (lf 8412724189696705167388) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557187603) (lf 7969714092754625363980) (lf 3557187603) (lf 3557187603)) (lf 7181492323) (lf 3211601)) (node (node (lf 47830433718291) (lf 119852807913524) (lf 47830433718291) (lf 47830433718291)) (node (lf 13624729795) (lf 8560262109091584475156) (lf 13624729795) (lf 13624729795)) (lf 893035) (lf 3506557)) (node (node (lf 14966579351) (lf 15301640278) (lf 14966579351) (lf 14966579351)) (node (lf 5167996997) (lf 1044936279626416164) (lf 5167996997) (lf 5167996997)) (lf 17114783975) (lf 136347495596043))) (node (node (node (lf 1597587) (lf 774704903452196892) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 1144050653250650198) (lf 59926403915789) (lf 59926403915789)) (lf 50033349713947) (lf 3260711)) (node (node (lf 1433745) (lf 11543429164) (lf 1433745) (lf 1433745)) (node (lf 11585104751532957843482) (lf 8560145011103226118156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1892455) (lf 3391835)) (node (node (lf 1269787) (lf 1144039658134208564) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 972878684648833046) (lf 112713432342661) (lf 112713432342661)) (lf 69826438324327) (lf 85767544340491)) (node (node (lf 123708011454621) (lf 136354743648356) (lf 123708011454621) (lf 123708011454621)) (node (lf 6375989323) (lf 972878685722574886) (lf 6375989323) (lf 6375989323)) (lf 208915397509228) (lf 85769020735512))) (node (node (node (lf 13221601413) (lf 10469687324) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 5534689831825006821388) (lf 4228243499) (lf 4228243499)) (lf 69825364418639) (lf 3506485)) (node (node (lf 10805715085) (lf 1026915279752052780) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956063) (lf 828750302298767380) (lf 69823350956063) (lf 69823350956063)) (lf 131407143297191) (lf 3424613)) (node (node (lf 15944730714125) (lf 12885606464) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457663250626) (lf 7010528444612839030810) (lf 126457663250626) (lf 126457663250626)) (lf 1657385143260479536) (lf 105557411659787)) (node (node (lf 15235063971) (lf 900825484362317888) (lf 15235063971) (lf 15235063971)) (node (lf 12396644405983100600336) (lf 1044936280431722544) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3260675) (lf 139646432870424))) (node (node (node (lf 352267) (lf 8043699236229295472668) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 6493929530858903093260) (lf 35737416622125) (lf 35737416622125)) (lf 1144037465621381278) (lf 3178821)) (node (node (lf 12013756563) (lf 14630469684) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028256) (lf 828755799856988180) (lf 175926223028256) (lf 175926223028256)) (lf 8121032805) (lf 3482023)) (node (node (lf 4228128799) (lf 13690896460) (lf 4228128799) (lf 4228128799)) (node (lf 14564270277) (lf 999900283084193824) (lf 14564270277) (lf 14564270277)) (lf 1859763) (lf 102260219002891)) (node (node (lf 1026915284114751620) (lf 1008916274136907848) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 52232775720983) (lf 1071961177267748926) (lf 52232775720983) (lf 52232775720983)) (lf 3293455) (lf 1035933474257109016)))) (node (node (node (node (lf 548875) (lf 126450683002904) (lf 548875) (lf 548875)) (node (lf 102816082665643) (lf 7114244180) (lf 102816082665643) (lf 102816082665643)) (node (lf 53332287234073) (lf 8781560015069509140550) (lf 53332287234073) (lf 53332287234073)) (lf 3293467)) (node (node (lf 7527046286980976582794) (lf 1116978477548781596) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387172460461703204) (lf 828755799320117260) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15504007331) (lf 3375445)) (node (node (lf 10256777031044749778950) (lf 139646433132596) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 15235375299) (lf 7969732112650693017622) (lf 15235375299) (lf 15235375299)) (lf 893029) (lf 3408255)) (node (node (lf 35736342732825) (lf 17046683734) (lf 35736342732825) (lf 35736342732825)) (node (lf 5167947789) (lf 8560145024297365651492) (lf 5167947789) (lf 5167947789)) (lf 1693419988130267224) (lf 139646433148939))) (node (node (node (lf 1409392645) (lf 900805692213329948) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786243596) (lf 9371981940512506298464) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 122610245066955) (lf 3522857)) (node (node (lf 1433759) (lf 11543593004) (lf 1433759) (lf 1433759)) (node (lf 102816351084699) (lf 6051207677487115059220) (lf 102816351084699) (lf 102816351084699)) (lf 56631493189671) (lf 3162463)) (node (node (lf 85232590957989897410068490) (lf 112162668904506) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026932878448541828) (lf 8560145016600784257046) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 140203773452463) (lf 1116978477548142603)) (node (node (lf 1008911880453079196) (lf 139653412798566) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13893198023) (lf 7969885243834116915238) (lf 13893198023) (lf 13893198023)) (lf 14093884496544902529086) (lf 918828887084204056))) (node (node (node (lf 319495) (lf 10469851164) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 6124985642184786214924) (lf 7449600047) (lf 7449600047)) (lf 105785658228184424395685918) (lf 3440955)) (node (node (lf 11879587985) (lf 8486529189186280128556) (lf 11879587985) (lf 11879587985)) (node (lf 140200686117039) (lf 7969714097152671875092) (lf 140200686117039) (lf 140200686117039)) (lf 9076843046387410583718) (lf 3408231)) (node (node (lf 1279039888305635340) (lf 126456722931776) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5973286983) (lf 8781415875692177211418) (lf 5973286983) (lf 5973286983)) (lf 974931) (lf 139646432870411)) (node (node (lf 12013887651) (lf 981890277923520576) (lf 12013887651) (lf 12013887651)) (node (lf 6107586627) (lf 7305793455477668479024) (lf 6107586627) (lf 6107586627)) (lf 3482023) (lf 704536))) (node (node (node (lf 1400971) (lf 1008892084881096732) (lf 1400971) (lf 1400971)) (node (lf 401453) (lf 828747003226963980) (lf 401453) (lf 401453)) (lf 53332690018337) (lf 3342661)) (node (node (lf 29139004497941) (lf 868404) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115691389089) (lf 882806691967041556) (lf 106115691389089) (lf 106115691389089)) (lf 136904835915977) (lf 3408249)) (node (node (lf 6375596059) (lf 136353133035596) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 8191327234213792120864) (lf 1663051) (lf 1663051)) (lf 958565) (lf 1116994970222804999)) (node (node (lf 10847144907794593103878) (lf 1008916274136924232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511432038939215151126) (lf 1071964475802632260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227925) (lf 109956800512024)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940568519524376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 1117012562409111636) (lf 837765199679471754) (lf 837765199679471754)) (lf 103972048137830297584074776) (lf 3490077)) (node (node (lf 647185) (lf 94563771777068) (lf 647185) (lf 647185)) (node (lf 1573049) (lf 7010555458514021908492) (lf 1573049) (lf 1573049)) (lf 107598678076773038304280612) (lf 3490133)) (node (node (lf 1237138) (lf 136347495612468) (lf 1237138) (lf 1237138)) (node (lf 55531042054213) (lf 7305658333195195957270) (lf 55531042054213) (lf 55531042054213)) (lf 7315693613) (lf 3539327)) (node (node (lf 53330676293657) (lf 14630600794) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758972044) (lf 8560181053094384680996) (lf 13758972044) (lf 13758972044)) (lf 136905708208312) (lf 136347495776267))) (node (node (node (lf 4630683653) (lf 1026906483658752028) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 1117018059967381604) (lf 97318390243469) (lf 97318390243469)) (lf 122060489244826) (lf 3375405)) (node (node (lf 1187857) (lf 8043645201829859950636) (lf 1187857) (lf 1187857)) (node (lf 1532061) (lf 7969669061156398088212) (lf 1532061) (lf 1532061)) (lf 108203214782563847118798886) (lf 3318163)) (node (node (lf 120409073868947) (lf 123157785346106) (lf 120409073868947) (lf 120409073868947)) (node (lf 98531217785703672605851654) (lf 828750302701420570) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139654017433774) (lf 837764092583575563)) (node (node (lf 1335331) (lf 8043645209526441345082) (lf 1335331) (lf 1335331)) (node (lf 16040714439) (lf 7231979454286396899370) (lf 16040714439) (lf 16040714439)) (lf 140203773386943) (lf 1116987273641295896))) (node (node (node (lf 13422952580) (lf 7379562406379015110684) (lf 13422952580) (lf 13422952580)) (node (lf 16040468655) (lf 7010429357724455305228) (lf 16040468655) (lf 16040468655)) (lf 140202833862863) (lf 3244351)) (node (node (lf 1812127763) (lf 1116987273641803820) (lf 1812127763) (lf 1812127763)) (node (lf 1144019871287689390) (lf 7010501419716539875348) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 7047274597) (lf 3441003)) (node (node (lf 88521223397517) (lf 13422461000) (lf 88521223397517) (lf 88521223397517)) (node (lf 7047159881) (lf 7231916398394055458848) (lf 7047159881) (lf 7047159881)) (lf 1007667) (lf 704523)) (node (node (lf 29140078338083) (lf 9150566950839874437184) (lf 29140078338083) (lf 29140078338083)) (node (lf 119860928987282) (lf 8781541988576371720240) (lf 119860928987282) (lf 119860928987282)) (lf 3195149) (lf 15435874328))) (node (node (node (lf 42334217805837) (lf 1116978477548601372) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995961004) (lf 7453178237092054122508) (lf 105564995961004) (lf 105564995961004)) (lf 123710025179297) (lf 3260743)) (node (node (lf 83417800140907063963435012) (lf 1008908577555300404) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 869299194036617376) (lf 7969849205141493235732) (lf 869299194036617376) (lf 869299194036617376)) (lf 136355080093896) (lf 3539321)) (node (node (lf 10805829787) (lf 15033172052) (lf 10805829787) (lf 10805829787)) (node (lf 113813212455107) (lf 7010528450110397169700) (lf 113813212455107) (lf 113813212455107)) (lf 8523817079) (lf 105558888153099)) (node (node (lf 15436464295) (lf 9371981927318366765128) (lf 15436464295) (lf 15436464295)) (node (lf 66526426882133) (lf 1071965575314260038) (lf 66526426882133) (lf 66526426882133)) (lf 3211543) (lf 1144024264971190296)))) (node (node (node (node (lf 1597573) (lf 1117015860944044056) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1117015860944044118) (lf 24741897609229) (lf 24741897609229)) (lf 16644833497) (lf 3244321)) (node (node (lf 647215) (lf 1116987273641361452) (lf 647215) (lf 647215)) (node (lf 16644571321) (lf 909828289194442764) (lf 16644571321) (lf 16644571321)) (lf 127558718603428) (lf 3178841)) (node (node (lf 48929945346069) (lf 1144034160575987764) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681115943860034904068) (lf 7305703369191469744150) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 8523735147) (lf 105557411430411)) (node (node (lf 87046201075363972919787536) (lf 126458870415456) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 647239) (lf 855785095410728998) (lf 647239) (lf 647239)) (lf 1007723) (lf 900805692213133336))) (node (node (node (lf 1351813) (lf 102265050841116) (lf 1351813) (lf 1351813)) (node (lf 3288719399) (lf 765696606900404250) (lf 3288719399) (lf 3288719399)) (lf 53332690034775) (lf 3375413)) (node (node (lf 3288604689) (lf 9371810775139363586092) (lf 3288604689) (lf 3288604689)) (node (lf 105565599924380) (lf 7231817312605183361044) (lf 105565599924380) (lf 105565599924380)) (lf 135805324288199) (lf 3514795)) (node (node (lf 8043618172539877081226) (lf 136351925076026) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 113263121064130) (lf 7969714100451206758426) (lf 113263121064130) (lf 113263121064130)) (lf 7449944113) (lf 1116987273641295879)) (node (node (lf 2886000675) (lf 1008908577555529786) (lf 2886000675) (lf 2886000675)) (node (lf 630857) (lf 891813893100847152) (lf 630857) (lf 630857)) (lf 140203706269886) (lf 119852807651352))) (node (node (node (lf 13422952580) (lf 9150449837458353291292) (lf 13422952580) (lf 13422952580)) (node (lf 12819226791) (lf 7969660049559096819724) (lf 12819226791) (lf 12819226791)) (lf 1144037465621479630) (lf 3440961)) (node (node (lf 14161191059) (lf 13422362676) (lf 14161191059) (lf 14161191059)) (node (lf 1144019321196232862) (lf 7010510426915794632724) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 860263) (lf 3309935)) (node (node (lf 720662262378037388) (lf 126457259802696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 128107668906183) (lf 882806692772347936) (lf 128107668906183) (lf 128107668906183)) (lf 2023651) (lf 1138794)) (node (node (lf 6778429477) (lf 9371954901322555981888) (lf 6778429477) (lf 6778429477)) (node (lf 12544308436063486623764) (lf 882809992917844030) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3162383) (lf 1008908577555300376))) (node (node (node (lf 81000834017453136398098442) (lf 1035913683047989276) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105564995944592) (lf 828750301761896460) (lf 105564995944592) (lf 105564995944592)) (lf 123709958062240) (lf 3195211)) (node (node (lf 10470203538) (lf 109956800512052) (lf 10470203538) (lf 10470203538)) (node (lf 5033746499) (lf 7969885233938512265236) (lf 5033746499) (lf 5033746499)) (lf 109412288176133265261609034) (lf 3391869)) (node (node (lf 10671579287) (lf 16643981396) (lf 10671579287) (lf 10671579287)) (node (lf 927853687049044106) (lf 855785095276511268) (lf 927853687049044106) (lf 927853687049044106)) (lf 8523800663) (lf 1144019866924613643)) (node (node (lf 7046832167) (lf 1035940071327055948) (lf 7046832167) (lf 7046832167)) (node (lf 53332287348761) (lf 1071975470918910040) (lf 53332287348761) (lf 53332287348761)) (lf 3326231) (lf 119852807913496))))))
set_option maxRecDepth 524288 in
private def p18954 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14419d433980a20ce20f7c04f03dd04460268110821b0134086410f809a043a085c04d02150dce034837280f7018c03d407f80c601fa149c57305250a462b98290852b15cc14a43e38ae20f8a1f0c57107c10f7e2b883de851f15cc147458b8ada162a2d6c59d0b5910b62d0842c8857168421542a98b460aa2153c5a3054d0a962d182a48b1f15b42c743dd8ae20f722d7c59d0b5d16ce2ce85b2893315bc24c44958ade125224bc56f092d1b1e37986d08c071bcc30146bf8de61b1a350c7010dfd171637585c48cfb1bac35045ef8dd617ba2efc6f90bbd170637c85c08ccb1be433e46638cca198a32ac6650ca9192633286488c7b199431e462f8cca18ba30cc6650c31181633286048d7b1afc35e46ab8d7e1aaa34ec6bf0d391a5e35f86968c2f1afc30b46d38dce1b62364c6e70d911ae638686d28cb7196c35c46a38cb61a8a346c65b0d1919be32d866e8d6f1adc36f46b58dba1ad2310c6dd0c41170e37d85c28cd31bec33445a78e12169a382c7070b4d1bfe37f85a68e071c142d345c98e06169a00bc5c9002d171e2e380168b8b171400b45c38b86005a2e0c5c1002d334e151816d048e0b22644c5731911313e0378c4e86fb01c41be408d80d602321bfc07106fd085e0378216842301bc108421380de084a10ac06f0429307e0378c1e811701ac045408980d60222047c06b011d04ee036813a827301b409c4c41860e3102616c03f185930ce0208c3299a3191431dc6e70c7532ee0bc8cba8087010c07d4ccf82fa11dc0d64ccd88ee06ba32bc5f90cad196635b86588d07196c3414ccb807e3132303c6f90c0d332601281f0998f029402a4cc582fa11e260bc1c1182d330e05280a908d133060208054984301bc610455d807e0162213c4270ab9324e238819c814311340508c930d6917962f280a0997f00ec61a4cbd807e30d2429c36300b120fe429883f05862102642cc8500f932ee08a801b1869017e020805e98d700ec63545f18dba17c20ccc2e3033132e603386e89937009464d4ca39946067a33fc6fb0cfd32de037825101690e06038838098fb028463e810c870701c41c14cb584a602d2659c16d00ca32ca13cc0a9016609e2659c0d70dd132c6054827c995f097429b45e98bd202822efc5df014132b6181832a995717e43054c6f802e028463785c28c6b1adc31a466b8dd619aa654c179022919ee32d867a990b321405045e18bc20282638c2a3014231c4095420b8546082a650c0af1941329e033820a992315b46484ca584da0ba2326c70f0e021932651c5f90c3d3286052827c993f033c13e48758d1a196c2ee404580d6032411b80448f4f1e9c07780f310e91e9e40380f50f4d327611b82789937094c0f84c998b16325e2d386ef0e021bfa316c6e70c59325607a897c99271b742f240d981b2045a2c6c56d079610342c64c918aee162a353c7010d4d323e13982e48de31bcc37845e78bce0282646c69d0d7e1c52348c7010d21322e2b9828305213226141828e9907060416f4c4b818a320a611c0a90a6d044e0c28112983300fc62546258dd61892374c04d014231f4088464b8e1a192a2ebc6fb0bad15762ae85a718461ba22d8c5d30b611b0e60c86c2987f125c2ae8c3f0d85011602280888c631bec3184c8782c60514050807b190b177c37c85d4990701ac01d80888b9b19ec05085cd0bd1178e2f180a099030bec05083370bc619d6375867498ff00f402a4c7598ea07c263dcc7b014117e637585f898fb17e437585e298f71794623810a8beb1be42fa4c7984be07c263bc0a518eb007402a460d8dba1832304c6fb0c1131ce1d884688ce31be43384c718c1231be37d85e098db186c0cd413d80da04f2635c0c500a9189e06c81128bf717ec36e862698bf18742f6c6fb0bd930fe38686e883d301bc0f4462980e230fa2e5c5cb0c511b5638086d483d3096c10a41e383c600740f4413f80da038409f470b838207c2372c5470b9f173c37246fd803e00a40f046f58b5e174e38585d30ba31bf42d342d980da04fa16bc2d9015e0b5a0e6cc5f0c95072e0e581cd0ad516361ef86970b1a174437a4c6981060e62633c12902991906380864087db160419983ec98cb02cc23341c7838e00aa631c19705cd31862ce85b098bf1c3431f4c438522190e2d38c430c8531762b6858c98b71854349c6f30d251a96352870d0c2531662c185ba98af1c3435246ed8d4a1c343764c55834e1202629c61518a31bcc3214c4f84b608421e8c3cb07a20c6c00b86670df21702626c0cd00a9312e1b5805a88c70c1c2314c4980e20ebc183838280af032c02b4003800e000c000839f069e0fa419a810d0cee311e36e85fa8237061c08d40ad815a00aa622c5a70d8e310e3798702838f07140e3856a98830ebc19f4c3f87620e0a61ec5930b0a0d1a61dc3b9016930e60be84608b3316142cc4c37819605e40d64c3581960152619c0cb06ce015a357c6f90d5d06d606c80fc835f06d405281ae9863160c2cb4c2f8b0a165a616c0cd00b130ae1b480589853033c17a827c984f095c29c446380e20ebc1be445f88c602c422f4c258b4e0b9437f87010cb9308e38686fc9843097410a4c1f8392084260ec56d0b16125c37786c58e021b1260dc5a70c761b9c3824c198e1a1c2a60bc26103e107e60e4825903f1305613885130455) (ReplayFast.packedGroup 6 0x20de01c835509260c72414c3b108661192299c5331046077c414453383b6077441b45318a6202cc299466986a60e3c01980bd073e0bec6978db50ce619d43348689063610241e34d2f86a60e3c01980bd07f20ffc18d8d2f078d28661fc83ff080628622e6c06500a20f940b785cd1b6937de17d839f071e00cc68186dd0bb2042433a83349beb0ae40d54df3819a36e26f8c05d00b602a46f7c01f067d145628a84949bdb055c0454deb87960f726f4c50f093135f6219813a994f329c31a8d7c94f305240a18a789bcf05cc1f5810c9bcb052405c807a967b00bc05c8b3c9bc7088403e4de1891212726efc44b0cb617fa6eec5210969376e32482949bb317fc32d844e9baf0a546eacd950931374e2c185929ba319dc33a8c470bc6002c0864ceb8912127a27bc4f909ee122425143d180ca0f42268c64105291336268855f09992cf60a48cea950b374459e8147150937460a4814314e9373e043839885b70adc16d4dcd85fe0dca6e5c641051d33ae03d8ceb01f137262c185949b8f343c03d4dc584e60ba26e1cd671b83365414745fb83de17ec0884dbf97e612cc60145378a6e13426dec5210b591c5e17286630e2d36ee24484ce9b730dac02e4db7803a07c2686c1671a1936d617d834d0669242601d890899c301046704db3876e0d026d8c3911b5f0c141be443188620b620e5c1cb03e136b6212812e9b570c3c2b54ad9848a07ba484c0c500b10b9e07882e707be1a4c32f487187660c3c1bf4803834211f2154c12905511f063e088030f4603cc438480381de03d440147c18f8220dc07889088d4b2b6456d83e9155d053e352814e9b53161c2dc4da7807a016a149c5590525369618b8da3890a12522a7c54f0aa2361a6d0c17b1aad367e28e848709fd190e2b986429b3b2e6c5d284fd17591b8e35f86e29b3716142ca4bb5976a2a8c10e8bc69b3303c46c44a8f84422a3a6accd5908e92aee5638abb028a29526cbc2910c921bdc62e4d958d92191269fcd3f0b4d2a5e10f821b152d190e3218c889b272a2c10e8b7a9b2301c403684530871363e2b68c9709d2162a1b8c37109fd363627284969b1706445674d8987920fe41ef4d8787be36161488d7f8c921a62154c50d04120aa428086d30ca1349e372870296731c0c36484949593349c2804a818b461a82538ca711afe2b240a38a8094e329c459c4d838506310a6c0c5cf0e0534c669885c8957b34e41ee4a71957a05245384d7f8286051452b4a87828e2a1a113c047011907462b986410d42089c14a41cf839e07442b54d7d80ce08f42f34d7b89660ce26bcc46d089d35de0648233011935d62be85ae9ae7033c6b8c17b016935be0678d6d82fa02d26b5c3b7068935a60bd825505e20b526b3c50f1a9535961c4838714b1358e1388c249ac30a5c2cb4d5f884a0dca6aec4c703e5356e30685db00f5356635e8704990b00dc6424d5780de096c05a4d5581a6035c5244c7d809a31f2655c16b025632ac0864d538376087c6534d518152029c2db85369a9f05fc07081149a830ebc6a04c4f83020ab412d82d484ff0ab4627427784fe029c13b4d4d8772309a6a5c483092d30fe1e483f307bd04162418c3e81ff041400d80fe9a93147c2d74d478a1e17426a2c5710e05350e1dc85389a830c1c1a04d3f8c32054236bc6bf0dad34f60238391060a0caa69dc5930abe127a69cc6970e0934d62838d349a6f0b0c15345038a1a174435c85028c9f193c6288c8a9a6b147c281448d891a00aa699c06500d234641e586a91a631a4c1ef4d2f8cd21a1a696c48d091600aa0d0c1a5034202d2695c271045934a607a81509a4f1b4c3814d2585820b9a691c64b0c25348614182a89a3f070c1094d1d8de21b5a68dc06500c606540a74d19879610b2641c25b055a320a1d4c0690752177a68bc06b018e02d268ac01b03c10d661818359067d344e023808a9a230e041c183050731343e2eb86729a1b090417182c89a17090417185e70cb20b22684c03b011533c60708ca880f301e4678819a9a0f0334615c0411855341606d817702aa04e2681c0bd00660e3c03e4d01827204f40748434898b108c23044c3898613142b54c718b5211a213dc25504f50c2e18583090ad51b46033824718e1040e1d085de8093012408186d099ff033463f4cfd8036015213ac25704e933ee05781aa99f3062416a4cf7854605b40954c3b831230ea67ac473078d33ce17d833499e3175c30e4c878772321a677c3b5068d30ee1318c3a99db0ed41a24ceb8bde1762674c30319cf0ed419f4c878b6e321a672c0250201338e1c7807a99c30d9c02d4cdf814e029416a4cdd88e6066a66dc10d188e171a66cc303067d335e2c8842099ab19a41c2831c99670fac0884c6d8bbe31b2643c2630a7132161ed80f88e031c0416a470d894e0d1a384c03f00a91c1e2db82da8e03098c2dc46ff895a1bee17d83368207009408146f982de177a379c5d30b591bae0658c7e8dcf0d8c2ae46df8b2213da36ec063190916c62ce85b087a302e464343cf879e0f42105c06704151b661258cb28da301240f045038b3e140a282c59f0a0914062cf850089ff167c27f44298b4210a2095c065025501f6031807c8103018c040420d80ce0832096c065025904be032812e866f014419b407980c601e21bac06906e90cd602883348677)) (q (ReplayFast.packedGroup 6 0xfc44cb897d18b70f2c07883df18b6319a6b7c2571add0b4616882cf01693abe229847c9d5b065423a4eab8082016a611c0a718453aa62b0856301d50236062808c976705dc16c422b841208aa408c28310212dd62d58b7e951f2ecc5478b7490230b0c152413182622042753cbbb153208845bf4ce38066338a752c18105b134560128d149d47034c0864e1784b6085a106c4fd041934462b98e169913097c0f94c6197c62fec2d58bfe815b0f5409880ad1cea10ea056c435086e0dfc09880ac9823146411741cd83b60732509c1db1911283e4e882c313790396072856a8a77029c054853a93e7304c60585ab182119361618c610c9a0a9a3fec2c31265101620287fc93db0a5c2ca4815850624da408c3d5086d134626886e0900f09cc69347f7900e1fdc20583f51029201e509880b080227b23fbc9f307f21fda1cbc80707ee10344084377872e34441bb8628900f283c20188068f7b0fd420587bc9bab37541474ea1978615045ff42dd814e029416e4e9f890a13fa74ec25505b93a6e1e583c913a512d628e84b4991b15fc64685ac9d33161420d8e9789de164a74ac41b09013a4e38785ae9cf7106c5b64dc19b82125a646cc8d07dd38c613782028a03147c27285008a2f21d41e345018a2e15bc35085d11c621b8435c854704361402653c23d194d18fe73d863e9d0b179435a844a85cb1b3436286630dc20b9474285469d231afc6b34e8f8a3e23ba450c1df1141389e20480f30b92310c3498e268a0312142804dcb8a0e372a746c7d11c06260a745c3b108c136161d98dab07051ed60cb87b49aff032c02e4b6d8b063582598c56f1c612c0e5818b31023a2db24f7c0f31b0927960798d7e8ffb1ff44f283ff0fdd203640689ef07f21fca744c4f11ba538162448e049d0f039408b4e858a360b0462c4e83823a11d2740c26f0a8d39fe2f686729cfb09c46934e7b98ae10aa406c3f5081620323fec3fb081e1ff2672c01d19c9278e1e289e29cf30a5c6e44abd862a2af21ebc02500520f5a71fc0f31c7d39de05484669ceb0ec41bf4e7387ee2612738c57b1305391e2068e469cdf12242504e6d887a16f247ec8fd11d139ae00e802906552f66137822a97632f640fd8bb091fb0f041e288fc9cd30ec41d98e3a923f15ec47249199cd2247c21f89189cd3110c22089108b1f15b42c7428985120a2c0154c438ae6310a515c5a10b3e28aa733c5a10b3e265a732c2510425398e16685bc9cc30c141bf4e558a0e3952461c5071185397e38b85ae9cbb076c14744cb899e132c1db833e9cb7147c27f854d0b5d39262d08e489cb319741744e57832a394672881529cab144c46b4e5384420a52461c5110a26230a6e5c5130a1e234260ecc1d0dde15646e54dc18aa23702728c5730c2a186462885a70aae0a42727c48714650a4e62882929c9b15c43504e4b81e60f7a724c3cb1579391e079854e9c33386427f47c781e21f1a63ac0cd18e939160fd8a4e85a7110c2d64135826a0b4c21b848d8ac216f2194c4a5093e0ca42464d959b2a0a5232fc6631949180e32f860302492af62b88abc9c8315c472087049c8703cc3cf4e418d2e380a71fcd851c050536093814c9c7b1a6430281249c77160c2dc4dab861a36aa6edcddb0b4d38e61d980b49c6f158421b4e2981ea153e2a78e289a97077c6a54e358c8e192434b85a70aaa0f826e1c0f51b860f826acc4431ab138ce020836c9c63167c2428509188b311424b4e2f832a063c40d47e58fca216a716c0b105b91bb6376842c9b3f009c00f81008b1b03cc2c64d838b4615cc6c14b3f8d2e1b2a2bcc579167e367a715c17f01c204ea714cc5d0dde19043488ddc9c4f156c1ef4d8787e2361a709c59d1c25388627684891c4138960ca81529673120c26b850f167137862768de09c4734e41f04dbd8afa36f225bcd670a8e07ec25b4e218b0a132270fcc510529387607a80f30f55101620484049a43007c0f241cd9a42073464444b5866612d2269c4d3099613bc19f4e1b883611e270cc5590521385e2b68571121935d62908d749c2b05dc05a4e138d421bbc6484d8f8aee363a3f2c1910fc935fe1f18d7f052936962718da48fe3160c2de4405880a0fcc3f843fd87fa1ff2708cacf08e22c126eec3df1b87156c1484d3f8ae203d469f4c978a1e28da2c7cc970b1d1b4626b8dc280f302e403c416d82da1b422e6c3ab0b99364e2be8ddc952f2a5c6c94d79874235e26c6c50f1b19378e0188de298eb094c63a4dad82de36b26d2c5091b4935ee1d68d7a99c702f46714d7384aa35ca655c0d71955082e123820a9bf70e746fd4829830620a2707c1831af937960178de49853095c6144d9f8a0e367a6b3c4d71acd35761308d5c90a703344294431830610c260fc259183d383609984389c1701940338d209c130ee412e80b48f0b054407a87849c0f16743814e0589da164c26584c904be0ed41ac870b094108b660d822c9c0703cc6c44d8d83be3632281c59f0a05380626c81dd0a2e352a6ffc25303ed3476012801b03c907060e081f4967f347462e4ad98766097429a4465877206242db8464950f06fc56c4a078a0e14442878a0694f329e45438b3e9bfb033413e46e38dc6151a218c0e9086134260628d08836b00f40da4dfb85fa0e1c1b94df985be0acc16e4db3897636ca697c0cb1b71) (ReplayFast.packedGroup 6 0x19e633c8c498a82294a33ccd0714b20eb46248d2f14be36d433c85cb199629347338253193d399e527824d096606e40f74c9f993e0bd452a4d5d8a822992624cc491976291a624c3e907d6297c530836b08ee107255dc54514a50c361d8830c94df0d7402f493b82ca058c49d8a4693a314fc531494f8866312249dcd4f149124e60fe889599962932152c64f05490d6e1ad8db2904f29bc55d4823929a0b0c49c480b929e0b0c49d47b193a2217c07a88fa8f5b1f1c405479b8f361eb441380f310451eb607780f111291e6e3d8879b01ea1eb25bdc38f070e29725b9cb7b16e609045bb4b7b847a091c5bd44c7876e35742638029068d043e0b283e9021d396e06983ec865f012c1974e1d876e0d1a439cc7d06ee20e600983348f4b1e9443980f310711f1e70e87c71079396616189369ca7039c09c4e49857603fa71ec0cd00bd384e066805c885f0b0c2174ac381ea310a53cca7915852b5610f821d15a9358e2b1856709912b062898d62950b2a145604d278146006402a454d8cea0cda273c27d04710a36014802705190a1e273854c81db0a1c0768290987315b426d8d26924b1ee43e680f50f3924862198c38913f24940ee889e913724840ee889a9c0b077c0ed88cc9bef15641474deb8bae37926f1c6710ccd371e05e86ab0712371a6e8c1711d45309643b80f310751a6e01b869a885f168c612430d861a10bc1c1454d83be15326e0c0cb03590c5662c83151c7535be1dc8d6e896b137425a4bd7850a0a4259dc39f07462f5a046c03b011929be59d8dc114dd2cee0a48a6e8e27059c06085e88ba7097410b45af8b3e141c2d786d309fe396c2a585d28b5f1c4c38185490b5d2a0e5418b87178e07ec5d54a83950608040fe8b9c95072de40ff8b7094e729cc0a38143150529ce539814916752b065608a5a9597007c02c4ac394be2b0c0a28ace957f2afc0a28aca95832b340a28ac094df29fc0a18a6e9b83051c59b4a3389d228ca6d1c1db03ba24926cbcd9711d6076c4554d9783be07744494a3389ca137c5194d7581ae04326b0c1cf0421342e1d88dae8393072425e81f299eb092c2ef4cdd830e0462659c06700ca29b2651c1651946042a64ac11d14a931ee1c78de5106e319e33785dc911300fc24e81e490bb22243d2819710b906ce0658179036531760608cdc98a71224276849e84b3072412c81f093bf1c2c01f80a700a922360fb80af0231040601e810090c3046408b80a51043006c02c47eb875e0c1c1a347179aea09cc38b47ab8f56277c3f5819110c11eae3d5888d031e20823d5c197032a1eaa613c2571962309a60ec34f19e927be1828e749357114c21b496d84c207da4a8cc5318cd15364a8854d1b81254660e858a861f159421b843b061e39d21f1ce3d07c518163028698927b0ec41be46b1889604b430486b08d8735d43618d66918715b4709484f896612ac5fa475f82ee04e22e3c2fd0072171a388c387106d1bde1a3802903e91bc60b983e71d451b461d58db48d8f0e7c1f48db48d5b032c24046ab874a0bfc19a46a981c2383a353c17319651a6e17d834d0d1f0f6c18d4663858239b22e7c1df0da1169662e86f70cc637122c6cbe709662f82152c283054912de241850f0e1e1c4438986c50d8e173c25b42cd823a0b322bdc5091d3d15d62848da28a8702ec6f14429809a37da1f6c04d18f50f7e0b38d0a86ef01346e843158b0a3812166c1651d45071e01f81c6844b0b340e8c5a5044a074472c42cd8d42172432e8c511ca60ba20a6c14d1d5e265c4c582cd136215ec3ec897d0b1a23ba166c2cd12a225f44c587d9056624f447782d19c060a0c4f742cd8fb20b34427818f07bd0b3616682d112fa053423e8453132e106c4b083f10ebe116422b80b506ee25b418a82bd118639221bbc08306ed0f7e168897d029a11f42298997087a262c1e483f10fb203c41ef868f0d32315c30c842902a601cc1bb838912d90b460a68480859b053424082d10a5e26ac215898b08a6265c1e6843d07e2106c4b0897d059a1a6c1f642d18856262c2298997079a02cc053814d0ebe316416082d112a212041f8841b12c225f4166865d191d10ae2c185b904c61fc21cbc5870a5e16ea173c0f519150b360a686910d4e11f421e8453132e37ac2148311062a0dbc1c9896c829b1f641668479131625f41e483f1029a25442ba85b90b7a098c160818b0ebe0e5c0d082e7109d0e5e166814d0aea16f40bd85b904c60b5405482b7035505362ba82cd029a16f2166c98b192a26c42bd839712a2069c3ec884f08060b321cbcc951362262c2bd8397192a26c44c5857b08a6265c1e68e67087a062c37786f70856198c4278ca5057a22ba215c56d0a8610ac094893d0d42144c15a88ae872f0e5c62e45438ada1aa435686ab0de2198c382858b0a860ba264ac4770aea165c64a82f312a1325617084770aea358262dc1a905a115d62c189b118b625442c389ab0aea062c26d858b0dde1bdc3208663194a22bc15e82b5109e24f44778c951915316e4c5858313621f6420181a7109e15d4166c7d9056624f4477828301de365a0a6c1a7109e1f640d4818b0ebe0b34168893d08ae3ac42b08583131626c4201897d01e2316c6c489970d3210dc30c814c9d63069c42782cd127a1d7c0d482d108ae1f640d1818b0b720ecc68084790872))) (q (q (ReplayFast.packedGroup 6 0x292c52c8a5f08e617343518a53041615dc75840e9849a291c085809d02d6292407380e90416294c013834709863572085c24d148e0344085867906c21ad4525420b849a291c026809b004e09b4129825504a2293c52b8a5102e2019c105844f0bc509b601080991c89082e312870d150d06fe30786590c6a06fc105826d19a50b7e211838314b9093604c8118848b085c15a8212813f0a8410b409b847600940f8823b00420264527823f14a63914527824b14ae08ec04c809b05be093453283b314ba0edc52d82ff077229841228a51047e294c1258a57013e034415082ad149210946d6860b0c2219d43418dfb14b2341c75b8eb28137093453283b314ba0ee4530824514a2092c52b809f013608ec06880250b52085c15082ad149210946d686110cb611342388ebe86ef11c40b48a5b073e0ddc2548a6306d6297c2908c2886ef11c40b4818b087a296c1cf853d14c60dac52f847f07ca30a4292878b06ed153652c8a5b05f60e7c02880710692113c04c83b10e22299433c8a4b019a391465a8cb704aa293c5288a570966059c2a68d508e2302641d886df84ae3912351c67b14b21a8c52d839f0d8e36d452383e519ba2982351c5450a82298c53284bb89761faa2e6c44f14ba2dec1ce83c68aef0edc04c82571a4e39121f6c4a7095a298c1b586de86ef113c02886791a0e292c52c816906963202106c249041906161bb8334821f172c543409981320d240878a5b0162029464f409981320e7452e810f14b6061452f823186c231020c2c099074229840c48a57030e291c0be8a4b03063554227847302421c446514099889e31d45278161147608c449c8a4b01320fb452b8185030206245238d5514c211c42e68c3914be0f9c63e810d049a17fc34686a30cb60f1c20b84151af2144472685771d2530e60878e6d14b517360878a5b18ea293c052812114be0d8475a43ed889e08c404c89391496043c52d8c75149e013c0b080b1014a092c2f2862107da291c0c38a6108e21c440cf8d2f0b991c4605280af05c20b8c13e8a528b9b061c2e68a6087db31d4527804f089e02640b0824b0bc618940878a5b03de004473683ed0d6b048452f4099889e043c52d8c75149e02c4034806501322974524830702fe06040c18a4714ae29842fd83e7067e0d8452f444f81823afa118c4a7021e296c33c8a4b0d6a0d8c1ae836114c6296452f8473089e043c52d87eb18ea293c0278161015e29745bd82fd078e1a24342866b0bbe1c44122823f149a294452981c30462084a35ac10f14b602c41a2444f80d23b0a087c10f1d8d05e61a58cf2821f0e7c0878a4702fe2924032816118ea293c0278179149603040c28a570496179435a85e30cea061c53080b1015e0d2437f8a5f07ca35e419c8d7b0b52129c29c8a64821f0e7c63a8a4f009e05840878a5f1272292c060844f07d629840c4818314ae292412580650bc619d476386ff86920dac1b38a630dfe2962227c939149603041cf8c75149e013c0b080a51d92295c0c08a4900ca30e422785e30cea0ce4657c34900b9113e61c893914963b2452b818914c211c41cf8c75149e0584058824d048a08fc5328a5114a6384c1a483390cee1ad422785a9195d30e60878a5f18ea293c0528c389d9324e4525839f0182043c52f8c75149e029412585fb187312b46dc8a62927331d449c410f98ea043c49c8a4a821f0fa41a7839f18ea293c0278161147603042398121021e17fc2fc867b0d1a1a8c19a83391af60f1c20b800f0a22178c11f8c38821f04840874ec7814a0172762c1cf042d3b0e3f58a5c9d8302fc75fc679149539b605880a51a5f0d8464fcdef00b131de2ff867b067131d60578c7703e1173605280af00aa00742e681f1149d173652f867914960484523817f1492029402a803f149a092c2e681fd14c530a61f286d1089e1ad433b45cd9856296402e836314b603042e649d187d60ce233cc9390cf2298c65e8a4d040231d45294939949e19e45318c2914ca274449c8a5293a319e44e84c29949e30a47368a529853095c64f46799d7e296c33c8a651a5e30a275fc3631afd3af617e8710985329546148a529d77094c52982611ab917ee0b8804d001a178c3748625002207ba006c00b001a17ea072c0e301c93ae629e8a629d6b016401f8a4d03f6384c5294e45819a02d26f9c1670482177a6a8c067048e178a49dc54514c5130675b80c100a20e74034893b14a6072426085e302ce05a40b18a5714c22924036854114ca354461d493b927629846838d6514b20334060839d1be6015452f801b183a1a2433a86c70236291a49dcd071aca03041ce8471078e1a2433a86ab07ca37cc52f44c1873a0bfc33a8337094e1aac060805100d207242608a6102d211c41f585df0bca291c34286b51d6a353c2a080a7015229245328539084a16a422644c1927607240288069073a03042f0867f0bbe1a1426080c1073a297c60e8d65098b0da475544c186d6306452684c114b63ae42358ce100ba296405280a9098a37ea260cced0982391275cc39d0d0a338452c8d6506960f1a0e4c23b047a08fc1218a51149e07245324eb786962964020834900b53ad61cf83c718563592759c337095a298a758c3a314c93a7e526820114a534be6978a4f1cdb32f4733c1fb149934be33c8a6504c212f40f9801d1869) (ReplayFast.packedGroup 6 0x33ea194c025005239ac194832c87fb3a646d3409d8f4a027407880f50f85027640280ef1215025e20a869f0cfa19c430f8335013a025c0cd43ed8e0216f21efc12318ba317c64243dd874e357a1cdc0db02750dde3fe894686b700cc05c81451ab604b219ec2ad08610cde01f805a85bf139428985210dc63802164cd2d09410a3e28888c284db0c6428a42538a1e0a1a128c511157909360788d30845303c4079883483ff07fc43680ef120d07fe07880f31065072650c81c9081a104450641f980e2098471c41f380e20ec46b641ef809a014455a41c99432287c50c8409142106fe0bb8dc0830b061440f880907e6204a0dcc1831d1506160c28e731001061620383fc825f0aec1598138825708a4668828e82230f2418c83dc821f06242334103874205d42ef40eb84c635c2074c0c10205027e23b813681330d24620400d813e129c095800d0132294a006c00d1275027e0068a630222043c52d800d14c603ac52784ad013207fc5294099821e296c04f8a65001a298c69386791496026412b80e9016a2974227839f06a20ee417f8a61066e11c433a8689078e33046b2412b801a298c088c0cd1575043e0068a63013e29942bb8aba81d700345318dff03823a7a04fceb9001b043c532800d14b600861b1800f9b66007c02d400d821e29940758a530392113c33c8a4b049a291c0b2804d073e026c52f836b001a32547558c1914b2293400785e30cea008404a83ed149d003e0338a5103f6293c25e81f8801b19e452584c114ba0934523800d0132003c1f58a61013e01945248e0f08660adc16c409f8cf2292c1268a47089e03ac52981c90136297c1b5839f02ca01342f18675004230647338a4e801f19e4525824d148e113c0758a530392026c52f836b073e0594007809f10e5003e0758a5303920934523839f0cf2292c0b2844f0136297c1b5800f030a027e1a5809e81370e7c0b28121069e0fa404d800f10e5043e0758c48813704841a7809a81d7349c08780eb14c9043e33c8a4b013215dc0748a5b09822972075ce131a0e296433c8a4b06c6296c1bb84c114c2153452e40e987661b7a04dc16507d2061204ac39f06961bea010c39f00ba338402d80a714b200741a582fb03e6129c19b401586060d6a006c02701d2296c00a8a49001a0e6c1d583a504da2982006cebf012a043c5328021089e00340758a4f01d2296c1268a47009a026c068801b02ca04ba087c01b0a8231345294095801a03ac52780e914b60934523809b012a04ac53284b30bf6295c12a8c48812b00340758a4f01d2296c1268a4701a202547608a5304ae09440888a6514a217f4259810e825700341268a4701360344131825d14ae29440b88cb8801b113c1268a47001a059475f400d81d2296c1268a4707d2297c026809b037e003453280210bc619d40758a4f01d2296c00d812a801b03ac52780e914b60934523804d013612cc00685e30c4a15040f78a5303722252006c00d14c20054524802700d229741d8825284db2974129c433070506fe0538cfc826f0ec4490400d801a293c075c0251d7607c2006c0e914b603ac53284b3049a291c0b983eb01360344227800d0dd103ae0758a53049a291c0b980e914b60fac04d80d104ae113c3748021802a2924013802500ce01a4528802114b903ae1268a4702e603a452d83eb009a026c068801b1d8219e4525854114ca03ac097cc7d0bd2048433d8a5f02571bfc02d40eb804a019c52885d3002a29240748a5b049a291c06882a1055a295c35386571a1900861d98217026e0e0a00ac0e914b60934523804d013601940b5802114a604ac76084a7002a29841f583ab0bd219ec4e8833b06920bec04fceab14b1005604f8a570042294c0758099002a29942db8df8813f008404f8a528043005453280210132095c2278e45002a29941268a4702d601940748a5b009a026c1cd83b3077217a452e8a610cf60bfc1f58eb7066904ae0748a5b073e294c04f8a571d820054532824d148e05ac03280e914b6026c06886e907d6321c530409f81d63b04012812f04a604ac04f8a50825f03a41cf8a5a81d73b0400a8a6501d6293c1268a4702d603a452d80d1004e02cc131825d14ae294415181bf04a604bc1d282de802b113c0748a5b075a0934523816b0136019402685e90cf6179c2e580eb149e12cc0f78541002a06e45298337149a0d2461640eb81d600940fa40eb804a31e4075420b8b6e330a075c4a714ae03ac53184bd041504ae0748a5b049a291c032816b01a2026c37483e914be0fac530804d0bce19642f0860907be0b240958a4b05c20504666425381d2296c1268a4700ca05ac068809b0dd20fa452f83eb14c201342f386590bc2182467b82a319a605041ef82e1199a292a105c0e914b629941d6824d148e05ac032804d0136034401380250132326c5298ec103e209642f085e70166294430486b7054604bc211838314ba13f46d6852b18e22982075c24d01d2049c26a80eb04c23322075cea91ac613242b280ea821702a419f40e9849a291c04d80d1004e03a41cd83b5075e0edc5308a5d14ca05cc034844f0dd20f9c52f810b06860d7c75c410b81d20ed4530824d148e0e6c0b9844f01a2026c1d78a5d00d21ba41f38a5f076e299419e8a550a7a335c53140e9804e0cfc07485ff0d1a0d2433c835d06c2)) (q (ReplayFast.packedGroup 6 0x2be4597811d16d51ea640f87a8925f24bc1618942949b2edc5c5821f154913063e787cd0fae1f2c3ea84c10fa5292e0598e2c86ef0ddc4c743d3803e00a403883d307011bce2ce86f29493147c50e4a47930224c64a282c3126127760c8818f13b928ee0908b22903f207c0ca87e89433124c4094a0d8ade31123f3c9510fcd15ee2bd8e4f09fd274628e89d093e33b1411c49eb80ee30423f9cb7b1aca2bea3f6c7ed07821fca4f3c3c5077e1fe24ecc9d9095612b45fb49d9974612a45d649c797da0e3c551478b803e0d0a25fc21d0f150c2e25f830a835b029c05781ac90eb21d4609854117b524ee1f58bf6923733b46b58e3a916b13b46cd482f97ee2eb42568c048707007c1c14803938e0e52400ce9b10011f662298da88b1f141c35045898866060c63944f789ee12921fbc58f0b120fda2c7c58f0fb223bc723897c8b1f13a4283858e8fcb09bc45a47a383ea007402d458f8b3e163a3cfc93b0f3e20ba196c32d1a2d15f63d18e2f0fca2762194cd91100509962be82648047008c194485b8182279a406c0c110b512560c0891a8917143c24a40ad804e02b2191c48b06451ac6032880c844b15cc112456d8b3e2b220b7c16f0d6110a605e8428896f13b42b6426589ca12da039c26500e50ca600e832893d302fc6f940e982d203a24f3c39f1839216e0b48c928b8f01a42e346438b46190a25ac58109691e8e42d87a3032e221a4e6cbed06962fd2400c80113991b462298eaf0da216f2401c453082a36a4297880293a3147c51a49c996ce29fc5af8b610f162c2a405c80b135d271e00f8088916703fc006449d8b46167c4594323864612724ddc4891b760c0c265445588aa11f24b9cd2d0939254642e818f032a2072490c3371d561292480c43f145d23d607a85149183029473b45198772095c05a422f8a3208ba432c52f0a5a02d237ac59d0de9053e0a7842c90af16fc0bd82d48feb2fd45518c0116521e2c5f647e1815202c40d547bb8f760e241c38a9a8f772fac1c78a9e85b33a9416c84590b791e7e49d8e428dab02241ca424d879209320a9c7f50566054a202c6d50d9d054e47a81530fea0adc3f089c90a1e10141458d3910ae03c46c489c68dc706546e2415392421fd4202895d056a0a2c28787050d2e185c3cf81530dc61eea0a9c28b031e03c40a98d8912020894460479f85161e7c4328e41105d24ee07a80f10f75248615b87f58fea24844ab49399a0210e2491c2170ba6096c2dd492191be1f24168895891eb27a447f850f05161b8a3fac28b1376143c37188f48517167c477859f13d6155c4f88e3f0fe903ee14580fa84db114c2dc411184da2cfc088491b855a04f23c5c3eb0f1503960728114896b121c25a491987921452285cbf1174e12cc5ff43718a160dc2485c0d71215244e1cf8334921f108c1be490b884604b246dc3eb1631230e36286411bee3632450cb8109662e2224ac48309ae125244dc56f167122562b582af1ac12226192849c8c17182c14885570ab6388a36bc4f10b26157c25045758aea1b5c2bd48799c0a226a43ac53d0a8a2f72439c06d1c291c0648c8701123520d605e80c31529208e551814916d1086e10d8a8882170c0c1ae810a90270e3c019834b05f602546f1831c8e231c4404a480d80c601a453b45af98ee04321d6c51f0b5d07261d6833880fb0e741c483c710ea01f20c2c1c9030920161f4878a90030f344e747ff8ffe2c6a1eac3e516490f4e2b583d507a51ffe2a08b2a87a70f4c01541e5807e079424488888ffb16ec23447c7977e0fa458d47c5873e0e8c1ce8c0e8f870c14192837e8f7f331424047ad8ae603d46ed47a587660dfa3c5c1790e23343c681470d80de382237cc0650df10aae0c082ab1ca51c06491844512250e361c6838709fd100e0ee88a087ef100c38087db07ee1f3a380c3f9081a2632201c7cd12e6100c4bf46ff95aa003237dc50f0dc510c60ef84e508611bc61d98dae8dd314442e846e389ca125a35dc183027911d635d865d032e11d463146df97062f0c0fd8ba688eb198c23a46d182f60fb235bc7c70f5a21e4077890e8d6b0af40658df48c7f04a431f8c8a83ff07fc3ff80f50f7d1a9e645818f12a11a8e3518c2501e203bc48646a390121ea407a87c48d070b0c46d467995da2d7408e8b228497092c1238b9a8227208c4d440e381c6044a04dc0c101350b4e2bf82d28457143411540ad804a02b232bc3a51b9905e61cf81788c4b047c378461187ca1b42307c063196504fe0bf813e88530d2c21445018b3a1402305c5711c69134e2c284d2815b006c056413588ba04d22fdcddf1d45179e0638d128b9b031c6f641b9886606e22e5c16b1ae915de12f81f68983120c26084d7167e09b22b6c5851c4236ec60b8cea831b063436e44b78a4212dc6de424d8ae209322b2c5130b9115362898bd8845f01dc60d822e85bf09bc16f44058ade15c44f44401880a20344f3880108022832295cd951acd14960ef8d951b1914562b88d3089fb15b464c449783be125a264c0330636319c03d44978ae61c0c2d386c90c9237dc24b44c38ae6389a260c3f3022112f62ce8e4085b7098c0c485b705b511fe0b2819a85b70aec16d444f82463212218c2831ba910562c384570a5a16e2208c325094901ce039821d151d0c2e185833e880f097c67c432d814e) (q (ReplayFast.packedGroup 6 0x222c47a8bab06aa234a47ac88b0692003c45cc8b91759234e1ac8ba09173033444fc5411739222e1a48ba306963aac5d0486381520e141c48e61174921862a18c1916e1036e0a081451686036c6be485d8922054a41bcb43103f353c589456f8ade351a3fec53118091f9e2c88bd28f3f1e7c3f7886301de23fa3e5c85d0fcd1c5616187148f6b147438547119aae1c343fe470b87ee26c235fc18f044a3942321c5130c85182e2b8860a8adb15cc2cf856d0ab2310a35ecc0312762caa33cc7c104a61a8a31ccad510a117263e983c10f951536219893c8a6f1724445445f8846117a299c5331b46234a299c1df113d133e6918d288997144c47a448f8312355a23ac5131d010cfe24484ed0b0a132c38580b304c20cfc71043fd81e6102423a82c98c821a44148855b1c950916283856c840309bc100422b83be153431c8c510d7e39742ac8d8c8403076c1158cd1142507f6139826f1171079600c89dc83c3032c61541cb8b3a1adc51e419191d2238c47286bd0f7104be5d783e7162d037e0288069074a178a029c0df00a60a7206fcc6b03162a640978ce117be00cc1c780df0cf22bb46f285d90cea19ac430834906d60d845f28be105f6078206fcda7007a0dac02a8be5019a0642029c05301be04be0978be30246036457640df80a6072c63580df019a3a9c54c8b7f19c22f7c681838f0bb219ac0f28da706d60d845f28be105f620da0f2c0530316046433c41cb80a631ac54c80df16fe017402a8041007a2f7c576812317c636e41b08be517c20bec63d40df80a6332c06f81918a8a2eea097ca3b17c5037e19b805318d6037c5408363098a2f8c54c8bdf0cd22f8206fcc1917c9014e02980df007e277c19b8055014e02a409784ef0b0a33841ae8dd30a6d04be19b84ef0b0a164c19b84ef13be16141b084cf091e079206fc05303fa046406f8a8b03223a6402e805b014e00740f8812e83230a5c164811901be2a2c0fe8ce100a6135473782bb0572064206fc2c90232014c0fe84d519c239bc2c284a718d60ff46d38c7f19fe0d8405380df099e123c122823913b614cc724820081bf16140e580df020108063da849304022f2a299ca97149a2ee450c8a90859307f426a8053045316142c941fd80a607f4277859115c907f602984a718d62a9c5c781fd179a0884540822918120d846f8422998d62a9c6708711180d07f66358aa700a6062c67f80cd103e2be402e805502923a6400d811b181a353c238815f045221ba0f0c09509ae0c72097c1fd15be047458a405380a60aec14b4053825e062c0f0859108360174052805b003604546d382970572014a0f0c11901fe2aca097c0ff12a20a5c15c80ff052e0784164803f02322a2c2c88041094a0642029c03f0082007c00e8c6b014e029405480cd00a60d04159812f12420844538853313b50b260c58c6b00aa028c052811515660ae4097859119c229c4164897303c50b26164853315172b5c08e8b0c83c331ac012801b00aa016c05380cd05720acc0f0821112a21644670811906c212944ed81918a66064443c49db96ee2e345458b0d17162dcc54b842892a30464559485d90ba25440c889da95cb017402d8da7014a006c08a8ab3956604740908af695672acc0918b2c9503302c091812115f203645974a518a1e294238ac5730b46141c28f83ad15021744387864b0b661094408464383b6190a35ec3f308860f241698c8d0e1e1c5434886bd1d063622296c5070a5a13fa56ac0f512fd2b4e2b98dda907317d433883eb075620e46f34119822e046400d8cc694fb05ec0be87f094cf29f458f8a670cd22c72565cbb1173129f60908a7d16ae19a45ac4ac988ee1d7c21b47e584e61f9255fc0b31961096612c8dff04711ab6356805c957b095462c4abb8aee25b462c48cd868a0d0c0548aca8f6b22e43da88cc956b2e8c1d58ba8954b2bbc1a58af0950b1adc290809c8b7716ec1a58a84953f141c47a4a9b87ea23d2544c32518960e6253fc51309be148453f4a878a2629fe6c08e8094cb15c42b988fe9473148451c4a0d918a03d441549a183be2cc244ec1df11391b3e0ef81dd1131172600686ff04422b92228c45106f224e2296c36f072504162b78104852715bc1494327810a0c9c1cc45098d9e1c3c53242938b920a4c50644fd83e62682270c45b0a5a36a2143c0291a41094e270825309fa142414344fd84a614242cf84fc84a7094c4774a77829a26ca539c59d0b9129966de83e51b25254617089508863143c21841ff828207fa1adc16306b516e671b85b894c709bc1174a6181ea375a52fc28d1b5529762a08bc680fb02f403e4a098b3a167c512491f877e282227ec91f09f9296e5bf8b9f03f62eea2fdc1730bf5139e63583948157338452d406f80de01ac05180ab09cd296e635839894b3010461a84808feb2ed43fa4a0384e629621cbc5111405073e0e78922859f0b3c1cb4a5984de22f2435ca5910d60f3443647b7918a20ac465824d0f6d29661e583c910f501de46580771401295e375848094ab144c73e4a538a0e325a528ce910b9109ee13d85be93cf007404449dd814601624d0c3b30b7116ee5398abf001907a661081e90b75252e09e8181030616f23f6c9e70fd9222e37f8ad28fd3268472c894a832f27743f4819711151fa63f489dd10bd293e1fc824c903f) (ReplayFast.packedGroup 6 0x242454640e597422e9c1a9800515ba0f6c00c87ef06c62eac2cd84e91011038e0e18baa81bb00045374021870a0e4401083c68147059423f83e90146186a06bc35d19d1031e11d80b4814719c42fa83350026043200ccc6b003100c629e8bac803300645d08001198100660008caf151a028c00c801b007e00f45b88add01ae2eac249800715060e3c019803116a2031c06e80e3174619ac1b0831f07b62e9a071c38f017a00c45a885d90d12338c1e38141028e11ac0df8b4281bb0e3c019803116a20cc417d8813063a27643338d6f0ce22ea40bc83eb01b732a458940d7800201741b58363174e19a45d140d18c020492063c3a307422eb46b78ba8806300040188b13023a31fc56e40a38002015203fc38f099100c66a78001000a2b740918031174d010e000803199fa33845d08b4315ba050c08d8ba9000e0d241b08ab5018211c4064801598d62a32003c00100b9001663f80018bd200145d480cb16a211c41d0888b016e018c02183c70d0e1a1434585d70c42001c406807b000200c40748b7119962e74133807e800f005456e80cb16a2001c0528141028a06d2021c38f10c62e8200ac0051752032c5a884710742222c05b802f029203245d088630a2e01ea003c423002a028c5a18007151a051447f4007800e108c0518b43002a05040638b5102862b7406e8042814717a400380150282039c052813901962d440a48add007a03ea00ac8ff018a2a340028ba90742001c44580b708e205a40518b9f01c62c4c0648ba101a2112c359865b0bf2188c166819b15ba048400a8ba681a300145d480a907d60f9c1ac8ba281930e3c28b8ce2814700145d480a3101a0b8c08540a3800a2ea40b484710742186c357844d0b5216ac6118bac80f301445d1400580f2032c5a88007018a2a34002814502922d0c56e80e701f900160028ba1018a2a340668b9d00f2001c0658b5101b6338c2ea86070a822eb405180e30556082c589890b1685028e0668b9d00f2032c5a88b9f05ee0b8c4204079800a2e8400380cb16a2036c44580b7028201e45a180cd018a2e745468033071e338c63485db0c4215045d682db173e0bdc17182410ee606744e283d108e60e7c5d38361174501e60a080051742001c0658b5101b6159c2b180b7014a03340628b9d151a00cc1c78ce30192176c3108541175a0b6c5cf82e3048206741de80e511ea1b7200ac3671b4d00160028ce1174d00160628a8d019a2e7400380cb16a2036c44580b7014a11cc03c8141028a00545a18ba50192394c1ce807d05420abc0008005194e2e6a03cc0d7018a2a3400380cb16a2036c62e86230d1a01e40518303060a2e8c5d2838910b501e606b80cb16a2001c06d8c5d0c3a175c23980c5151a03345ce80b700f201ec0688389060a2e9206dc16702ca2e7c0718b128147031454680070ac615a40518031005e2dc456e80dd038d035e0658b51000e159c2b180a502420394589401582920052068c007014e028c10c8221043a2dc45cd81c500960a2410840c9800e159c2b18569014e086410e8895173500861ce8ba4802b036c56e4007800e2e8c0668b9d0a8215145d680211755001e0628a8d00c6032c5a880cd173a03245d38015016e04fc5d08007070a0e245d283051a1615342118b43028a058c11e812d01a2035c08d8b12847b0e7c02884730c1a181c2f2861b04d60672003c39f01962d440628a8d01922e9c00a888b014a216c34486870cea19fc2eb8de515ba08f4003833507d2189c589423d818a2a340658b511bca2b7405b80a500f608f40a08145084606d61cd8b42827f032c5a880c5151a02dc1c7803310b61a2434386750cd6175c363869b00f62c4c56e81410369032600a80c91746031454680cd173a33845d0830b06d604fa185c0cd173a12e4028839f071e0d6c5cf830b04150d6e0658b51019a2e7403189e90baa15144308baa861700cc1c782fb073e0144445842306162d0c2198ba51bf61a04335885d06390c2e019838f01962d440668b9d07a20d6c12080d101aa2e7c56e82db01fb00f407e423d816e02946f2807b0cae234a0e1c545173903260858015015204fc1af830b19d900560648014827f15145d540c9975211c447f4015975200545d180c5151a23fc03180510742222c05b80a9019203a434283c7070a0e241c784631749032645c83a1111603345ce8241047a2e7c5cd83d30d121a1c33a867f0bae03245d282ff07121aac1ee837307d62d0c2118b13055a04fa064c0b7014e12ec2a18b710386347c2e98219055a032403f44bb870a0e3c25d43d3911602dc05483c70a8a0e141c48bab07a62e9225dcba1060a1e9225cc541175912563d28bac87a721c43d28ad909720f4a231ce61174100565d48463002a2e9425d810a819305145a1401587420054343867f0bae0324085c0cd17390326120823d173e2e6c0628a8d0192042c5d040c99bf6338c2118425028212545a14015911602dc1e38389070e2a345d080c9173a090c00a446388c617a60628a8c897715042a28bad09762eaa231cba90742222c05b80a900c60464589804d02e6177c2f486850cb60f1c1c2838f07122e845d284630846112c1f3835986b22e9a47fc0cb16a100562a28bad002a2eaa445c0a90692222c5d38353069e2e8466c8ba291eb013458948d395ba036c5d2488b8152))))) (q (q (q (ReplayFast.packedGroup 6 0x2d412a889e80632e9c1a48353069e2e846748ba280172ea4005801580fe039a005c36701f60dac5d08ba31756002c5a181831a4e00042a2853d173a14645d6400b9a4e001c5d280c1000a2b7401b82ff074a0144034800101aa050c0098a8d0a8a14f40058b9d175a2dc412b8c3b1d7a2e7c333816d0b822e6c0db82330425002e00085450a7a2e745d682571939001e0028add002a2d44003805f1519001e0058ba30462001a005c01516a201141c2800515ba002c5d080191482290c0428b4300ca03540b18143010e022c018807900e2000411d80b503122e7c1258241173a08cc4f382128117001456e801516a202145a1814302c60354032803100f201141c2800b174201c400c80011482290c6e782b7010e08ec05a8189173e093c1258c211759021e1a5839f05f6014406080370bbe178c63785eb0cce19d407b831d012a0764528408582b6000401884331c1e1aec00d82b5011100c6022800b17420d2c1cf801516a203041c2800515ba00645d4803102d211c40cd83c702861a245a1867501fa05e203cc04500162e841a5839f002a2d440608385000a2b7400c83b106f22ea4018816908e2066c1e3814102861a145a188391c562c4a022c08d057a3422018c007008a186c018801900162e8430f8675175200545a88007000a05e407e88390087010c589403180162e841a4834b18822e8a00ac015000a2b74086800719e22c4c04f8ba9000a2b74069800b17420064018804584622e8a018c34b073e379c1f585ff0cf633ca005c007000a2b740058a8d002605246198b508017002c0038d3d06ca2eac1d9803080170e44730400781ca0374546803b000e2ea45d3800515ba00045d183e50016022c1c28391174205e46f1869a8017001c5d48ba717460f9455a800515ba002c5a180d501ba2a3400c814102162e841c8809908da25640b7836908462eac37889d9099a203a003c07901ba2a341c88ba1070a2e9c0028add000e2e8c34d866b0d12216c65f8b50800f01e406e8a8d000e02141c88307008a021c1b188531b6612e45ce4087800a2b745b88ba717420f6c5d584a50b36124c2748a1a808b01e406e8a8d000e021c00080450dce038a003c00515ba2e9c06e8a8d00f20e445d083db006e0d4c1c2800b1686035400c8001007602240a08c850be619bc18f849103c6001406e8a8d00f20e445d0800115ba002c5a180d5070a00ec044814100322e9c642803706a60f6c2f9866f0d362e8c18f8b7109262eac1b1800680f301e400f8e7480f327bc5d083b1000a2b740058b4301aa03745468ba7003200040458141190a17ac303807916a20e040568423025a05ac06d4079800a2b745d3800b168603540b183de8017002c5d48079028204e203ccba701ba2a340058ba9076210cc6d88ba1000a2b7400c80791626034c64285eb0ce21b1c4a78ba280f3002c5d480e102350106335868910b5002e06e8a8d174e0dbc0028add003211b4048809302ae2d440b480970182066c30f861b0bf219f43128b1302fe002c5d0839101320dfc1d780790081002e060846d003205a40cd861f0cfa17bc30d807106de001456e800106a6113c004800b0082031c0744093812203745468ba708da10f40028add1a120e445d083db08f221ba048c0dd151a2e9c23683a1000a2b7400c81411a120e141c88ba1006e0f6c1a98091078e1a24335867d063e094c20c4091974e0374546814106de34241c88ba106a6001456e8037070a312c23683a1024e006404980910182030c5a88b9d020a08cc0228b1317362dc41f381bb0bf60f3c0a7409788de001456e801905f20c141838ba117460f6c1a683e5012d03760028add01ba017c5a8410d9686051c00940dd821a03745d083af174e001456e8013071e05040a38b43020a2c4c091894f1751048e05e83a107ce048a086c00706922e8c5d3800515ba006400980bd0282051c5a18105162604fc09b8ba908da043209fc00515ba0064235810d175204e62198e0f004e18a2086c3e901a60e7c0b988390b5e0434342869f078e105c26d828e820b1aa423c8c3680ff001456e805f8292004a020c6af0ce20e842368ba500320ebc1d98ba3175a0f9429e81c90962148448984170a46162c22483010df21bb2009c00515ba01fc009800114de017c0098305020a0e14020832b06d22eac29e8494820b2e8c1cf8013020a2e9c02f8099017a001456e802f0032000403d85d90bba19d42f7868d01f20f1c42d846d07e62d445d4833903e625641b48bab0a8a276412b8b9c81330d3c04c8ba280bf041400980bd000a2b74017801900022e941c4807b0bb217bc07c81390692017a09cc013000a2b740178ba7174a0e2405e807b0bba1a341ce8001078e0fcc6e38a6f1745041667080139742004c1a580e51745004e5d08ce30bb217bc00c800515ba00bc5218139174e004c1ec813f01ee041407d8ba2820b338c2ec866b0cea17541c7806300a20bec0bc8095063a17042c081d909ae143c1428104827f001456e807f81a6035441b401399c617642f780bd005e01fc00980f88273338c2ec85ef017a0f6c642801300fd048e031800515ba006400080d302e631f4751823b0bee21cc2eb8de516a102fe05f8198821b034c1f58dd91bcd042e3088e7f190903f61f5881e81cb000453780e501f700041b0805c81cf) (ReplayFast.packedGroup 6 0x5640d540259b22114c15982b900f63abc0d381a318b6010c0d48939016a1fc42de85bf06de095c12e8561135634143af80250036009c044837f08f2108403f8325073101fe1f88dcb03ce19e429b849d0f6e094c4688579119d01ee75784e1016202a405982b908a60acc0d384511272023c1d983af1cd213f423c82150b7216fc2b08ac91a9e0bbc17880250036322402b836b06ce1fd400184e9135901e661882ef0fe101c6139842e80db0c6424184d709160444362850880d713b4114405f81ea182a026c6950d321b4c3248e188097206450b840b13e9011e5ba8b84808b100c46a81db124d010e0d481a3059e105405a4041878225c201dc57f08860f241f9859d0ae2356448c87050de616c40b380c10d3a0e8c1278e5b07dd00de35188b2806b03c407788e280631484426402f935e14744d9401589ca0052010c59d0df500666f08c53096e012c65640158a1e09cc37d82e50aa63632009cd4f19ba3a1c21b40118022094c00984f9069213cc25381fd03c609dc1b4836305322de45de8bbf0072204c04a82fb152a19cc66a808c802707f4009827705322f1a009c4e9002309dc50181e30a660a645bc400b800e0682004c3f71405001e229826d04c616f2002c2830551000e000884f105d0006072800916a232ec5d1800916a20004589800307d60fa45d48ba7199e050463580131519000e001800515ba2c4c0698007174a2e8c17f83a500a200245a8806900221aac00585f70cfe175c32b8375084600545d48425168600640a08157151a00bc03d80bb0102170c5ce8219036e081c7328b9a803300245a88177069204ec00d8056802b2e8c0038ba505fe0e94589800300220cec00585f70cfe195c21185fd0cb2175c30484a70d5600245a8800102fa00543868b9b003200846438b9f00622d0c15986ba8063091c17084a702d60a8c16585a90a6100660048b5102fa00043868b9b000a2b74069814100622d0c67b8019173e069c2324031828200245a8800515ba01b40ab8d6f151a2e7401780bb00f500660048b5102fa00043868b9b000a2b740698019195633dc1508b9f04c61c1a00acba3000e2e9417f83a51626000c008833b001617dc33f8375090e195c2fe86590d560d240028add01a6014403480011482290c5d68d9d0a5212c427d85270aba2dc401a85c3037a00542138b42804300245a8817d000200da00ac051000e2e94034800515ba034c17f80350b8606dc0048b5102fa19fc32b84230692000400a8b9f02e200840188037836211dc1a78ba68063001456e80350bda175c0048b51003205040ab80f7151a075c040402185c20b2c1508821176500561568e168017001c5d28ba31626000c00886ab06920bfc1d2800515ba034c028800916a201a400c80011d46379c2e58dd102c22ea45a18b9f0aba2dc401a800b06ea1a042e281b703762e6c19e8c4f1b42096c64182ad04fe0bc422d85b5027a05744f8400b800201b461d8007001500460028add01a6001c5d282ff074a006400086730cee19fc62383751bce172c6e88ba916862e7c0368c3b0017367419e8c83055a16d40e7400396260e140028add01a6001c5d28ba305fe01440048b5100d200640008389070e2a345d080470bce089c2e68141168605ac00580c3173a30cc1198237174e2e6c5b883e9000606ec66d400b82d6001456e80d3174600245a88007174a002c2fb85f90c12037c096823b084a2ea40be8d1707722eb41218249173a08cc5cd400b82d6001456e8ba300122d4400c8ea307d230cc5d34009802a002423880c1000e2e941d3800515ba0d240058ba300222e8401b82fd070e0f1c34483610cd61a3c5d3401180160d745d1400b869201fc546800908e203040b48007174a006400082ff00162e841b38ba707ca244c33b86750c421a240108c5c8017001c5d282ff001211c406083a7070e0f1c344800b0cea244a005c009000a0f9407e83eb00862e9a004c007174a0e740058ba90062001456e8ba900222eb40008041173e0304004803b04961c340c18b43028603540c38b1302ce002c5d3801908e60f7c0518ba101ae2e8a004c00b174e2ea40038ba5000a2b74026800900a22c4c5d180d717420f6c02f403b975200445d683b900822e7c0b3800b174e001c5d28069000a2b7400c80010bbe186c03f8a8d00d600ec0a18b43030602d412b8b9d05c611cc0cf403b82ce001c5d280690bbe186c00c8c5c8023004403f8a8c8023002c5d4803100222e840208b9f049e002c5d38ba901ae2e8c0288167000e2e94034801900020304239871318da1a34010c1410042344a008c00b174e001c5d2800515ba00641ed8011009a00245898045151a00ec02fc387000e2e9417e800515ba00dc00c831b0cce19b433285f106e603e42118141028638ac5a1404587162cf2008c007174a01a40208b9f02ce093c0028add002200ec54680b9071637ac2f0403b86922422008c00b174e01045cf80c1000e2e940348167049e0bf40028add07b600dc00c85e30bc20ea42f7866b0c62186c18d838507162a3401d8d09011a050410c80bf190a2e740088d77041a2e6a020c07f151a002c5d38ba9000e2e940028add008a2e8c0388ba1070e010402f407180022ea403f8a8d00d630ec5d6853d17560da400a405f870e1a6a022c00100d630ec5d68189076a)) (q (ReplayFast.packedGroup 6 0x2b6a07bc1db0f362bac0fd87a315c503c603580e99b2e038e56d8b7d04de1e6a070c3f907fe25da06fc3b519de13bc61e40d798820e52067c3ff0faa14ac3eb40498576033c024898b090a149407087ce809301242c2859309da261a067c2bb01fe033c02485850b2613bc4ac84ed122a24143de83171d562bf2067c2bb1062033c3dc404980922392067c0f11209012615d80490f9e26244c38847090603bc292404981be13c42c9855f093e0aec06f80ff09e23a2406781d50572345408b87cf197a28240248831120a225c481857114c501262b9804910fe27fc53188c88093211c0778048819f037c06780ad89e202b42c940cf819e0ae40f140cf98d60aec01782b911ca03fc06782f5114e035c511809d0dfe08aa067c2bb01fe0ae447280cf02320aec06b880f013a038a073c7b903be1fea027c04f19e900d64928035108a03cc41640e5818207ec071cac515b6048455740df8f9e0aec06f80e191ca03bc42340df8d5a25647098eab121201746d38337119a046405380cb03ee030406f81fb130a103c56d40df95c60d4c57040cf83be033a06ec1db052a19143168e3081af261c2e78283056624ca069c59d14fd012626f8b0715720484568402f805e166c02488eb09e200bc46f83c50d5a23a2024c02f186223cc06b82df0572224a017c02f098a166a017c0d7186201244c7802f1352120c6c686cb0d2e260470187dc805f30c4024898f01ae30bc2cd849109e20214199802f07ea2602017cbf11ad600bc5ff404981ae034c2cb855f185e166c61880dd092213c404280df05720ccc15d84a300921bf41a18af081bf166c06e80d70a42034c26a85970abe128c0ea80df0572229a06fc4d108e9037606b85210b3a15cc2cd84d501be0ae406e40df81ae034c15c8d970a55037654388aa81af30bc06e899f078a166c61780d709e2257a06bc0d701a6166c26a8c2f186226bc4d181df0b3a143c14940dd81ba144c61782b91159037662a80d70b3630bc61880dd09e225ec4d789890b3a0f244268a9b12bd03766178c31135e167406b80d30b36135406e81df0525037661789a281b709bc4f540d7985e23b206ac0f10f71034e15d80d501a603d4079879c81a70aec069884481ab034c6178c31105a23cc4768c550a420642069c0350f7200d407a87cc819f076c4634095819e025474a82f3052d033e51984f3019e0af415d8010819f0a7433c8af48193095c55e40c789060442060ca6716b62c8408e8aea817f0c5c4f240878b0a3a5a011c41b09e20a5c2cd4019891213b416780190942021c01181f08177167c2c740b98a0e363a058c4f11d2a32f420840ad8abe2222051c1c104b1028626284e6813f001c16c40998a2634aa04bc0f5079604a431f86630549025620d8c30811b08841118e56803313b419f8323003102164b2895d010a13544ae8573011a0254276895f0a42025c45182b9128209cc4b085070dca381a04bc8430516144c0ed87ad12ad0256046884309aa258c64886ef0c821a4404a81d509ee0c446e18956812b210c14a80f512ad0216042809387ee258a042c7c905160214046884301de024615c88a3011f15cc2b281db1c3d023615e82b7114624b41008960810b259414b88b512be148426f80848117121c1b840898a92397a043c58509da26ec25040859b921ff2040c50f072d01fe4848eab0731009e47b8815004d01ee26f8bc680ef077c1398203118618aa021c0f312ed009e4df89771c7e1f7a012c3511599001e1fb8027056a001c2c380250da1009e03b807f0102009c00387d90a5e10540128d91010a04d405a804300f5021603f8025057d020607f807f8652001a013c0070fb2364420a852f004e02d40658eae80ef009414b4043819e3aba013ca7d08a9001e0038eae801701dc44040079b22114c0138043034a05544d584390ac2001c27e800a808703fc0134037817a0322013c0270102021422987f10b7e16f42b083f7135a10d43f5836f0a3600dc0218153135a294c0a6898d096a10142bd404388a616fc2de8561086a0ecc021823b004a26ac0bb83f703f2353c1b7851b0fe211ac2118349035601fc14d8141106a00040438aa117e612b41cf870b134e03242ba40878002013c41a85a908d6021c5348b230742018c0ba80a0810f0004027883508d6021c54e8bbf074203240a689a70a8a15d2043c17307560fac3c68e84810b020422985bd0ac216fc21a83b3014e14d2040c0cb02f600946c88453010203ac13183b305aa38340d5408182f6009c01281ab057a114c0128e3b002100de0128d91006e2afc6b94037819e114c2de85bf0ac2095c21a83b30085009e0128453004e033c01b82b51ad216fc12b82bd0fc2010a01bc27504f5009e0128453004e10e421a81770ac20fb4003826d02661f8429a4027804a114c01385bf02f609b42b089ab010200dc03fc157065900de22980271c7611e42df802504da15844d58c4f08420a6c1fb8d4f0fd601fc15e8036810302cc3f0813310ad01fe0128453004e38ec14d883508f216fc13685611356313c1fb8d4f0fd611ac2108349006e0504099885701661f0c5018bbd152a2cec06440378fc21a8c01b87c315ce2ba45588af315e212fc57740278766009c29a407b8d46280c57440439b22114c43980eb091a26aa013c0a7000e15844d580af004a) (q (ReplayFast.packedGroup 6 0x20c04380270e7a110c39d4027857a018404180870142009c221876881430af40308083010e019403382a70ca21b4c31d86550b3a0284058409980ca019c15386510c76018c04c40b180c6019c04c877a814301a4033850d0a0a152c2d3408780ca018c033877f0e82021c3b8408380c20af405080b10886020a058c7410ee2019403381cd0e9d021e04382a6812b018c033877f0e821dc404a874e8107019403180670ef21e5449b873d010e34da030c2bd00c201940338583016239a405e80830fe238ec0f48b4d19be03ac59a84710eb5020e05e80b11cd20af42c1806500ce03040638c5901062d1a05ac1cd0e8d020e52f851b00ca019c51f860f00c2035422e8e7502ba020c59a80b510ca07e412b875d0fd62d045a28b4905c612bc122877a81ab36141468628818f019403380bd057a02c4060860f0b6e2d3c0c48e690b06018423080c7061e020c05a82550a822d12063c30d0ad6019c0328b4f051a101c5a084d30eba1fac2598b488183160c0f440bd816206e43f8842b03020b52058c2bd0b0601940348067016207a45a540b1857a056c2c1806900c6019c0f48a9281431ddc3c782c30ed10276705874e81031d8c705874680930af403e80491d32106c15b875d00ca018c033848108f21efc0d2815d02b229b4358870d183e29ec53584b30fd629d2024c0490e8e1ccc15b874501621d22024c2b7013a020407980490eca102c0504081856e0202050c0a10e8e1ccc3a280b18b4615c4056c06300ce02642898c1a814301a40318067013a03cc69980490ed61cdc3b180070ee2026431b86b91a6a1db204ec06300ce1c7c38d871d012b382c043c6510c760262040c06500ce1ce40e6876680fb1d843aa800d07e201f415d872280fb01e430a8c510d2601f407a8ddc80fb1ee46cc874a80f301940318d2901aa0542035cd290e99013668c87868093193c70540418c2a1a4c61f875680671a8c563402f832e1ea2009c2bd1ca900360068087066e0aec00680871c26004c026840100d60ae40744013801a021c6d3400d9c9201240178dd3019e131455d804d018e038408c8c6b00260aec01a800d156e2b8c57e8aff03de018c0848107017a0e3c019839f05f625ac0f581ed18dd00be15d802f009201346358119018e038402082ed199633fc0668cc10162025402a801f00f200b417a834901020d8c3f583471c3a2c0c13c821900fa1f0435b809d09ae27ca03ec00d1c2201f2040c02f0092004c0268c6b0232031c070804105da332c67f80cd198202c404a8055003e01e417a80e71c6501e60508d4d01fa00d45848219001a2adc57e8aff15ee093c21440418092013406380e1023231ac0568c7f00aa3304384801d003e07d402080a1057601e401a80e515c501060568055003e012402680c701c202c406080490026013406380e1016202b402a801d03ea1c2456580951c66135404084430081030670e80c0815b012402680c701c202c405480cb118214ec05680e30576037c024804d018e03840098287065e0d1c1b680e7806a1354708808081c7040468e80df89e221d2056ce490092013406380e10a7602b42628874815b029c0fb8049009a031c07088c10a76032c05880ad01830d8c43a40ad8dae012402680c701c22b2c08c8c6b00260db405680c109aa07ec040847116a502c608c8c6b1d56016c6d3805d066e384c6bf8df1003a230406080b103ea02b40fd88db025d031e009804d0b9102566608094810323a44bb808101c21302040c081018e380c34a86c901be28b450281df063237a206fcd4b1339031e40d87f9018e2072067c3631be102b65658b0f07d62e52050c0df19cd0136356804d0901025638486d6809b013452c8cbd0dad0136050809514ae01340d38cbd14b231ac3dc804901e2004c23c80fb03be039c3e08e750fe5013602680a1812a037c23c4095803e30d2036c1f701661bda026cc6b1d3200bc04a81a705ea062c02480f1002632f411c804d186a007403685830566248a036c8eb11c223b4471806d11e501360098049140e03ec0ef87c1001a25a44bc89a3134a0fe470183e30a3a0e2c0264095834e012407881e301f9004e024802f015a1ee415c8013019e03c405082bb14b201fc3568e991d2a025417a83930a621fac6cb80e30d4a047c5428b108143295c009ce4918d6012400980ad0f7223a41ff82bb00f202840c180f88143004c15d807918d6012405687b911d20ffc07b8dd3014206e407cca79105903de460846719820ec41c9407982fa3702009c079002602b447482bb01fe012401787b907fe0bac17987f10162110c35b8d8b107901e615d80ff009202b43dc88e907fe31ac08c807901621c0421f85831cc620cc4a58a7881632c14599811d16dd01e6024802f0f7223a41ff82f5035a01e465e8c350e0236dc56540ad8572012405680f1019e02c407b80f91d32386c74a81a91b2e04143f58cef003e0c8436a410581fe03ea07cc0ad01f203dc05880cf009203c407f80fd9b2e03ee01a86a481f303dc0568c4108f212041da8ce70352336440140f798aa02b2078ccbb19ba11ea058c0ad00ff02c403f40cf83c602c419b40ad857203c406780ad03c5033e078808705720aec72480f70092365c07c80e1006a033c3e940f789e234ea078c2b90576392420083371c2603c407b80f9806a) (ReplayFast.packedGroup 6 0x2f441a88bce80af01f420d890880a7001c00a40518b3e01ca025c05316b900564738975002a076c3e880f3052a191c34b8e8c804b139403b401591520af400a4023877e01aa00ac0150fa1006618b806a802b00540118e4712e9005600a80231ce220cc483818f081a169200ac019002a019c011859d01722752011c99911ce0064068801500d600940118992804b00540108066802b0054034802503fe00541a4801900ae275c0258051142d01ce28380b680af104c03c4025802a20cc442841300e6153c4364015802a03441a486ac802b037c00c83f100e6009402b8015031e25144008e4b05a21a644db8649052a076c15a88b6802b0fc406f886b10da02fc441807f002a219c2ce825080ff01fc06840578032020c4e94025803203fc06f807300ae16441a48d7f1be20094568405786922b1c3f08c3300ae37bc55240df9222006447c8833031e241c06f86051b31037e48381ff08160492068c8490032239c4a489910ae61b8c32e80bb132d02f61f880b680e703bc079886c803300640394079909238a44ba4019930625d400c83c9001a0fc405e859d05720acc03c87a109961eca05ec59d10661ee44838911149e144c15c889881270d4c03540918a3a28e2042c9d1146101ae035828b010a1bec46f406b8126054c2c1806b1bc212dc18a84ed098e26ea035c95f11be01ac4b080bd010901ae04880930516299406889411146144c56086a105821b8462c851b00d503463e4809101262db446f894112ae0af4068884281230a2c15d879f0122237a023c0471711035648f89f681a303cc1f88051831e014406840c784ee2de2045c3f711e100161fb8005018e160c2c38d1107ee269c1fb89ad01aa001c1fb8a2b0b5229dc4cc851d0116226c2b7896f06221ae42964005818e160c002814d11e2141c2c188b1057a0ad431c8d83127d00162c188f1018e001c2c18a2b0b0e26b4688855f0b5229dc4cc851d011625bc002895314aa135426e888912c500162c18587135a121c15d82b310a2001449f408b8a3a022c35c86e881b70fdc4bf40c787ee031a06ac483090e28da063c58311e2160c063859f1361031e2c18587135a34440638e550d4222c43da86e100d5031e06a80c70b060af44c689b110a20f2454f40d58b0625fa063c583030900de547803704362a52042c08511bd02fe0ef80be818313b42c289ec817b13644d040b79886156c28a404f866e3aac2514027804e013a01dc027007502d60138c6c8163009c0814017804e005a056c0270b8902861378273117d027622b87108133076c06d40958302060c3f840819d8a0f5c10b4015802a264c00c8080810f1f9c5ea4083831e21ea040c99b0b062db44f684ed0fa2266c033834912360204473401991ce1f4400c8015132500664cd800d00ce0d2400c891b01030d244ba8995130603cc2758333010216446d38af08103369c580401592ea020404180151335020e04082731336020403384e30a1e23bc1728da48103021c04089750d9e143c03384e3062e1264366862f010638c444c408380ce00341f886cf017e1f42040c0870d9e143c03384e3139e23e418b8081056e020a043c8e700ce25d40ef82b90fc6102c05f4083886226da040ca6110b101f60068b6c80f30b4449a40679336019c039c3f7133101ae26f847480d30fdc48e406791ce256c2c1806705c200540358069142901ae00a806b05c2160c1fe80731cf628a2039c58305c201a2035c2e10b06005440b806989e227b2033c7d1130625d41688949056624d2028c0f3059100de5478073043e2de2016cdf100ba032c5b480cd178e02dc4848aa317ea01441cf805b066e369c755802d170e2bd45f689c7139a088441187c9006e09a40c6406587ee1f6a031c7bb12d5018629e854517910136447851f112100ce14f80ff035e00bc01940498ae2169a020c22d0712140a013c3f7004e01f43a94027808201243998049004e010403280630e36063c077814b0c2e19846e240498092076c3a140498e8615cc138806300ce04ac2ab80ac804f009c391404180ca01a4024861318ae013402087588093009c0248722809b346421683cd0f05012603c875480830134020874f00820124013807d000e1c843a388e91a36065430b87490cc2349404040418082018402682b50ee10106003875b00d601f43a987551a3603d4020406b80fa009c392804d0e62001c39480490b061c9c1fe871880c3009c2d180610e4215cc70586550b4e009c283872a80c3018403280630106001c474806b12ed020e026806500c61e2404186530c2e34a43a74083809a0272030c04d00c2012403280671a36184c3258e0b054e0b043a4874f0103346c30c86c10fe210f43a583f31d590186013807d00ca018c030872480d7133c70540618e8e382c32986171a521dd2026c2b5009a01a40338d350db61954030807d0101018603480671a6a1b6c32a80651a6e1d42026c07d056a009c032806300ce1cac3b6877b1a6e194c30b878511dd01263cb804900fa1df4013872f00d2019c2cf8507009a1c142e886170d72346c69a8793000e1e62026c5730e9901263c88787004e1cbc032806300d60194034861318ae0132013c76100fa012415b8061057a02543a882bd004e019c39a8065010615fc32680b481071ddc15e873505860262013c061057a)))) (q (q (ReplayFast.packedGroup 6 0x16c57780a9003e01ac1a08af08087365c0234041800a372429c890f0006018a01dc2bb11de2394471882d000a167c3dc800d07e2141c1264039808623a2019c445088221f2017cd9b0009006e1a383090fd601e200bc0010a1636fc1f383d4802b0fa44c44013800a00340d78c31139215f43d587cb18c21b0c132846d0fd1004647486fb110d002e0f98009815e3192002c08b00120ae4002814d0016038c073808500c9002e2ce8009028605340a58ad28013006c0a6870b0b3e002407b809f0026042a004c0050e1600cc004801b0b3e02fc07c81230ae205342d38649011e0b9c07782b5021100260a6801b0066002404585710e16167c2d386550c9202ec387800b002a147c008401585ce03a2008c5710b3e169c32480f5052a1c0c369861900220b0c16280d11586017c0768bd70ada156401c84ff05fa171c00b860d0c6a354c2a88d291b5a1bca008c5710dea1544561400b8e1602dc05c804d0586204438a83ad0b66049c1b7801480131c2c2cf801b056a002428f8087028a033a004c2b5001200cc2b8814d0e16006c05d86e10016151c0348011005e2a2407e402f806615c438582b501761b84387814d002200242a380690cba002c01d80eb020604141698c8f1b8a0b140c9802e80230ad4008403b856a006c544403380161c2c2cf801b01c62514083812900660ad40788147025a344452a8a8900d1002e385800b128a167c071812900660ad40788271003602446888141045d00ce4a2814d01be0484139808900e1002e38580330016053400d80b90b3e0444009ca4f00c9002e01d80e50ae21c2c2cf82b501761c3c0058d490afe2b04056400b80761c2c0a680e50a3e15c4539869318a200cc16382c501160ad41c2859f00360534020812700260f240058d3f0139004e2cf814d00363514369857101761974024801307860eec652805101ea03cc08e80b480a30f8414885590719012600d859f029a046c07d812b1a7e2b4c1f080ed17ae15b403a8d53062601ca020c01b056a053406482c10b3e15c41388041040a0ac404a8281158500ee019870b029a006c2cf8109017e0ad407780490c7a026407c4033829a006c072857114e6314401980bf05ce03e2019c14d00e100be2bf85ad088e02c4342813e80370adc00d802f057a03ba017c0e10c86022a00dc08b0ae6053407085a30e0618ec38582bd019208240ed8c148027130c009809d007602da009c0f500350016009802f00660acc0298051000a044404681168067004c092802f00a61684028806500660ad404e8947015a047c35f403380260494017805300a2019400280330222014c046c097013900ce06f89450d4e0242009c05100ca004c08b402f80a2019406d802f00270adc009808d022100be028810d00ca036c079840900660acc07f81af005e107c567403380a2044403280db011a047c15c803281b7045c028c0db02a2019407980510e15054603283f1030a0fe4240818b02a21efc24085130d6a03c20a8c0530b4215cc0a88d8301be0ad404780f082a3014c2d08143024a251415e85a70cbe03c20a7c989088a24020a6c5070e150516047814501c5005621e80148297076c0644149878225da0a3c50101c5051606780f5016d050e15d8034828303dc0ed80f0827f0d241e3406b869601aa09ec34f00d504ee1ab806a82730ccc035413787f601aa09ac42308d1005621c8014826710ec00a413186f60052097c0ff0395006e0ca801a825b0fdc4d3403387ee00ca026c3f70099002e1fb800a805f0fdc017412b87ee2832094c3f7149104961fb86a282470fdc3d8412187ee283a08fc3f71ca904761fb872c82370fdc39f411787ee2842088c3f7138104361fb8a1e82170fdc48b410987ee26e2083c3f713f104161fb8a0082070fdc3c040fd87ee21a207dc3f7105503e61fb88fa81ef0fdc48640f187ee2312077c3f7117903ae1fb8a0a81d30fdc4e140e787ee289a072c3f71369038e1fb8a1c81c30fdc49f40df87ee26f2068c3f70edd033e1fb892a81930fdc45840bf87ee217a05cc3f710a902de1fb8890815b0fdc465409f87ee20ea04ec3f7110102561fb885081230fdc43b408d81e6360a009c3f70025021e1fb88d70a3e2362042c3f7097a26d2041c13100290206048808480ff09cc4aa407d84de09cc45d4079886a0052039c0ad0c6501a6275806a80cf106c006405787ea01aa00dc01b044a395a00dc1d11c4a185430b8c510cc20a5404682e8800f01e422b845900fa106c0f2800701923912003c07d0836242402b80070b223064067801b00ba016c01b80a7003a084a00dc07d000e164403e841b1212020403c847700d6015c02d8da7154a006c041879a800f01f420d8909010201fc03c847708ae01ac1f88057000e372419b807300ce016c6d3801b003e01a41be815f0b761e6c3f9882480e701f420d8df080cf019c1aa834b155a2e5c110808680cf019c0398351155608845c9408380d2057a040cce100f901fe03e807908ae106c0038ce100b60e0c1c9407980fa106c6bf847c80ef15cc4034073972208845544069800e160c04a809f056e04ea02bc07d00ae106c19b405780ae033402b80c900d2003413e40698836017202bc0070b06015c11c807300ee10ac0344077800e116404e4073814e015c11c80070b0601a615a808080cf) (ReplayFast.packedGroup 6 0x600081e300e6001c0698d9716f1001e0008073000e099403e8b7903ba2272005c00100e601b400583470dfa0d8c541400b876e0ed405580c70016003e03880908017000400381e30085002600081e3003601cc2368879170202c45bc4001808a021c00780ab0012033c05780db0016004415a8000802301141b180908003000400380ab002202fc05a8003002e01c421e8265016d0046591858d17c200545f1400b98d6002406780ab01b6021c057800701b2353c65d815f104e0ad405c803117cd0026022800f0156004c037804f06d2002403485630abe002c04c809f064e0e6465d86eb02fa0e4c11a85890762074c7548135026200aa005c00908d60114027836906c601c40098219015631ac41a823909021efc23c80cb0e1a00440058cbb0091002e022800f0002001c01181f30f8a1eec09f800b0d09008e0078001010e001c055820f016a014405b81df11410046063848e8017009c163808c801331ac0038045009e01c4055800b06c600241b7805300360da42ce802301b2353c056815f0266209c22f801100660392011c00906de1eec0118087015614c400d80070b3a1ffc1f489fd0df6240a005c045009e0da41cc8045009e0d8c009800b0036021c05582b50a6202ac0448087004a00b2005c01b008a013c1b48013001e001c05580d9197e0ad40448a5b0182002c04e40538ac201a2027c013001e2a0a009c091007e004c02a404997c62f8454c8bdf100a2c8a009c04506d201c468e836303aa021c10c80ab014a02a406280cb0a76028415a8115057a12042338012808b021c014c09100d213d42af804e801f021c0078007015615dc0e0806d12da223415a8091005a00945ff8b8300522f8a016c00701562fdc5c08be100533a3c0ef80b700e22422012c00701560094747802916fe077c04089088053148405a402581562f9c0228b2a801f021c051400b88e62d7c1ed8ac6800f024400580ab001e001c034808f1bfe034405783450a1626ba007c087000e024c09e80cd1c7a01643c58be8800f021c055800700ca02440078273178604f45df8d411212018c1ca80d4801f024426a80ab000e24a40328071146a09cc2878a45092d001e0488007001701c40558024800f00b4003825f04c202cc05581f50052003c5e4800b09ea0d0405e8bbe801702ac5dd8bc303ea00a4038800b056a0d1c44687c7017d01161f480be800f07dc0558045000e01ea022c0ab005a01c4012c8f313520094033402d8156000401687f70dbd00b605584f50aba126c054853b01ce12cc0558345000e2efa007c0ab000d002e05581e3008a0122004c0ab0036003c016802300a6015c061839f00fe0024000823f011623040718bf900160ec403b84670136061c595408b8a62300a004c0ab011600241308c02811700b40fb407f8156006c007802d0046014c2a0805680ef006c0558b6716c600241d88829021e119c59b8b5d030e2c2c0fb83e90db2000202bcbc1178a0ec4460800b01c6043c2338b5517922eec0c3824f01362c6a029c023001e00b400d80ab07ca262402b8a4500a611b447489fb1442144426f852100ed015e011801b07ca0372016c079012d008e5df800f015615142a08bf517ee01e4298400f8036015c09d813d005a003c0f0806300fe2efc239802304e6022a007c01b027600b409e809317d22ef4007854101cd015e484801b1d56035c09e801b177e015c06ec27300a502c61f280dc8037006c043c08f00d1006e055801b17f6230400480e3010e3a82040c0710101006e07680d101d602ac0748989029e10f4058801b04aa2fc463083eb145e2c9c056847116c903b60758ea081d302ac2988bff01da2fc4285852117fe03a45fe80ab017a02ac5ff81c101022e0c0ef88f2817b01c409c80bc81db03a45fe80ed01a23a82076c363068903a607480eb17fe12a42558bf10dee0002075c0ab0a6103a605580d1178614fc2988bfe81cf2ffc0498bee81cb11cc5b340e38012350a05ec51d144901fe5b2813d16c1015e02b813712ed003605e8970800f003403f4005800e001203ec00d00f9038600687ca81bf00140068e7881bb00343f240db801a3a72069c00d03f903460068abe819f003465040c9916a0012037c00d00dd031e0068a4a818300343f440bf801a0dda05ec00d125d02ee006857c8173003441f40b7801a044a05ac00d101502c60068dfc815f003461340ad801a06ca055cc310009028600682dc813f3a54002409d801a24c204cce1b0009025e2cc8004812b106c00240918b360012047c585000902360068942811700344e54089801a0b5a043c00d04f9021600681ae80f313bc0024075801a2532039c00d04ed01c6278800480d7165400240698b2e0012033c00d12a9019600689e080c730ac0548cd880bf003414b402180422112029c00d128d0146006868311b9012600680a1018d008601088e3001a25144bb85730dc6197405d897c804300840028007130100864718005001a15cc4a28007004225e4060897b0e2e291c15a80d3114900ee3018dc4801b012401d800d12cd00ee0248149057200140338143009200ec03480dd1149003600280ab0019012615d803b009201442cf87a680a300142ab85550076361c006404d8df61f52024c1430092144c28382b9115d0126002800d017a00ea023ceab00ba)) (q (ReplayFast.packedGroup 3 0xd8402a810119ca367c06f80a70152230404181f518d20102003c0050012001c038808501fe00bc01a8af5158e137c07040098012002c0028001010a03fc01a8ac701c202ec26c836b15e9002e047806b00f200260028007883a0002002c005000e0024064812f001601343dc400b8002001c07f80090016025406483f1004200345778019109601d40c7803a801b3384000400b800e00d2004c001000e03fc04a8035008d001e0008095000a35fc4848e1300ba338419b805b1b4e11f40af8399014e028415e801d056e162410887bb006e003402587ae8003021c0148007012201c4000843d08f1001e007800b0012) (q (ReplayFast.packedGroup 2 0xc047807900d5000e0038003057a01ca001c009000231ac67080050006007c005836b1b72011c1cc80a911fa1fb41bf80f30f76278c01c400b800600740fa803f1505000e000800500b601541b58361014e029405480df03ee119c29c800313121af40308a5c801300046358ce1000e00146d3803d06d6) (ReplayFast.packedGroup 0 0xbe04640008005083a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18954 : (runProg 6 (evenMask 217) (s18954,get4 s18954 0) p18954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h46 h56 h64 h68 h76 h84 h90 h91 h94 h104 h106 h107 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s18954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4861 u76 76) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z983 20),(R Z5723 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2251,(R Z7766 u28 28),Z2251,Z2251⟩,Z3433⟩,⟨⟨Z272,(R Z5027 u107 107),Z272,Z272⟩,⟨Z1235,Z6937,Z1235,Z1235⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z3665⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5354 u90 90) u107 107),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1674 1),Z7156,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2741,Z3875⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1921 u117 117),(R Z7524 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z3032 57),Z4545⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4888 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z5801 u107 107),Z1088,Z1088⟩,(R (R (R Z2292 u76 76) u106 106) u107 107),Z3472⟩,⟨⟨(R u7 Z317 7),(R Z5207 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1447,(R Z6998 u28 28),Z1447,Z1447⟩,(R Z2610 u122 122),Z3727⟩,⟨⟨Z553,(R Z5397 u90 90),Z553,Z553⟩,⟨Z1739,Z7244,Z1739,Z1739⟩,(R u56 Z2830 56),(R Z4059 u90 90)⟩,⟨⟨Z788,(R (R Z5493 u27 27) u91 91),Z788,Z788⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z7589 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4953 u27 27) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1137 7),(R Z6409 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2404,Z3564⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5249 u107 107),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1553,Z7061,Z1553,Z1553⟩,Z2649,Z3764⟩,⟨⟨Z652,(R (R Z5431 u27 27) u91 91),Z652,Z652⟩,⟨(R Z1814 u67 67),Z7320,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u56 (R u40 Z2888 40) 56),Z4251⟩,⟨⟨(R u65 Z840 65),(R Z5557 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z7691 u28 28),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3317,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨Z194,Z4990,Z194,Z194⟩,⟨(R u71 Z1174 71),Z6898,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2449 u107 107),Z3618⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5316 u27 27) u90 90) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,Z7099,Z1606,Z1606⟩,(R u56 Z2677 56),Z3827⟩,⟨⟨Z705,(R (R (R Z5450 u27 27) u91 91) u117 117),Z705,Z705⟩,⟨(R u68 Z1853 68),(R Z7446 u28 28),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2956 121),(R (R Z4363 u27 27) u91 91)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5646,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2161 u46 46),(R Z7734 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3384,(R Z4826 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4866 u76 76) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1032,Z5746,Z1032,Z1032⟩,⟨Z2255,Z7780,Z2255,Z2255⟩,Z3443⟩,⟨⟨Z294,Z5037,Z294,Z294⟩,⟨(R u121 Z1279 121),(R Z6949 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2535 121),Z3691⟩,⟨⟨Z500,(R (R Z5376 u90 90) u106 106),Z500,Z500⟩,⟨(R u65 Z1700 65),Z7169,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 Z2777 62),Z3879⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5476 u27 27) u91 91) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1928 40),(R Z7530 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3071,(R Z4587 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4931,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1097 u30 30),Z5817,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R Z2316 u46 46),Z3505⟩,⟨⟨(R u71 Z322 71),(R (R Z5214 u27 27) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1472 u30 30),Z7009,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2619,Z3737⟩,⟨⟨Z609,(R Z5411 u90 90),Z609,Z609⟩,⟨Z1757,(R Z7255 u28 28),Z1757,Z1757⟩,Z2838,Z4095⟩,⟨⟨Z804,(R (R Z5498 u27 27) u91 91),Z804,Z804⟩,⟨(R u7 Z1993 7),(R Z7594 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3211,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4958 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z6885,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2422,Z3570⟩,⟨⟨(R u71 Z363 71),(R Z5280 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1574 u27 27),Z7073,(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2660,Z3780⟩,⟨⟨Z663,(R (R Z5435 u27 27) u91 91),Z663,Z663⟩,⟨Z1818,Z7336,Z1818,Z1818⟩,(R u57 Z2933 57),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u65 Z849 65),Z5592,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2086 57),(R Z7696 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3325,(R (R (R Z4801 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5010,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z6907 u28 28),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,(R Z2453 u107 107),Z3633⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5320 u27 27) u90 90) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7118 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u56 (R u20 Z2684 20) 56),Z3833⟩,⟨⟨(R u7 Z714 7),(R (R Z5458 u27 27) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u68 Z1860 68),(R Z7451 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2963 121),(R Z4387 u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5666 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2198,(R Z7741 u28 28),Z2198,Z2198⟩,Z3390,(R Z4836 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1070,(R (R Z5759 u106 106) u107 107),Z1070,Z1070⟩,⟨Z2261,Z7849,Z2261,Z2261⟩,Z3449⟩,⟨⟨(R u7 Z302 7),Z5056,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6973,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2560,Z3708⟩,⟨⟨(R Z519 u27 27),(R (R Z5382 u90 90) u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1712,Z7214,Z1712,Z1712⟩,(R u62 (R u56 Z2786 56) 62),Z3883⟩,⟨⟨Z771,(R (R Z5481 u27 27) u91 91),Z771,Z771⟩,⟨Z1957,Z7539,Z1957,Z1957⟩,Z3117,Z4643⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4943 u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5853 u117 117),Z1103,Z1103⟩,Z2334,Z3519⟩,⟨⟨(R u71 Z331 71),(R (R Z5220 u27 27) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1499 u125 125),(R Z7043 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2630,Z3752⟩,⟨⟨Z632,(R (R (R Z5421 u27 27) u91 91) u106 106),Z632,Z632⟩,⟨Z1765,Z7279,Z1765,Z1765⟩,(R (R Z2872 u117 117) u120 120),Z4119⟩,⟨⟨Z808,(R (R (R Z5504 u27 27) u91 91) u117 117),Z808,Z808⟩,⟨(R u71 Z2018 71),Z7627,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3234 u64 64),(R (R Z4774 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4964 u27 27) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),Z6889,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2429,Z3594⟩,⟨⟨Z387,(R Z5299 u117 117),Z387,Z387⟩,⟨Z1589,Z7080,Z1589,Z1589⟩,Z2664,Z3787⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5439 u27 27) u91 91) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u40 Z1824 40),(R Z7413 u28 28),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u57 Z2941 57),(R (R Z4315 u27 27) u91 91)⟩,⟨⟨(R u65 Z856 65),(R Z5615 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2102 57),Z7710,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3337,(R (R (R Z4805 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5015 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1197 56),Z6923,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u40 Z2463 40),Z3642⟩,⟨⟨Z453,(R (R (R Z5325 u27 27) u90 90) u91 91),Z453,Z453⟩,⟨Z1640,(R Z7130 u28 28),Z1640,Z1640⟩,Z2706,Z3860⟩,⟨⟨(R u7 Z722 7),(R (R Z5463 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,(R Z7491 u28 28),Z1879,Z1879⟩,(R u62 (R u57 Z2971 57) 62),Z4419⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5676 u107 107) u117 117),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z2242,(R Z7750 u28 28),Z2242,Z2242⟩,Z3417,(R (R Z4840 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4881 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z5772 u106 106),Z1076,Z1076⟩,Z2268,Z3458⟩,⟨⟨(R u7 Z309 7),(R Z5200 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6992 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2586,Z3715⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R Z5389 u90 90) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1729,Z7223,Z1729,Z1729⟩,(R u62 Z2792 62),(R Z3975 u76 76)⟩,⟨⟨Z779,(R (R Z5486 u27 27) u91 91),Z779,Z779⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7561,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,(R Z3121 u122 122),Z4731⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4947 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1125 u118 118),(R Z5859 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2345 u110 110) u125 125),Z3530⟩,⟨⟨(R u7 Z336 7),Z5241,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7051,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2644,Z3757⟩,⟨⟨Z646,(R (R Z5425 u27 27) u91 91),Z646,Z646⟩,⟨Z1790,Z7298,Z1790,Z1790⟩,(R Z2876 u120 120),(R Z4215 u106 106)⟩,⟨⟨(R u1 Z814 1),Z5519,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2023 71),Z7653,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3258 u125 125) u128 128),(R (R (R (R Z4784 u27 27) u76 76) u90 90) u91 91)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4983,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u71 Z1167 71),Z6893,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2437,Z3611⟩,⟨⟨(R u65 Z415 65),Z5312,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1602 u91 91),Z7088,(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R u20 Z2670 20),Z3806⟩,⟨⟨(R u94 Z681 94),(R (R (R Z5445 u27 27) u91 91) u107 107),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1846,Z7437,Z1846,Z1846⟩,(R u57 Z2946 57),(R (R Z4339 u27 27) u91 91)⟩,⟨⟨Z873,Z5632,Z873,Z873⟩,⟨Z2145,Z7727,Z2145,Z2145⟩,Z3375,(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117)⟩⟩,⟨⟨⟨Z268,(R Z5020 u106 106),Z268,Z268⟩,⟨(R (R Z1231 u84 84) u120 120),Z6928,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3649⟩,⟨⟨Z462,(R Z5344 u90 90),Z462,Z462⟩,⟨Z1659,Z7143,Z1659,Z1659⟩,(R (R Z2718 u84 84) u120 120),Z3866⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1899,(R Z7512 u28 28),Z1899,Z1899⟩,(R u57 Z3020 57),Z4443⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z5715 u106 106),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z2246,(R Z7758 u28 28),Z2246,Z2246⟩,Z3425,(R Z4852 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4862 u76 76) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z5732,(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z2252,(R Z7767 u28 28),Z2252,Z2252⟩,Z3434⟩,⟨⟨Z288,Z5030,Z288,Z288⟩,⟨(R u57 Z1242 57),Z6938,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2509 57),Z3670⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5364 u90 90) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u65 Z1689 65),Z7159,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2743,Z3876⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5473 u27 27) u91 91) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1923 u117 117),(R Z7527 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z3045 121),(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4921 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1089,(R Z5802 u107 107),Z1089,Z1089⟩,Z2295,Z3475⟩,⟨⟨(R u71 Z318 71),(R (R Z5210 u27 27) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1461,(R Z6999 u28 28),Z1461,Z1461⟩,(R (R Z2611 u118 118) u122 122),Z3732⟩,⟨⟨Z559,(R Z5402 u90 90),Z559,Z559⟩,⟨Z1744,(R Z7248 u28 28),Z1744,Z1744⟩,(R u56 Z2832 56),(R (R Z4063 u27 27) u91 91)⟩,⟨⟨Z794,(R (R Z5494 u27 27) u91 91),Z794,Z794⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z7590 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4954 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z6411 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2407,Z3566⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5264 u117 117),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1557,Z7064,Z1557,Z1557⟩,Z2651,Z3775⟩,⟨⟨Z653,(R (R Z5432 u27 27) u91 91),Z653,Z653⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7322 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u56 Z2891 56),(R (R (R Z4255 u27 27) u90 90) u91 91)⟩,⟨⟨(R u65 Z843 65),Z5586,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u56 (R u40 Z2046 40) 56),(R Z7693 u28 28),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,Z3319,(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4992 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z6899,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2450 u107 107),Z3619⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1614,Z7103,Z1614,Z1614⟩,(R u56 Z2678 56),Z3828⟩,⟨⟨(R u7 Z707 7),(R (R Z5452 u27 27) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u68 Z1854 68),(R Z7447 u28 28),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2957 121),Z4371⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5653 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2162 u46 46),(R Z7737 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3385,(R Z4830 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4867 u76 76) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,Z5752,Z1044,Z1044⟩,⟨Z2257,Z7792,Z2257,Z2257⟩,Z3445⟩,⟨⟨Z295,Z5040,Z295,Z295⟩,⟨(R u121 Z1280 121),Z6950,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2541 121),Z3692⟩,⟨⟨(R Z514 u27 27),(R (R Z5377 u90 90) u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u65 Z1701 65),(R Z7192 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2780 62),Z3880⟩,⟨⟨Z758,(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),Z758,Z758⟩,⟨Z1931,Z7531,Z1931,Z1931⟩,(R (R Z3093 u28 28) u64 64),(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4935,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1098 u30 30),(R Z5833 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2318 u46 46),Z3509⟩,⟨⟨(R u71 Z325 71),(R (R Z5216 u27 27) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1485,Z7014,Z1485,Z1485⟩,Z2620,Z3739⟩,⟨⟨Z620,(R Z5417 u90 90),Z620,Z620⟩,⟨(R Z1760 u106 106),(R Z7256 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2851,(R Z4107 u117 117)⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5499 u27 27) u91 91) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1995 7),(R Z7595 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3231,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4960 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z6886,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2423,Z3589⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z5283 u107 107),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1577,Z7074,Z1577,Z1577⟩,Z2661,Z3782⟩,⟨⟨(R Z673 u30 30),(R (R Z5436 u27 27) u91 91),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u40 Z1819 40),Z7337,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u57 Z2935 57),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u65 Z851 65),Z5601,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2089 57),Z7697,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326,(R (R (R Z4802 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5012 u106 106) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1191 56),Z6919,(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2454,Z3635⟩,⟨⟨Z436,(R (R (R Z5321 u27 27) u90 90) u91 91),Z436,Z436⟩,⟨(R u94 Z1633 94),Z7124,(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R u56 (R u20 Z2685 20) 56),Z3854⟩,⟨⟨(R u7 Z716 7),(R (R Z5459 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u68 Z1864 68),Z7459,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4391⟩,⟨⟨(R u20 Z921 20),(R (R Z5668 u106 106) u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z2207,(R Z7742 u28 28),Z2207,Z2207⟩,Z3412,(R Z4837 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4874 u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1072 u117 117),(R (R Z5760 u106 106) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2262,Z7851,Z2262,Z2262⟩,Z3451⟩,⟨⟨(R u7 Z303 7),(R (R (R Z5193 u27 27) u90 90) u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1312 u28 28),Z6976,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2576,Z3710⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R (R Z5383 u90 90) u107 107),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1717,(R Z7217 u28 28),Z1717,Z1717⟩,(R u62 (R u56 Z2787 56) 62),Z3884⟩,⟨⟨Z772,(R (R Z5482 u27 27) u91 91),Z772,Z772⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z7544,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,(R (R Z3118 u122 122) u128 128),Z4667⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4944 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z5855,Z1105,Z1105⟩,Z2336,Z3521⟩,⟨⟨(R u71 Z332 71),(R Z5231 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7044,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2632,Z3753⟩,⟨⟨Z635,(R (R (R Z5422 u27 27) u91 91) u107 107),Z635,Z635⟩,⟨Z1773,Z7287,Z1773,Z1773⟩,(R (R Z2873 u117 117) u120 120),(R Z4191 u90 90)⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5505 u27 27) u91 91) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2019 71),(R Z7633 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3235 u64 64),(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R Z4965 u27 27) u91 91),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u71 Z1161 71),Z6890,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2430,Z3595⟩,⟨⟨(R u1 Z389 1),Z5301,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1595,Z7083,Z1595,Z1595⟩,Z2665,Z3801⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5441 u27 27) u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u40 Z1829 40),Z7419,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u57 Z2942 57),(R (R Z4319 u27 27) u91 91)⟩,⟨⟨Z859,(R Z5617 u107 107),Z859,Z859⟩,⟨(R u121 Z2126 121),Z7714,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3341,(R (R (R Z4806 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨Z247,(R Z5016 u106 106),Z247,Z247⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6924,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R u40 Z2472 40),Z3644⟩,⟨⟨Z456,(R (R (R Z5326 u27 27) u90 90) u91 91),Z456,Z456⟩,⟨(R u94 Z1644 94),(R Z7134 u28 28),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R (R Z2714 u84 84) u120 120),Z3861⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,Z7501,Z1893,Z1893⟩,(R u62 (R u57 Z2972 57) 62),Z4425⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5679 u107 107),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2243,(R Z7751 u28 28),Z2243,Z2243⟩,Z3420,(R Z4842 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4883 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z5777 u106 106),Z1077,Z1077⟩,Z2285,Z3469⟩,⟨⟨(R u7 Z314 7),(R Z5201 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z6993 u28 28),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,Z2602,Z3718⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z5390 u90 90),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1734,(R Z7238 u28 28),Z1734,Z1734⟩,Z2825,(R Z3983 u76 76)⟩,⟨⟨Z780,(R (R Z5487 u27 27) u91 91),Z780,Z780⟩,⟨Z1977,(R Z7568 u28 28),Z1977,Z1977⟩,(R (R Z3123 u122 122) u128 128),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4950 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,Z6031,Z1129,Z1129⟩,(R (R Z2346 u110 110) u125 125),Z3531⟩,⟨⟨(R u7 Z337 7),Z5242,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z7058 u28 28),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2645,Z3759⟩,⟨⟨Z647,(R (R Z5426 u27 27) u91 91),Z647,Z647⟩,⟨Z1791,Z7299,Z1791,Z1791⟩,(R Z2877 u117 117),(R Z4219 u107 107)⟩,⟨⟨(R u1 Z817 1),Z5526,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z7688 u28 28),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4787 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z4985,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1169 71),Z6894,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2441,Z3613⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5313 u27 27) u90 90) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1603,Z7091,Z1603,Z1603⟩,(R u56 Z2671 56),Z3809⟩,⟨⟨(R u94 Z686 94),(R (R Z5446 u27 27) u91 91),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1847,Z7440,Z1847,Z1847⟩,(R u57 Z2947 57),(R (R Z4343 u27 27) u91 91)⟩,⟨⟨(R u20 Z875 20),Z5633,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2151,Z7728,Z2151,Z2151⟩,Z3376,(R (R (R Z4811 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨Z269,(R Z5021 u107 107),Z269,Z269⟩,⟨(R Z1232 u120 120),Z6931,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R Z2503 u110 110) u128 128),Z3651⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5350 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),Z7146,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2722,Z3868⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1902,Z7513,Z1902,Z1902⟩,(R u57 Z3021 57),(R Z4455 u117 117)⟩,⟨⟨(R u20 Z971 20),(R Z5718 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2247,(R Z7763 u28 28),Z2247,Z2247⟩,Z3427,(R Z4853 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4863 u76 76) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z5733,Z1023,Z1023⟩,⟨Z2253,(R Z7768 u28 28),Z2253,Z2253⟩,Z3439⟩,⟨⟨Z292,Z5034,Z292,Z292⟩,⟨(R u57 Z1244 57),Z6939,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u57 Z2512 57),Z3689⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z1692 65),Z7167,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2744,Z3877⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5474 u27 27) u91 91) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1924,(R Z7528 u28 28),Z1924,Z1924⟩,(R u121 Z3046 121),(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4926,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1092,(R (R Z5813 u107 107) u117 117),Z1092,Z1092⟩,Z2310,Z3501⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1470 u30 30),Z7001,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2612 u118 118) u122 122),Z3733⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z5406 u90 90),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1750,(R Z7250 u28 28),Z1750,Z1750⟩,(R u56 Z2834 56),Z4071⟩,⟨⟨Z799,(R (R (R Z5495 u27 27) u91 91) u117 117),Z799,Z799⟩,⟨(R u7 Z1990 7),(R Z7591 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z3181 62),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4956 u27 27) u91 91) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z6495 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2413,Z3568⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5275 u106 106),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1562,Z7068,Z1562,Z1562⟩,Z2656,Z3776⟩,⟨⟨Z654,(R (R (R Z5433 u27 27) u91 91) u106 106),Z654,Z654⟩,⟨(R (R Z1816 u67 67) u107 107),Z7332,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u56 (R u40 Z2897 40) 56),(R Z4259 u90 90)⟩,⟨⟨(R u65 Z845 65),Z5587,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z7694 u28 28),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3321,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4993 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z6900,Z1182,Z1182⟩,Z2451,Z3620⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7107,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u56 (R u20 Z2679 20) 56),Z3829⟩,⟨⟨(R u7 Z710 7),(R (R Z5453 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1858,(R Z7449 u28 28),Z1858,Z1858⟩,(R u121 Z2961 121),Z4375⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5663 u106 106) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2194,(R Z7739 u28 28),Z2194,Z2194⟩,Z3386,(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4869 u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,(R (R Z5754 u106 106) u107 107),Z1046,Z1046⟩,⟨Z2258,Z7794,Z2258,Z2258⟩,Z3446⟩,⟨⟨Z296,Z5041,Z296,Z296⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6961 u28 28),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u121 Z2542 121),Z3696⟩,⟨⟨Z515,(R (R Z5380 u90 90) u106 106),Z515,Z515⟩,⟨(R u65 Z1703 65),Z7206,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2781 62),Z3881⟩,⟨⟨Z765,(R (R (R Z5479 u27 27) u91 91) u107 107),Z765,Z765⟩,⟨(R u40 Z1936 40),Z7532,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R (R Z3094 u28 28) u64 64),(R Z4615 u107 107)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4937 u27 27) u90 90) u91 91),Z35,Z35⟩,⟨(R Z1100 u30 30),Z5838,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R Z2320 u46 46),Z3512⟩,⟨⟨(R u71 Z326 71),(R (R Z5217 u27 27) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1487,Z7020,Z1487,Z1487⟩,Z2623,Z3741⟩,⟨⟨Z621,(R (R Z5419 u27 27) u91 91),Z621,Z621⟩,⟨(R Z1762 u106 106),Z7261,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2868,Z4113⟩,⟨⟨(R Z806 u76 76),(R (R Z5501 u27 27) u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1996 7),(R Z7596 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3232 u64 64),(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4961 u27 27) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z6887,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2425,Z3591⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z5292,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1583,Z7075,Z1583,Z1583⟩,Z2662,Z3783⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5437 u27 27) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1820,Z7340,Z1820,Z1820⟩,(R u57 Z2939 57),(R Z4307 u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5608 u106 106) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2095 57),Z7703,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328,(R (R (R (R Z4803 u27 27) u76 76) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5013 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1193 20),Z6920,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u40 Z2459 40),Z3637⟩,⟨⟨Z446,(R (R (R Z5322 u27 27) u90 90) u91 91),Z446,Z446⟩,⟨Z1637,(R Z7128 u28 28),Z1637,Z1637⟩,Z2694,Z3858⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1865 u104 104),Z7475,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4407 u117 117)⟩,⟨⟨(R u20 Z924 20),(R Z5671 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2210,(R Z7746 u28 28),Z2210,Z2210⟩,Z3413,(R Z4838 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4875 u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1073 u117 117),(R Z5762 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2264,Z3454⟩,⟨⟨(R u7 Z304 7),(R (R Z5198 u90 90) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6982 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2581,Z3712⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5384 u90 90) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1723,Z7218,Z1723,Z1723⟩,(R u62 Z2789 62),Z3885⟩,⟨⟨Z774,(R (R Z5483 u27 27) u91 91),Z774,Z774⟩,⟨(R (R Z1973 u104 104) u118 118),Z7548,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R (R Z3119 u122 122) u128 128),Z4671⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4945 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1110 94),Z5856,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R (R Z2342 u110 110) u125 125),Z3524⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5238 u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7046,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2634,Z3754⟩,⟨⟨Z641,(R (R Z5423 u27 27) u91 91),Z641,Z641⟩,⟨Z1787,Z7295,Z1787,Z1787⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4195 u27 27) u91 91)⟩,⟨⟨(R Z810 u76 76),(R (R Z5508 u27 27) u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z2021 71),(R Z7650 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3256,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z4977,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R Z6891 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2431,Z3596⟩,⟨⟨(R u1 Z392 1),Z5302,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1600 u91 91),Z7084,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2666,Z3803⟩,⟨⟨Z679,(R (R Z5442 u27 27) u91 91),Z679,Z679⟩,⟨(R u40 Z1830 40),(R Z7434 u28 28),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u57 Z2943 57),(R (R (R Z4331 u27 27) u91 91) u106 106)⟩,⟨⟨Z864,(R Z5628 u117 117),Z864,Z864⟩,⟨(R u121 Z2128 121),Z7716,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3372,(R (R (R Z4807 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨Z265,(R (R Z5017 u106 106) u117 117),Z265,Z265⟩,⟨(R Z1229 u84 84),Z6925,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2477 u46 46) u64 64),Z3645⟩,⟨⟨Z459,(R Z5328 u90 90),Z459,Z459⟩,⟨Z1649,(R Z7135 u28 28),Z1649,Z1649⟩,(R (R Z2715 u84 84) u120 120),Z3863⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5465 u27 27) u91 91) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1894,(R Z7502 u28 28),Z1894,Z1894⟩,Z3018,(R Z4431 u106 106)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5685,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z2244,(R Z7752 u28 28),Z2244,Z2244⟩,Z3422,(R (R Z4845 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4884 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z5788 u106 106),Z1079,Z1079⟩,(R (R (R Z2290 u76 76) u106 106) u107 107),Z3470⟩,⟨⟨(R u7 Z315 7),(R Z5203 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z6994 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,(R (R Z2607 u118 118) u122 122),Z3722⟩,⟨⟨Z547,(R Z5395 u90 90),Z547,Z547⟩,⟨Z1735,Z7240,Z1735,Z1735⟩,(R u56 Z2826 56),(R Z3995 u76 76)⟩,⟨⟨Z782,(R (R Z5488 u27 27) u91 91),Z782,Z782⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7578 u28 28),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R Z4736 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4951 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1132 7),(R Z6131 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2401,Z3534⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5245,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7059,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2646,Z3762⟩,⟨⟨Z649,(R (R (R Z5427 u27 27) u91 91) u117 117),Z649,Z649⟩,⟨Z1797,Z7300,Z1797,Z1797⟩,(R u56 (R u40 Z2884 40) 56),Z4227⟩,⟨⟨(R u1 Z819 1),(R Z5549 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z7689 u28 28),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,(R (R Z3260 u125 125) u128 128),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z4986,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z6895,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2443,Z3615⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5314 u27 27) u90 90) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1604 u91 91),(R Z7097 u28 28),(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R u56 Z2672 56),Z3823⟩,⟨⟨(R u94 Z692 94),(R (R Z5448 u27 27) u91 91),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u68 Z1848 68),(R Z7444 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2948 57),(R (R Z4351 u27 27) u91 91)⟩,⟨⟨(R u20 Z877 20),Z5636,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z2157 u46 46),Z7729,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3380,(R (R (R Z4812 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨Z270,(R Z5022 u107 107),Z270,Z270⟩,⟨(R (R Z1233 u84 84) u120 120),Z6935,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3661⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5352 u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u1 Z1666 1),Z7148,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2735,Z3873⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1919,Z7518,Z1919,Z1919⟩,(R u57 Z3029 57),Z4463⟩,⟨⟨(R u20 Z974 20),(R Z5719 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2248,(R Z7764 u28 28),Z2248,Z2248⟩,Z3428,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1030,(R Z5739 u117 117),Z1030,Z1030⟩,⟨Z2254,Z7774,Z2254,Z2254⟩,Z3441⟩,⟨⟨Z293,Z5036,Z293,Z293⟩,⟨(R u57 Z1245 57),Z6942,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2518 57),Z3690⟩,⟨⟨Z497,(R (R Z5374 u90 90) u106 106),Z497,Z497⟩,⟨(R u65 Z1698 65),Z7168,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u56 Z2774 56) 62),Z3878⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5475 u27 27) u91 91) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1925 40),(R Z7529 u28 28),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u121 Z3055 121),(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4927 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z5816 u107 107),Z1095,Z1095⟩,Z2313,Z3503⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1471 u30 30),Z7007,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2613,Z3735⟩,⟨⟨Z599,(R Z5407 u90 90),Z599,Z599⟩,⟨Z1751,(R Z7253 u28 28),Z1751,Z1751⟩,Z2836,(R Z4083 u106 106)⟩,⟨⟨Z800,(R (R Z5497 u27 27) u91 91),Z800,Z800⟩,⟨(R u7 Z1992 7),(R Z7593 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4957 u27 27) u91 91) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z6884,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2418,Z3569⟩,⟨⟨(R u71 Z362 71),(R Z5279 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1563,(R Z7072 u28 28),Z1563,Z1563⟩,Z2658,Z3778⟩,⟨⟨Z657,(R (R (R Z5434 u27 27) u91 91) u107 107),Z657,Z657⟩,⟨(R (R Z1817 u67 67) u107 107),Z7334,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R (R u56 Z2900 56) u64 64),(R Z4263 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5589 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z2052 40),(R Z7695 u28 28),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3323,(R (R Z4798 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5004,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,Z6906,Z1184,Z1184⟩,(R Z2452 u107 107),Z3632⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5319 u27 27) u90 90) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7108 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u20 Z2681 20),Z3830⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u68 Z1859 68),(R Z7450 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2962 121),(R Z4383 u106 106)⟩,⟨⟨(R Z915 u90 90),(R Z5665 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2196,(R Z7740 u28 28),Z2196,Z2196⟩,Z3388,(R Z4833 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4871 u76 76) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1051,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1051,Z1051⟩,⟨Z2260,Z7822,Z2260,Z2260⟩,Z3447⟩,⟨⟨Z297,(R Z5052 u117 117),Z297,Z297⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6972 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u121 Z2548 121),Z3707⟩,⟨⟨(R Z518 u27 27),(R (R Z5381 u90 90) u106 106),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u65 Z1704 65),Z7211,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 (R u56 Z2783 56) 62),Z3882⟩,⟨⟨Z770,(R (R (R Z5480 u27 27) u91 91) u107 107),Z770,Z770⟩,⟨(R u40 Z1937 40),Z7537,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R (R Z3097 u28 28) u64 64),(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4940 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u30 30),Z5846,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2332,Z3515⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1490,Z7039,Z1490,Z1490⟩,Z2629,Z3750⟩,⟨⟨Z625,(R (R Z5420 u27 27) u91 91),Z625,Z625⟩,⟨(R Z1763 u106 106),Z7263,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2869,Z4115⟩,⟨⟨(R Z807 u76 76),(R (R Z5502 u27 27) u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2016 71),Z7614,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3233 u64 64),(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4962 u27 27) u91 91) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z6888,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2426,Z3593⟩,⟨⟨(R u71 Z368 71),Z5298,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1588,Z7078,Z1588,Z1588⟩,Z2663,Z3786⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5438 u27 27) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u40 Z1823 40),Z7342,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u57 Z2940 57),(R Z4311 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5609 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2100 57),Z7705,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3335,(R (R (R (R Z4804 u27 27) u76 76) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5014 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6922 u28 28),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,Z2461,Z3641⟩,⟨⟨Z452,(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),Z452,Z452⟩,⟨Z1638,(R Z7129 u28 28),Z1638,Z1638⟩,Z2700,Z3859⟩,⟨⟨(R u7 Z720 7),(R (R Z5462 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,Z7483,Z1871,Z1871⟩,(R u62 (R u57 Z2970 57) 62),Z4413⟩,⟨⟨(R Z943 u27 27),(R Z5673 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2212,(R Z7747 u28 28),Z2212,Z2212⟩,Z3415,(R (R Z4839 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4877 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1075 u117 117),(R Z5766 u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2267,Z3456⟩,⟨⟨(R u7 Z306 7),(R (R Z5199 u90 90) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6983,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,Z2582,Z3713⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R Z5388 u90 90) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1726,Z7220,Z1726,Z1726⟩,(R u62 Z2790 62),Z3886⟩,⟨⟨Z777,(R (R (R Z5484 u27 27) u91 91) u117 117),Z777,Z777⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7550,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R (R Z3120 u122 122) u128 128),(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4946 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z5858 u117 117),Z1114,Z1114⟩,(R (R Z2344 u110 110) u125 125),Z3527⟩,⟨⟨Z334,Z5239,Z334,Z334⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7049,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2635,Z3756⟩,⟨⟨Z644,(R (R Z5424 u27 27) u91 91),Z644,Z644⟩,⟨Z1788,(R Z7297 u28 28),Z1788,Z1788⟩,(R (R Z2875 u117 117) u120 120),Z4199⟩,⟨⟨Z811,Z5513,Z811,Z811⟩,⟨(R u71 Z2022 71),Z7652,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3257,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z4979,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u71 Z1165 71),Z6892,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2435,Z3609⟩,⟨⟨(R u1 Z398 1),(R Z5308 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1601 u91 91),Z7086,(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R u56 Z2667 56),Z3805⟩,⟨⟨Z680,(R (R (R Z5444 u27 27) u91 91) u106 106),Z680,Z680⟩,⟨(R u40 Z1835 40),Z7436,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u57 Z2944 57),(R (R (R Z4335 u27 27) u91 91) u107 107)⟩,⟨⟨Z869,Z5630,Z869,Z869⟩,⟨(R (R Z2131 u106 106) u107 107),Z7717,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3373,(R (R (R Z4808 u27 27) u76 76) u91 91)⟩⟩,⟨⟨⟨Z267,(R Z5019 u106 106),Z267,Z267⟩,⟨(R (R Z1230 u84 84) u120 120),Z6926,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2487,Z3647⟩,⟨⟨Z461,(R Z5333 u90 90),Z461,Z461⟩,⟨(R Z1657 u128 128),Z7141,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R Z2717 u84 84) u120 120),Z3864⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1898,Z7503,Z1898,Z1898⟩,(R u57 Z3019 57),(R Z4435 u107 107)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5701,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z2245,(R Z7753 u28 28),Z2245,Z2245⟩,Z3424,(R Z4848 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4887 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5800 u107 107),Z1082,Z1082⟩,(R (R (R Z2291 u76 76) u106 106) u107 107),Z3471⟩,⟨⟨(R u7 Z316 7),(R Z5206 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z6995 u28 28),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R (R Z2608 u118 118) u122 122),Z3725⟩,⟨⟨Z550,(R Z5396 u90 90),Z550,Z550⟩,⟨Z1738,Z7241,Z1738,Z1738⟩,(R u56 Z2827 56),(R Z3999 u76 76)⟩,⟨⟨Z783,(R (R Z5489 u27 27) u91 91),Z783,Z783⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7588 u28 28),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4952 u27 27) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1135 7),Z6245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2402,Z3563⟩,⟨⟨(R u7 Z342 7),Z5246,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z7060,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,Z2647,Z3763⟩,⟨⟨Z651,(R (R Z5429 u27 27) u91 91),Z651,Z651⟩,⟨(R (R Z1813 u67 67) u107 107),Z7303,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u56 Z2885 56),Z4245⟩,⟨⟨(R u1 Z823 1),(R Z5552 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z7690 u28 28),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4791 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z4989,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u71 Z1172 71),Z6897,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2448 u107 107),Z3616⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5315 u27 27) u90 90) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1605 u91 91),Z7098,(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R u56 (R u20 Z2673 20) 56),Z3824⟩,⟨⟨(R Z700 u110 110),(R (R Z5449 u27 27) u91 91),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1852,(R Z7445 u28 28),Z1852,Z1852⟩,(R u121 Z2955 121),(R (R (R Z4356 u27 27) u91 91) u117 117)⟩,⟨⟨(R u20 Z879 20),Z5637,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z2159 u46 46),(R Z7733 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3382,(R Z4819 u76 76)⟩⟩,⟨⟨⟨Z271,(R Z5024 u107 107),Z271,Z271⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6936 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R (R Z2505 u104 104) u128 128),Z3663⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5353 u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1672 1),Z7154,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2740,Z3874⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1920 u117 117),(R Z7522 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3030 57),Z4467⟩,⟨⟨(R u20 Z977 20),(R Z5720 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2249,(R Z7765 u28 28),Z2249,Z2249⟩,Z3430,(R (R Z4860 u76 76) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18954 ok18954)
