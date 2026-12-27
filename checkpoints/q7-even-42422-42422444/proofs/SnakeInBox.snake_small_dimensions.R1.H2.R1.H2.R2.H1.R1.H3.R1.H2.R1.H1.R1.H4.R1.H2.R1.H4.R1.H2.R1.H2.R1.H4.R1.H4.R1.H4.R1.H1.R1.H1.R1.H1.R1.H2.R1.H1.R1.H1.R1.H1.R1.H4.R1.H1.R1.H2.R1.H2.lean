import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s11031 : Store4 := (node (node (node (node (node (lf 17314627602) (lf 51132995510293) (lf 128655343566906) (lf 17314627602)) (node (lf 48929945329673) (lf 16644907208) (lf 137999850078246) (lf 48929945329673)) (node (lf 16040468655) (lf 3350935) (lf 16040468655) (lf 16040468655)) (node (lf 1468216364308684866) (lf 3359091) (lf 1468216364308684866) (lf 1468216364308684866))) (node (node (lf 1207006483456327693) (lf 48933972287513) (lf 126458870415456) (lf 1207006483456327693)) (node (lf 4228112411) (lf 131407344877742) (lf 138002669437008) (lf 4228112411)) (node (lf 4228177943) (lf 3326223) (lf 4228177943) (lf 4228177943)) (node (lf 129206375243971) (lf 3506557) (lf 129206375243971) (lf 129206375243971))) (node (node (lf 113261375897744) (lf 6241820749) (lf 1130507970007253012) (lf 113261375897744)) (node (lf 12953297041) (lf 2040053) (lf 138002265997386) (lf 12953297041)) (node (lf 12953559197) (lf 3506485) (lf 12953559197) (lf 12953559197)) (node (lf 1695823) (lf 9150539907251877609496) (lf 1695823) (lf 1695823))) (node (node (lf 12013723795) (lf 893033) (lf 1130500273828397082) (lf 12013723795)) (node (lf 1062952877965000844) (lf 2056381) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 175926223028272) (lf 3178833) (lf 175926223028272) (lf 175926223028272)) (node (lf 101553310987325458780586000) (lf 116561923440716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)))) (node (node (node (lf 1597587) (lf 134154714497220) (lf 9150539933640156676168) (lf 1597587)) (node (lf 1946378259) (lf 9224444023324234498218) (lf 1130507971483648042) (lf 1946378259)) (node (lf 12819226791) (lf 3178761) (lf 12819226791) (lf 12819226791)) (node (lf 40136939708425) (lf 3408249) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 10537246853) (lf 66526963769369) (lf 1130488178260787212) (lf 10537246853)) (node (lf 1302679) (lf 24831082578) (lf 1130514569895690302) (lf 1302679)) (node (lf 12886417560) (lf 3277079) (lf 12886417560) (lf 12886417560)) (node (lf 128656552321218) (lf 3408255) (lf 128656552321218) (lf 128656552321218))) (node (node (lf 5435957257) (lf 794719) (lf 1130494776001740822) (lf 5435957257)) (node (lf 12013854883) (lf 2023655) (lf 138004682096728) (lf 12013854883)) (node (lf 4362592315) (lf 3359035) (lf 4362592315) (lf 4362592315)) (node (lf 5302214727) (lf 112160655638556) (lf 5302214727) (lf 5302214727))) (node (node (lf 5704458261) (lf 1892455) (lf 1130514567479771162) (lf 5704458261)) (node (lf 3288719403) (lf 25636487230) (lf 3288719403) (lf 3288719403)) (node (lf 12953575609) (lf 3490133) (lf 12953575609) (lf 12953575609)) (node (lf 114912858317001) (lf 1736788) (lf 114912858317001) (lf 114912858317001)))) (node (node (node (lf 1122313) (lf 14899888278) (lf 126457528238156) (lf 1122313)) (node (lf 102814874558611) (lf 893005) (lf 138000118513706) (lf 102814874558611)) (node (lf 1369129474381430800) (lf 3178765) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48933703852041) (lf 3539321) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 253969) (lf 6241738779) (lf 1130507969470382092) (lf 253969)) (node (lf 12819095707) (lf 2023651) (lf 138001863196740) (lf 12819095707)) (node (lf 172627486793754) (lf 3195179) (lf 172627486793754) (lf 172627486793754)) (node (lf 44535388921869) (lf 128653061865496) (lf 44535388921869) (lf 44535388921869))) (node (node (lf 14027202705) (lf 1585320401323098192) (lf 137998776188950) (lf 14027202705)) (node (lf 126455515504802) (lf 25233924184) (lf 126455515504802) (lf 126455515504802)) (node (lf 106115691405487) (lf 3440961) (lf 106115691405487) (lf 106115691405487)) (node (lf 7449731143) (lf 1277980) (lf 7449731143) (lf 7449731143))) (node (node (lf 954848893111279762) (lf 1071984270166999206) (lf 1130534358689366042) (lf 954848893111279762)) (node (lf 4228243499) (lf 17248821441) (lf 4228243499) (lf 4228243499)) (node (lf 1597507) (lf 3490145) (lf 1597507) (lf 1597507)) (node (lf 1008921229322158224) (lf 1917034) (lf 1008921229322158224) (lf 1008921229322158224)))) (node (node (node (lf 83572548509828) (lf 53332287332425) (lf 123159530176596) (lf 83572548509828)) (node (lf 1286173) (lf 1957999) (lf 1130514568956166192) (lf 1286173)) (node (lf 105564995960976) (lf 3211535) (lf 105564995960976) (lf 105564995960976)) (node (lf 1663051) (lf 3391869) (lf 1663051) (lf 1663051))) (node (node (lf 1433745) (lf 761885) (lf 1130485979774369812) (lf 1433745)) (node (lf 14966841503) (lf 1859795) (lf 138002265882694) (lf 14966841503)) (node (lf 12953559227) (lf 3211569) (lf 12953559227) (lf 12953559227)) (node (lf 936861435992506508) (lf 8265042148516679974936) (lf 936861435992506508) (lf 936861435992506508))) (node (node (lf 1812127763) (lf 876643) (lf 1130525562327777302) (lf 1812127763)) (node (lf 15772115115) (lf 2056427) (lf 15772115115) (lf 15772115115)) (node (lf 864796144299262110) (lf 3227975) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16040730831) (lf 112163071557696) (lf 16040730831) (lf 16040730831))) (node (node (lf 1253401) (lf 8121032807) (lf 1130511269750145062) (lf 1253401)) (node (lf 7449600047) (lf 3252619) (lf 7449600047) (lf 7449600047)) (node (lf 1613893) (lf 3457381) (lf 1613893) (lf 1613893)) (node (lf 14295916739) (lf 8486421110491804434490) (lf 14295916739) (lf 14295916739))))) (node (node (node (node (lf 1204357) (lf 12544200349672429731908) (lf 116561118134336) (lf 1204357)) (node (lf 10268893333) (lf 61030076604459) (lf 1130534359494672422) (lf 10268893333)) (node (lf 11745452199) (lf 3449251) (lf 11745452199) (lf 11745452199)) (node (lf 12027736546106405347394) (lf 3391859) (lf 12027736546106405347394) (lf 12027736546106405347394))) (node (node (lf 147339658526733) (lf 66526426865689) (lf 138001058430984) (lf 147339658526733)) (node (lf 4228112407) (lf 131407344681134) (lf 134705745166440) (lf 4228112407)) (node (lf 20804255782) (lf 3277077) (lf 20804255782) (lf 20804255782)) (node (lf 1053955576194228418) (lf 3539325) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 1187857) (lf 6241820701) (lf 1130514567077117972) (lf 1187857)) (node (lf 15101075613) (lf 2007253) (lf 1130525565817438282) (lf 15101075613)) (node (lf 1548445) (lf 3522869) (lf 1548445) (lf 1548445)) (node (lf 5436465227) (lf 123155503644696) (lf 5436465227) (lf 5436465227))) (node (node (lf 12013756563) (lf 860229) (lf 1130507970409906202) (lf 12013756563)) (node (lf 129754989936780) (lf 2105581) (lf 129754989936780) (lf 129754989936780)) (node (lf 21475369022) (lf 3244369) (lf 21475369022) (lf 21475369022)) (node (lf 12396576851988690042896) (lf 123158993305676) (lf 12396576851988690042896) (lf 12396576851988690042896)))) (node (node (node (lf 1597603) (lf 134154714497172) (lf 9150593976835685220424) (lf 1597603)) (node (lf 3959660571) (lf 9224435015574619766954) (lf 138000118366250) (lf 3959660571)) (node (lf 16040452263) (lf 3211529) (lf 16040452263) (lf 16040452263)) (node (lf 44535120453641) (lf 3424633) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 13758472325) (lf 66526426767385) (lf 1130494775330652172) (lf 13758472325)) (node (lf 1564831) (lf 2023669) (lf 1130517868430622782) (lf 1564831)) (node (lf 16644513944) (lf 3162407) (lf 16644513944) (lf 16644513944)) (node (lf 128656686538946) (lf 3539327) (lf 128656686538946) (lf 128656686538946))) (node (node (lf 11879456909) (lf 123160269275294) (lf 1130496975025029142) (lf 11879456909)) (node (lf 15235080355) (lf 2039929) (lf 1130534363252768862) (lf 15235080355)) (node (lf 532543) (lf 3391803) (lf 532543) (lf 532543)) (node (lf 6375989323) (lf 116558702215196) (lf 6375989323) (lf 6375989323))) (node (node (lf 5704491029) (lf 61029942616103) (lf 1130517866014703642) (lf 5704491029)) (node (lf 3288719399) (lf 25636356158) (lf 3288719399) (lf 3288719399)) (node (lf 12953575601) (lf 3539285) (lf 12953575601) (lf 12953575601)) (node (lf 123709085556937) (lf 126458870415456) (lf 123709085556937) (lf 123709085556937)))) (node (node (node (lf 145137145610249) (lf 135254830104726) (lf 128656551526476) (lf 145137145610249)) (node (lf 86871888846994) (lf 15906726093) (lf 1130534359763107882) (lf 86871888846994)) (node (lf 167129056133136) (lf 3195149) (lf 167129056133136) (lf 167129056133136)) (node (lf 128106595131529) (lf 3187075) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 385055) (lf 794717) (lf 137998105100300) (lf 385055)) (node (lf 14966579355) (lf 2023603) (lf 1130517868833275972) (lf 14966579355)) (node (lf 9224227824150620029098) (lf 3244331) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59928820162629) (lf 1245208) (lf 59928820162629) (lf 59928820162629))) (node (node (lf 1204243) (lf 15101321425) (lf 1130514567211335702) (lf 1204243)) (node (lf 1400875) (lf 1153058410315284712) (lf 1400875) (lf 1400875)) (node (lf 106115691405471) (lf 3522881) (lf 106115691405471) (lf 106115691405471)) (node (lf 7449862223) (lf 116558702215196) (lf 7449862223) (lf 7449862223))) (node (node (lf 954848893111279748) (lf 1108016365787996326) (lf 1130496976098770982) (lf 954848893111279748)) (node (lf 7449468971) (lf 3162371) (lf 7449468971) (lf 7449468971)) (node (lf 5570601027) (lf 3514795) (lf 5570601027) (lf 5570601027)) (node (lf 1728595) (lf 2031736) (lf 1728595) (lf 1728595)))) (node (node (node (lf 109961364447364) (lf 66526963769429) (lf 9150593983432754987092) (lf 109961364447364)) (node (lf 10537361549) (lf 7449960551) (lf 1130517867491098672) (lf 10537361549)) (node (lf 12550824099) (lf 3244303) (lf 12550824099) (lf 12550824099)) (node (lf 5167996995) (lf 3416479) (lf 5167996995) (lf 5167996995))) (node (node (lf 1433759) (lf 6510321749) (lf 1130494775867523092) (lf 1433759)) (node (lf 12953313437) (lf 1859763) (lf 138002668585030) (lf 12953313437)) (node (lf 1548475) (lf 3375413) (lf 1548475) (lf 1548475)) (node (lf 1062963875027697804) (lf 9150485864056349065240) (lf 1062963875027697804) (lf 1062963875027697804))) (node (node (lf 10134659219) (lf 15772475619) (lf 1130534358420930582) (lf 10134659219)) (node (lf 1053944579064422562) (lf 2056379) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 105565935485086) (lf 3260743) (lf 105565935485086) (lf 105565935485086)) (node (lf 14966972619) (lf 116561118134336) (lf 14966972619) (lf 14966972619))) (node (node (lf 13745439023113) (lf 8121032777) (lf 137999849930790) (lf 13745439023113)) (node (lf 11879702699) (lf 3260675) (lf 11879702699) (lf 11879702699)) (node (lf 5704884293) (lf 3391851) (lf 5704884293) (lf 5704884293)) (node (lf 51132995625029) (lf 8633995063081749282874) (lf 51132995625029) (lf 51132995625029))))) (node (node (node (node (lf 1597573) (lf 12544200349672429731860) (lf 128655746220096) (lf 1597573)) (node (lf 101715094462613) (lf 13355938164705535475786) (lf 1130500274902138922) (lf 101715094462613)) (node (lf 12819226795) (lf 3514795) (lf 12819226795) (lf 12819226795)) (node (lf 1468229558850879559) (lf 3252619) (lf 1468229558850879559) (lf 1468229558850879559))) (node (node (lf 10537279629) (lf 66526963769417) (lf 137997836812296) (lf 10537279629)) (node (lf 6375596055) (lf 1076488969238724782) (lf 138004682702958) (lf 6375596055)) (node (lf 20804255766) (lf 3162391) (lf 20804255766) (lf 20804255766)) (node (lf 113263389532354) (lf 3359103) (lf 113263389532354) (lf 113263389532354))) (node (node (lf 1140957193) (lf 6241755165) (lf 1130517865612050452) (lf 1140957193)) (node (lf 15101075609) (lf 16712130791) (lf 1130534361910591562) (lf 15101075609)) (node (lf 1564735) (lf 3359031) (lf 1564735) (lf 1564735)) (node (lf 5436465223) (lf 9150593950447406153752) (lf 5436465223) (lf 5436465223))) (node (node (lf 1220629) (lf 892997) (lf 1130511268944838682) (lf 1220629)) (node (lf 129754989985932) (lf 1153058959936815292) (lf 129754989985932) (lf 129754989985932)) (node (lf 21475369008) (lf 3342673) (lf 21475369008) (lf 21475369008)) (node (lf 12396644407632502259728) (lf 1671244) (lf 12396644407632502259728) (lf 12396644407632502259728)))) (node (node (node (lf 106663500726404) (lf 134154714382484) (lf 8634031101774372962380) (lf 106663500726404)) (node (lf 3959676955) (lf 1941613) (lf 1130514568553513002) (lf 3959676955)) (node (lf 16040583343) (lf 3227913) (lf 16040583343) (lf 16040583343)) (node (lf 48933166964745) (lf 3449251) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 13758603405) (lf 6241804363) (lf 1130496974353940492) (lf 13758603405)) (node (lf 1826975) (lf 2007267) (lf 1130525565012131902) (lf 1826975)) (node (lf 34638576050203) (lf 3227943) (lf 34638576050203) (lf 34638576050203)) (node (lf 1679437) (lf 85772107743256) (lf 1679437) (lf 1679437))) (node (node (lf 1450129) (lf 1843297) (lf 1130500273559961622) (lf 1450129)) (node (lf 161635054764071) (lf 206716307046488) (lf 127555697705048) (lf 161635054764071)) (node (lf 516155) (lf 3350935) (lf 516155) (lf 516155)) (node (lf 7449731147) (lf 123155772080156) (lf 7449731147) (lf 7449731147))) (node (node (lf 10182981046451145187346) (lf 61029808136231) (lf 137999044771866) (lf 10182981046451145187346)) (node (lf 4228259887) (lf 17249018081) (lf 4228259887) (lf 4228259887)) (node (lf 12953559217) (lf 3318163) (lf 12953559217) (lf 12953559217)) (node (lf 114912724066449) (lf 1835104) (lf 114912724066449) (lf 114912724066449)))) (node (node (node (lf 1188989885655154697) (lf 16510501014) (lf 136353133035596) (lf 1188989885655154697)) (node (lf 102265185861787) (lf 1941739) (lf 1130507971886301232) (lf 102265185861787)) (node (lf 12953460911) (lf 3244301) (lf 12953460911) (lf 12953460911)) (node (lf 127557309112516) (lf 3219847) (lf 127557309112516) (lf 127557309112516))) (node (node (lf 647199) (lf 761941) (lf 1130517865075179532) (lf 647199)) (node (lf 12819095703) (lf 2056419) (lf 138001863344196) (lf 12819095703)) (node (lf 9224227824150619963546) (lf 3309867) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 114912724082829) (lf 105563317338136) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 1812111379) (lf 140752589668560) (lf 1130517865746268182) (lf 1812111379)) (node (lf 163831125229611) (lf 1153058410315284664) (lf 163831125229611) (lf 163831125229611)) (node (lf 105565935583406) (lf 3547567) (lf 105565935583406) (lf 105565935583406)) (node (lf 14027448523) (lf 126454307012636) (lf 14027448523) (lf 14027448523))) (node (node (lf 1252017190694215698) (lf 1108016365720846502) (lf 1130500274633703462) (lf 1252017190694215698)) (node (lf 4228243495) (lf 3187075) (lf 4228243495) (lf 4228243495)) (node (lf 5033746499) (lf 3391845) (lf 5033746499) (lf 5033746499)) (node (lf 696403) (lf 8486403096093294919738) (lf 696403) (lf 696403)))) (node (node (node (lf 1155085) (lf 53332287332377) (lf 126458065109076) (lf 1155085)) (node (lf 10537312397) (lf 7449960527) (lf 1130534360165761072) (lf 10537312397)) (node (lf 12550824083) (lf 3260687) (lf 12550824083) (lf 12550824083)) (node (lf 7181295691) (lf 3441021) (lf 7181295691) (lf 7181295691))) (node (node (lf 1695903) (lf 6510321741) (lf 1130496974890811412) (lf 1695903)) (node (lf 12953297049) (lf 1728691) (lf 138004682096710) (lf 12953297049)) (node (lf 12685107357) (lf 3391797) (lf 12685107357) (lf 12685107357)) (node (lf 1062962225558880396) (lf 8265096191712208519192) (lf 1062962225558880396) (lf 1062962225558880396))) (node (node (lf 10403094675) (lf 15772442819) (lf 1130494776270176282) (lf 10403094675)) (node (lf 11879669901) (lf 25502253148) (lf 11879669901) (lf 11879669901)) (node (lf 105015844126878) (lf 3293511) (lf 105015844126878) (lf 105015844126878)) (node (lf 16040714443) (lf 1572928) (lf 16040714443) (lf 16040714443))) (node (node (lf 48929945346069) (lf 136904835915977) (lf 1130514568285077542) (lf 48929945346069)) (node (lf 11879702695) (lf 3293443) (lf 11879702695) (lf 11879702695)) (node (lf 117111747322053) (lf 3285391) (lf 117111747322053) (lf 117111747322053)) (node (lf 51133264076869) (lf 8634112156672061128762) (lf 51133264076869) (lf 51133264076869))))) (node (node (node (node (lf 1335443) (lf 12544200349672429617172) (lf 8265096218100487585864) (lf 1335443)) (node (lf 1269787) (lf 13355929156955920744490) (lf 138001058709546) (lf 1269787)) (node (lf 16040452267) (lf 3383707) (lf 16040452267) (lf 16040452267)) (node (lf 1468229558850871362) (lf 3375481) (lf 1468229558850871362) (lf 1468229558850871362))) (node (node (lf 13758505101) (lf 53332287234073) (lf 1130485979237498892) (lf 13758505101)) (node (lf 6375858207) (lf 811091) (lf 138001460543550) (lf 6375858207)) (node (lf 136902151184537) (lf 3227927) (lf 136902151184537) (lf 136902151184537)) (node (lf 128656686547147) (lf 3383707) (lf 128656686547147) (lf 128656686547147))) (node (node (lf 3288473609) (lf 1826911) (lf 1130534358286712852) (lf 3288473609)) (node (lf 11476983971) (lf 2040055) (lf 1130534362313244752) (lf 11476983971)) (node (lf 4362592315) (lf 3408183) (lf 4362592315) (lf 4362592315)) (node (lf 7449747535) (lf 128653061865496) (lf 7449747535) (lf 7449747535))) (node (node (lf 1946361877) (lf 1603340847951921220) (lf 137999044624410) (lf 1946361877)) (node (lf 1433647) (lf 7449862207) (lf 1433647) (lf 1433647)) (node (lf 106115691389105) (lf 3391829) (lf 106115691389105) (lf 106115691389105)) (node (lf 12396644407632368042000) (lf 128657088397396) (lf 12396644407632368042000) (lf 12396644407632368042000)))) (node (node (node (lf 13221568645) (lf 16510599378) (lf 8634085144969901506636) (lf 13221568645)) (node (lf 102815008792731) (lf 893035) (lf 1130517867088445482) (lf 102815008792731)) (node (lf 1450033) (lf 3293449) (lf 1450033) (lf 1450033)) (node (lf 44535120437257) (lf 3506553) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 918820095555379332) (lf 6241804315) (lf 1130500272888872972) (lf 918820095555379332)) (node (lf 10671579287) (lf 2056439) (lf 1130534361105285182) (lf 10671579287)) (node (lf 172627486793770) (lf 3309863) (lf 172627486793770) (lf 172627486793770)) (node (lf 59928820162635) (lf 116558433779736) (lf 59928820162635) (lf 59928820162635))) (node (node (lf 1712273) (lf 1585320401457348696) (lf 1130507970141470742) (lf 1712273)) (node (lf 11678310562) (lf 25233924200) (lf 11678310562) (lf 11678310562)) (node (lf 4228341791) (lf 3408193) (lf 4228341791) (lf 4228341791)) (node (lf 6375989319) (lf 128653330300956) (lf 6375989319) (lf 6375989319))) (node (node (lf 117108525703317) (lf 1108016365787996386) (lf 1130525562596212762) (lf 117108525703317)) (node (lf 7449485359) (lf 17249018049) (lf 7449485359) (lf 7449485359)) (node (lf 17248559281) (lf 3408225) (lf 17248559281) (lf 17248559281)) (node (lf 1008921229322190992) (lf 1884262) (lf 1008921229322190992) (lf 1008921229322190992)))) (node (node (node (lf 145140366835721) (lf 135254830104726) (lf 8634085149367948017748) (lf 145140366835721)) (node (lf 102265185853586) (lf 1941709) (lf 138000521019440) (lf 102265185853586)) (node (lf 12953460881) (lf 3162383) (lf 12953460881) (lf 12953460881)) (node (lf 114362699776136) (lf 3375485) (lf 114362699776136) (lf 114362699776136))) (node (node (lf 1216014783430770704) (lf 761933) (lf 1130534357749841932) (lf 1216014783430770704)) (node (lf 14966579351) (lf 2056403) (lf 1130534361507938372) (lf 14966579351)) (node (lf 9224218816401005428890) (lf 3178801) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 112713566560397) (lf 7822320290746845429784) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 5570207763) (lf 843875) (lf 137998776336406) (lf 5570207763)) (node (lf 1342130966965370923) (lf 1121531563521933496) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 105565935583390) (lf 3162439) (lf 105565935583390) (lf 105565935583390)) (node (lf 14966989007) (lf 1523770) (lf 14966989007) (lf 14966989007))) (node (node (lf 86871620378770) (lf 1908841) (lf 1130507971215212582) (lf 86871620378770)) (node (lf 7449468967) (lf 3195139) (lf 7449468967) (lf 7449468967)) (node (lf 13624713411) (lf 3424613) (lf 13624713411) (lf 13624713411)) (node (lf 1745107) (lf 109963645616186) (lf 1745107) (lf 1745107)))) (node (node (node (lf 147336437301261) (lf 66526426865737) (lf 128657088397396) (lf 147336437301261)) (node (lf 846763051944411276) (lf 131407344877774) (lf 138002266783818) (lf 846763051944411276)) (node (lf 2523156) (lf 3293455) (lf 2523156) (lf 2523156)) (node (lf 129206509478091) (lf 3473789) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 1695919) (lf 6510321693) (lf 134702523645972) (lf 1695919)) (node (lf 15100780697) (lf 9224480056518695862450) (lf 1130517869235929162) (lf 15100780697)) (node (lf 1581245) (lf 3424565) (lf 1581245) (lf 1581245)) (node (lf 1062963875027648652) (lf 116558433779736) (lf 1062963875027648652) (lf 1062963875027648652))) (node (node (lf 10403111059) (lf 15772442787) (lf 1130496975293464602) (lf 10403111059)) (node (lf 129754989985962) (lf 2056429) (lf 129754989985962) (lf 129754989985962)) (node (lf 1581121) (lf 3342663) (lf 1581121) (lf 1581121)) (node (lf 16040845519) (lf 1638472) (lf 16040845519) (lf 16040845519))) (node (node (lf 48929945346057) (lf 16644907238) (lf 1130517866820010022) (lf 48929945346057)) (node (lf 12819243183) (lf 3318163) (lf 12819243183) (lf 12819243183)) (node (lf 112713432342661) (lf 3482023) (lf 112713432342661) (lf 112713432342661)) (node (lf 48933972254741) (lf 126456320278586) (lf 48933972254741) (lf 48933972254741))))))
set_option maxRecDepth 524288 in
private def p11031 : Prog := (q (q (ReplayFast.packedGroup 6 0xb6416d83fd08fd002e0ce800b00a9016616c81c7021612f202ac2d9071a076c0d58177096202b4125824d034e06b418c818f002e0c341c2836303cd002e040838d033a002c0e282d903b606ac0bb8171001202b412581a7025a0b6c02a81eb036a0fda02ac0ad0966062400b830907260bcc000805500b2111422a8077010a128218fc2d9035605dc0d382df01fa15042a18040836b06340c484b4833b0e3404081b50972002c040812d05b20b6c0ce84008633136c25d41b58392071424a414585b2042a089c269063d041e0c684c08143140c1ff4081801603c4050803706320e5419880808047075c0ef84c6801702841c682d905b6041c0ed81a7035606b40058177028a0cb429b80db01f6008c25e8497038e06d419c8112804707440e28437096e10e4011432d8916071426d848e828b076c16c81ab02ee05c4005814505b60cb4291853701b614a407d8037062e0c6c1c9838506120d6425b83370302061c0c4826d08f10cb60ed82d9035605c4245849106b20e1418d803701ce14f40e94107871a041c19681c7039a125626d84be865b041c07c80a1006e0c6c1c28359065a148c246848b0a4605d4248c181031a1242219c18b03010cb608380f90142125400f832d014203e419b8036822703e40894337862e0e4c19b80f90226125a196c0f9014200dc18d8385065a0c4423e850301990c4601b831b070a0d640ba819b03020634240419b82ea00dc18d838506b2152200fc03701ba007c0cd84b885ef0134020419b86320e5417b831707260c440cd8432803f00dc18c839505ee0c5c1c98311011211f42158175003d0226136831e803f022400f449581f2028401b831b070a0d64246847309fa122a083c38d020e131424a81c309b6131a24ac4930a46051429480a1006e0c6c1c28359097a05d40c0818d0991041e16c81df020e042e08582a2820f15341528107092a12e424581c30a6a12ea24ac1c9038a123429a84be854b03b407a8474820f077c05082d9006e0c6c1c28359065a0a942458533020e1252299c0cd08f50a960ef82d90a6605d40c3818104d206341528107092114ce24685350a6515360ef852785b2149a2a5c2d905b60a6c20043fd84ea09b41fe454984da061a0cdc023003e066c044c0890001151e01b831707260d8418d838506b2151616c818b03c606b40c081710351150e02581be8a8307540288040895f05a425744b7897a12dc0c480168a7f0574254453d83ba14220c1c1c302ea062c0c142a184d20a82217c047008a10ba29dc10d02b914e60ee82a28a6f0b6c16c810701b6002c0ee81aa8a67123425f8523009214ca29ac1d905b2041c1514533831611f407a84fe886f10dc27784c68a63074c24480f3095d14be03d80748a5b0424288847083a703c40e9452182e205dc290818086bf0d7c25e81c9098914ae07480ed091114a629480f701f211da294c48301ea12ba056c0a9015a137218fc31f019900ee01d82a287070e6c1c182a8892b09a415240e981e203a424a41d381f2124a05cc1d30171143616d80ff0a190cd61b683348a4f04041514507808a007c00a84398a0e0c52040c12d01a901fe040807f0871148e16c82db0a450d2e1cd834a8a4b02ac2304523818e040c06d45218312119228fc0fd019d1476167851b85ba0e241cd8398871b0abc15b820e839f00dc0e7801487170e341c5444f88c61294227436787360d9a28cc2d905b6100228bc0cd04d20a7a252c0af094914560a681308a270764151451188be0a0c234450f83b20102286c0b102b9142e086850985b20a8a088c0ef0221141e1c2830c8a0b0a0c23e4349874e0d220dac2d9034e10cc0da84ba8a0711f413684b886730ce401144ed89da044a275c45d04da119a269c2a905ba134c1c043a589d60baa183c307074a0baa280c2f5019913be0ea84ee86bf07340e884b886030d7c01b830106410bd617a832a89ff00dc18b82f585ea0c2400b42ff81de0b6c17f81c707fe044c19b82f5062e0cac01b80cd011a117217fc47f097603340e8832f05fe0d740c244fd84da13f2277c2d909dd13f60ba818689f7001c06d433986260e5419c41cf839e0c22084c2d907e102d608480b482ab0b6c0b3815489f304140ae411185b604440af815489ef04240ae409b81360252170c2e105be039217cc037063605ae17c8359030102ae05582db01fe05ac0ac409585b6025227ac03709e70c6c17c832700e913c602d807689df06d40d3437b87360dea18fc32f006e0bfc18f44a585b613ba0b4c4a505b605a40aa44ef80be025a088c11109db00dc19b81cf87260c5a05cc1cf097902d616d815d017202d426ec2b709b90ba617484eb874a0c1c1cbc39705b90b4e16d809682af0adc157821482ab055c01d815481970b0c0be82088193032406582be84fb0b0413e82d2860b0da41688305071d0cf61cd833c868b0e9c1a2436f86ce0e6c1b7433f858607dc037820a86070cfc0b1830306a1139608f82dd09ca0cfa26ac38d067d105615a82ad09a9104620a8279082104de16d813b026d13a616d813685af0b1c16b44e7827e0b921bbc2dd06ee13961c6839c89c7076c0d544e1858e0b4a26fc39306c11376157821289b702b412981d70495136611482d089af050c17244d582820b92269c3a7072d13461c4837587360dd2267c3a70749) (q (ReplayFast.packedGroup 6 0xd7c005847108ba11a41368175008b061c1ae836d065e0332011c00b0a590076024801d007e0054291802305b602b40b3402380160424056846b08e21504288401d80160124011803f021202b416c82db008a00742338097000e036c24582830972150425d4023807e002c08480ad05b20b6c0eb802303b611ac25f80970506001c06d848e808b0abc024803f001602b415b80450a8203d2022c00b014e0054294803f015a0b6416d8045094a025c00380db01cd01160e0800b021211c422e851101ba10a40228088809302b416d804902d6059c046416b8092023407bc4a508f6048422840e782120344073828302a9039e22d8121090503462398121089502360058466809300fc00a8109015a0b6416d80f7094a025c003805d01b6074c04680d104d205ac0ed8159031601240e080e708a6110c03d81ce82d7005408380f6811b0b6c01f82d9015a025c00380db094a042408381db011a0566051845b08a603e6141844a811b074c084815901f20234136812108b5056602481c101ce055600f847c820f129426e40f9892609b423940f780920704005810908e203e407b85230a22076c053854681ef002c23880f90316012422e826d0a0103c60ed800b08e20b9c2374015815a04040aa818f01e212ac17b800b089e118c16d80ad012e0174220807b0382077425484a702ea0052078c2d902020a8c0aa800b055e0adc0ef80f701e203d607a846a81ef002c23384a508a205ac090847a81e3002c0ef81dd055e0adc078846901eb129410b40f181ea148c00581df014e07040aa818f020202b416d80f7094a025c003805300ba0344134818301ce0d6c078837d089610f4194852e81ef03d4291800b03be029c0e08155031e040422f80f1020d03d600581dd01ea11f40ac846881eb002c0ef80a70382040405682d905b603dc04b800701b6065c07880f508e5065e0ba818b02aa063c17c40f78016077c05381c102aa063c08082d908ba03d407b418f801602b40228049086a026c23541858a5e11120b5c00b015a0b6c2338167812e001c28f4159894a007e0908452802b062c00f801482ab0764293410b801602b416c82db08c6122427d8096814f028c0538459094a11ba083c2d901ef0a84073c3010305035e26d84ca814300fc0ae408d8a0a120a040c017003f0c241c983570301007625e81d90975004614184b880170e340058011008e012404280ab0215004600880b5003900460058011095e0ad415782d90101007600e800b094d00460058011003a142c253401d871a002c00f801d016a021200ec01f01420044005838d01ae12bc0e880f7003a0d641c2831b006e023426d82af056a09d423f826d0085035e00f801100160e34284810d010b136c255401f871a02b4008824b049a002c0e2818b003e148c0a284af016a122407981e506c60d941c2834d06b20c840c28037011a152a00fc18b038a02841c680ad0022092c126800b01ce12bc00e8085011a00dc00f80d6810b152c04240e78316071428480e7021a11dc077818102e205d409684a881df0b641ae836d065e145a050c38d0016041c07780fd015a004418f800b05b614fc008838d015a092c126818b038a0282077c00b071a03bc083c4db015612aa07bc1d101ee05c40ba812d0a06041c0c2412d85b206aa07bc1d10302061c0c6826d090103be00580110a4e12bc077826d015611da077c011071a02b4125824d0016149c257818b010b0744042818481af074416c831706360e4c1c2836106b207840c08185035a05c40d18502814305d40c0808586ae0e4c1b081e48023002c1c682b5055e0b640ef84af0022129c05a808184ea0fbc14d83f08023002c1c681df095e075c15a82af002212ac05a847f04ea09b41f7401180160e340ef84af03b6070412382d905b6062c00880f3010202d42548231050610040468037062e0e4c1b081e3035e0e92040c38d03be075c040800b095e0044079818b03b6070404382b5055e0b6416d8275010a0a0c00f8037011a1002042c4990a060bfa040c00b071a076c04084a902aa127a040c08100160e340ef84af002203cc0c581c102ea0a0c06b816b066502061c681db007e002c05682db0a7e0704005838d03be12bc00880f3011a015601b801f86360e141ac818b02ea0602008c00b0022148c05a848880230e340ef8011001612bc0ed81c1056a0abc13a801f011a152c021c2db07fd007e00e831109da126200ec0ef01ee11d2008c00b0022148c02a401180160e340ef84af03b6075c15a82af04ea0044021801d003e037402ac0ab0911007e00580ab0861007616f801d036206ec00f404385b6028200fc2d905b60fec14d83f88023002c0e0803f015a0b6c046808b0086004400f80dd091205640b38486803f002c1c681df095e076c0e0842d003e10aa021c00b071a077c25781db0382123423e801f81ee007a008c1750362008418a838506b210ca005c38d0016012418c838d00160114024818f008e042c042812d008602b400882b5055e0b6416d8081033a149c02a843704ea13bc0d3847f036e09b40da819707e9067607e804081030e340ed8080831f136c21a40558a4e136c25f84c705060152085c4db0935021626d843501ba123a040c00b00920114023838d03ae008c25f849b086a0374247812d0506146202ac2b5055e) (ReplayFast.packedGroup 6 0x1ec1d540c98192033a076c2f109cd03ae12c826681c3050c14b802d01c103a60f984d281cf0e2419e811e81b7047c03a839105a1035e033811e81a30b2410a40cd843a02e60fa820480ab047c03a836a808b011402a8266803f0b1c00f40498092080a05bc2c705de007a05ac4d1059d02b617682c70252007a013c117027e0a5c01380e080e713541a8407185de0b92001c073000601c2024c059009102ae1248233049d02a61b3837504ce0a9c10140a782960492052c1f70065028e06c813681430e24168403581b200d204dc0d90029026628d82d0812f09641434095852e06f2008c25f002102360b7816d05c902260fb802080ef02dc03b4085852600c2041c153008101b60fb80ca806f07fc0364017802e00da029c05300f6058a040c2c105ad01fe16084e0808f0e6c023407b86aa0d4a03ac355068501761b9837080b30dcc1b4405586fe0de201dc3a70075014e1d182dc80930e8416e404787320b72022c39f05b9010e1ce82dc80770e04154400185fa000201bc2fb000100d616c828880670b0c105403185b20a2a011c2c3041900861618208803f0b0416a401d85b604d200ac2db0265001e0038424802702a404184f080230974006400b800e108a004c03d0075001e16d80ad000e13dc00380ad05b20b6c009800b012e002405081aa80170044005845d0026119c00a80310066001c00e816909d6033417082f509de062c235401d800e0b6408685388027004c056801101360b8200bc37d0645004e00380ad05b613e400380ad05b6004a00ac007002e02d400a4017803e001a00ac01d015a0b6416d8017012e00240d5803f0029005e00e8011000e002c22e846708c203ac00b816903a2022200ec007003a007e00f850d00a9007e02380070016149200ec01d000e042400f829d02d1007e00e81c10a16001a00ec1090022001c00a8105021a007c0888168802b0b6c056815d000d004e29d8022802302ac003c00b015a0b6416d8011002a118c22784a5012e0154003800900a6017400984a9035606a4253803f038207740ea81db035a036c29884ad014a028c01b401380160054227846305b602b404b805d088201ec04a809900220154009830b072a0c4c00e80a5095a021404d84310362008200ec011002a002c227846305b602b404b805d088201ec02a801306120e4c192805300e90056008800b015a0b6400a801d0a46011402c8043006200d405381db049604b40d3815702e205dc0d684a508ce06d4129818108d60d5c26f808c80870b6400580ad055e0b6c15b80430092119a021c2d9015a0abc16d82b70102010c03f40a3862e0c6c1c9838506c20c9c046818508a902360c581e280ff002c03f40818016129403fc46108e2011c0e88037062e0c6c1c9838506c20d6403f8521025901fe005847103a2118402381d50a8a11aa02cc1dd0289007600a800b003a00c401a80a703b604b40ab817102ee129423381b501010076005801d01ee119a00ec011002a0b6405682af05b60adc00e8049894a010e04b80090356076c10b401d854a005c005847108c2074402380f1025a05dc232818909fd005e16c800b015a0774096800902ee0b4c232846108ce11740c48047002e0c241c9832b0a2d005608480150086148c01184a502b20054021852300460b6c056809700ba014c0088055094a074c00e804908a6110c03d84f3006e070402c80b9097e136c2614049802a010c291802305b602b404b805d00a6004402a84a503a6012403f80368093042429180488087007404684a50086028c2284043803a02342528155002a14a4008801d011a010c03fc1cb039a070c06b84c68087015425284ed089a048423a401d802a0044084801d0a46008c252805502b2074c01182db015a025c02e8053094a0d7c0848043006e012618d8385064e012403f82830a5e111a03fc52f0879012607c845a8087114c221807b09e9007e24c84850506127200ec011002a14a406882af056a09d41af800b08e211a422e826d003a053c021401d80161184023819a802b00540a28049001602b416d808d094a025404b809900ba007405180a70136136c22b8427097601fc0c88506803b0044024808d094a02b402a82db012e017402982a501ce007c224843b08fa01ec03a832506520e4c1be8309063a007401b401f802a0b6414f80ad01ce0044024808d094a015416d809700ba0a9413480cd065e044c1b6830f003e00760e184db0039039e024847b00220054024808d094a015415280e901ce007a074c2d9053d039e08981cb02421162024c04901a312940ab4055815a026c2174049802a002c234814502ea0724008800b08c203b422e846d031a03bc0c0404581d214ac242401d831e1154222807b0025005600881df020e002c0ef80a703b2063c0e0846108d211ac23380ed00a900460058109015a0b6416d80150022118c22784af012e002402e844100f600740798283095206ac25381c103aa076c0c784ab095a062c05281ce803b004408580fb09110046056801d002203f417b4011803a002c05682d905b6011400881ab08ce002404b4011808a005400e8109015a023417b80fb097a004424684a502120a0c0684045802a14a400e800b015a0b6402481ab001205c4169847108ba13ac0e880448093005429482af056e012425282148093))) (q (ReplayFast.packedGroup 6 0xfe13b814d05d20a6401f80ce80bb04640df405782f603f2021c29107c900fe12d8104807b00fc01e403783420212010c28102b203fc266401785b2096c06e40018002005c01980e7013a0f3c03583e6802f00cc00b82cf072201ec04b8021017e008419f80010086103401b840f04ca018a01bc0010086008419f80370819010e010833f000200cc167838b00ae105c14882410085015e010800100ae0cfc0c1821b00660b3c1c7805d00c606cc0ad4057847a00cc28e403782d2103a00bc405000300dc010803300f2005c00040378066012405a840302a200dc10080da806f0a3c05a81fd0a39008601b83c70042088c01b809d083d00de010803300fa005e1678389067a047c14780170472147200bc2cf0712096405a838300ae05cc00b803680fb008404c8033059e0e1c1a28389067a047c03e80a6813b00cc024c049059d02661da80210446100c01982cf0712096405a816b0705008601083b100660b341c4833d004202bc04c841e809b039402680e0813300cc1668049821e0e22010c099006600841668389067a012204cc0330131008601080018066000204cc2cd07120dd40ae80ea804300cc166838906ea03ac0bc8259051e0dec04e82cd07120dd4075817904b202a401080a0809301241d780d707950006166838906ea03ac1bd828f06960cf4000809881530f6c05483d88127040c03383be80930a3c168838700920262000c259023e02840b9805700020cd4116822f02c6024c0a480f301a9032609d80fa805f0a54017409d81c2060404a4077859207dc03b404984b202d40fd803a806700cc064809d00720cfc1f6815700920fa2064c09d017e00ca04ec09d01d205dc05281650766019411480da813b09dc0ba80e901920b2c019809d014a05dc0328411046e1392074c3e9029e0eca064c10703d603a201cc28f07e100ce0ba80c9007209dc01980e982fa0652019c0c9020e00ca064c0c907a2090c1f440c987a20fc41f4828f025900e601c813902ea00e40f5810707d202cc1e8403387e20f441f28259048a03a4019403982ea055403680390596144c06782c904ee04140a280f705720ad40644183852210320bbc2c903ee016c052415382a60f8c11f83c882cf060c121817682030a5c08040f981f2059c20c418387c209141e5417784820f220abc15707d904de21083d5026e10720aac15507d105861f6823b07d105561f6813707a100e601c803f03dd04c609d8176821f0cf409080a482170534098802481c7047c12383070675022e130808b04720e5c1a48514811f023c08b4097812e0392070c14301c5034e0b080d3021e0382054c0a90215038e14b802d01c503ee06c81550061013602680fa81cb050c016829701c903f6148825701f905660ba83f282af086c1f440358062077401a4153847a054a081c06700d60eb2043c08702050546147851c82630ea41a5808b026104e61298012825b01ac27240a9852202a206ec2c301b9005609d80148037050400d40a9848202a2009c0a503ee004a093c06b0259016e10a805b00ed047614a80d90276038a033c06900ce0f4a018c29501b200c2080c2c305c903b614b80ec818f031c071405180a2040428740ff823a05440ac822b044a0ef206ec1f7024d02ce03580b281630a5c26b401d82720072020c13b01ba03fc27480b1008100be06c813b01be038c025802e8207060c0ab404584ae011207cc21b04460f0a059c24309c9018e10d80f8802b036400e801500c602ca067c3f304f20fba063c0c70206033a0c2c2bd0566084a0c1c183069d03be0a580ee83070d2c09840fd86ee03f204dc13b013505de01a80d902a900d614a8034812b00b404a4163851e05da075c28f01d5037e09d80de822f045c08a8040821b01ac08f407380e6055a012c24905d5006e012810c801f003c00d4149829204c20adc23b04a1055e0a4816282a305441db8229080d0546111821b077104760ab811d02b6106a076c02d0375020e0a8808281970a5416c80ec80ef085403b820e813b05f40f580cb004607e40c182e3013a06fa0c1c255013a138c0dc418181a60664143417784b20a120bac27b07bd05c616282ed04f905b60fb803380660194272416b82f200820b4c21b009308ec023804904c6042a0b3c229077d059613c83ea80e701cc08f411983d204620aec1790111056e1138408819b01a402ac0550199053e111814e81f30c1407c415782ae04720acc21b043e088c1dc4157843a088420540138026084208ec3c5077608641e0411b802a003608d811d001900860f9802082ab0aec00a40ef82c603bc1754153848a0f3205ac28f016a03aa024c1f5009102861c180a0815305ec054414f80d2036a0a2c2ab055a09ba088c11104e904de10d806b01b504d60a580528267086c06d412d8296044a093c2c9057d00f601e815a824b04fc038412180ca047a08cc1ed008102be034811e812f043c0b24093851e025a02fc0af00be024a027c04f03e1044e181811e82230aac172410d822e0392038c2c100e103ee07d811882170e2416640df852a037a066c235019902ce0598092803f0bb400f40b7824e02da083c28f0522104a082c2c904dd037e06c80de81fb0a4413340f9846a07d410140e781ce0b3a05cc235017103de13982b104e103d614b802d037d03c6034820681df) (q (ReplayFast.packedGroup 5 0xe00180b700020fa41d980690039000e1f483dd0022000c1ee804d0015004609383d08007000c05b800d87ba000400a400387be0ecc1f4806900020fb410c800c800300041ee814b00060f4409383e9014a004c03280e2800700041ee8011017e0eca000c0c3000203141d940018002005c03c8003058e07dc02d400580720b641468005024a0fca000c00107e5005e05283e900ce047c19d834100b207d405c803b04420f7c0b8825707dd00460088015802e0fb2008c14b00220fa405280650225004603c8011029e0fca008c15f0159002e021814b00160fbc0b8806b00a5002e0af804307ca00440058129003e0fa2005c2690296002c120804705d200541a38122803f0cfc1e8824502d9004602183e5003e0204035827709ca015c022806502f2004200dc147003500761f483b300aa0fb200dc01b00ca047c19d833d06920d3c069812e803700b40a18087013d006619d84cf0049005e12480ee802b09ac1f7400f8326003a006c0ab06de02e2005c24100ad0026002804d00010016002800d00160024019827b05960f7c06783b3002e01b41f684d907120d9c1f4816104c603c2005c0bd0001002600080c3059e0e24005817906ea03ac000800500120b0c14b8109011a0392005c001000a002404a80f503aa01b402740098002050400280bd018202ec14b802d001a0b2c00d812b004203940b78115018e1054004805d02fe00640058015016209fc251401b817a02ec095802101ca045408b8119033e03b2004c00900a214e4076401582220abc13a400d8186000600a800100620f4404583d680030004014813b01b2037c08e80230056003408d803d00350056014803104f60f7c03682cb005200c4019802f0082096c01b80d9007e00d40138083002a007402f8184806f00dc1e8404184f204da017c13f05260b641788085018a00bc172403f81b2026c01a8027010500c60248030806f0fb408583d680630b3c1c4833d00c500be0958003012610fa014c3e5000a0a4404b813507b9005e07c81f701a201dc03080168047097401b401b80960102008c02307d10016165801b006600a40028011008601ac0174005803600a401982cb000a054c021802f807e0f5a002c02f000a033c12d80308053006c019808501860fa41e880430165006e021801b00f60f9200dc08f07d9004614a80df023a006c014807d010600d415d80110122028a047c0c3011e010c04c4031806200d40d2409982a61472047c08f0586032c08383e50a3a025e12283d0811f010c0b3851c810b0b0c065407d81b2032400e813103ba023a03dc23d0a3901ae1f6823d07c9018e1f4810d07a1) (ReplayFast.packedGroup 3 0x3400383d100020fb411f800300ca00142724007800e010c0018065000201ac27240078006019400083ed00120f5c00883b3023e01d41c884d907e601cc1ee814100260fa40018065076601cc1ee82ef0016022403f8101001e001a009c0110766000406683ec802300041f6800300ca002403783e902660fcc1eb80b700360f72005c00107da0874113800b07d10026001806500020fb400483dd023e052c00c400b80da0f7a004c001052e04f416d807107e6002c0ab800905a1002e000829705b604f403883f300060fb403783b309b200261c4833d0242000e052800102c2000c1f9815705a20e240048043008d))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11031 : (runProg 5 (evenMask 217) (s11031,get4 s11031 0) p11031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h50 h56 h64 h80 h84 h90 h91 h99 h107 h108 h109 h110 h114 h120 h127
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u82 := (R u18 Z864 18)
  have u17 := (R u50 (R u26 (R u18 Z873 18) 26) 50)
  have u20 := (R u50 (R u26 (R u18 Z879 18) 26) 50)
  have u22 := (R u50 (R u26 (R u18 Z882 18) 26) 50)
  have u2 := (R u50 (R u26 (R u18 Z884 18) 26) 50)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u86 := (R (R (R (R (R Z5070 u20 20) u22 22) u56 56) u84 84) u120 120)
  have u27 := (R (R (R (R (R Z5099 u20 20) u56 56) u84 84) u91 91) u120 120)
  have u45 := (R (R (R (R (R Z5169 u20 20) u56 56) u84 84) u109 109) u120 120)
  have u63 := (R (R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s11031 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),Z2154,(R (R Z5581 u56 56) u120 120),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,⟨Z561,(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6436 u108 108),Z561⟩,⟨(R u71 Z1165 71),Z3328,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1787 u3 3) u43 43),Z3833,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z2257,(R (R Z5844 u56 56) u120 120),(R (R Z269 u2 2) u5 5)⟩,⟨(R u7 Z719 7),(R (R Z2873 u120 120) u127 127),(R Z6552 u28 28),(R u7 Z719 7)⟩,⟨(R u27 Z1358 27),Z3390,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z1903,Z3878,Z1903,Z1903⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u62 Z2365 62),Z6136,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u80 Z798 80),(R u126 (R u121 Z2992 121) 126),(R Z6660 u108 108),(R u80 Z798 80)⟩,⟨(R u126 Z1542 126),Z3569,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z1977,Z4866,Z1977,Z1977⟩⟩,⟨⟨(R u65 Z427 65),(R u50 (R u18 Z2573 18) 50),Z6252,(R u65 Z427 65)⟩,⟨(R u86 Z1126 86),(R u126 Z3199 126),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3689,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2052,(R (R Z5138 u20 20) u84 84),Z2052,Z2052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2183 u108 108) u110 110),Z5670,(R u65 Z32 65)⟩,⟨(R u45 Z606 45),Z2767,Z6460,(R u45 Z606 45)⟩,⟨(R u71 Z1172 71),Z3351,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1822,Z3859,Z1822,Z1822⟩⟩,⟨⟨(R u86 Z290 86),Z2261,Z6040,(R u86 Z290 86)⟩,⟨(R u80 (R u71 Z736 71) 80),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),Z6580,(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z3427,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R Z1922 u69 69) u109 109),Z3882,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩⟩,⟨⟨(R u7 Z341 7),(R u63 (R u45 Z2404 45) 63),Z6184,(R u7 Z341 7)⟩,⟨(R u65 Z851 65),(R u121 (R u107 Z3058 107) 121),(R Z6700 u108 108),(R u65 Z851 65)⟩,⟨(R u63 Z1557 63),Z3589,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u7 Z1990 7),(R (R Z4910 u20 20) u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩,⟨⟨(R u26 Z456 26),Z2613,Z6272,(R u26 Z456 26)⟩,⟨(R u7 Z1132 7),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u80 Z1638 80),Z3713,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2057,(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120),Z2057,Z2057⟩⟩⟩,⟨⟨⟨Z141,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R Z5744 u56 56) u120 120),Z141⟩,⟨Z631,(R u62 (R u50 Z2789 50) 62),(R Z6480 u108 108),Z631⟩,⟨(R (R Z1203 u20 20) u22 22),Z3372,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z1836,Z3864,Z1836,Z1836⟩⟩,⟨⟨(R u7 Z304 7),(R u45 Z2304 45),Z6068,(R u7 Z304 7)⟩,⟨(R u71 Z745 71),(R u121 Z2955 121),(R Z6604 u99 99),(R u71 Z745 71)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3519,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z1928,(R (R Z4764 u20 20) u84 84),Z1928,Z1928⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2480 u16 16) u64 64),(R Z6208 u99 99),(R u71 Z370 71)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1581,Z3616,Z1581,Z1581⟩,⟨(R u7 Z1996 7),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩,⟨⟨(R Z489 u90 90),(R Z2662 u99 99),Z6292,(R Z489 u90 90)⟩,⟨(R u7 Z1143 7),(R u126 Z3306 126),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1659,Z3762,Z1659,Z1659⟩,⟨(R Z2081 u120 120),(R (R (R (R Z5187 u20 20) u56 56) u84 84) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z2253,(R (R Z5771 u56 56) u120 120),(R (R Z188 u67 67) u84 84)⟩,⟨Z652,Z2825,Z6512,Z652⟩,⟨(R (R Z1233 u84 84) u120 120),Z3384,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1871,Z3874,Z1871,Z1871⟩⟩,⟨⟨(R u71 Z321 71),(R u62 (R u45 Z2358 45) 62),Z6104,(R u71 Z321 71)⟩,⟨(R u71 Z751 71),(R u121 Z2961 121),(R Z6632 u99 99),(R u71 Z751 71)⟩,⟨(R u126 Z1530 126),Z3546,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z1972 u110 110),Z4842,(R Z1972 u110 110),(R Z1972 u110 110)⟩⟩,⟨⟨(R u1 Z398 1),(R u57 (R u50 Z2512 50) 57),Z6224,(R u1 Z398 1)⟩,⟨(R u86 Z1058 86),(R u126 (R u121 Z3155 121) 126),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1603 u127 127),Z3645,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u71 Z2013 71),(R (R Z5116 u20 20) u84 84),(R u71 Z2013 71),(R u71 Z2013 71)⟩⟩,⟨⟨Z546,(R u50 Z2668 50),Z6420,Z546⟩,⟨(R u7 Z1149 7),Z3322,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1712,Z3780,Z1712,Z1712⟩,⟨(R u121 Z2117 121),Z5537,(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2157 u58 58),(R (R Z5614 u56 56) u120 120),(R u65 Z21 65)⟩,⟨(R u80 Z573 80),Z2735,Z6448,(R u80 Z573 80)⟩,⟨(R u71 Z1167 71),Z3333,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1788 u3 3),Z3835,(R Z1788 u3 3),(R Z1788 u3 3)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u22 22),Z2258,(R Z5992 u28 28),(R (R (R Z270 u2 2) u5 5) u22 22)⟩,⟨(R u7 Z722 7),(R (R Z2875 u120 120) u127 127),(R Z6562 u28 28),(R u7 Z722 7)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z3417,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,⟨(R Z1918 u109 109),Z3879,(R Z1918 u109 109),(R Z1918 u109 109)⟩⟩,⟨⟨Z334,(R u62 Z2367 62),Z6148,Z334⟩,⟨(R u80 Z800 80),(R u126 (R u121 Z2997 121) 126),Z6664,(R u80 Z800 80)⟩,⟨(R u126 (R u86 Z1546 86) 126),Z3570,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R u7 Z1981 7),(R (R Z4886 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩⟩,⟨⟨(R u65 Z430 65),(R u50 (R u18 Z2576 18) 50),Z6260,(R u65 Z430 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R u126 Z3201 126),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z3691,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2053 u56 56),(R (R Z5141 u20 20) u84 84),(R Z2053 u56 56),(R Z2053 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2185 u108 108) u110 110),Z5691,(R u65 Z33 65)⟩,⟨(R u45 Z609 45),Z2770,(R Z6468 u99 99),(R u45 Z609 45)⟩,⟨(R u71 Z1174 71),Z3352,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1825,Z3860,Z1825,Z1825⟩⟩,⟨⟨(R u86 Z292 86),Z2262,Z6052,(R u86 Z292 86)⟩,⟨(R u80 (R u71 Z739 71) 80),(R u121 Z2949 121),Z6584,(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z3498,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R Z1923 u69 69) u109 109),Z3886,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z2451 u109 109) u127 127),Z6188,(R u71 Z363 71)⟩,⟨(R u65 Z853 65),Z3071,Z6708,(R u65 Z853 65)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z3591,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u7 Z1992 7),(R (R Z4911 u20 20) u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩,⟨⟨(R u26 Z459 26),Z2620,Z6276,(R u26 Z459 26)⟩,⟨(R u7 Z1135 7),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u80 Z1640 80),Z3715,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2067,(R (R Z5173 u20 20) u84 84),Z2067,Z2067⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),(R (R u107 Z2238 107) u108 108),(R (R Z5747 u56 56) u120 120),(R (R (R Z162 u2 2) u3 3) u20 20)⟩,⟨(R (R Z647 u69 69) u109 109),(R u126 Z2806 126),Z6492,(R (R Z647 u69 69) u109 109)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),Z3373,(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨Z1860,Z3866,Z1860,Z1860⟩⟩,⟨⟨(R u7 Z314 7),(R u62 (R u45 Z2351 45) 62),(R Z6076 u99 99),(R u7 Z314 7)⟩,⟨(R u71 Z746 71),(R u121 Z2957 121),Z6612,(R u71 Z746 71)⟩,⟨Z1495,Z3521,Z1495,Z1495⟩,⟨Z1936,(R (R (R (R Z4765 u20 20) u56 56) u84 84) u120 120),Z1936,Z1936⟩⟩,⟨⟨Z387,(R u80 Z2489 80),Z6212,Z387⟩,⟨Z1023,(R Z3118 u108 108),Z1023,Z1023⟩,⟨Z1582,Z3619,Z1582,Z1582⟩,⟨(R u7 Z1997 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩,⟨⟨(R Z492 u90 90),(R Z2664 u99 99),Z6404,(R Z492 u90 90)⟩,⟨(R u7 Z1145 7),Z3317,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u1 Z1668 1),Z3763,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2083,(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),Z2083,Z2083⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z2254,Z5772,(R (R Z191 u67 67) u84 84)⟩,⟨(R u80 Z680 80),(R u63 Z2836 63),Z6516,(R u80 Z680 80)⟩,⟨(R u121 Z1279 121),Z3385,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u45 Z1876 45),Z3875,(R u45 Z1876 45),(R u45 Z1876 45)⟩⟩,⟨⟨(R u71 Z330 71),(R u62 Z2360 62),Z6120,(R u71 Z330 71)⟩,⟨(R u80 Z787 80),(R u121 Z2962 121),(R Z6636 u99 99),(R u80 Z787 80)⟩,⟨(R u126 (R u86 Z1535 86) 126),Z3563,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R Z1974 u110 110),Z4847,(R Z1974 u110 110),(R Z1974 u110 110)⟩⟩,⟨⟨(R u65 Z415 65),(R u121 Z2544 121),Z6232,(R u65 Z415 65)⟩,⟨(R Z1075 u69 69),(R u126 (R u121 Z3157 121) 126),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1604 u91 91) u127 127),Z3647,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u71 Z2018 71),(R (R Z5117 u20 20) u84 84),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨Z548,(R u50 Z2680 50),(R Z6424 u99 99),Z548⟩,⟨(R u71 Z1158 71),Z3323,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u50 Z1729 50),Z3803,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2141,Z5538,Z2141,Z2141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2159 u58 58),(R (R Z5647 u56 56) u120 120),(R u65 Z23 65)⟩,⟨Z575,(R Z2740 u61 61),Z6452,Z575⟩,⟨(R u71 Z1169 71),Z3337,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1790 u3 3) u43 43),Z3854,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩⟩,⟨⟨(R u86 Z287 86),Z2259,(R Z6016 u108 108),(R u86 Z287 86)⟩,⟨(R u7 Z723 7),(R Z2877 u127 127),(R Z6568 u28 28),(R u7 Z723 7)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z3422,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,⟨(R (R Z1919 u69 69) u109 109),Z3880,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩⟩,⟨⟨(R u7 Z335 7),(R u62 Z2368 62),Z6152,(R u7 Z335 7)⟩,⟨(R u80 Z803 80),(R u121 Z3046 121),Z6672,(R u80 Z803 80)⟩,⟨Z1553,Z3572,Z1553,Z1553⟩,⟨(R u7 Z1984 7),Z4887,(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩,⟨⟨Z440,(R u50 (R u18 Z2579 18) 50),Z6264,Z440⟩,⟨(R u86 (R Z1128 u82 82) 86),(R u126 (R Z3210 u110 110) 126),(R u86 (R Z1128 u82 82) 86),(R u86 (R Z1128 u82 82) 86)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z3696,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2055 u56 56),(R (R (R (R Z5145 u20 20) u56 56) u84 84) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z2188 u108 108) u110 110),Z5713,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u45 Z615 45),Z2772,Z6472,(R u45 Z615 45)⟩,⟨(R u71 Z1175 71),Z3353,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1827,Z3861,Z1827,Z1827⟩⟩,⟨⟨(R u86 Z293 86),(R u45 Z2300 45),Z6056,(R u86 Z293 86)⟩,⟨(R u80 (R u71 Z740 71) 80),(R u121 Z2951 121),Z6592,(R u80 (R u71 Z740 71) 80)⟩,⟨Z1461,Z3501,Z1461,Z1461⟩,⟨Z1924,(R (R Z4748 u56 56) u120 120),Z1924,Z1924⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z2454,Z6192,(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z940 u3 3) u17 17) u20 20),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z7764 u28 28) u108 108),(R (R (R Z940 u3 3) u17 17) u20 20)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3613,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u7 Z1993 7),(R (R Z4914 u20 20) u84 84),(R u7 Z1993 7),(R u7 Z1993 7)⟩⟩,⟨⟨(R Z462 u2 2),Z2632,(R Z6280 u108 108),(R Z462 u2 2)⟩,⟨(R u7 Z1137 7),(R u126 Z3302 126),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u80 Z1646 80),Z3756,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2069,(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),Z2069,Z2069⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R Z5750 u56 56) u120 120),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z649 u69 69) u109 109),(R u126 (R u86 Z2807 86) 126),Z6500,(R (R Z649 u69 69) u109 109)⟩,⟨(R u86 Z1210 86),Z3375,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R (R Z1865 u99 99) u108 108),Z3868,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩⟩,⟨⟨(R u7 Z315 7),(R u62 (R u45 Z2354 45) 62),Z6084,(R u7 Z315 7)⟩,⟨(R u71 Z748 71),(R u121 Z2958 121),(R Z6616 u108 108),(R u71 Z748 71)⟩,⟨Z1497,Z3524,Z1497,Z1497⟩,⟨Z1954,(R (R Z4835 u56 56) u120 120),Z1954,Z1954⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z2501 u108 108) u110 110),Z6216,(R u1 Z392 1)⟩,⟨(R (R (R Z1044 u5 5) u17 17) u22 22),(R Z3120 u108 108),(R (R (R Z1044 u5 5) u17 17) u22 22),(R (R (R Z1044 u5 5) u17 17) u22 22)⟩,⟨(R (R Z1601 u91 91) u127 127),Z3620,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u71 Z2007 71),(R (R Z5048 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z2665 u99 99),Z6408,(R (R Z515 u3 3) u43 43)⟩,⟨(R u7 Z1146 7),Z3318,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u1 Z1672 1),Z3776,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5527,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩⟩⟩,⟨⟨⟨Z247,Z2255,(R (R Z5780 u56 56) u120 120),Z247⟩,⟨(R u80 Z689 80),(R u63 Z2839 63),Z6532,(R u80 Z689 80)⟩,⟨(R u121 Z1280 121),Z3386,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u45 Z1885 45),Z3876,(R u45 Z1885 45),(R u45 Z1885 45)⟩⟩,⟨⟨(R u71 Z331 71),(R u62 Z2362 62),Z6124,(R u71 Z331 71)⟩,⟨(R u80 Z796 80),(R u121 Z2963 121),(R Z6652 u99 99),(R u80 Z796 80)⟩,⟨(R u126 Z1536 126),Z3564,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z1975 u110 110),Z4861,(R Z1975 u110 110),(R Z1975 u110 110)⟩⟩,⟨⟨(R u65 Z418 65),(R u121 Z2550 121),Z6244,(R u65 Z418 65)⟩,⟨(R u86 Z1105 86),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R Z1605 u91 91) u127 127),Z3649,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u71 Z2019 71),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩,⟨⟨Z550,Z2700,Z6428,Z550⟩,⟨(R u71 Z1161 71),Z3325,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1749,Z3823,Z1749,Z1749⟩,⟨Z2147,Z5577,Z2147,Z2147⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2162 u58 58),Z5665,(R u65 Z31 65)⟩,⟨Z599,(R Z2744 u61 61),(R Z6456 u28 28),Z599⟩,⟨(R u71 Z1171 71),Z3341,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1791 u3 3) u43 43),Z3858,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩⟩,⟨⟨(R u86 Z289 86),Z2260,Z6036,(R u86 Z289 86)⟩,⟨(R u7 Z725 7),(R u57 Z2945 57),(R Z6576 u99 99),(R u7 Z725 7)⟩,⟨Z1439,Z3425,Z1439,Z1439⟩,⟨(R (R Z1921 u69 69) u109 109),Z3881,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩⟩,⟨⟨(R u7 Z340 7),Z2401,Z6168,(R u7 Z340 7)⟩,⟨(R u65 Z849 65),(R u121 (R u107 Z3047 107) 121),Z6688,(R u65 Z849 65)⟩,⟨(R u27 Z1554 27),Z3574,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u7 Z1987 7),(R (R Z4898 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩⟩,⟨⟨(R u26 Z452 26),(R (R u50 Z2581 50) u58 58),(R Z6268 u99 99),(R u26 Z452 26)⟩,⟨Z1129,(R u63 Z3231 63),Z1129,Z1129⟩,⟨Z1637,Z3708,Z1637,Z1637⟩,⟨(R Z2056 u56 56),(R (R Z5153 u20 20) u84 84),(R Z2056 u56 56),(R Z2056 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u107 (R Z2236 u99 99) 107) u108 108),Z5734,(R u65 Z65 65)⟩,⟨Z628,(R u62 (R u50 Z2777 50) 62),Z6476,Z628⟩,⟨Z1182,Z3357,Z1182,Z1182⟩,⟨Z1831,Z3863,Z1831,Z1831⟩⟩,⟨⟨(R Z295 u69 69),(R u45 Z2302 45),Z6060,(R Z295 u69 69)⟩,⟨(R u71 Z742 71),(R u121 Z2954 121),Z6600,(R u71 Z742 71)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3505,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z1927,(R (R Z4758 u20 20) u84 84),Z1927,Z1927⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z2477 u16 16) u64 64),Z6200,(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u63 Z1569 63),Z3615,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u7 Z1995 7),(R (R Z4917 u20 20) u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩,⟨⟨Z479,(R Z2660 u99 99),Z6284,Z479⟩,⟨(R u7 Z1139 7),(R u126 Z3303 126),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u80 Z1652 80),Z3759,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2080 u120 120),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),(R u107 (R Z2241 u99 99) 107),Z5770,(R (R (R Z164 u2 2) u3 3) u20 20)⟩,⟨(R (R Z651 u69 69) u109 109),(R u126 (R u86 Z2818 86) 126),(R Z6508 u99 99),(R (R Z651 u69 69) u109 109)⟩,⟨(R u86 Z1222 86),Z3382,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R (R Z1866 u99 99) u108 108),Z3873,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u62 (R u45 Z2356 45) 62),Z6100,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z749 71),(R u121 Z2959 121),Z6628,(R u71 Z749 71)⟩,⟨Z1498,Z3545,Z1498,Z1498⟩,⟨Z1957,Z4839,Z1957,Z1957⟩⟩,⟨⟨(R u1 Z396 1),(R u57 (R u50 Z2509 50) 57),(R Z6220 u108 108),(R u1 Z396 1)⟩,⟨(R (R Z1049 u5 5) u17 17),(R Z3121 u108 108),(R (R Z1049 u5 5) u17 17),(R (R Z1049 u5 5) u17 17)⟩,⟨(R (R Z1602 u91 91) u127 127),Z3642,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u71 Z2012 71),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z2666,Z6416,(R (R Z540 u67 67) u91 91)⟩,⟨(R u7 Z1148 7),Z3319,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u65 Z1692 65),Z3778,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5529 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u22 22),Z2256,(R (R Z5783 u56 56) u120 120),(R (R (R Z268 u2 2) u5 5) u22 22)⟩,⟨(R Z703 u110 110),(R (R Z2872 u120 120) u127 127),(R Z6548 u28 28),(R Z703 u110 110)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z3388,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z1900,Z3877,Z1900,Z1900⟩⟩,⟨⟨(R u71 Z332 71),(R u62 Z2364 62),(R Z6130 u28 28),(R u71 Z332 71)⟩,⟨(R u80 Z797 80),(R u121 Z2964 121),Z6656,(R u80 Z797 80)⟩,⟨(R u126 (R u86 Z1541 86) 126),Z3566,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R Z1976 u110 110),(R (R Z4865 u56 56) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z2551 121),Z6248,(R u65 Z424 65)⟩,⟨(R u86 (R Z1124 u82 82) 86),(R u126 Z3197 126),(R u86 (R Z1124 u82 82) 86),(R u86 (R Z1124 u82 82) 86)⟩,⟨Z1606,Z3651,Z1606,Z1606⟩,⟨(R u71 Z2023 71),(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩,⟨⟨Z555,(R (R (R Z2714 u84 84) u114 114) u120 120),Z6432,Z555⟩,⟨(R u71 Z1163 71),Z3326,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1751,Z3830,Z1751,Z1751⟩,⟨Z2151,(R (R Z5578 u56 56) u120 120),Z2151,Z2151⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11031 ok11031)
