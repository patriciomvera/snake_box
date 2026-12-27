import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s15225 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1103500666968145956) (lf 548869) (lf 548869)) (lf 12027736546106405347334) (lf 1720444884832141374) (lf 126457259802696)) (node (node (lf 1695903) (lf 675614716265152520) (lf 1695903) (lf 1695903)) (lf 14698569875) (lf 3342673) (lf 136347495776300)) (node (node (lf 4228112407) (lf 91266445082662) (lf 4228112407) (lf 4228112407)) (lf 15101321423) (lf 126452897726488) (lf 1117002666804592712)) (node (lf 101717107957927) (lf 1007735) (lf 3892674584) (lf 1130488178260787212))) (node (node (node (lf 1335443) (lf 1130511270018580522) (lf 1335443) (lf 1335443)) (lf 57730333745161) (lf 3162383) (lf 125358956118106)) (node (node (lf 5704458261) (lf 972878683709308936) (lf 5704458261) (lf 5704458261)) (lf 14967054487) (lf 3490145) (lf 1026920777712959542)) (node (lf 1297054836638023696) (lf 12986944728738600517664) (lf 15436144742) (lf 9371954912317672259668)) (node (lf 11585104749883086422042) (lf 2023635) (lf 125351036928024) (lf 137998642053140))) (node (node (node (lf 13221798021) (lf 138001460543550) (lf 13221798021) (lf 13221798021)) (lf 1679437) (lf 3277089) (lf 139653412798566)) (node (node (lf 48930482233367) (lf 828744804740546580) (lf 48930482233367) (lf 48930482233367)) (lf 66526963769369) (lf 3424633) (lf 1117009263874179130)) (node (lf 11074289796) (lf 13134568226422340206660) (lf 136348770959418) (lf 9371981940512506298464)) (node (lf 12752191648) (lf 8523800631) (lf 13690830892) (lf 137998776467478))) (node (node (node (lf 221195) (lf 138002265931850) (lf 221195) (lf 221195)) (lf 1827023) (lf 3473723) (lf 1026932871938015276)) (node (node (lf 10805797013) (lf 828750302432985110) (lf 10805797013) (lf 10805797013)) (lf 104576584825608357357895706) (lf 3408255) (lf 8265096218100487585864)) (node (lf 3154468903) (lf 1621361843598295112) (lf 136348770959466) (lf 1130496974085505032)) (node (lf 125908377182403) (lf 206716307161176) (lf 139650191573046) (lf 134702523744288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130496976098770982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 57729259987013) (lf 3195139) (lf 125358016593996)) (node (node (lf 5435957261) (lf 693629114103578632) (lf 5435957261) (lf 5435957261)) (lf 12544200349672429731908) (lf 3490133) (lf 8043681236124437119030)) (node (node (lf 10805829783) (lf 12348883024) (lf 10805829783) (lf 10805829783)) (lf 140202833862815) (lf 1138732) (lf 8412697194487219961932)) (node (lf 100617327796375) (lf 1007667) (lf 125351036813336) (lf 1130507969470382092))) (node (node (node (lf 872488965) (lf 1130525563669954602) (lf 872488965) (lf 872488965)) (lf 13490487432) (lf 3326223) (lf 139652607492186)) (node (node (lf 1237015) (lf 882780298453483528) (lf 1237015) (lf 1237015)) (lf 1108007568621060246) (lf 3457381) (lf 954873077803057210)) (node (lf 1843361) (lf 15101264032) (lf 16644104312) (lf 1117009263874359380)) (node (lf 69823216705583) (lf 1859795) (lf 109958276907032) (lf 1103469879702585366))) (node (node (node (lf 319495) (lf 1130525565012131902) (lf 319495) (lf 319495)) (lf 13758972100) (lf 3326247) (lf 1026920777309929516)) (node (node (lf 48930482233353) (lf 7969714097152671875092) (lf 48930482233353) (lf 48930482233353)) (lf 16711885013) (lf 3539321) (lf 1144034160575987770)) (node (lf 88859811120685952352403462) (lf 125909316706469) (lf 116555346771979) (lf 1144039658134257764)) (node (lf 14161584323) (lf 2040055) (lf 15301640236) (lf 134702523695130))) (node (node (node (lf 1269899) (lf 16442523728) (lf 1269899) (lf 1269899)) (lf 101553310987325458780586000) (lf 3350935) (lf 116555346772012)) (node (node (lf 10738679956) (lf 101165136658454) (lf 10738679956) (lf 10738679956)) (lf 1126020317460381850) (lf 1105944) (lf 9371900862525073948744)) (node (lf 450611) (lf 13355992207350703931434) (lf 12214255640) (lf 1130511267736879112)) (node (lf 117111478853765) (lf 136905708437688) (lf 14630469690) (lf 1130514567882424352)))) (node (node (node (node (lf 1335429) (lf 137999849930790) (lf 1335429) (lf 1335429)) (lf 44535120453641) (lf 3350935) (lf 119860995244116)) (node (node (lf 1204243) (lf 8191075019440519381000) (lf 1204243) (lf 1204243)) (lf 119311307415701) (lf 3440987) (lf 9371846809433940754486)) (node (node (lf 12819095707) (lf 107759119499332) (lf 12819095707) (lf 12819095707)) (lf 140202699612319) (lf 475147) (lf 1008918473831350348)) (node (lf 9076626847213796245654) (lf 13651140118577370775602) (lf 900819985864507416) (lf 1130485979774369812))) (node (node (node (lf 10000343173) (lf 16845832262) (lf 10000343173) (lf 10000343173)) (lf 1663051) (lf 3326231) (lf 136354475212896)) (node (node (lf 10256632915856606773254) (lf 972852292208869384) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1777753) (lf 3457387) (lf 1117002666804314170)) (node (lf 11208532131) (lf 7181492323) (lf 1026920777309929483) (lf 1008926170412744794)) (node (lf 17114325175) (lf 2040053) (lf 1035951066443415576) (lf 134702523662358))) (node (node (node (lf 1368199) (lf 138001863196740) (lf 1368199) (lf 1368199)) (lf 5436465227) (lf 3424565) (lf 954873077803057196)) (node (node (lf 50031738707987) (lf 972878684514615316) (lf 50031738707987) (lf 50031738707987)) (lf 123709622493385) (lf 3391869) (lf 139646433312826)) (node (lf 126456052375686) (lf 134155788124324) (lf 1035947770123173978) (lf 1103464381204840456)) (node (lf 46734412161093) (lf 17114783927) (lf 17046683692) (lf 137999044624410))) (node (node (node (lf 9887797105876965343236) (lf 828743704423596040) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 6107603027) (lf 3227975) (lf 1026943867054456876)) (node (node (lf 1302559) (lf 82470351978518) (lf 1302559) (lf 1302559)) (lf 6241869901) (lf 109960223064088) (lf 981894677043822664)) (node (lf 12282388627) (lf 7315693645) (lf 14227767320) (lf 134699301863432)) (node (lf 125907840311429) (lf 1007707) (lf 868410) (lf 137999447556128)))) (node (node (node (node (lf 1335431) (lf 134701315325990) (lf 1335431) (lf 1335431)) (lf 44535120437257) (lf 3227913) (lf 14227947604)) (node (node (lf 10134659219) (lf 8191102041038283653128) (lf 10134659219) (lf 10134659219)) (lf 1098995421161226388) (lf 3318163) (lf 8265123229802647207990)) (node (node (lf 14966841503) (lf 122052770775110) (lf 14966841503) (lf 14966841503)) (lf 53332690051105) (lf 14228185172) (lf 1117004865827848268)) (node (lf 34638576050203) (lf 2007251) (lf 109955995090968) (lf 1130496974890811412))) (node (node (node (lf 11074117765) (lf 134705074077790) (lf 11074117765) (lf 11074117765)) (lf 927853687049044106) (lf 3277083) (lf 136354743648356)) (node (node (lf 18143619768341) (lf 74773770665992) (lf 18143619768341) (lf 18143619768341)) (lf 66526426865737) (lf 3359091) (lf 1026932871938015290)) (node (lf 11476983971) (lf 15504007363) (lf 119856096297018) (lf 1026943867457142880)) (node (lf 1564857) (lf 8523817079) (lf 1144040757645852696) (lf 1130514567211335702))) (node (node (node (lf 9195012228) (lf 16844980294) (lf 9195012228) (lf 9195012228)) (lf 6375989323) (lf 3424567) (lf 1035937872303685676)) (node (node (lf 85232590957989897410068490) (lf 999880487445512212) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 51133398212635) (lf 3506557) (lf 8412634141893413404744)) (node (lf 90068884532267569981440010) (lf 66527500755045) (lf 1117015860944044043) (lf 1130491476527284232)) (node (lf 117111478853827) (lf 2039929) (lf 116560447045686) (lf 134700510019610))) (node (node (node (lf 1302667) (lf 8191020976244990836744) (lf 1302667) (lf 1302667)) (lf 14295916691) (lf 3195211) (lf 125351439925292)) (node (node (lf 6375612447) (lf 87967910117408) (lf 6375612447) (lf 6375612447)) (lf 1826911) (lf 119852807421963) (lf 1026930673317609544)) (node (lf 20669825044) (lf 1892559) (lf 15435874328) (lf 1130525561388253192)) (node (lf 8412670170696942895236) (lf 893021) (lf 116561655005256) (lf 1103486373316771876))))) (node (node (node (node (node (lf 548871) (lf 1103503965503078436) (lf 548871) (lf 548871)) (lf 12027736546106338197510) (lf 14093884496544902398014) (lf 136352864600136)) (node (node (lf 113260301992070) (lf 7969669054559328321544) (lf 113260301992070) (lf 113260301992070)) (lf 51133264076869) (lf 3375445) (lf 1026920777309962294)) (node (node (lf 6375596055) (lf 101166479114282) (lf 6375596055) (lf 6375596055)) (lf 17114603743) (lf 136348502523928) (lf 1144024264971468872)) (node (lf 105015777091751) (lf 974947) (lf 109955994976280) (lf 1130491476795719692))) (node (node (node (lf 1597587) (lf 138000118366250) (lf 1597587) (lf 1597587)) (lf 99135754527527676485861384) (lf 3211535) (lf 126458467762266)) (node (node (lf 14295408787) (lf 101164197412872) (lf 14295408787) (lf 14295408787)) (lf 16577667223) (lf 3514795) (lf 9371972910223507357750)) (node (lf 10625756950164884619280) (lf 15101313240) (lf 15435874315) (lf 1026937270387376212)) (node (lf 1564735) (lf 2056419) (lf 954873077803057176) (lf 134700107366420))) (node (node (node (lf 1105927) (lf 1130514569895690302) (lf 1105927) (lf 1105927)) (lf 44535388921925) (lf 3162407) (lf 16643981418)) (node (node (lf 48929945346057) (lf 7969669061156398088212) (lf 48929945346057) (lf 48929945346057)) (lf 66526426767385) (lf 3449251) (lf 1008926169741606970)) (node (lf 15302172834) (lf 13134568226422340206628) (lf 981896878281670732) (lf 1117015860944126048)) (node (lf 1597507) (lf 7986798647) (lf 14227767340) (lf 1130491477735243802))) (node (node (node (lf 352267) (lf 1130525565817438282) (lf 352267) (lf 352267)) (lf 53331750412361) (lf 3522875) (lf 112157300195372)) (node (node (lf 10805797005) (lf 7969714098252183502870) (lf 10805797005) (lf 10805797005)) (lf 104576584816600607743361050) (lf 3441023) (lf 8412670170690432434248)) (node (lf 4228243499) (lf 13355992207901063921738) (lf 139646433312779) (lf 134702523547656)) (node (lf 117111747322053) (lf 206716307046488) (lf 13422362682) (lf 138001058627616)))) (node (node (node (node (lf 1106053) (lf 134702523793446) (lf 1106053) (lf 1106053)) (lf 40136939708425) (lf 3219847) (lf 126457528238156)) (node (node (lf 2214731785) (lf 828750301493461000) (lf 2214731785) (lf 2214731785)) (lf 12544200349672429731860) (lf 3539285) (lf 8265042165009354391606)) (node (node (lf 12819112095) (lf 104458973921342) (lf 12819112095) (lf 12819112095)) (lf 14967070927) (lf 12214919222) (lf 981896876067078220)) (node (lf 105015642742935) (lf 811091) (lf 126450682658840) (lf 137998105100300))) (node (node (node (lf 1409359877) (lf 134701583761450) (lf 1409359877) (lf 1409359877)) (lf 118760746287240) (lf 3162391) (lf 125359358771296)) (node (node (lf 84022336846697872777953286) (lf 882780299124572168) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 135254427451542) (lf 3342697) (lf 981894675969933370)) (node (lf 1335331) (lf 1859683) (lf 17046683659) (lf 1144030862041235540)) (node (lf 69823216672815) (lf 1859763) (lf 1035940071326973976) (lf 1130491477466808342))) (node (node (node (lf 581639) (lf 134702925938750) (lf 581639) (lf 581639)) (lf 13758972044) (lf 3195179) (lf 100062672109612)) (node (node (lf 10330573015638421454868) (lf 8191075026037589147668) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 15101272265) (lf 3187075) (lf 1026943867054456890)) (node (lf 127005875298467) (lf 134155788370116) (lf 1117009263874179083) (lf 1144050653250650218)) (node (lf 15235326147) (lf 16712130743) (lf 15435874348) (lf 138001058578458))) (node (node (node (lf 1400971) (lf 16845176912) (lf 1400971) (lf 1400971)) (lf 12396576851988690042896) (lf 3547567) (lf 1117009263874179116)) (node (node (lf 10738679948) (lf 972878684648833046) (lf 10738679948) (lf 10738679948)) (lf 9224371956382669815962) (lf 1138712) (lf 8265123239698251857992)) (node (lf 483379) (lf 7315742821) (lf 475160) (lf 134699301781512)) (node (lf 125907571875973) (lf 2056315) (lf 15033172026) (lf 137999447359520)))) (node (node (node (node (lf 1597573) (lf 1130514568285077542) (lf 1597573) (lf 1597573)) (lf 48933166964745) (lf 3449251) (lf 123159530176596)) (node (node (lf 1543675923) (lf 720650714149552136) (lf 1543675923) (lf 1543675923)) (lf 1098997070630109380) (lf 3539291) (lf 8043699250522946633782)) (node (node (lf 14966579355) (lf 118753162035270) (lf 14966579355) (lf 14966579355)) (lf 17114587295) (lf 1138746) (lf 9150593979034708475980)) (node (lf 9076653868811560468630) (lf 2023669) (lf 1008906378532012056) (lf 1130488178797658132))) (node (node (node (lf 11074084997) (lf 134703731900490) (lf 11074084997) (lf 11074084997)) (lf 58829979623499) (lf 3424537) (lf 139653010145376)) (node (node (lf 12282159251) (lf 999873890375745544) (lf 12282159251) (lf 12282159251)) (lf 53332287332425) (lf 3539307) (lf 1144024264971190330)) (node (lf 11476967587) (lf 15504023779) (lf 1035927978913873974) (lf 9371954915616207143002)) (node (lf 17114325151) (lf 2007269) (lf 1035953265466703896) (lf 138001058545686))) (node (node (node (lf 9739988966106397196292) (lf 1103500669115629636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 5436465223) (lf 3473717) (lf 981894675969933356)) (node (node (lf 10404224882845061103626) (lf 8191210134026410508308) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 1117015867454554312) (lf 3416479) (lf 7822338331533634011208)) (node (lf 58827026571307) (lf 1892455) (lf 1035947770391609434) (lf 1130485978969063432)) (node (lf 55530505183301) (lf 2023655) (lf 12214288438) (lf 1130514567479771162))) (node (node (node (lf 13758472325) (lf 666607516339306504) (lf 13758472325) (lf 13758472325)) (lf 1745107) (lf 3260743) (lf 1035951066443415596)) (node (node (lf 2214846491) (lf 82470352060438) (lf 2214846491) (lf 2214846491)) (lf 6510321749) (lf 112159246352408) (lf 9150566955237920948296)) (node (lf 20669939748) (lf 7315693613) (lf 14630469656) (lf 137997836746760)) (node (lf 125908377182341) (lf 1007675) (lf 16643981370) (lf 1103473179177041956)))) (node (node (node (node (lf 1597575) (lf 134702523826218) (lf 1597575) (lf 1597575)) (lf 57729259970569) (lf 3260681) (lf 136353669906516)) (node (node (lf 10403094675) (lf 828755799051681800) (lf 10403094675) (lf 10403094675)) (lf 1098997070629994644) (lf 3342687) (lf 8412697182392592056374)) (node (node (lf 8191210140627843104918) (lf 118754235842640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 53332689952801) (lf 14630871130) (lf 9371927890719907987540)) (node (lf 32439015923739) (lf 2007219) (lf 116553870163992) (lf 1130507970007253012))) (node (node (node (lf 13221601413) (lf 138003608961118) (lf 13221601413) (lf 13221601413)) (lf 981897982156300426) (lf 3293467) (lf 139653278580836)) (node (node (lf 13745439023113) (lf 999873891047030792) (lf 13745439023113) (lf 13745439023113)) (lf 66526426865689) (lf 3252619) (lf 981901273039798330)) (node (lf 8338730055520019054755) (lf 15504007331) (lf 123151745236999) (lf 9150612004428334268512)) (node (lf 12819308705) (lf 8121147495) (lf 12214255660) (lf 137998776270870))) (node (node (node (lf 109960357789828) (lf 138003608223814) (lf 109960357789828) (lf 109960357789828)) (lf 6375989319) (lf 3359035) (lf 109958276907052)) (node (node (lf 14698143899) (lf 81370840350740) (lf 14698143899) (lf 14698143899)) (lf 52232909840411) (lf 3539325) (lf 918844282260521032)) (node (lf 1400970) (lf 57731273498697) (lf 1117018059967332363) (lf 1103472077786349576)) (node (lf 125907571876035) (lf 66528440295513) (lf 123157516910646) (lf 137999044902938))) (node (node (node (lf 1695883) (lf 666607518621007880) (lf 1695883) (lf 1695883)) (lf 1794259) (lf 3260747) (lf 1117018059967332396)) (node (node (lf 2080595991) (lf 7453250307880231714852) (lf 2080595991) (lf 2080595991)) (lf 69825498701915) (lf 123154362794008) (lf 9150611991234194735176)) (node (lf 1499191) (lf 2089167) (lf 868376) (lf 134699302060040)) (node (lf 8412670172895966150788) (lf 208915397443676) (lf 119860189937736) (lf 1103489671851704356))))) (node (node (node (node (node (lf 548883) (lf 1130525563267301412) (lf 548883) (lf 548883)) (lf 1646665) (lf 1148555360443547838) (lf 139651399532616)) (node (node (lf 1140957193) (lf 8191029983444245594120) (lf 1140957193) (lf 1140957193)) (lf 51133264076821) (lf 3391829) (lf 1116992771199549494)) (node (node (lf 6375858207) (lf 12348686406) (lf 6375858207) (lf 6375858207)) (lf 15101321375) (lf 139647037456408) (lf 9150539935839179931724)) (node (lf 105015777091735) (lf 974931) (lf 116553870049304) (lf 1130496974353940492))) (node (node (node (lf 1597603) (lf 1130514568553513002) (lf 1597603) (lf 1597603)) (lf 119310502109321) (lf 3244303) (lf 14630600794)) (node (node (lf 14295408773) (lf 855758700689211400) (lf 14295408773) (lf 14295408773)) (lf 135254830153938) (lf 3391845) (lf 9371981917422762115126)) (node (lf 1319071) (lf 123709958062240) (lf 1106026) (lf 9150611997831264501844)) (node (lf 34638576148527) (lf 2056403) (lf 1008916274136809496) (lf 137998642249748))) (node (node (node (lf 73735) (lf 138001460625470) (lf 73735) (lf 73735)) (lf 44535388921869) (lf 3227943) (lf 17046683754)) (node (node (lf 18143619751945) (lf 675621314945531924) (lf 18143619751945) (lf 18143619751945)) (lf 15101272277) (lf 3473785) (lf 1026940568519524410)) (node (lf 15302172804) (lf 13134568224772871192612) (lf 1008918476045942860) (lf 9371981942711529554020)) (node (lf 5033746499) (lf 17114800375) (lf 14630469676) (lf 1130494776270176282))) (node (node (node (lf 614411) (lf 138002266128458) (lf 614411) (lf 614411)) (lf 53331750395977) (lf 3277119) (lf 1117004865827602476)) (node (node (lf 10403094669) (lf 720658410730946582) (lf 10403094669) (lf 10403094669)) (lf 1126021967331868874) (lf 3506559) (lf 8486457146985404858440)) (node (lf 4228243495) (lf 13355992207901063921706) (lf 1144050653250650123) (lf 138001058430984)) (node (lf 125907840344261) (lf 136905775325369) (lf 13690830906) (lf 1130507970812559392)))) (node (node (node (node (lf 1138821) (lf 138001058676774) (lf 1138821) (lf 1138821)) (lf 48933703852103) (lf 3252619) (lf 136353133035596)) (node (node (lf 5435957257) (lf 720650711867850760) (lf 5435957257) (lf 5435957257)) (lf 12544200349672429617172) (lf 3359067) (lf 8412616117599299239990)) (node (node (lf 14966595743) (lf 104460584534078) (lf 14966595743) (lf 14966595743)) (lf 17114587355) (lf 12214255627) (lf 9371927886321861476428)) (node (lf 9076653869361651925158) (lf 811059) (lf 7113900056) (lf 137998105182220))) (node (node (node (lf 2483101701) (lf 138000118644778) (lf 2483101701) (lf 2483101701)) (lf 14497161352) (lf 3227927) (lf 126458870415456)) (node (node (lf 10256524826167014998022) (lf 882780300735184904) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 135254830153878) (lf 3391851) (lf 1026930672914726970)) (node (lf 2617548835) (lf 6913040483) (lf 9328607276) (lf 8412724223781565628506)) (node (lf 11732412989545260630046) (lf 1728691) (lf 1035944469373550616) (lf 1103472078725873686))) (node (node (node (lf 1122439) (lf 138001460822078) (lf 1122439) (lf 1122439)) (lf 13758922892) (lf 3375413) (lf 119852807700524)) (node (node (lf 1269787) (lf 720657311219318804) (lf 1269787) (lf 1269787)) (lf 16711950553) (lf 3219847) (lf 1117015860944044090)) (node (lf 100066766635142) (lf 134155788370084) (lf 1008926169741606923) (lf 1103463281693196296)) (node (lf 15235375299) (lf 17114783975) (lf 868396) (lf 1130507970409906202))) (node (node (node (lf 1663115) (lf 138003608305758) (lf 1663115) (lf 1663115)) (lf 12396644407632502259728) (lf 3162439) (lf 1008926169741606956)) (node (node (lf 10335977612) (lf 82468741365782) (lf 10335977612) (lf 10335977612)) (lf 6510321755) (lf 9060171800) (lf 8412697192288196706376)) (node (lf 3959873587) (lf 7315742797) (lf 13422362648) (lf 137997836664840)) (node (lf 125908377247941) (lf 1040507) (lf 15301640250) (lf 1130525562998865952)))) (node (node (node (node (lf 1138823) (lf 137999850012710) (lf 1138823) (lf 1138823)) (lf 57729259986953) (lf 3514795) (lf 125358553464916)) (node (node (lf 1812111379) (lf 747672309632122888) (lf 1812111379) (lf 1812111379)) (lf 1098997070630109332) (lf 3211615) (lf 8265096208204882935862)) (node (node (lf 12819095703) (lf 6979977286) (lf 12819095703) (lf 12819095703)) (lf 9371954918371161129118) (lf 13422878792) (lf 1026932872340865100)) (node (lf 16711622839) (lf 2056437) (lf 1026920777309929496) (lf 1130491477332590612))) (node (node (node (lf 13221568645) (lf 138002266783818) (lf 13221568645) (lf 13221568645)) (lf 58829979607107) (lf 3195163) (lf 126459138850916)) (node (node (lf 12282224791) (lf 74773770584072) (lf 12282224791) (lf 12282224791)) (lf 66526963769429) (lf 3285391) (lf 981896874993221690)) (node (lf 12013838499) (lf 15369789635) (lf 116553870163979) (lf 1026940568922259546)) (node (lf 140200551833759) (lf 2007253) (lf 125351439925272) (lf 1130507970141470742))) (node (node (node (lf 79791760533807327459983364) (lf 1130525565414785092) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6376005711) (lf 3522869) (lf 1008916274136809516)) (node (node (lf 10404368998033136959498) (lf 855765300040679444) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1794139) (lf 3441021) (lf 8043699260418551283784)) (node (lf 58827831877675) (lf 57731273252903) (lf 1117012562409111563) (lf 1130488177992351752)) (node (lf 55531042054213) (lf 16577781943) (lf 109963377180726) (lf 137999044706330))) (node (node (node (lf 112159649513604) (lf 666607517010395144) (lf 112159649513604) (lf 112159649513604)) (lf 14698586323) (lf 3342663) (lf 1117015860944044076)) (node (node (lf 2214846487) (lf 999881587628425238) (lf 2214846487) (lf 2214846487)) (lf 6510321741) (lf 116557292929048) (lf 8412724213885960978504)) (node (lf 20669939732) (lf 7315497005) (lf 15033171992) (lf 1103500665089097736)) (node (lf 7822338331541218279556) (lf 2089211) (lf 17046683706) (lf 1103475378200330276)))) (node (node (node (node (lf 1204363) (lf 138001058709546) (lf 1204363) (lf 1204363)) (lf 48933703852041) (lf 3326217) (lf 139652204838996)) (node (node (lf 10403111059) (lf 101164197134344) (lf 10403111059) (lf 10403111059)) (lf 14564352151) (lf 3408225) (lf 8412724203990356328502)) (node (lf 1318945) (lf 53332287299617) (lf 15033491552) (lf 8412724220483030745172)) (node (lf 11585104751532957909034) (lf 2056439) (lf 119852807700504) (lf 137998641971220))) (node (node (node (lf 11074183301) (lf 16443179112) (lf 11074183301) (lf 11074183301)) (lf 981896882577490058) (lf 3178785) (lf 15435907174)) (node (node (lf 48929945346069) (lf 101164465569804) (lf 48929945346069) (lf 48929945346069)) (lf 66526963769417) (lf 3375481) (lf 1008922871206674490)) (node (lf 1351717) (lf 1876069) (lf 123154631229498) (lf 9371972933313251541088)) (node (lf 1564833) (lf 8121147447) (lf 475180) (lf 1130525562327777302))) (node (node (node (lf 13422895238) (lf 16442523718) (lf 13422895238) (lf 13422895238)) (lf 14966972619) (lf 3391803) (lf 1117002666804314156)) (node (node (lf 14698111123) (lf 81370840432660) (lf 14698111123) (lf 14698111123)) (lf 104576584825608357357961290) (lf 3359103) (lf 9371864833728054919240)) (node (lf 11476942986) (lf 66527500755017) (lf 1144039658134208523) (lf 1130493675550572552)) (node (lf 117111747289283) (lf 1693419988264484952) (lf 125356540198966) (lf 1103472079396962336))) (node (node (node (lf 1302663) (lf 828744803935240200) (lf 1302663) (lf 1302663)) (lf 1728707) (lf 3178833) (lf 1144039658134208556)) (node (node (lf 4228112411) (lf 91264834388006) (lf 4228112411) (lf 4228112411)) (lf 12913153249393756454942) (lf 123151744958475) (lf 9371972920119112007752)) (node (lf 34638307581975) (lf 17114652879) (lf 16643981336) (lf 137997836943368)) (node (lf 12027628456416746422278) (lf 2048244) (lf 123158724870216) (lf 134701180829732))))) (node (node (node (node (node (lf 548899) (lf 134701181108260) (lf 548899) (lf 548899)) (lf 44535120453701) (lf 3187075) (lf 116561923440716)) (node (node (lf 2214731789) (lf 675614717875765256) (lf 2214731789) (lf 2214731789)) (lf 51132995510293) (lf 3424597) (lf 7822320307239519846454)) (node (node (lf 10805829787) (lf 12348883014) (lf 10805829787) (lf 10805829787)) (lf 140202833862863) (lf 360459) (lf 9371900864724097204300)) (node (lf 101717107859607) (lf 974899) (lf 123151745122328) (lf 138001058463756))) (node (node (node (lf 7158066364012550996100) (lf 138000118448170) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 14497161412) (lf 3260687) (lf 136354072559706)) (node (node (lf 116558232961156) (lf 8191210127429340741640) (lf 116558232961156) (lf 116558232961156)) (lf 122060287918230) (lf 3424613) (lf 1144014369366818870)) (node (lf 15100813471) (lf 15101313184) (lf 1138794) (lf 9371972926716181774420)) (node (lf 69823216705591) (lf 2056371) (lf 1026930672914726936) (lf 1130488178931875862))) (node (node (node (lf 188423) (lf 1130522266477199422) (lf 188423) (lf 188423)) (lf 112713566560397) (lf 3260711) (lf 900819985864507436)) (node (node (lf 48929945329673) (lf 828750302298767380) (lf 48929945329673) (lf 48929945329673)) (lf 14564368585) (lf 3506553) (lf 119853881704506)) (node (lf 10846928735012479320070) (lf 13134568226422339960868) (lf 981901273039798283) (lf 1117018059967381604)) (node (lf 13624713411) (lf 16712130791) (lf 15033172012) (lf 1130496975293464602))) (node (node (node (lf 1155211) (lf 138003608223824) (lf 1155211) (lf 1155211)) (lf 53331750363153) (lf 3309887) (lf 1008922871206674476)) (node (node (lf 10805747853) (lf 8191102048734865047574) (lf 10805747853) (lf 10805747853)) (lf 1126021967331868826) (lf 100064618266635) (lf 9150539933640156676168)) (node (lf 1466419) (lf 109412288167125515646877738) (lf 360472) (lf 1130507969201946632)) (node (lf 125908377215173) (lf 136905708437720) (lf 14227767354) (lf 137999447277600)))) (node (node (node (node (lf 1204357) (lf 1130507971215212582) (lf 1204357) (lf 1204357)) (lf 57729796874311) (lf 3285391) (lf 139651667968076)) (node (node (lf 5436088337) (lf 7969714090555602108424) (lf 5436088337) (lf 5436088337)) (lf 119311307530437) (lf 3391835) (lf 9150485880549023481910)) (node (node (lf 10671579287) (lf 972885277557702724) (lf 10671579287) (lf 10671579287)) (lf 14967070879) (lf 475143) (lf 8412724216084984234060)) (node (lf 9076653869361651925142) (lf 679987) (lf 136347495268376) (lf 1130525561656688652))) (node (node (node (lf 9463472261) (lf 138001461477438) (lf 9463472261) (lf 9463472261)) (lf 118760746287240) (lf 3277079) (lf 15033253984)) (node (node (lf 10256632915856673923078) (lf 74772159971336) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 135254830104726) (lf 3441003) (lf 109958276907066)) (node (lf 2886000675) (lf 7181475939) (lf 136348770959404) (lf 8486511200076538052698)) (node (lf 12819292319) (lf 9224480056518695862450) (lf 1026943867054456856) (lf 1130496975025029142))) (node (node (node (lf 1237127) (lf 134703328313412) (lf 1237127) (lf 1237127)) (lf 1695823) (lf 3391797) (lf 7114014764)) (node (node (lf 50031738740763) (lf 8191102047635353419796) (lf 50031738740763) (lf 50031738740763)) (lf 16711885001) (lf 3375485) (lf 136347495776314)) (node (lf 126455045701766) (lf 1099004218327990436) (lf 1008926172627337306) (lf 1130484879457419272)) (node (lf 1613893) (lf 2089207) (lf 16643981356) (lf 1130511268944838682))) (node (node (node (lf 1155085) (lf 630578719320277000) (lf 1155085) (lf 1155085)) (lf 1728595) (lf 3211591) (lf 119853881704492)) (node (node (lf 10738630796) (lf 999881586957139990) (lf 10738630796) (lf 10738630796)) (lf 6241869909) (lf 3892510731) (lf 8486484168583169130568)) (node (lf 12282388643) (lf 7315742765) (lf 13690830872) (lf 1130514566271811592)) (node (lf 117111747289221) (lf 1007723) (lf 15435874362) (lf 134700912672800)))) (node (node (node (node (lf 1204359) (lf 1130525563401519142) (lf 1204359) (lf 1204359)) (lf 57729796874309) (lf 3178761) (lf 126458065109076)) (node (node (lf 1812127763) (lf 747672310303211528) (lf 1812127763) (lf 1812127763)) (lf 9002984002601856041108) (lf 3277151) (lf 8412670160794827784246)) (node (node (lf 14966579351) (lf 118754235842630) (lf 14966579351) (lf 14966579351)) (lf 1843297) (lf 13422911560) (lf 9150611993433217990732)) (node (lf 16644513974) (lf 2007267) (lf 1035927976698888216) (lf 1103472078591655956))) (node (node (node (lf 10000375941) (lf 16845832272) (lf 10000375941) (lf 10000375941)) (lf 99739700883462732043010058) (lf 3244315) (lf 15301689444)) (node (node (lf 819742003734659206) (lf 972852292208951304) (lf 819742003734659206) (lf 819742003734659206)) (lf 53332287332377) (lf 3482023) (lf 1008918473160097850)) (node (lf 15235063971) (lf 15369789603) (lf 119852807700491) (lf 8486529217773582450784)) (node (lf 139650796011678) (lf 2023543) (lf 1144039658134208536) (lf 137998776188950))) (node (node (node (lf 9740205138888510980100) (lf 138002265882694) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 5302214727) (lf 3408183) (lf 1026930672914726956)) (node (node (lf 10404369013426501148682) (lf 81369229738004) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 52233044189211) (lf 3473789) (lf 8265060189303468556360)) (node (lf 58827831894059) (lf 135255434215590) (lf 1144034161448697946) (lf 1103469878763061256)) (node (lf 55531042086981) (lf 2023607) (lf 112162400469046) (lf 1130525562596212762))) (node (node (node (lf 81605370723245044590002182) (lf 7969660047360073564168) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 14295916739) (lf 3457353) (lf 1144037459110920236)) (node (node (lf 4228128799) (lf 87966299504672) (lf 4228128799) (lf 4228128799)) (lf 6241820749) (lf 119855827861528) (lf 8486529204579442917448)) (node (lf 169328146415636) (lf 2089191) (lf 15301640216) (lf 1130522262853320712)) (node (lf 8412634141899923931268) (lf 2056411) (lf 112163608428616) (lf 134702523777060)))) (node (node (node (node (lf 1597579) (lf 1130507971483648042) (lf 1597579) (lf 1597579)) (lf 57729796874249) (lf 3244301) (lf 123159932829786)) (node (node (lf 1220629) (lf 101164197216264) (lf 1220629) (lf 1220629)) (lf 16577716441) (lf 3440993) (lf 8486511180285328752694)) (node (lf 53328528744465) (lf 12986944728738600517712) (lf 15033171979) (lf 8486511196778003169364)) (node (lf 11585104751532957909018) (lf 2023651) (lf 123151745237016) (lf 1130514567077117972))) (node (node (node (lf 13221666949) (lf 1130511271360757822) (lf 13221666949) (lf 13221666949)) (lf 981897982089117834) (lf 3244321) (lf 136354877866086)) (node (node (lf 18143619768329) (lf 101164465848332) (lf 18143619768329) (lf 18143619768329)) (lf 53332287234073) (lf 3408249) (lf 1026937269984591930)) (node (lf 6778363941) (lf 57731139018789) (lf 136347495383051) (lf 1035951066711900256)) (node (lf 1515681) (lf 8523800679) (lf 13422362668) (lf 134700241584150))) (node (node (node (lf 106507) (lf 16845176902) (lf 106507) (lf 106507)) (lf 1695947) (lf 3440955) (lf 1144024264971190316)) (node (node (lf 981871590588432522) (lf 999880488116797460) (lf 981871590588432522) (lf 981871590588432522)) (lf 104576584825608357357961242) (lf 3383707) (lf 8043735289215570313288)) (node (lf 59926403964965) (lf 66527500738633) (lf 136347495776267) (lf 1130494775062216712)) (node (lf 125907840311491) (lf 206716307161192) (lf 12214681654) (lf 1130496975696117792))) (node (node (node (lf 1695879) (lf 675614715594063880) (lf 1695879) (lf 1695879)) (lf 1728659) (lf 3244369) (lf 1144040757645852716)) (node (node (lf 6375596059) (lf 91266445000742) (lf 6375596059) (lf 6375596059)) (lf 15101321435) (lf 125353386082328) (lf 1035937872572366920)) (node (lf 11437512784544503578646) (lf 17047535822) (lf 17046683672) (lf 1130484879725854732)) (node (lf 98531217785703672605851654) (lf 1720444884832141406) (lf 125357748158536) (lf 1130514568150859812))))))
set_option maxRecDepth 524288 in
private def p15225 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x25c100846d08de132c266847d086a09ac120823b08711e4e0dc810b0fc510ae3c9884902161fb2000c21501020fd41bf835301e201143d982f9023225f405f8097000225040ff4001800210aa3d9c7b3109226960dc883a8f67085404083f506fe0d4c0788045134a04543d9893f812e24fa4d2c08100f20fdc422831b04da11fc25d847103fe070c0e289a48f670474312811b03721eca49fc045017e02b449f820082b3058c0cc8005000e036411a81588c8b02fc32249ad873a0e94084810d055d269e022840693431034100449d817e12724bec849022e1ed24bcc31b043e09b24b0c08112ab0fd43ca47a7842209b23cac37f07460e741ab4793821a04643f244398872210a3c8c09701591dfe0cc81ac8c8b025c0308644885718943e68097017e022c078804500aa10ac20b464581a610de4bc84368c4b044c0a2839d074a0aba30cc08b011a1faa2efc31b04d9149e25a84648a4b0fd44d0443b81fa018421d44998326065a233c06702b510ee0d680d308ce126421d44e5807204cc0a0440b80ee102c06942ad80ee09b41568420898301ac09c4121817e048224fc19901a5127604b80aa891f041c4b080170042051403483a7073a06f40c9808306f2053a227c4d3089d1176269845c8243011404580f5024202ac21fc97d087d01be4b0809b01de01bc0a2877f0f2203143d5445b809a25fa09cc13902b9115e1ef841587f612fc26984d0880700bc07743eb80fa25fa190c27105760bbc20a42df87720f7a0bfc4d3091d0306060845702fe1f340dd87ca82ff115c0bf80c1023a0fdc31283f50c8a149429383eb020e037c007809b025215ec317805905f60bb416f8321018602f43a742df85f6127425084d30946123c27282df070a100a22bc17f0152030408e85f107ee18941fa8645074e0e740d181a70bbe063c0ca857b0c860ee4094862f05f60bb41608321093e0f821cac4c3098106163e681450f6905fe4d681bf018317c41fa864502fe068c0d385df03820654321857b077205ac0c280c1072a05d422a846b09920f8415882c1065218ba1cac57b0a4a0e541d2809f0142031430c829901d203bc01d814500b21d4a060c57b0182254c4aa41858be20fd4322817f034e177c0d181c102d6065432183b907ee18943e181450f56115c3ca8175013611544b0846b022613243f683e105f60ac40c244578af60e541d2809f014202ec30c8759053200d422b417f934e05fc3e18145132625dc3d58795001e115e292857b00b202ec3ac417f82fe15ea0c2c3250c5d05fe22d89a70a4a26b43c980c502fe06143d3875312ee003c02c417f8be20fd432283eb0bbe05b41e0817f08ae134c22e819e8f2726bc08a8145030a02dc04c8792935f1e9c4c98790935b1ecc4d5c1450f951216269848492ab02e40ba445b8be2255422d84df089a15ec05c89a982d605d24d3c7cd0fca05143da85250af602fc05c876712fe1e6a060c1950c8615ec1dc80c107c125562f883eb12a9269611f8842934705ac0b949a1822206da4cfc359124d05160878144933b00a4015878901ca1e6a4cdc16d034e067a3bfc0bf01761e54071877e92ab05ac0cf44dd89be13744aa493192621d524ccc2610629265e0e28008932b0fd408a8185036d264e04d89769323013c08a8185016d03ee07d87a701e61eaa20cc4bb0831263e02380ac92e7011c4b9498d89be116a4c5c081036d26260b9895307bd03ee07a80fb0f8525ae018805a889f113c0b9492987220fec49484b888eb00ec03a4411805e00c4076440d88ea01dc2088428880f01dc2108425080e103420b847112d6015a4c3c07703fe109425d8470930b01240258810930707141014981804205720a2c069028925fe018805892f725ec03b497d897610b24bdc42d097610924b9c077084a103421680b092d700040ff447b80c2018c3e3444392e6110a215c407085602b221cc2db01a9103e03b8425081a11c40fe440b886a1334211400381aa10d421c840b081e108c23d8077000608da21ec083049e048403b896b087925a61d3839d009e01440c8896892f3103421680ac92ef04444b04975813202da4b9c4cb082d25c6035815a92db00bc02c44ad89a612b20a2c3f712d9050e0a18011028925be097814692db027406f496b899610824b4c3f500fa06da4b3c291014d25961dc840112460f724b1c013004a0502267c4cf07f525861fb895f80d2037a4aec3a5073a0aaa4adc3b503c60a4a20ac28b09120f8420a84c692b30ed41fe495787760d741ee4955877225224a3c94708b5254e25f895189a6113a4a7c3d707cd253609a802692970f04201494987da100a228c175026f0fec09b8450890f130c243448d89be12324a3c4df09790f9e1d883e688b304a41944413882611640bf4945898611424a1c3a3072e0ff224fc4c10986127a1a5c3b30695016e026805a928302b449fc473127b12d4217493b87f6129c09bc4c309a904d609a8137075d24e6036877904ba08fa49bc3c907cd24d613080829267013402c4225844a016a1d0c46d055b132c23e42a7855a0e8415349318ede0b6c3bc492f877a0b041f0492d874a0e641fe492b85ba0fec246892989be133a493c3df068612fc252c4d3094924961f882f104660b8a16fc2ed05bd248e25e892189be137248fc3bd07c1247613b8279004d) (q (ReplayFast.packedGroup 6 0x2112134c3f7047f01b411f4201840211b4265847d04d901c601481c5048a01c420f84bb08e209a20e1c1c3010a02343c680670002127c4aa861980a2020a29ec78d08ce209a24fc2610029070e00a800103860974067c06d07ee033a0e1c1c30c32215c0e186190c49070e24f81c302c6018407e804500ee1084265847d002a09841fb83f500020c5418b885904da087c42f448181fa0184240449f8386058c03080fd008a01dc21084cb08fa005400083f707ea127c130831510c20c5c3d3449f8386058c03080fd008a01dc21284bb08e2108c266844b086a00540ac804507ea098424f4269808a1b220e1c0150a7a070c23f882304a6209a0e1c47f07ee0fd4000825d062a0c5c036823f038e070c11d8241104620843c7820b08da132c23e8269104d1e3e02288270d9308440fe453d802a03f4030800107ee0fd41308315062e127426088230c8a14f4416846d042a132c23e826d104d191630c88570c4b094442c461984ae094c430453d87ea098402281ab038a127e101835306fd12761fa82610f29120604b843782fa25ca215c845085306e441b43a18116023442281bd0fd504e60dc8830823706fc41a401587ee005408d806d04be08ec11f885b0482070c0e388550416219c129808d07ea0dfc1a9826b0742106208dc01510ce046c4b88829027203f40798437109104e61fa837f06a600544318001085221240db813910b6101e1288045038a101a214c3f506fe0d4c128808d00c201140b180770846109426684bb086a112c238815910b610660228407842207fa08dc01510c6219c08d8849002a269209cc17b10c609440468061008a11c423984bb096a1094217807702c2205c0de818b0fda1274214411b802a216c108807b04a20234030804501fa046c414816300ee1084265847d04d60904121824510aa11d43c7411b808a04e40ae88170266059408d8804805b132c23e826a802b00041fb8407002a01b40674015880e005401682db0002210c43081bd08160c9c3f4831b0a79102e04181b912d1101e01682db073a0e9412f8481055d00b600083f7005a0346036825f019f10ac11f402d805a058c06882db01fe005403080450852218404b808d04aa102a016c2db01fe01841fb802d019e01b412f801b047d034602780150002033c0b1840701a1034e12a804504220802068c06105b6218404680ff008a095403b8425097611c421184cd086a215c10880d3000a07f2067c2db01fe0184016847f0832208a016c86104aa06ac42b4015819e034430c80150f7a00041fa802d109206dc0bd8121086f1fb40dd883a8857006c0414015802a01b41fb825f047e006c24f4015802a0b6c30c80d100020fd42148843036e05ec09087e9037620d200ac2db07ee066421b8019002a006c03f815d0855186606880cf0c3200b44248995107500b60308199105201ac09c847f02ba205c431812b02660594402802d10ce0114046825100ee108c2668409132e216a30cc04f086e0b6c240806d04be013c24fc001010512064218995106910de16d8199086e208c42b847f80d6057401283f704be08fa21bc199019e106612d82db00c2000420381ab808a2094430806b027202340d5440780da097c04141ab82ba0844409813302ca1ffc08dc077005a109420c8056800326b430c862500021f44000862512c2130423d80f1008a06ac08d81090216043423f843900ee108c266843501aa101c06a80d7012e06643da44298f7a0b6c3dc41ab8c4a2584260847b0102000408d810b08fe03c4022810d087201dc21084cb08fa01e41fb885f10b6216410f82db04d606ac42b411b8236045c08c80010c4a2584260847b01e201143f387b70852025c05f843688ff11fc0b1884088ff130441144298f6e208c4208097093d046e2148625023606e400088308853258400084390982208c312847b01e2011408a884102c601dc21084cb08fa10a221cc85b04aa2162214c00110b61f9c42f897910b1101e04b87ae8357090411d40ad817602b20d2c15102f606b2058c17b029900064b084c10c4a03c4022800104b6094c43388270faa043408c81170fd621143dd81990c89000604083f506fe0d4c4b08625098211ec0788079008a0fdc00080b1105a21ac0b1821100ee10a4212826b09760904238823b03fe071443240b1800202041fa837f06a618944b084c108f603c403c8045042a10a421c8407040211ec078808100f20fdc1fa847108e612ec25a8425085e01dc0b187df0f8e209c084826b0f5e090404b823b016220940d581a505b61b22203c045010203c44b084c10c4a11ec1fa837f06a6000410a847f021a101c414447f8872011404080f112c21304312847b07ea0dfc1a98001042a1f7c203c163080d10e6022808101e22584260862508f60fd41bf83530002085421c847f08e211cc25d84b5084a10bc03b81630f8e20a408b87af017e1e4223fc045040110e60228079010203c44b084c10c4a11ec1fa837f06a6000410a84290bbe209c0b189a688530fdc23f8481097611a4238842903fe01dc0e181c502c610ae11f8824855b0c6c15640018c4a00043e681b90f95000604083f506fe0d4c0788001109a21ac085811504221fc449f87c0800302041fa837f06a618944b084c108f603c403c804507ee0854000842b0f261f9442281090f6a) (ReplayFast.packedGroup 6 0x41fb800902720024003800500e200544aa407187ee01a4033806d0f02092c0d487d2802b000430c4009800a0e741d2826100e2002400a87d480e3001413080fb049e01fc03d808d000201141fb82030fa2018c0b1814501be01dc3db8091013610943ce84bb017610b4055840902fa2042004c00504c2097c1ce83a500121f4c00ac145055d002600484c1000a098407d824f00fe01ec0468001008a0fdc038814501be0084048809b029e0d4c203801508e6058c25a87af0f3210bc056407180121304002826101f6093c03d808d0f8e058c06c8241048609143e784750f010026002826101f6097c127807b011a00041fb8009102610343e9816500c6105a004c00504c203ec127807b00020fdc00480df004205740388163040305944044071838a0194108808d008a103a004c00504c203ec127808d0f8a059400a83550fb5001e046800500020fdc00387cd108a01a406f8017010600140c287cd07ee01a400080df01361e6c05d899d01820114127825f108601c44204007811a001400083f70012001c09cc7d501a701a406f80170105001e0468009000a000400380d30fa201a430c40d3811a00244aa400787ea0234004837f06a6001c0b18063000a01141fb82530422080407d80770272108421284cb097611f423880d304d61f5c431824100d208ea046c0050116021404687eb0f1a038c3ea4009800a098407d825f049e01fc03d800702c6018c000804507ee01dc21284bb085a002420482350faa051406f87bb0122026c05687a088130014000804507ee1f440a280df0f6e0084048809b0f3a02ec058c0b1015508d60028001008a0fdc09c87d3028a037c3dc8091013602b43cf4009800e018c0b1800504c203ec127804500ee108c266840904be01ec0048429102a107c430400980c600140608001008a0fdc3e8881110ae037c09782350122026c004802b0f3910a6002826101f6097c127807b00020fdc09c87d31026105e0a280df0f72024421b4007800a000421484170982209c3e3800700d2186400287c7028a1ebc1fb80690002037c04d8799017600ac060804504be10341018071846a0156108807100a9105e4aa8429000a01ec12f8261082e080c20680fb02ca107a214c085011a14f220fc065049e011403b8425097611c409c849f1305080e002800107ee1f441018822882f001400083f70f8a080c404440d800a00041fb87d3104a080e4c080de82730014060823301b103ee08081050f7a05143eb40d980ca0844022802d80ee00b42104015808a01942068406800b0054002808b04050056002808d010a00541fb88450a7a033e0cc85e880e3105c265846d03f900160008005000e2164003824f04ae033c4304007849e094c12880cf10ad00160038001000a01c407e841f01f501c6002842900e1035e130886680e3001400384c1002a0114030884501ae209a002c00700a2018400080d9000a03f407d81bd0106019c03688410f1201c44214005800a068c09c800501b2146c0dc82011075146e002800700020fd40db818b073a0e9417c82ae800b001406c80070982014400a800107ee210441181990a72020a100c211000201141fb83f5062a0c5c100446783320c6c3ef400581b2001c028801500020fdc002808300ce01b43c4824b108606a61228542800b001c06c83f506fe0d4c028801500c2000402283f7010601b429c8557000a06a403b40d9874a0364003800107ea06dc0c5839d0857098415740d9800e130400a8061008a098407f80d91082208c06bc19902c601dc21184cd086a035a07fc0fd01fe212206cc061008a036403b842b08ce058c4174467800e1304215881c8357047418d832703550366215825f04220364417442b84c2001c028839d074a0de40a88187055d10663f281630fbd06ae1fb83f50d861ccc39881570352207a002c425097611c421184cd086a101c20c80051085001e21580070356000400a83f70a36102a101c1b9037a1f8a003c1ab037220dc0d581bd04c2080c0dc80071061080e07f80f30fd9001e0d581b9101a09840d581b9000e20ea0adc16112dd001e0d5825f00f606e4030800702c2056c41a81c50406101a0adc35502b620b2101c1b9002a018423784cd08f208dc122881d08ce1e1a003c21100020fd40db817b008a01dc2108425099612ec23e8471088a080c20c80070291080e0de83550bbe1fc20d5c1ab108a10ac4aa80fd03560184022825f10c2205442c81c502ca01dc21284bb08e2080c24fc35510d510ae1278954835706ac4aa41c380da08ea0d5c26112aa06ac42081ab008a00540e143a18332035a0e1c0fd049e01ec030825f10ae20440b280770846133421a844b08f2070c11b815902b6208a0e1c07b0482090c122885108ea1e2a0d5c9550356212440780ff04a60054030804504be210c0e281c3080e0d5442641c388de11c426684bb08f2109411b8077048a05843c48467103d06ae12f80fd00f608441298061008a036403b816302ca056c40440d9808a108c21284cd097610d4238800503f9035607e806101220352002c0fd002a018400281c501b206640d5401583860e840e18015027304e442040158386005421540fb819a0fd407980fb0fca062c0db401580020fdc00a83f5093e0c5418b80450422080612983f506fe0d4c100441f837a))) (q (q (ReplayFast.packedGroup 6 0x56a03ac06700e906361d9834c829b01440a6418b80da08e20c2c06d0479053e028814e82a301440a8418387ea10120aec3b5052905661fb82e682af0fdc174415387ee0b9205bc04f016d0176026805c82930ecc1a8414587660d3a09cc3b5053504be1da829682570ed4149411f876a0a6208dc3b107d1040e1fb82ea800f08c400340ff80d6057207ec0010ef103ee000877681ef00043b940df80021dba06cc0010ed9035e000876881ab00043b040d380021d7a067c0010eb902c60008758815b00043a740ab80021d52048c0010ecd0226000877c80ef013c4ba406f859e24da02cc02f1265001e00283a7073a001c0a280ac800f0024003800512d201ba004c071000f06e4002c00700a2001403483f70012041c06f8021091e0532004c00700b200043b380770011016602c80770012001a043c02303f50166003800500021dbc000875901ee0194260805100d20fdc1fa809106a60dfc0a780810042037a003c005000e0fdc034810701be003c00b81bf00b201c60008764800f001c00080710ecd01de0188402800f00140038071809a01644b6803101dd001e0a2806900021d7c3b787590ea6059407b817d00ca01240008773011a094403b8425097611140038149025604bc0ae8760800f00043be83550ed9001600387d3000a13043e881c504ae1f343e3816300021d5423d87d50fb6083c04380710f85021e02583f501ee023c03b8421084a132c25d847d08e207fc1a9837f04c2177c3eb4007800a001c00c8071837e01441d3839d00120044006814d029e063c1bc81090105006600081bf0ec900260288058800f0064002805100020fd4130837f06a6001c3b388430fca01c442280ab1082213402581c5041e07fc23684cb08fa09b4135831d0486211c004883e800f00141fa801904c20dfc1a984c108f603f4003882510c2035442b886502c6012c129820f1341002601a8224800f001405884c108f60fd400c826106fe0d4c07e809100a200240cc850f000e25b404387eb01121e0a043c08f010e1e32058c2570c49001e0b180fd00a201dc21384b508ca1dfc0bd80070299002626080510fbe209c322882d1046023c107804b038a07fc23684cb08fa0024135409180021d8404687730eda1df40b1825100960714107898680330014260847b01fe0064421884905b6212412c87e509822114055884103560c6c0258077084e12d424b82fc8033001400c80010ede01440374019800a130400c84c101ae034c05880cf0121035e0b184191052209c16d81aa81a7095c21c40cf80a2033c3f5808712da1e32067c051011e02244b6878281630c9c025882310b621643f38199063614ea048c0ff098211ec1fb809110ce209c16d80ce812301dc21384b508ca109425d8471084613342258435064e13041fb809105b617a4233861e81231304028882910da06640ac81a506a6216c10781fe803300043b0819900310156019893280330c9c00083f712621de43b9875906361b0a002c96112e2001200ac019000f004402c4005800a001c3e6849d01f5001e24e80fe800b00141ce83a5093a0aba002c955000a013c00083a7073a001c3aa81bf031a0052003c261000a046c00381bf1075001e4c2824f00aa013c003847b01221334211846f092a01dc03782db130a093c00087730eda071405882fc81230b6c127804f08f2034c04888451082071411b824512da1e22069c43505b600041d08766800b001c06987d50f86023c002895481a7255402a800708f6093c13080050156035406987ed011e035a06ac861011e1fa2069c199130a0c9c1fb82db01221b0c266846f0b3a047c3f387eb038a02c613381fc8157211404787e4812310d416d83a0811b00043ac808f0ee501be208805880ab013c4aa8825104e0944404804900021d84003847b04c2015403b808912da1e1202ac825104607143e3882905b60944000876108f6108c2668479046e00261218821006a0162003c00702c6058440740078402207a002c98504c2093c23d80770842108c21284270996133425d84b508fa10d42228465000a09840278001000e05ec00480150ea90026027800100121d9c00ac059001e02da004c04f000202dc00780d500b224c2003c98504c2093c02780090efe1f143ea87d7000e1f42004c98504c2093c027880f108a21244208007800204bc0a483550fe2177c3be820500b9001621384b5092e093c41287c7104e20a43ef82db06360bf2000c0b1000e00041fa81b702f606f400a826107ee01a400080df0122051400280090242040c3f640098f5603e43de4005811a001c055800107ea06dc0c584c100aa0fdc06980690002037c048800707ea06dc0bd8005018206f4037800902ae054c2c040d3800e000400280c10f8e055c0a980d30a5a102a069c39d074a10aa02ac0ab01620fdc034800101be0244010800707ea06dc0c5817b0982014402281bd002a01bc004824f00c610f403b80550f5502c600380ab00020fd40db8183000a1f2a056c52503720642055c007000a00041d3839d07ea06dc0dc89ab032101c612b884080ab011421284bb085a02c200ac3f701a500263d781210fbd001e002800107ee023400387cd108a01a406f8017010600140c287cd07ee01a400080df01361e6c05d899d008a093c12f88431082071402a4007800a) (ReplayFast.packedGroup 6 0x140c1f0895707c60edc280835f09ad011e07e804688670ccc0c640e387520e7c155404780be0654026804701c622da023c04d00be08140ca80471156082445c40fd8866017c10284e701fa088410d891300fa065402384f1909e0ff207ec85d01f913b6149850489cf017c10582151222084c10a843300be08140ca8047123510ce02f84df00be235a1a0c2151211017e02684e700be099644e821f120d017e02f8219043a139c102807d032a0ba44ac826485d30ecc1fe426786820f8a132c01b00160b4c0fc890e84c709cc219410187720a4a02fc19500be038e15e82bf0a05017e273804d00a22254027887f04c6099c132888d03762294080817d02ca0ba444480e301c221bc439805f012625ca132c205032a139c02688b105a6013c43f8265116a085c454804710e602e428184f306be07b427f44e7809a083c108877b01fb01f41fe404785220b4a021c04302fa0594273804680fb01fc03e804d07ea0fdc18a80fc89b7113c25f4347827e0dcc1a344d9809a227410788a2893b013443d820f10e50b3e027804d110e083c43f429f809a224c107888c832b143c0ca829f059e13c214fc29f07620144290849d07f90f2e027804d09d9065628782cf09b1046e1e5819502351366287829f009a005c0058515096a1364108820f0592029c26d851889b31364026801700160b240538519014221ca26cc051009e087c47f84d911e1148602685211232087c45945218422083c45d41a5834a05ca28dc4a902e50a7e14f850f87920f9a276c4ed0a1e21c4027804d017221f2287c04f09da013444544ed89da02fc06288c089db231c05d88e0853f0b3c14f850e89bb005c00580a6853f0b2414f84dd09da1452287c2c90792046c16784e90792013c15783a900a20d5c28780170016029c28d8525017602fc465451b809e013444285211121143e287804d002e002c0dd8195014e14cc45988bb0a3614b2299c5250176234c46f88d902fa14b61aa85328a4b013c47a88ef042a1452290c0b910f1146e027804d110a05f4453450f80a2013c02680170016226447380bb014e233a285c21511e513b627480170016146405380a111ae137e10a88dc89bb1454028804d0036002c45788b9112e08241aa88ab0592148426981f889b7028443d44d9832a142c2748017001602fc05d817d0592029c46681bb11a9135e26984fe89ab268c276447788ee26a2269c051096d00be017805a835706ac11c829489a3165c1ac8594868312fc2528340899b0f5c1d744c386e2130a23dc32f06810e161c2838708f50f461e881b10305132e13d82ae8987074c1af834089830ee41ee44bb86660d2a25cc3d7054907ae0ed81eb004d021e0078086896f0ccc1ab43c387860cc449444b58792046a24fc49f12b21202258c175095f090c26483e089570b4409544a9846a114a253c16902e9125e0338069092d128e1e982aa826f04dc4d1446b88d612fa125c06d00ce092a250c32f0685127e03c806d07ea06dc002449b858a0ca224bc12901d512560aa82968903019c00e800d00d21202247c2b7091309c41454481814e03b2239c06d00d211ca23ec23311f511ee145847982ea11de121848a88eb019c03480ea88e709d40ab4471835608d41a0446f87e60712231c3f308c5104e20984e288db01b4034827b02ad11ae4a889a288d307f41444467807601d2232c6150c0e074c2fc446386de0554267898d03391156098814e88970434041444589ba12f2221c04f054d11061978344887f105448f404781ea25ec023443d834e247c4918948881f0bbc050840e88730ec41fe424f849e12ba123c03b048e071c0fa423b82d2090c0b941fd847607f221bc27502b90ffe1b583fe886b09cc162815c886707b408f442f87ae0aba216c1e702710a660d58239053110ae139815c885307b40a244278802109622f8423928a26a2210c2f902b1100603080630801107e09481c08833073c095441783ce0d2a208c337004d051e17d8146881f018403282db04e21244243828a881b0ee41f0440b814a047a204c337066a009a203c27b02b10b6e17782da880b0dec1938127824e020a1c0c1ff07020f82201c41507b910060b581a087ff019403183e887f710541f043e9865e0a6216dc27104d903ce0078140800703cc04b82db00050c2e185827b02a50e9e1818322874309cc0954391826e05da1b4c117016d0d9e17681a886cb0b1c1b1c27312b50d4e0b5819c86a300940fb420188360804091434f887e263a0cdc19b12510d36221815a834b06942264077822a01da18ec1e506950bae49d83448393072c0e483ae8007019400142e982ca1202173c3f313350b9601e814085c70fb44b242e187da252a16ec3f71271015e022805680a70114029429b87de0da214cc3ef06cd0a5e1f78364852b0fbc1b1414787e20b82057c3f105b901260248146808f011c057429387da0ffa0cec3f3033909b61f882e283430fcc0d0419f87e6067a135c3ed080101be1d8806e84af013c4bf4251898610ca127c4c3094d071626981c4848b11ac231424388d6115211ec4a3094108ee2518488847312dc2584237896e11da11ac4b70951069626f81a4844b11a4255420388d2126a100c4b5088107fe26d83fa83fb13641fd41c589a20fea0d5c4d707f506a626a83fa834b12e41c8415b8092)) (q (ReplayFast.packedGroup 6 0x51a276c1eb069509761f683ef0e95062e12e818a871302840a34201857608021c3c6d305ea1b821c0c381048605cc1c4838707f508de179823689c70ee41de83bb0d49042e08580e880cf01a403380ec870313241c044cf85ea0bb4349448d899e123449244df85ea072226ec2c1057a16a226dc4db06da0dbc33244db8d020dd438c44d9826a05021e5c3f10795135e199814480570f3401544d587720ef435344d385be113e49384bf071a113a263c3870a35131617a82ed0e1507fe1b981fe89830bd41768708893b04fc2e3448f832e07020ffc13f03fd11fe09f85ce888b1a74176869a888704fc2e24441838e07de01f81f682f305e407a443d92420b82218c71b05e21c1a20dc25f0385106609f861488230dcc0e2440b927611ea1f4c2ef05ee1c321dfc3bb07f50a4e1df8292879709c423443c585de0bcc3994201814208021dbc2b10aad0e8609f832d0776267a0f8c149031a07c42084179895205e21a7c13f069e247a143c3e1097e12944a880f5050e05e2146c3bb05190e6609f823b82d205ca106c36b041907360128013039907fe11d81fe871f0e3c1b983710cc50e3e33c83750e2908361b7836d0cc107360e681c704190e1615a8201870a0802146c35907bd08461b6821083fb07f4146435d844e00d4116435384be0dfa1a7c16909b50d061f7832f06d606aa192c35d0c690c8619086f5058616ba190c2bd0582169a18fc1ef08150c6e15884188633038419242fd8046004c05342dd81420c82167c36b07d10b361de83de853f0f4c1524299928e0d4a147c9a912a60b7a10cc21909c508061f084bf12a21214100421587da0852145c4bf07bd09d625f83e284230cc41084265816e0aba131c27f075d096e13f80b3085d08f61c983fc846f0ad41464223888a0f82110c525123d08760f2822884330e5416f4215838a12fc16f421187de0a62105c3ed038a12fc260420985660ad437d4203878a060a0fcc3ef06d607e2100c38f051507e6197829883930fb41dc83fa832b10541f1417d878210f20a3c2ef091d04b6176814681eb0dac220400180020b72058c06100ca1f4c031847f0f8d024e16383a080ff0b44191405f82520c9a029c131029901260eb81d50bed011e09681650091010e13a815880570ebc0e4801b8676009a005c00b0036013c02682cf1101006e023800b009e0844285400b808e006c1058211042a002c488401b808e002c0268208802f0bbc1388288801708740058017040a13741fe4017809a01fc058400b80be073c0be82b1002e024c04f8205017203d4100831700160b4c28184d7098a263c11b893d0836006c13184ff06be088c015808b00a5006e1008017017205f4158800b09ae131c11e84c5046e140c18b820505a60a3c02f81cf008e014402784f305ea0c7c17c825b04ca0abc10c83d7079e14041ae822300862402005c201002e02e410281cf02fa0ac410e804f0036002c1f2819505f20c641648265055e07e427a818d04de0a242458243027a1352100c017017205f427d82cd002e02e427d820501ea073c0be82b10126011c00d800b0a0608840fc84f5131e10c4101831b053e0f8412d82fd097e0bbc138820086370edc1dd84d30a010a7e0be80170172140c11084f5039e0ac41f084bf097a121449084ed009e0f3c18182af099609bc27b82ef0511088610f801682470a4c49183e080bf005c11080b900be023c07a81228443011c10e820509ba088403f83fc8443084414f421f813e10d210dc39907260aba106c1410289048e09180f501260d3a100c485051105f61068046824304a41e54047808e0484483821f120904860df8121008e23dc10f88f88243011c04580170056013c10d805f024223a407a8200824306e4090405f862e017a090c0470436087c110801702fa024c090422180a223fa0bec04f11e10486090817d1219086e023801700a2013c48288fd11da024c0dc82210241017e18d805e808f01343b580d907f9005e00b8047009a082445488af042e22d2104c2090a65086602883d306ad08261078208808f0d0410d8219008e2452100c0bf04010d060238001002e13c2171c4c507c5011e00b820b042208544884043811602fc281804305c6141200bc047002e002c4b384430682137c026887488870d040268211041e21ea1a0c04d093a14ec0234265809e0ea41cf82ae843b013410e82650682227a132c21d0422136210ec905009a0992023c04705f2110a109c3df02eb254c0ba407f80fe006c13481bb00090836026820d042614b2023c205008e1484000821d0416084c29e83fc84030804029453d89ba214a10ec047043a1486023853d0b0201342904581809a083629e820d0eea0ff2106c53d041a01343b883fc8aaf0f141f3453d809e257226ec01b00160ed41d981f88913005c00583b5014d037e03f8051009a006c1348007800e037a03ec2ef0911011e03e8047058a1372257c4af135114ee14884dc871f0e3c0ba4533915a081c45c452d8422085448d4047808e1472292c4bf094f2544253422182fa242a10ec221043a087c48b42219226088448a407d80fa013424ec87311ae087c46d407d80fa084426f40fd87920b341f3407d809a127443a4047809a0c5c02f80fd10ea0c5c03e80fd009a011c290c76b07f9082610488aa89cf0cbc1b5834289af) (ReplayFast.packedGroup 6 0x9661b782588a070a4423544fb866e04c40c641b5836a0c4a1d2c3c3049e0a52159c73902aa1b2a131c4fb0565038e1eb82ab01c60e941d6824704c513ee15c82b50ca907ee09f8136806b00d40fd4109822a04240e041838896060a272c2b50bb111de281867b06de1d1a03ec0a100f9084e1de821286330d7c20542c586ee1b9203ec47700f9031e16280c7086906ee466853b11c9031e0dd82ff0631015e18b80c6805300a402b442d858e10b2015c3f5005510ce02684e482a709ec0a9427587e209d21c7c36f071d02b61fb80ac864b0d7c192403d807a253200dc0a50146006a1e3c3590dfd02be05782310491014e1e384b700a610ca09dc14b02750c2604f84fa854b0f4c13982a4860f0c24183808286d30aac04c836882ef05ac0bb45538592253a238c3bd08ad0d0e1b9813f094a254423883428aa30b0420644ed875605c40b784ec88cb06cc1898494885307940a4442186b20eec4c4404980921824232804903a217fa024c04908c90f361e68182806f03ac01b80e888070ad420141ef83de047a063c0c7077218a2063c37707761cbc1dd83030aa2154c20240c38b0a161a05ec429017a2304063887c817b030c05e8870855b0554042422385ce069c0668421044509560ee811e847f00d4499415982b208fa07cc0f904aa0ab22a7c04d01051096212855684a70fbc129454585760b0438e448d923e1a8a23ac30f0a59104e209858e84a70fc41f986c6805b094c0b1802c85a30db4246400d801a11d2036c2d10651003600e806d0019150e16081c885cb0b942a282ed0a850b9617882f50a9d01b61da806d05ca0ff22d2c1370a25142e1d9850a8b470fd41fe459d86da11a2264c1e701251076014836100ae089420e44c5898a1324398449d893a18aa238c38d02e5106620c83b50b8510661d983b50831105620a828c86730dcc19c432d865a11c2205c36b0815166e04089348b0f1c7c16085ac8b0b0ad415d85b0834305ac0aa81a0867304fc19c435180220d42131c263004d112e130844a86270f3c189818289a70ee41b984d2889f0ed40e6410185f604020e3c269038e0012042c1a702da067202bc08500ad00ce01984d8833f05b40cf43838062029a19cc44f07060ce2227c44f07bd104e2098587056a16122c7c66b0cea0adc2c7441385820aec33343c18782104c1704597819a155a253c4a709c116060d182228aaf05ac0cf453d8726037e06f83fc8a7702ec05c88928a670f5413e83ab03250a561b5829488f70fd417443c386d611ea0a2c3ed028909661f783c28007096400144e580662532266c2f1035112561bd8082836706cc041442991a2228405d88ea88370bec17043cb81660642131c51504c5078619a81e1069507d60fa8148870f0bbc1e542e5837a00120a9c15302ae0c2c089808285030e1c17982f70dad09f61ea8356820f041c4af424787ae09f20f6c331092907361fb83fc83770bfc203414587e60fbc368414182821b0c17886b682830bb417a86b4821f04f44d1403b80da00ea079c3f70a2a02b206ec0dd050102b613d84cc815705540ce403f86ea0722000c00107660ff401f812507ee06f40688004807f0ecc1fe83a3007e051407580ef0a760b9204dc10f013a02da04ac02101e501a6020834a807f037c07580ef00d214ec04d8993007e001401dc1c7004d002600488c910ee02fc461402f856a166a004c009110603144714009817202ec4474001801200041d983fd0746051401d842900e900061d9800907fa00bc03881b907660ff427280d500c60fdc048800502c6106c06c80f7048207b40258253039a025406b800101ce081c082808d0059002601783b307fa14cc12383b300120ff204ac4e500720ecc1fe807101aa0504056813101a6058429d80e9015606ec0cb809102f6025229dc02500420fdc4af8977010209a61348004812b066404a453387460d2a296c0db02b11496343868b056a1a3a27fc3d50a2a0eba1e2c4ff0789098e1eb82628a2b05bc28a42b38cba19d4159866a85470a8c14e83ae8a2b05c4013400b80161452290c5210b460b04370452185760ad42d244f1877213c2091c3b90245146e19b818c83eb07d419a818c8a1706341d183fc84ff0f5c13f8171075d141648e802701460572235c03f014d10be05a842e886311ac16f42818502056210cc21902010fa61f48430834b0ef40d2436985560da4152435d845a0d7449944c3865e130a269c13f09a50a56197829480cf0b2c113400d801a029c03344c783ae075436a443f82d2131c21f4095812a10ea263c2b1098e0572264c2f10e2112361f782f10919131e04f84508673131c1a1401b8672006a1a2c1e304910c6e15d857484470ee4111423585e618420d2c13f06e60694137813f077a05a40b98453048608d4264834506360f8207ac51b01e910ae163842a8a070dcc1b58680887b0bec21e848284eb0ad41798381038a0f2c19f827485c704fc1c04287846a0b8a142c3590c590a0e1438283050a05e20d2c16903490f161e2872080e701cc0774501827e174227fc2f305da1c6a27dc0cd01d113de164842a87cf0f2416483e688170fbc20544a185e60bb436f438f827e146c250420d841a0e3a27ac0e901d613ce01b80a6828f05a40a344f187c2248c135427d84fa0eba23cc231039e09220a3c0a108f2)))) (q (q (ReplayFast.packedGroup 6 0x341a583a907460e7c01e40958146047a020c02b01e2063c04a804106fd02560c7802b01e206bc05b837e80830d741eb809512c6115402a825f0082001c14e8134816f020400680b704b504d61d9800d026a10cc0938228835f00340a4851b024d054e0a98613058215c20a9c2b5063501060068209008206e40a9418f805603c425d81db06f20ecc0c481af04d20ff2019c31d073e0e8c1d48429076600cc10e4041801a063c1a58041033a04340c9418f8756063a0cdc00d029206340f981f8831f0cdc0a7819282ef077c1a541378292077c09b4153821a0642091c3d90001043627d814e81e30f64000802a81b701541154087825201b2015c0870056003406d821107a1036e058805f08b20be413c40b1816218ea043c08701b6039600680e281b700ac025836501b618ec30485770c560b0417a823281b70d6414280b101b6030c2a18578810f0034071802b00eb021c00680e50c76103425f84bd12a2248403a81010c4202340a9825f0105039605883ed06b20a1405880db0c2e17bc2bc82f3014205da06dc35906e6172a061c359050a0bd430540b186b2190203ac49d050a268c3654037824a036c01b807501d5023613d8474810f030c1ac85450aed012e192819b064a17fa024c2610bc500ae015805f060a00ac02f800d005b0c04041402b80560ddc086809f12e20de40c483eb005a24b405a81e904fa128c17c82b1024618741e283850c6500b61bc8189035e03c41208049049a03940738959012203dc06b80d901aa02c40468217009600b2024c3b5038e0ff2015c10d06ee051404f820d005609241dc818f04460f8425f8395090a021c1af80490c5608dc30a418f831e04341398125014a01d40758113085d063e00683790105021e14081a880570434015818f001e021c4998228831f11ac1c1822883130034041410d801a0de404181af07aa02d42998283021a06fc0c4818e850700341bc8083016a0f5449680e902260aba13ec27b061e10ba0f4c00d085e020a097c2c7054900c60f4822f006204ba13cc2b1024508ce10681c883130eb40c482ae81bf08cc06f86f884eb0ea400d815c84c30d7c2f642498c0a0d7c31d423381be0db436c42238a420d7c105c2b90c2907f619181dd065100f601e811e81df03bc194402783b2009a0d2c26107a1052e059800881e7052c13e402b801a0ed413982c7012610ac251829f03d20764051801b016a067401580f3133105de10581a903fa251419f8176817b08cc111824904ea17f416085a709ba0cbc16080bd034a160a13ac68b05821642124c249081a12f449082790bc6069c13a85fd0836067c1a7865284f3113c345840d097a248408086888493013437e8691069e197a111c2330a4208cc13c82490bc6103425e8921034e17f420d85fb097e117413d822284eb05f417c81a7081a12f449084bf08ba1bd420d82750dd909e6119804d017a1a4434686870a4a1a2c20682f3097e104432342758b2e101a131c129093508ce2ea82490bc604a4119817d05f2017a124c04d0c0908ce158832884630aec257419f834e24844c682e105f2067c0668042809b0134100c3b50b4506f619781a4836710dc0ae8279009d060e0de818281db06c424f81b2809f013c076410b8222042a071c37b0401002600480e2807b002401e41838012060a00dc009003508460048306841300242764201801211920fdc00909fd07e6004840883e300242cd41b3801206ca0f5c00909290776004844a82a700240a9403b801200ea079c00901e506ae0048504833b002428a402b801200aa09bc00903e1049e00481ea81df002409340b7801224d2041c0090105009e0048026809b013413d83cf061a0f4406e852d016e132a06fc37106d61b6a02bc0090809013602683f50871013602686a90dc61b9c328816b027e1084162404d809a015c37686f30ca61bac1b9813f09420ad41c04057833a013405e82ef00ae098c06f837303f5037e10486f480af015c0d582ef017a037c0fd865c81bf0bbc13a80de80af0bbc37d865700ae0dbc37c4057817a0efc1bb86f6809b067407780bd03ba06ac02686f30ca6015c378813f050604da026c121035602f400482ef04e2092c23481cf049208c402682f90809077637686fb05de08042d341ab86e60dac32d419d8d621aac17782010b31048615883a681df17dc2fc8121033a17ec0eb837101dd06761bb86ed05ee1bdc37c833104660db405e81aa824304842fb419b86b21802090c1210dda1b7c37984c705ee1bc4205835906ee1bba090c12105e2066c1b881dd0dce067416241dd86ee07740fc870104660bc41a041f986e202f408383c683bb075c1b882f103ba02f419686fe83bb08cc1d2419d817a10520cdc2f1024202f437186fb04e21be41b6823305a20ddc37b83bb0662066c10841218d5a1aac35482f70d5e08cc1a04107865e08cc13881d705ee11a420582d103f20f6c0cd40ef876e0e1a06fc2e30ca902f61f983ef0d5d01461e681a3033a0e3414b404f820e03ba026c3f11255002e0ee812a80130024037800a8013002424480de801313a4004812100a2013c0dc853d01be0e6c24c40098a52002c274851d0582002416385190a3a0bcc274852901420e12004c04f009a02f40df8008895f02842574557817e02e43a644cd87e21332109c1690425) (q (ReplayFast.packedGroup 6 0xec0e384e101ae11741564091833e03b201dc0ed07ee0ba401d809101da03fe1fb843881af1ce417987228077077c09f80ed07ee10e40e681df0076042c0aa897102861fd206ac5eb05e6179a069c02b067103060dd86be81231c94179873a80771b0417986cc804b11fc31c4023842e19f2003c013004a016c048814d000e004c01180250076035a048c01300b601c42f1801300b6009408f814d01a60e8c1ce81b901fe024406a80d903320d5c1aa80c102aa196208fc01300b60222047c02b09a5006e02482148017000c1ea816f00160ea4195824b04ea006c08f81cf0562023c1b98266811f0ac414383c30b99002e139831f02b2092c139831f067a000c047800b05620ed41d781fb02ce04e404f817507c505664998088811f25c40a1808e824b01241ef4119837a158208ac127029e00be1eb802e8223079c25540af839e02ba085c72905e61d0a076c0ed0c260bbc30f40ed85da08d2073c13f03bd022e09f85cc80e704fc2b3402f82e20f2a00cc31107a1000e02480028017002c0d54003800605bc0178959125a0c7c03981e300b60062039c11f01ce0932017c00302de0f641b2802f0097256402d81f0805f02940394003800600bc240808b030500be001802f06f603b2017c3d9091d000e0018195021604441ec802f0826012c0b6838e8223049424f808306f205bc08584e307ba062425f410b89aa0ce42c686690462193a001c16f07b20904496800281170e7411e4003832e07044b8898b036e042c08c8111022a0bf41f5815909ea01c401083fd029a1f8440d88390f921ec43b18833101605840458002832b125c0948329064e0ac417c821107c612fc25289510686065427389a30c9d065628085bd02fa16ea017c02f03ba1af20b7c33d0277050c01b4107867a087207cc24b03f9023e19d813a801709dc005406d87e2041a020c08f01f100de285806d009207140d28377008225c401b81c302de06540da8082832b094c10682e50a1204fc2d2416f84a6142c106816f0982065422b82c103a900de01b846d010507160368177893e038a0b7c49d0ce21c3c3968739056611f2020c06d092e0102063c16902d6174a036c16f018e01b401583390ba101b6063816f005605dc26985c10a1601b401584d303fe171a036c02b09a61704094802b09a60b7c25f84a500da16fc26185cc82ef05bc015850b0389031e285863b02de00ac285820d040e142c0bb802b05be0e542858609099a031c3104177805607aa0b7c04902de142c0eb820d0412134c1f685c70b8205dc2dd41d7840e08220b7c50b04c6071430e85d10c76183c2f081d702de12a41a341c5841a0fb416f84bf03d6134c2e085c305ee07120f5c60903d6185210ec1d703a601320f5c2f703d508262e883390c75081e315860903ff0bd40f5416f8ba20e6431d413b82de04ea0f8c19700e107ae1dc83ed05be115c25f81eb08220dc42e041eb8b920dd430441df8b8e0bcc2e1402f858200ba0eec2bb0b3d076e1f983ef0d9d07561dd85b283770bcc36541a9837606a443d41d183b61c940e881d50e2d076e0e981d50e0906f629781550a81040e081825f02b100b6182802c837706ec06280bf118906ce0d9857d057a15d20d9c2c3057e18c20d4c53b110d035e07b80d7040e03620cfc3f705d1062625284ad078611e414a418585fe09ec14f404d809a1ba20bbc2f508e1050619a8176827309dc12a40af85da02ba084c2f30805037603d81f081871c9c179873c81631a5c179869c809713940254095829a07ca03fc1e7029101d618981ea80930394024403d882e079c01e83a9012a07e2025c59305761a52024c04b009201d4015810902a206141744075809600cc024404b821202c403a8049001a012c03f81dd00d9012e024807501860ac41b181090272076c04f80dd041200ac02581df135205040cf844c809708341f6804b0352108c36540dd86b203742c582c10ce503761f680dd031206f439f418985820bd42d540dd87da07fa061c075021201240d980dd041a062410e81a702da030c26f860881870d6406185cb08c618f206ec02b09c608341f680dd07f501d608480b100ea00ac02f845905f20ac41ec81970b02107a10ec5ed06b217ba03ac10900e9012e10683ed058216d4025858884131cdc16085b283b700ac26882c10d3e0d6434e41b386a60d120c2c3a3031a0d2c0ed805507ee06140034189850a18aa0a0c141098a26a4229844d047226340c482ad02aa06842678445059e0b6434c41398272119c0d940dd8056082417a85da811b023413d80dd04c90426006892d06f2020c092802b07b20f4c0cb81090382046415740bd817a18ca0e4c1c9043a19241b5864a843b0dbc1b986a0842f0dbc3a442098056175a0f9c3d3096d02f615a861c809705a412c826f087d0126024812300950126091804900560f6405e41e9843e0882024c12300920ac422c82bd05860d7c2d741df8d960bd435c404980920ddc12441c7877209aa0d7c3bd02d2028415d84b083370884351404980560f6405e835f0092066c31b85c9034e055414c840c833700ac2ea835f0bb9063e09384ba8313170417a82f10cd9015e1bd81b5031101061818056805700ac23d8040826b074417b859c80fb17ec03e85e281e318b41798616816f0b2c116403d801e07cc0cd81e10766) (ReplayFast.packedGroup 6 0x8405380410eb61d8c01c8187037e1d442ab8756808301340158040809b0ecc1d8802500aa1fdc3cb80c5017606fc0c387a880830ecc41e8807030e06fc0d48038802b00540a7403b92b20174067401784e20bec0578016806b193c04589a2806316241b785b4804f009c0bb40298d061b1435f85a1077a0b72013c20107a206c40d2802b02f60fd4240897101060ff408b81131056212c3df87d902c6025c0cc843a803f082c21a8320800b046c23d8053033e0014009c08106fd001600280c1133100160378005037212d2002c4b50236143c1f2808d0026020406880050871004e00982690871004e009896303c205040fa401d87e20d9a005c01d00560f8c15880f9003e00c4013802b05be00a400e80c107c60ac40c2862900160fa401a86dd01be1c0c026806d0d6500d615c87070e56041c18c400b8056002a018c027003a030401583e305be17fc16185b6803f007401583e30562021c191830100ce02dc07c80c1006a007c0774029804e0074060809b077600ac16f874501360eec01582df067219fa013c01d0056018200ec05701360eec01583e305be00743a082c10b71007601583e30562015c00e83d90052000200ec04100560f8c158809b07760b7c01382bd0062007433f803b0e8900c62ff803b0cbd009e39e803b0ced007613983b5025e128c03b801d016a009c03d84730629009e1398031004e089a020c02b07c60b7c05e403f807e0102031c35b0c45018609083e2807f0184032803f0092018c06a82cd0a61018e030804901ae0194001806301a602b42b140d7807e018406b80030a620ef4032812481af035c06a40ad86ee02b206ac06100ca034c015803f0aba0ddc06a40d7827e141a01fc06500c2030428f803f125e154428680570a5503561ef83bb0a4502b6146852280cb144425f845d0801018e273824f07fd018603080fd0abe018c2ad83ff01b612ca031c0c100c302b406a80630a7e019403080ad01aa018c2aa80d70a960b6c24982450801035e05680d500c6035c05680d500c615540308065025a124c06dc245080214fa06bc2010ac9018e06b80db05da019403080e704da0e2c287806500c60b2429a840108c208e414d854881cf143c249824508020b2429a40db80ca018416d8493048a12442438389080213ba06bc50f09f20b242a380a1084e14da06ac0ad0ab2153428782b10592184c20784fc815b03fc1fb855f0a7e1004230823907fe0ba42ad407980e22644002407588a205ac2f94029876601d40f98333003a01dc01481270302061c03c80ad054e0ddc4cc409d8256006202dc96b03de016a003c00704d1026e01583de80d30ef41ca812480ab01542bd806900fa15ac0b5803902e611344c68567055a046c2b4407d8afa01a42bb800300560ce42b34069818200fe01f80558afe13ac071403f807e250c1a5403f8aea0fb401f807d00de00bc1e48055056200642b884eb039e01a41d4833506660d242bc857b01360a24241892105260be417d82af0ae6040c04e8137026a15ba04dc0550ae209c40cf857280d300fc03e83c90562015400c857107660634034809b0512005c137857307ee136204dc18d027a122c121809a80fb143c01f405587ce00fe01f80550366132401740558afa015425f895100f9030e09e850a80fb01f4285405587c20f8c1de802b0ad100fe2be80550a1604f40a98019007e15fc1bb857907760f8425f89510137268c2b5403f8ade159c01f857c80ab026c00081e500aa08ba04dc03305a501f6087856a803b003c00e4077867603ca03ac0db09ad00be03b85d5005e068c28b807d00ea181203ec02f034e178a017c56d005e01de08d80d4805f039c2fe80d50baa00bc03b82030c0a01f42fc80a101e217ec20380c30bc501f607385fd0baa05a406a83c9059209cc15480a901360f0420380d680ef00bc06a83c900fa17e4164827302ba01dc154407d81da1752017c5d501ce042c2fc802f01420434186807c821b0be430284a705c1042e06a83c9059209cc1b4815c81e310f41c440ed81ce17f406a83b1028e07342fd40e781fa035206bc2fb0bf50356301804901aa00042ff40d58c060ce42df40d380560b7a01ec03d0001030e066842480d301a40c6401b86de006a060c0fd0002015405b40b18b7604fc2ee40958a0218ea039c0250fed00e60398576805f17f415b85f8805302540f9806f016200bc014802b0c7e0d5406088bd012a0154014802b016205ec19e82050072226c0ad8449044a0d8201cc02900560cf4102841c805300bc04a80b102f6015410288a3018200a445f402f80aa01c404a850b001a00bc1eb83b3007207e44b1819d03220a8c11640c180aa02540f9850b001a04cc08a82288053240c1a68028812b00341d9810d0666142c098809500aa01c413f818e80ab0154060401d803a00840a540c1847e0522058c80b101a0ff204cc0990a0502463d287a307f9014601980008077034c0014019807603b400c802b012207340a1880701ce12741798614803300ec001801901da0fdc17480b10216030a00cc0d501da077c01d83f908f60df40248019093e000c06080b101ae0ef40aa828b06fa117425680510622020a00cc0190902020a06ac0ed007601241fb82e901aa03c40ef83f907760f7c25f84ad03da077c1fc83a101ad042e0ef80c1034e))) (q (q (ReplayFast.packedGroup 5 0x4c013863a8027000c00580110b92004c176844f000d004e001800b003618da005c00b0066048a005c011062e002c0a9850b027a002c013814500220c5c00c804907c612fc4a889a30bca17d41dc845706da17c2005c4c90a1604f41ec8015001612fc4a889a30a2600f2008c003006a00c4008802b004e04a431d85c90c6e004c2f64035818200c6001862b0022002c25f89510bd6030c4d14011804e00442e385db0bd618cc06381a700d2117c055862e8023030400183d9002217740438615035e01f2001c003001612fc01583430062000c00584bf12a200d2018c0030056002c25f84a509ce04f40c48036801f010c0034009801e0022014c00f048d008e00783fc802b048c008c02f002a000c01380110d4616dc0d787268023000c10583ed077200442c4803107f6006409480490b6a004c2d040118772000c1058027002212f4490801f000e0b7434b8221013e008c08086128047000c34b8027002212fc22e812901d203341738028803f003c0e64015800600bc00a82c3003e165404f80490425005600a8003004e008c10f819a804700540f480030c9204a402486a100261a0a00ac003004e113c19080150d4611140e440158006113c0038321004e004425e8921097e0e5400a801d0202008a00ac9510476117439e86710bd60214173817d02be0b5c2374011881a1232003c015002200e421c805d00e2022401f83790372001a01fc011000a005401780630c4100e608d801080430afc017401580de004631380150006009c314800b097e1294015833d0886139c00840158c42189c013862900920054218813d006e10a400040158c4e009c31480490c420ee41f680c10a721b1c2f5864d007a0dbc08486ba80270b7c25f845d051e0c240d040118cde023c39a400f8022003c1cb839306ad004600a8011037e061c00987ef0f7e015405f80b90ef6116c0484013802a00440c381bf07660ec40158055028600943ee87ad017e02e43ad845b0f2d004600a883d00560ecc1d8814300e5003e00680110026003c2a780dd0435003e0088257002624cc02c800f0a9e097c185804e8027038c009401187660ec40a18011004e038c012806b02321fd2008c3b10766050c008839307360ed400a80210c7e0154012875b0fe61fdc02281bf03721f740c987f9018a032405981650f2e200404c84f305421fec12688030ffa074401f835510d1008600a83b3028600ac40380150766025420c802b02f6004440c83b300720aec1dc821909e204140b28047088e149c11881ac802b0ec41d98143076a065c3fb8025016200e400181af0c29004600a845507660ed40a8814f0022) (ReplayFast.packedGroup 4 0x941f38003058e09cc049815d039e027c0bc800a800b001c00280070012079c0004009800e024c01f40078aa6001c049803a800f00f41318033000609cc0e7801b01c2003c00e800903b2062c0058035000e0cbc01c4009803a00f401980a304c6006c070800d0522029404f827303ee0d44220896b03960024003807900520fc4013816708a1007601e8263052201541398365003e010401080fb0045003e070811d05220154001809f07ae09cc15483d1001e02a4018800b065e010c1b2801f0042007412880ca8087073c0018039804e00e200dc03d052209cc25c803d05220114021801a808b0f5c13981170555010e01e80a3008603ac2338365007500f627b842b007700940a1803a802f005c1c84013807a004a016c05f092e00b2017c0d9005e03da00ac00b01ea05ac00a402785da0bc4013402f841e00ba021c2d512bd001e0ab800680830d9402d403f800a000201ec1d3005d00e601282ea802f05ac0b480168007000c31c4037800601d2012c003004900d600181da8067000c23b403180060972015c00309b5009e0018712803f000c318401780061a1200ac0030be5004e001860c8023000c30d400b8c86000e00880030016004c01386150c760ad420684bf090a05fc00a80170037007c0034015801604ea009c00b0006)) (q (ReplayFast.packedGroup 2 0x1bc02e802f011100060008011000a0394018802d0032000c01b400581420152001c02b00a200ca000c00107ce001c0028273063e012a000c3e7000e00040048003004a0052004c0130005000600383e70001001e1f3800504e60d9416380e5000e04440f3842d00fe027404f813d005600c400b400787ce) (ReplayFast.packedGroup 0 0x84390002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15225 : (runProg 6 (evenMask 217) (s15225,get4 s15225 0) p15225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h76 h78 h84 h90 h93 h96 h99 h104 h107 h110 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u94 := (R u126 (R u96 (R u78 Z1542 78) 96) 126)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s15225 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z6386,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1790 u43 43),(R (R Z3233 u55 55) u64 64),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨(R u71 Z331 71),(R Z6759 u104 104),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z2128 121),Z3696,(R (R Z5308 u86 86) u117 117)⟩,⟨⟨(R u7 Z722 7),(R (R Z7625 u104 104) u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u107 Z2432 107),(R Z4030 u76 76),(R Z5703 u117 117)⟩,⟨Z1369,(R u57 Z2938 57),(R (R (R Z4770 u76 76) u86 86) u93 93),Z6040⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6464,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1838,Z3382,(R (R Z5166 u20 20) u84 84)⟩,⟨⟨(R u26 Z456 26),(R Z6844 u28 28),(R u26 Z456 26),(R u26 Z456 26)⟩,(R u107 Z2222 107),Z3762,(R Z5495 u117 117)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z2477 u64 64),(R (R Z4170 u20 20) u84 84),Z5773⟩,⟨(R Z1472 u30 30),(R u121 Z2956 121),(R (R Z4820 u76 76) u93 93),(R Z6152 u104 104)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6576 u99 99),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1924,Z3472,(R (R Z5186 u20 20) u84 84)⟩,⟨⟨Z553,(R Z7043 u28 28),Z553,Z553⟩,Z2261,Z3860,(R Z5549 u93 93)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z2581 u58 58),(R Z4416 u93 93),Z5846⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R u57 Z3031 57),(R (R (R Z5062 u20 20) u84 84) u86 86),(R Z6228 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6656 u104 104),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u119 (R u71 Z2023 71) 119),Z3594,(R Z5262 u86 86)⟩,⟨⟨(R u78 Z679 78),(R Z7192 u28 28),(R u78 Z679 78),(R u78 Z679 78)⟩,Z2319,Z3882,Z5665⟩,⟨(R u7 Z1141 7),(R (R Z2692 u20 20) u56 56),(R Z4716 u117 117),Z5984⟩,⟨Z1746,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5101 u20 20) u84 84),(R Z6310 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6404,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1821,Z3319,(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R u7 Z338 7),(R Z6772 u99 99),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z2157 u58 58),Z3713,Z5446⟩,⟨⟨(R u71 Z736 71),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,Z2437,(R (R (R Z4124 u20 20) u84 84) u86 86),Z5726⟩,⟨Z1381,(R u57 Z2944 57),(R (R Z4778 u76 76) u86 86),Z6068⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6484,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1867 u99 99) u104 104) u116 116),Z3390,(R (R Z5171 u20 20) u84 84)⟩,⟨⟨Z493,(R Z6856 u99 99),Z493,Z493⟩,(R u107 Z2238 107),Z3780,(R Z5522 u93 93)⟩,⟨(R u96 (R u78 Z800 78) 96),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z4182 u20 20) u84 84),(R Z5784 u117 117)⟩,⟨Z1568,(R u121 Z2961 121),(R (R Z4845 u76 76) u117 117),Z6174⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6592,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3506,(R Z5216 u86 86)⟩,⟨⟨Z564,Z7078,Z564,Z564⟩,(R u107 Z2271 107),Z3864,(R Z5565 u93 93)⟩,⟨Z943,Z2596,(R Z4575 u117 117),(R Z5859 u117 117)⟩,⟨(R u65 Z1694 65),(R u121 (R u107 Z3047 107) 121),(R (R (R Z5067 u20 20) u84 84) u86 86),(R Z6254 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6682 u104 104) u116 116),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z2052,Z3613,(R (R Z5273 u86 86) u117 117)⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R (R Z7250 u28 28) u99 99),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,(R Z2346 u110 110),(R (R (R Z3978 u20 20) u76 76) u84 84),Z5671⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z2745 u55 55),(R (R (R Z4753 u20 20) u76 76) u84 84),Z6000⟩,⟨Z1753,(R (R Z3119 u116 116) u128 128),(R (R (R Z5107 u20 20) u84 84) u93 93),Z6328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6424 u99 99),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1825,Z3328,(R (R Z5149 u20 20) u84 84)⟩,⟨⟨Z387,Z6790,Z387,Z387⟩,Z2177,Z3737,Z5453⟩,⟨⟨(R u71 Z745 71),(R (R Z7810 u104 104) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2443,(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z5734 u117 117)⟩,⟨Z1391,(R (R u57 Z2948 57) u58 58),(R Z4801 u76 76),Z6104⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6544 u28 28) u99 99),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1871,Z3430,(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R Z519 u43 43),(R Z6865 u99 99),(R Z519 u43 43),(R Z519 u43 43)⟩,Z2242,Z3806,(R Z5530 u93 93)⟩,⟨(R u65 Z840 65),(R u57 Z2518 57),Z4347,(R Z5819 u117 117)⟩,⟨(R u96 Z1586 96),(R u126 (R u121 Z2992 121) 126),(R Z4884 u76 76),(R Z6194 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6604 u99 99),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1981 7),Z3566,(R Z5248 u86 86)⟩,⟨⟨Z618,(R Z7133 u28 28),Z618,Z618⟩,Z2279,Z3874,(R (R Z5583 u93 93) u117 117)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z2612 u116 116) u118 118),Z4630,Z5962⟩,⟨Z1723,(R u121 Z3057 121),(R (R (R Z5072 u20 20) u84 84) u86 86),(R Z6268 u99 99)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z6738 u28 28),(R Z269 u14 14),(R Z269 u14 14)⟩,(R u57 Z2089 57),Z3645,(R Z5292 u86 86)⟩,⟨⟨Z705,(R (R Z7276 u99 99) u116 116),Z705,Z705⟩,(R u62 Z2356 62),(R Z4002 u76 76),(R Z5683 u117 117)⟩,⟨(R u121 Z1277 121),(R u62 Z2789 62),(R (R (R Z4758 u20 20) u76 76) u84 84),(R Z6010 u104 104)⟩,⟨Z1757,(R u62 (R u57 Z3130 57) 62),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R Z6344 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6442 u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1831,Z3353,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩,⟨⟨(R u65 Z415 65),Z6815,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z2187 u110 110),Z3756,Z5481⟩,⟨⟨(R u71 Z751 71),(R (R Z7830 u99 99) u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2458,(R (R Z4150 u20 20) u84 84),(R Z5748 u117 117)⟩,⟨Z1461,(R u121 Z2952 121),(R (R Z4814 u76 76) u93 93),Z6124⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6558 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1920 u117 117),Z3446,(R (R Z5181 u20 20) u84 84)⟩,⟨⟨Z547,(R (R Z6876 u104 104) u116 116),Z547,Z547⟩,Z2256,Z3833,(R Z5536 u93 93)⟩,⟨(R u65 Z849 65),(R u121 Z2547 121),(R Z4392 u93 93),(R Z5839 u117 117)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R u57 Z3019 57),(R Z4897 u76 76),Z6212⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z6636 u99 99) u104 104),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R u7 Z1992 7),Z3575,(R Z5253 u86 86)⟩,⟨⟨Z625,(R Z7155 u99 99),Z625,Z625⟩,Z2304,Z3878,Z5657⟩,⟨Z1049,Z2668,Z4667,Z5972⟩,⟨Z1740,Z3071,(R (R Z5092 u20 20) u84 84),(R Z6286 u116 116)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z6745,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u121 Z2119 121),Z3663,(R (R Z5299 u86 86) u117 117)⟩,⟨⟨(R u7 Z714 7),(R (R Z7472 u99 99) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2401,(R Z4019 u76 76),(R Z5694 u117 117)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u120 (R u119 Z2857 119) 120),(R (R (R Z4763 u20 20) u76 76) u84 84),Z6020⟩,⟨Z1762,(R u62 Z3191 62),(R (R Z5128 u20 20) u84 84),Z6366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z6390,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1791 u43 43),(R Z3234 u64 64),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),Z6760,(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,Z2147,Z3707,(R Z5425 u93 93)⟩,⟨⟨(R u7 Z723 7),(R (R Z7650 u28 28) u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u107 Z2433 107),(R Z4042 u76 76),(R Z5704 u117 117)⟩,⟨Z1372,(R u57 Z2939 57),(R (R Z4772 u76 76) u86 86),Z6044⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6468 u99 99),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1844,Z3384,(R (R Z5167 u20 20) u84 84)⟩,⟨⟨(R u78 Z473 78),(R (R Z6846 u28 28) u116 116),(R u78 Z473 78),(R u78 Z473 78)⟩,(R u107 Z2225 107),Z3763,Z5498⟩,⟨(R Z780 u14 14),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z4171 u20 20) u84 84),(R Z5775 u117 117)⟩,⟨Z1553,(R u121 Z2958 121),(R Z4839 u76 76),(R Z6162 u116 116)⟩⟩,⟨⟨⟨Z88,Z6580,Z88,Z88⟩,Z1925,Z3498,(R (R (R Z5188 u20 20) u84 84) u117 117)⟩,⟨⟨Z555,Z7049,Z555,Z555⟩,Z2262,Z3861,(R Z5559 u93 93)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z2582 u58 58),Z4524,(R Z5848 u117 117)⟩,⟨Z1659,(R u57 Z3033 57),(R (R (R Z5063 u20 20) u84 84) u86 86),Z6236⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6664,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z2035,Z3596,(R (R Z5264 u86 86) u117 117)⟩,⟨⟨(R u78 Z680 78),Z7198,(R u78 Z680 78),(R u78 Z680 78)⟩,Z2320,Z3883,Z5666⟩,⟨(R u7 Z1143 7),(R Z2740 u55 55),(R Z4719 u117 117),(R Z5990 u28 28)⟩,⟨Z1749,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z5103 u20 20) u84 84) u93 93),(R Z6312 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6410 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1822,Z3320,(R (R Z5143 u20 20) u84 84)⟩,⟨⟨(R u7 Z339 7),(R Z6783 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z2159 u58 58),Z3715,Z5447⟩,⟨⟨(R u71 Z739 71),(R (R Z7777 u99 99) u104 104),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u107 Z2438 107),(R (R Z4130 u20 20) u84 84),(R Z5728 u117 117)⟩,⟨Z1384,(R u57 Z2945 57),(R (R Z4779 u76 76) u86 86),(R Z6076 u99 99)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6486 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1868 u99 99) u116 116),Z3422,(R (R Z5172 u20 20) u84 84)⟩,⟨⟨Z514,(R Z6858 u104 104),Z514,Z514⟩,(R u107 (R Z2239 u99 99) 107),Z3800,(R Z5524 u93 93)⟩,⟨Z811,Z2507,(R (R Z4187 u20 20) u84 84),(R Z5785 u117 117)⟩,⟨Z1571,(R u121 Z2962 121),(R Z4854 u76 76),Z6176⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6594 u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3519,(R (R Z5218 u86 86) u117 117)⟩,⟨⟨(R Z569 u28 28),Z7079,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u107 Z2273 107),Z3866,(R Z5566 u93 93)⟩,⟨Z958,(R (R Z2607 u116 116) u118 118),Z4583,(R Z5871 u117 117)⟩,⟨(R u65 Z1695 65),(R u121 Z3048 121),(R (R (R Z5068 u20 20) u84 84) u86 86),(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6684 u104 104) u116 116),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z2053 u56 56),Z3620,(R Z5275 u86 86)⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z7253 u28 28),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,Z2347,(R (R (R Z3980 u20 20) u76 76) u84 84),Z5680⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u62 Z2777 62),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R Z6002 u99 99)⟩,⟨Z1754,Z3124,(R (R (R Z5108 u20 20) u84 84) u93 93),(R Z6332 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6428,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1827,Z3333,(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u1 Z389 1),(R Z6791 u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z2183 u110 110),Z3741,Z5456⟩,⟨⟨(R u71 Z746 71),(R (R Z7823 u99 99) u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u107 Z2446 107),(R (R (R Z4136 u20 20) u84 84) u93 93),Z5736⟩,⟨Z1393,(R u121 Z2949 121),(R Z4806 u76 76),Z6108⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6546 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1879,Z3434,(R (R Z5177 u20 20) u84 84)⟩,⟨⟨(R u107 Z535 107),(R Z6866 u99 99),(R u107 Z535 107),(R u107 Z535 107)⟩,Z2253,Z3809,(R Z5531 u93 93)⟩,⟨(R u65 Z843 65),(R u121 Z2535 121),Z4350,Z5822⟩,⟨(R u96 Z1589 96),(R u126 (R u121 Z2996 121) 126),(R Z4889 u76 76),(R Z6196 u28 28)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6614,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1984 7),Z3568,(R Z5250 u86 86)⟩,⟨⟨(R Z620 u14 14),Z7142,(R Z620 u14 14),(R Z620 u14 14)⟩,(R Z2294 u76 76),Z3875,Z5653⟩,⟨Z1027,Z2613,Z4632,Z5964⟩,⟨Z1724,(R u121 (R u107 Z3058 107) 121),(R (R (R Z5088 u20 20) u84 84) u93 93),Z6272⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z6741 u99 99),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u121 (R u107 Z2112 107) 121),Z3647,(R Z5293 u86 86)⟩,⟨⟨(R u7 Z707 7),(R (R Z7285 u104 104) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u62 Z2360 62),(R Z4006 u76 76),Z5685⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u62 Z2790 62),(R (R (R Z4760 u20 20) u76 76) u84 84),(R Z6012 u104 104)⟩,⟨Z1758,(R u62 (R u57 Z3131 57) 62),(R (R (R Z5113 u20 20) u84 84) u93 93),Z6350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6454 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1834,Z3355,(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u65 Z418 65),(R Z6819 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z2188 u110 110),Z3757,Z5482⟩,⟨⟨Z754,(R (R Z7844 u104 104) u116 116),Z754,Z754⟩,Z2463,(R (R Z4160 u20 20) u84 84),Z5767⟩,⟨Z1464,(R u121 Z2953 121),(R (R Z4816 u76 76) u93 93),Z6136⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6560 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1921 u117 117),Z3447,(R (R Z5182 u20 20) u84 84)⟩,⟨⟨Z548,(R Z6881 u116 116),Z548,Z548⟩,Z2258,Z3854,(R Z5543 u93 93)⟩,⟨Z859,(R u121 Z2548 121),(R Z4393 u93 93),Z5841⟩,⟨(R u96 Z1638 96),(R u57 Z3020 57),(R (R (R Z5058 u20 20) u84 84) u86 86),(R Z6216 u104 104)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z6644 u99 99),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u7 Z1995 7),Z3589,(R (R Z5254 u86 86) u117 117)⟩,⟨⟨(R u78 Z629 78),(R (R Z7156 u99 99) u116 116),(R u78 Z629 78),(R u78 Z629 78)⟩,Z2310,Z3879,(R Z5659 u117 117)⟩,⟨(R (R (R (R Z1073 u86 86) u87 87) u93 93) u117 117),Z2669,Z4687,Z5974⟩,⟨Z1741,Z3079,(R (R Z5095 u20 20) u84 84),(R Z6288 u116 116)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z6746 u116 116),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u121 (R u107 Z2121 107) 121),Z3666,(R Z5301 u86 86)⟩,⟨⟨(R u7 Z716 7),Z7506,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2404,(R Z4022 u76 76),Z5696⟩,⟨Z1341,(R u120 (R u119 Z2859 119) 120),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R Z6022 u116 116)⟩,⟨Z1763,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5130 u20 20) u84 84),Z6370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6392,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1818,(R Z3260 u128 128),(R (R Z5137 u20 20) u84 84)⟩,⟨⟨(R u7 Z335 7),Z6761,(R u7 Z335 7),(R u7 Z335 7)⟩,Z2149,Z3708,(R Z5429 u93 93)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u107 Z2434 107),(R Z4046 u76 76),Z5715⟩,⟨Z1373,(R u57 Z2940 57),(R (R Z4774 u76 76) u86 86),Z6056⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6472,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1859,Z3385,(R (R (R Z5168 u20 20) u84 84) u117 117)⟩,⟨⟨(R u78 Z484 78),(R Z6849 u99 99),(R u78 Z484 78),(R u78 Z484 78)⟩,(R u107 (R Z2236 u99 99) 107),Z3776,Z5502⟩,⟨(R u96 (R u78 Z787 78) 96),(R (R Z2503 u110 110) u128 128),(R (R (R Z4174 u20 20) u84 84) u117 117),Z5777⟩,⟨Z1564,(R u121 Z2959 121),(R Z4842 u76 76),(R Z6164 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6584 u104 104),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1928,Z3501,(R (R (R Z5189 u20 20) u84 84) u117 117)⟩,⟨⟨Z557,(R Z7051 u116 116),Z557,Z557⟩,(R u107 Z2269 107),Z3862,(R Z5560 u93 93)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z2585 u58 58),Z4528,Z5856⟩,⟨(R u1 Z1672 1),(R u121 Z3045 121),(R (R (R Z5065 u20 20) u84 84) u86 86),Z6244⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6668 u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z2041,Z3610,(R Z5266 u86 86)⟩,⟨⟨(R u78 Z683 78),(R Z7200 u116 116),(R u78 Z683 78),(R u78 Z683 78)⟩,(R Z2342 u110 110),Z3885,Z5667⟩,⟨(R u7 Z1146 7),(R Z2741 u55 55),Z4731,(R Z5992 u28 28)⟩,⟨Z1750,Z3107,(R (R (R Z5104 u20 20) u84 84) u93 93),Z6316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6412 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1823,Z3322,(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R u7 Z341 7),(R Z6786 u99 99),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z2162 u58 58),Z3733,Z5448⟩,⟨⟨(R u71 Z740 71),(R (R Z7780 u99 99) u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u107 Z2439 107),(R (R Z4131 u20 20) u84 84),Z5731⟩,⟨Z1389,(R u57 Z2946 57),(R (R (R Z4780 u76 76) u86 86) u117 117),(R Z6084 u104 104)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6488 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1869 u99 99) u104 104) u116 116),Z3425,(R (R Z5173 u20 20) u84 84)⟩,⟨⟨(R Z515 u43 43),(R Z6861 u116 116),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u107 (R Z2240 u99 99) 107),Z3803,(R Z5526 u93 93)⟩,⟨(R u1 Z814 1),(R u57 Z2509 57),(R (R Z4200 u86 86) u93 93),Z5817⟩,⟨(R Z1574 u32 32),(R u121 Z2963 121),(R Z4863 u76 76),Z6178⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6596 u116 116),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3563,(R (R Z5227 u86 86) u93 93)⟩,⟨⟨Z599,(R Z7080 u116 116),Z599,Z599⟩,(R u107 Z2274 107),Z3868,(R Z5570 u93 93)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z2608 u116 116) u118 118),Z4623,Z5958⟩,⟨(R u65 Z1704 65),(R u121 Z3055 121),(R (R (R (R Z5069 u20 20) u84 84) u86 86) u117 117),Z6260⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6704 u116 116),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z2055 u56 56),Z3642,(R Z5285 u86 86)⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z7273 u99 99) u104 104),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,(R u62 Z2351 62),(R (R Z3994 u76 76) u93 93),Z5681⟩,⟨(R u57 Z1248 57),(R u62 Z2780 62),(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z6004 u99 99)⟩,⟨Z1755,(R u62 (R u57 Z3125 57) 62),(R (R (R Z5109 u20 20) u84 84) u93 93),Z6340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6432 u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1828,Z3337,(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u1 Z392 1),(R Z6811 u99 99),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z2185 u110 110),Z3752,Z5466⟩,⟨⟨(R u71 Z748 71),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2451,(R (R Z4142 u20 20) u84 84),(R Z5739 u117 117)⟩,⟨(R u96 Z1427 96),(R u121 Z2950 121),(R Z4807 u76 76),Z6112⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6548 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1888,Z3443,(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R u107 Z538 107),(R (R Z6867 u99 99) u116 116),(R u107 Z538 107),(R u107 Z538 107)⟩,Z2254,Z3823,(R Z5534 u93 93)⟩,⟨(R u65 Z845 65),(R u121 Z2541 121),(R Z4383 u93 93),(R Z5824 u117 117)⟩,⟨Z1598,(R u126 (R u121 Z2997 121) 126),(R (R Z4890 u76 76) u117 117),Z6200⟩⟩,⟨⟨⟨Z163,Z6620,Z163,Z163⟩,(R u7 Z1986 7),Z3570,(R Z5251 u86 86)⟩,⟨⟨(R Z621 u14 14),(R Z7143 u116 116),(R Z621 u14 14),(R Z621 u14 14)⟩,Z2295,Z3876,Z5655⟩,⟨Z1032,Z2623,Z4643,Z5968⟩,⟨Z1726,(R u121 Z3059 121),(R (R Z5090 u20 20) u84 84),(R Z6276 u104 104)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),(R Z6743 u104 104),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,(R u121 Z2115 121),Z3651,(R Z5296 u86 86)⟩,⟨⟨(R u7 Z710 7),(R Z7290 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u62 Z2362 62),(R Z4010 u76 76),Z5687⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u62 Z2792 62),(R (R (R Z4761 u20 20) u76 76) u84 84),Z6014⟩,⟨Z1760,(R u126 (R u121 Z3151 121) 126),(R (R (R Z5114 u20 20) u84 84) u93 93),Z6354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6456 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1836,Z3359,(R (R Z5156 u20 20) u84 84)⟩,⟨⟨(R u65 Z424 65),(R (R Z6841 u28 28) u99 99),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u107 Z2219 107),Z3759,Z5488⟩,⟨Z758,Z2472,(R (R Z4162 u20 20) u84 84),Z5768⟩,⟨(R Z1469 u30 30),(R u121 Z2954 121),(R (R Z4818 u76 76) u93 93),(R Z6144 u99 99)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6562 u28 28) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1922 u117 117),Z3469,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩,⟨⟨Z550,(R (R Z6994 u28 28) u99 99),Z550,Z550⟩,Z2259,Z3858,(R Z5544 u93 93)⟩,⟨Z864,Z2560,(R Z4396 u93 93),Z5842⟩,⟨(R u96 (R u88 Z1640 88) 96),(R u57 Z3022 57),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),Z6224⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z6646 u99 99) u116 116),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,(R u71 Z2018 71),Z3591,(R Z5256 u86 86)⟩,⟨⟨(R u78 Z632 78),(R (R Z7165 u104 104) u116 116),(R u78 Z632 78),(R u78 Z632 78)⟩,Z2316,Z3880,Z5662⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z2674,Z4691,Z5976⟩,⟨Z1743,(R (R Z3092 u58 58) u64 64),(R (R Z5096 u20 20) u84 84),Z6294⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z6754 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 (R u107 Z2123 107) 121),Z3689,(R Z5302 u86 86)⟩,⟨⟨(R u7 Z719 7),(R (R Z7613 u99 99) u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2423 u43 43),(R Z4023 u76 76),Z5697⟩,⟨Z1358,(R u119 Z2868 119),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z6024 u116 116)⟩,⟨(R Z1787 u43 43),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126) u128 128),(R (R Z5131 u20 20) u84 84),(R Z6374 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z6394 u116 116),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1819,Z3318,(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R u7 Z336 7),(R Z6762 u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,Z2154,Z3710,Z5444⟩,⟨⟨(R u71 Z733 71),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2435,(R (R (R Z4123 u20 20) u84 84) u86 86),Z5716⟩,⟨Z1375,(R u57 Z2941 57),(R (R Z4777 u76 76) u86 86),(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6476 u104 104),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R Z1865 u99 99) u104 104) u116 116),Z3386,(R (R Z5170 u20 20) u84 84)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6853,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u107 (R Z2237 u99 99) 107),Z3778,(R Z5505 u117 117)⟩,⟨(R u78 Z788 78),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z4176 u20 20) u84 84) u117 117),Z5778⟩,⟨Z1566,(R u121 Z2960 121),(R Z4843 u76 76),Z6172⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6588,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1957,Z3503,(R Z5210 u86 86)⟩,⟨⟨Z561,(R Z7072 u28 28),Z561,Z561⟩,(R u107 Z2270 107),Z3863,(R (R Z5562 u93 93) u117 117)⟩,⟨(R Z938 u20 20),(R Z2586 u58 58),Z4559,(R Z5858 u117 117)⟩,⟨(R u65 Z1692 65),(R u121 Z3046 121),(R (R (R Z5066 u20 20) u84 84) u86 86),Z6248⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6680 u104 104),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z2048,Z3611,(R Z5270 u86 86)⟩,⟨⟨(R u78 Z689 78),Z7224,(R u78 Z689 78),(R u78 Z689 78)⟩,(R Z2344 u110 110),Z3915,Z5670⟩,⟨Z1235,Z2744,(R (R (R (R Z4751 u20 20) u76 76) u84 84) u86 86),Z5996⟩,⟨Z1752,(R (R Z3118 u116 116) u128 128),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z6324 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6416,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1824,Z3324,(R (R Z5147 u20 20) u84 84)⟩,⟨⟨(R u7 Z343 7),Z6789,(R u7 Z343 7),(R u7 Z343 7)⟩,Z2164,Z3735,Z5452⟩,⟨⟨(R u71 Z742 71),(R Z7799 u99 99),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u107 Z2440 107),(R (R (R Z4133 u20 20) u84 84) u93 93),Z5732⟩,⟨Z1390,(R u57 Z2947 57),(R (R Z4782 u76 76) u86 86),Z6092⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6536 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1870 u104 104) u116 116),Z3427,(R (R (R Z5174 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z518 u43 43),(R (R Z6864 u99 99) u104 104),(R Z518 u43 43),(R Z518 u43 43)⟩,(R u107 (R Z2241 u99 99) 107),Z3805,(R (R Z5528 u93 93) u117 117)⟩,⟨(R u1 Z823 1),(R u57 Z2512 57),(R Z4248 u86 86),Z5818⟩,⟨(R u96 Z1585 96),(R u121 Z2964 121),(R Z4883 u76 76),Z6188⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6602 u99 99),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1977,Z3564,(R (R (R Z5231 u86 86) u93 93) u117 117)⟩,⟨⟨Z615,Z7104,Z615,Z615⟩,(R u107 Z2276 107),Z3873,(R (R Z5582 u93 93) u117 117)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z2611 u118 118),Z4624,Z5960⟩,⟨Z1712,(R u121 (R u107 Z3056 107) 121),(R (R (R Z5071 u20 20) u84 84) u86 86),Z6264⟩⟩,⟨⟨⟨Z247,(R Z6724 u99 99),Z247,Z247⟩,Z2083,Z3644,(R (R Z5288 u86 86) u117 117)⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z7275 u99 99),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,(R u62 Z2354 62),(R (R Z3995 u76 76) u93 93),Z5682⟩,⟨(R u121 Z1276 121),(R u62 Z2781 62),(R (R (R Z4757 u20 20) u76 76) u84 84),Z6008⟩,⟨Z1756,(R u62 (R u57 Z3129 57) 62),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z6342 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6440,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1830,Z3351,(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z6813 u104 104),(R u1 Z398 1),(R u1 Z398 1)⟩,Z2186,Z3754,Z5467⟩,⟨⟨(R u71 Z749 71),(R (R Z7828 u99 99) u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2454,(R (R Z4144 u20 20) u84 84),Z5741⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R u121 Z2951 121),(R Z4808 u76 76),Z6114⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6552 u28 28) u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1893,Z3445,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z540 u76 76),(R Z6874 u104 104),(R Z540 u76 76),(R Z540 u76 76)⟩,Z2255,Z3830,(R Z5535 u93 93)⟩,⟨(R u65 Z847 65),(R u121 Z2542 121),(R Z4391 u93 93),Z5838⟩,⟨(R (R Z1605 u87 87) u93 93),Z3018,(R Z4893 u76 76),(R Z6208 u99 99)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6632 u99 99),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1990 7),Z3574,(R Z5252 u86 86)⟩,⟨⟨(R Z623 u14 14),(R (R Z7153 u99 99) u104 104),(R Z623 u14 14),(R Z623 u14 14)⟩,Z2299,Z3877,Z5656⟩,⟨Z1038,(R (R Z2663 u99 99) u116 116),Z4648,Z5970⟩,⟨Z1729,(R u121 (R u107 Z3060 107) 121),(R (R Z5091 u20 20) u84 84),Z6284⟩⟩,⟨⟨⟨(R u7 Z317 7),Z6744,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z2117 121),Z3656,(R Z5297 u86 86)⟩,⟨⟨(R u7 Z713 7),(R (R Z7469 u99 99) u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u62 Z2365 62),(R Z4018 u76 76),Z5693⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R u120 (R u119 Z2856 119) 120),(R (R (R Z4762 u20 20) u76 76) u84 84),Z6016⟩,⟨Z1761,(R u126 (R u121 Z3156 121) 126),(R (R Z5127 u20 20) u84 84),(R Z6362 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6460,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1837,Z3375,(R (R Z5165 u20 20) u84 84)⟩,⟨⟨Z440,(R (R Z6843 u28 28) u104 104),Z440,Z440⟩,(R u107 Z2221 107),Z3760,Z5489⟩,⟨Z776,(R Z2475 u64 64),(R (R Z4163 u20 20) u84 84),Z5769⟩,⟨(R Z1470 u30 30),(R u121 Z2955 121),(R (R Z4819 u76 76) u93 93),Z6148⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6572,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1923 u117 117),Z3471,(R (R Z5185 u20 20) u84 84)⟩,⟨⟨Z551,(R (R Z6999 u28 28) u116 116),Z551,Z551⟩,Z2260,Z3859,(R Z5545 u93 93)⟩,⟨(R u26 Z882 26),Z2576,(R Z4415 u93 93),(R Z5843 u117 117)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R u57 Z3029 57),(R (R (R Z5061 u20 20) u84 84) u86 86),(R Z6226 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6648 u99 99) u116 116),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u119 (R u71 Z2019 71) 119),Z3593,(R Z5257 u86 86)⟩,⟨⟨(R Z651 u93 93),(R Z7170 u116 116),(R Z651 u93 93),(R Z651 u93 93)⟩,Z2318,Z3881,Z5664⟩,⟨Z1083,Z2680,(R Z4715 u117 117),Z5980⟩,⟨Z1744,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z5098 u20 20) u84 84) u117 117),Z6304⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z6757 u99 99),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 (R u107 Z2125 107) 121),Z3691,(R Z5306 u86 86)⟩,⟨⟨(R u7 Z720 7),(R (R Z7616 u99 99) u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u107 Z2428 107),(R Z4026 u76 76),(R Z5698 u117 117)⟩,⟨(R Z1364 u28 28),(R u119 (R (R Z2877 u87 87) u117 117) 119),(R (R (R Z4767 u20 20) u76 76) u84 84),Z6032⟩,⟨Z1788,(R (R Z3232 u55 55) u64 64),(R (R Z5132 u20 20) u84 84),Z6380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15225 ok15225)
