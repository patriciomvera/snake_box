import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s41592 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 909828289194442764) (lf 90117)) (node (lf 95669055742090) (lf 1008916274136809496) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449747535) (lf 112162400469046) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 137998641561608) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1400971) (lf 954848891969896476) (lf 855785094336987158) (lf 1400971)) (node (lf 1080969475564880016) (lf 94568469331996) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232775721031) (lf 126450951569466) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307144792) (lf 137999044624410) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 46730922074117) (lf 1008916276754251848) (lf 999900283755282474) (lf 46730922074117)) (node (lf 34638576148527) (lf 9150666010240467468316) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909905947) (lf 13422641224) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 138003608223814) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 136348502524004) (lf 999917870841004102) (lf 4228112411)) (node (lf 56630687899719) (lf 1116987273641410604) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007331) (lf 1117010363385856086) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 96761721257992) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597573) (lf 3375481) (lf 8781325800401094754324) (lf 1597573)) (node (lf 15906218125) (lf 116554944118808) (lf 15906218125) (lf 15906218125)) (node (lf 62128917192781) (lf 1008906379203444790) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194349) (lf 138004682096648) (lf 16175194349) (lf 16175194349))) (node (node (lf 7527046286980775231620) (lf 9060515880) (lf 82468741365782) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 1116978477548388380) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 918839884214009920) (lf 135804653068439) (lf 135804653068439)) (node (lf 761917) (lf 1130525563401519142) (lf 761917) (lf 761917))) (node (node (lf 47830836387863) (lf 1117004866834595916) (lf 972874282441424944) (lf 47830836387863)) (node (lf 175926223011888) (lf 136347495383080) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241820701) (lf 13690945612) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 76971182751752) (lf 3490077) (lf 3490077))) (node (node (lf 3422871587) (lf 16107233392) (lf 3422871587) (lf 3422871587)) (node (lf 48933166948361) (lf 8486421102795223040044) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911075) (lf 1117015860944044122) (lf 16040911075) (lf 16040911075)) (node (lf 3440973) (lf 1071961172301299720) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 855765297758978068) (lf 1409392645)) (node (lf 16040468655) (lf 7114276888) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 105560230330426) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 1130485979774369812) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 954863185621057590) (lf 999900282681540634) (lf 1695879)) (node (lf 135802505322647) (lf 918820092602056732) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106505241) (lf 12885770304) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 1130511270421233712) (lf 3187075) (lf 3187075))) (node (node (lf 10330573011789929414664) (lf 117656804687958) (lf 1071964475802632260) (lf 10330573011789929414664)) (node (lf 5570617411) (lf 963886874261880872) (lf 5570617411) (lf 5570617411)) (node (lf 12913153249393756454942) (lf 131955086458956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260715) (lf 101165136265224) (lf 3260715) (lf 3260715))) (node (node (lf 1368103) (lf 7113867288) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 94565114265644) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930564976683) (lf 8855473106447699329120) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490135) (lf 130849266335752) (lf 3490135) (lf 3490135)))) (node (node (node (lf 22541129293829) (lf 116557561364504) (lf 8191327227616722354196) (lf 22541129293829)) (node (lf 62126769446953) (lf 868376) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726246480931749908) (lf 116555346772026) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 1130496975025029142) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 112159514787898) (lf 8781505954281794551846) (lf 1812127763)) (node (lf 34638576115739) (lf 1008892084881145884) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311441764553) (lf 8265105225299742343240) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326217) (lf 138004682702958) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 131950724382810) (lf 7969876249829001691198) (lf 15944730714125)) (node (lf 55531042021381) (lf 15435874344) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025212121) (lf 123159530176596) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391803) (lf 101166210138120) (lf 3391803) (lf 3391803))) (node (node (lf 1035927981061849222) (lf 1035927976698888216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 136350985551916) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693645) (lf 131956831289446) (lf 7315693645) (lf 7315693645)) (node (lf 3473761) (lf 8781316788803793485836) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 1071957875780075532) (lf 155655)) (node (lf 33538393350187) (lf 1117002666804314136) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989319) (lf 954863183674900534) (lf 6375989319) (lf 6375989319)) (node (lf 131957436235950) (lf 137999849668616) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 80999653353768227677749252) (lf 85771235917852) (lf 101165136740374) (lf 80999653353768227677749252)) (node (lf 1499315) (lf 7822239228152575868956) (lf 1499315) (lf 1499315)) (node (lf 65427317907527) (lf 868410) (lf 65427317907527) (lf 65427317907527)) (node (lf 17249018041) (lf 999883787524096026) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537312403) (lf 109960491778120) (lf 101166881488944) (lf 10537312403)) (node (lf 11732412989545260630046) (lf 1116987273641295912) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 104576584825608357357961242) (lf 7896161338824648720460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326231) (lf 1130534361910591562) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 1080990363466727526) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821732469624815622) (lf 8265006130714777223212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603345245797105732) (lf 9150593984532266614870) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3211591) (lf 107764488110088) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 3473785) (lf 7969741118750436147220) (lf 1597575)) (node (lf 3288719399) (lf 1117009263874179096) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192721) (lf 1035927976699265078) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363505) (lf 1130485979237498892) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 253959) (lf 136348770959400) (lf 972859988790345750) (lf 253959)) (node (lf 11437512784544503578646) (lf 7896071240443822080028) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108004270019068054) (lf 116561118134336) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056413) (lf 1130507971483648042) (lf 2056413) (lf 2056413))) (node (node (lf 84023517546408279781031942) (lf 116557561413716) (lf 882809992917844030) (lf 84023517546408279781031942)) (node (lf 12953575601) (lf 918844280247222312) (lf 12953575601) (lf 12953575601)) (node (lf 15101304989) (lf 123158993305676) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 792714901499052040) (lf 3227943) (lf 3227943))) (node (node (lf 1368227) (lf 819740897712504856) (lf 1368227) (lf 1368227)) (node (lf 12101460473106039078920) (lf 112161729380396) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16577781927) (lf 126450951569498) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 972885277557686280) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155205) (lf 109960223064075) (lf 7453367392674450538516) (lf 1155205)) (node (lf 12819226791) (lf 1035951066443415576) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 954873077803057210) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 1130500273425743892) (lf 2056419) (lf 2056419))) (node (node (lf 1140957193) (lf 100064886997046) (lf 8781415882289246978086) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 112160655638556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 918844281186779208) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 1130522265537675312) (lf 3252619) (lf 3252619))) (node (node (lf 50029725442067) (lf 1035945571368353878) (lf 130854232637510) (lf 50029725442067)) (node (lf 15235326147) (lf 14227767336) (lf 15235326147) (lf 15235326147)) (node (lf 123160269340878) (lf 963886875604074580) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457325) (lf 909809593067159560) (lf 3457325) (lf 3457325))) (node (node (lf 56628003282983) (lf 918828887084204056) (lf 56628003282983) (lf 56628003282983)) (node (lf 927853687049044106) (lf 9150593961442522431532) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 58830516477995) (lf 131956428636256) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359067) (lf 5682263784414951669772) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926082057) (lf 9060515864) (lf 828747003898052630) (lf 40134926082057)) (node (lf 91882494649641645491159056) (lf 918820090991149084) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510330785989) (lf 1117010363385823290) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 137998776188950) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 9329000506) (lf 91264834388006) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 10469720092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043081) (lf 117661166649416) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326221) (lf 138001460625470) (lf 3326221) (lf 3326221))) (node (node (lf 10478164998020038606868) (lf 123154362826848) (lf 8781623061066245931070) (lf 10478164998020038606868)) (node (lf 117111478853827) (lf 16107044904) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101305049) (lf 14227898452) (lf 15101305049) (lf 15101305049)) (node (lf 3211583) (lf 91264834125832) (lf 3211583) (lf 3211583))) (node (node (lf 162730942472230) (lf 116553870163992) (lf 162730942472230) (lf 162730942472230)) (node (lf 121509793800333) (lf 1116992771199549494) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177901) (lf 136355548954736) (lf 16175177901) (lf 16175177901)) (node (lf 3375461) (lf 675616915288408076) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 6272568606372032331796) (lf 286739)) (node (lf 11068532865974057410602) (lf 112156226453528) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 16040714443) (lf 8265105215404137693238) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 138001460477960) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552868493) (lf 1116978478823964700) (lf 855766397270605846) (lf 112711552868493)) (node (lf 12282388627) (lf 819740900799725596) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 7896107289032050409536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 1130500274633703462) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670533) (lf 954875280248963148) (lf 999900284157935664) (lf 117108525670533)) (node (lf 12886466734) (lf 954863182198259752) (lf 12886466734) (lf 12886466734)) (node (lf 6510321755) (lf 116561923440716) (lf 6510321755) (lf 6510321755)) (node (lf 3162395) (lf 1130534362850115672) (lf 3162395) (lf 3162395))) (node (node (lf 15101075601) (lf 15436177510) (lf 15101075601) (lf 15101075601)) (node (lf 44535120453701) (lf 105564659515436) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808365607) (lf 1117010363385938006) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342663) (lf 118759604551688) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3219847) (lf 792714902975676436) (lf 1335443)) (node (lf 4228243499) (lf 117654455762968) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298487312) (lf 8855473083357955145782) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007735) (lf 1130500272888872972) (lf 1007735) (lf 1007735))) (node (node (lf 81605370723245044590002182) (lf 94567328596012) (lf 747682205236772890) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 864776897476165660) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 117660629778496) (lf 53332287348821) (lf 53332287348821)) (node (lf 140754267504860) (lf 138000118448170) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 963870385950048390) (lf 1035944471588290644) (lf 972881985465417790) (lf 963870385950048390)) (node (lf 17248559289) (lf 109957874253864) (lf 17248559289) (lf 17248559289)) (node (lf 1008927826794610844) (lf 1117004865827799116) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3375401) (lf 81368558239752) (lf 3375401) (lf 3375401))) (node (node (lf 11476983971) (lf 1008892084880637976) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 954857685714108460) (lf 58829174317131) (lf 58829174317131)) (node (lf 16711999689) (lf 136347495776346) (lf 16711999689) (lf 16711999689)) (node (lf 3391829) (lf 5369282568) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1613957) (lf 85771235328024) (lf 972858889278636052) (lf 1613957)) (node (lf 1450033) (lf 15033171992) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 112156226453562) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859763) (lf 1130514567077117972) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 100064887078966) (lf 101166210400294) (lf 5435957257)) (node (lf 16711622839) (lf 954848890023739420) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 7896161336625625464904) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 138001864130628) (lf 3482023) (lf 3482023))) (node (node (lf 85232590831888008332066826) (lf 1080981567373705302) (lf 118759604551760) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 7114276904) (lf 1613893) (lf 1613893)) (node (lf 14967029966) (lf 116554944168020) (lf 14967029966) (lf 14967029966)) (node (lf 3244337) (lf 1071939182068416520) (lf 3244337) (lf 3244337))) (node (node (lf 88859811084653856798556166) (lf 1080958476085461016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 1080958476085919788) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 131948912394340) (lf 1941613) (lf 1941613)) (node (lf 3162463) (lf 828743704692031500) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79791760605869320014209030) (lf 9060565016) (lf 7010510428015306260502) (lf 79791760605869320014209030)) (node (lf 106114751766673) (lf 6715389547731715719196) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 131948912263226) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 1130534358420930582) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 963875882433953856) (lf 972868784883367974) (lf 12013723795)) (node (lf 4094124061) (lf 123155772080156) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930377) (lf 123158724870216) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260687) (lf 138001863196740) (lf 3260687) (lf 3260687))) (node (node (lf 14832345243) (lf 1117015861950873696) (lf 972885277557784644) (lf 14832345243)) (node (lf 117111478853765) (lf 819749696892747820) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 1080980466318524500) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 882798990016725000) (lf 3375425) (lf 3375425))) (node (node (lf 58827026571307) (lf 900825483422728216) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062962225558880396) (lf 7527172402059630149686) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929895) (lf 138000521404464) (lf 62129856929895) (lf 62129856929895)) (node (lf 3506533) (lf 828753600296828940) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 675621312663830548) (lf 1106053)) (node (lf 130304007577771) (lf 1080976068271767576) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192783) (lf 100062269751350) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 138002265882632) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6346382602072256233604) (lf 109960223064104) (lf 882787995034877974) (lf 6346382602072256233604)) (node (lf 12349489300) (lf 918820090991296540) (lf 12349489300) (lf 12349489300)) (node (lf 135804653084887) (lf 8855337980866691924032) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007725) (lf 137999849930790) (lf 1007725) (lf 1007725))) (node (node (lf 1237015) (lf 1035940073541779532) (lf 882802288686039088) (lf 1237015)) (node (lf 35738356260913) (lf 109955995090984) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321749) (lf 117661435084876) (lf 6510321749) (lf 6510321749)) (node (lf 3326235) (lf 101164465094664) (lf 3326235) (lf 3326235))) (node (node (lf 123158188490896) (lf 1106026) (lf 123158188490896) (lf 123158188490896)) (node (lf 44535120453641) (lf 109962706092076) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 9150666042126304673878) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 104458302767112) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 3441021) (lf 101165002440724) (lf 1089541)) (node (lf 7449600047) (lf 1117010363385823256) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 131953610063926) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 1130514566540247052) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 100064886734902) (lf 855785094605422618) (lf 1695889)) (node (lf 135802102669463) (lf 7822320292945868685340) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 123158187999296) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952545) (lf 101166881873968) (lf 17248952545) (lf 17248952545))) (node (node (lf 48929945346069) (lf 14228185172) (lf 909834889216999492) (lf 48929945346069)) (node (lf 4765294659) (lf 112156897542184) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 1080976068272013388) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522857) (lf 1071938082556772360) (lf 3522857) (lf 3522857))) (node (node (lf 15235113123) (lf 3892641816) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 8265105209906579554348) (lf 58829979639883) (lf 58829979639883)) (node (lf 16644882632) (lf 123152416669792) (lf 16644882632) (lf 16644882632)) (node (lf 3539285) (lf 111056043720712) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 109960223064088) (lf 7969903248337021779988) (lf 319495)) (node (lf 35737416605737) (lf 819224) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972254741) (lf 13690830906) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 1130525562193559572) (lf 958565) (lf 958565))) (node (node (lf 1450129) (lf 1080963975187660854) (lf 999900283486847014) (lf 1450129)) (node (lf 34638710399019) (lf 963856088875843612) (lf 34638710399019) (lf 34638710399019)) (node (lf 103971162662587912732344344) (lf 8486457146985404858440) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211529) (lf 12349038672) (lf 3211529) (lf 3211529))) (node (node (lf 10470252682) (lf 14362435670) (lf 1071975470918910040) (lf 10470252682)) (node (lf 55530505183301) (lf 15033172008) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 8486511196778003169364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408183) (lf 84667093172232) (lf 3408183) (lf 3408183))) (node (node (lf 127005875298467) (lf 918834384642424856) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 126455380754476) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 16107044964) (lf 7315742765) (lf 7315742765)) (node (lf 3342687) (lf 7453151215494289850380) (lf 3342687) (lf 3342687)))) (node (node (node (lf 352267) (lf 1138712) (lf 7969759134248457289750) (lf 352267)) (node (lf 864788446912544912) (lf 8264916049926136627228) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 972894631594852500) (lf 123152416636986) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2039929) (lf 1130500273828397082) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 918844284475113544) (lf 101166478835754) (lf 7748434236364146507923)) (node (lf 1564735) (lf 8855473069064303984668) (lf 1564735) (lf 1564735)) (node (lf 1117015867454570696) (lf 1117002666804543560) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3195157) (lf 1130534361507938372) (lf 3195157) (lf 3195157))) (node (node (lf 14832345237) (lf 126452897726564) (lf 1071967769371164742) (lf 14832345237)) (node (lf 918844288368394372) (lf 864785690750566444) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7181492323) (lf 136353669906516) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 1071950177184858120) (lf 3506497) (lf 3506497))) (node (node (lf 90068884478223274941366282) (lf 918844280247222296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 109963377180726) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995246) (lf 138003608412254) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3424615) (lf 792710505600253964) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 101164465651724) (lf 155653)) (node (lf 94569476931722) (lf 109957874253848) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 7896161326730020814902) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 82471626653704) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1663115) (lf 963856091224653852) (lf 882806692101259286) (lf 1663115)) (node (lf 1080969475564863632) (lf 819740897981153308) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232775720983) (lf 1080990361923141690) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130777) (lf 1130514567479771162) (lf 16712130777) (lf 16712130777))) (node (node (lf 10182728842672787832836) (lf 109960223293512) (lf 1071957877793341482) (lf 10182728842672787832836)) (node (lf 96111964126363120197550110) (lf 131951865233436) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909840411) (lf 9150666034429723279432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 138004682096710) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 1106020) (lf 1071978764487606342) (lf 6375596059)) (node (lf 56630687883331) (lf 11543199788) (lf 56630687883331) (lf 56630687883331)) (node (lf 126459072495778) (lf 14362034262) (lf 126459072495778) (lf 126459072495778)) (node (lf 3227973) (lf 96762392346632) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138823) (lf 3408249) (lf 828753600833699860) (lf 1138823)) (node (lf 1062946280693907596) (lf 1035944469373550616) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395921) (lf 8855446061760190873654) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107185) (lf 666609718516678668) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 253969) (lf 126452897726504) (lf 972859988790263830) (lf 253969)) (node (lf 65425170161703) (lf 10469457948) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621101266) (lf 112163071557696) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 14020074998952721350716) (lf 1130534359494672422) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 47832447000599) (lf 13691314252) (lf 7969903263730184568880) (lf 47832447000599)) (node (lf 106115691389105) (lf 475176) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241755165) (lf 1008918473428697164) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 972854491231649800) (lf 3522845) (lf 3522845))) (node (node (lf 6644097059) (lf 16107266160) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852041) (lf 918828889097732140) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007335) (lf 15033172058) (lf 15504007335) (lf 15504007335)) (node (lf 3457357) (lf 107756837699592) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 9059893259) (lf 855765298430066708) (lf 4630618117)) (node (lf 11745452199) (lf 136347495645208) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1116998268757737530) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 1130488178797658132) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 954863185889493046) (lf 8191210137324945391642) (lf 1695919)) (node (lf 7010591510958326464662) (lf 8486421093999130017820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882073) (lf 131954281152576) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 138000521019440) (lf 3195139) (lf 3195139))) (node (node (lf 1261056275853262856) (lf 117657073123414) (lf 12348686406) (lf 1261056275853262856)) (node (lf 6644359235) (lf 116554944118824) (lf 6644359235) (lf 6644359235)) (node (lf 12913153249393488019486) (lf 136353133035596) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309867) (lf 855766396733407240) (lf 3309867) (lf 3309867))) (node (node (lf 30239321546787) (lf 131948911853592) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291233317385788735498) (lf 11543461932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 9150621011627589025888) (lf 61030076801099) (lf 61030076801099)) (node (lf 3178841) (lf 999917870841004040) (lf 3178841) (lf 3178841)))) (node (node (node (lf 22541666164741) (lf 117656804573208) (lf 8781623037976501747732) (lf 22541666164741)) (node (lf 91880723694654925561987088) (lf 1117024657037197336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400518164) (lf 14227767354) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 1130500273559961622) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422740499) (lf 9060433978) (lf 882796791127900198) (lf 3422740499)) (node (lf 34638576050203) (lf 85768618590236) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043093) (lf 963880278131654728) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178765) (lf 1130511271360757822) (lf 3178765) (lf 3178765))) (node (node (lf 51129237069845) (lf 136348502523994) (lf 104458973921342) (lf 51129237069845)) (node (lf 97926090784102505085681668) (lf 131948912394280) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321437) (lf 1035944469373681748) (lf 15101321437) (lf 15101321437)) (node (lf 3440955) (lf 855775192826560520) (lf 3440955) (lf 3440955))) (node (node (lf 1035927981531652230) (lf 1116992771199516696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871749) (lf 864791188308705334) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693613) (lf 136354877866086) (lf 7315693613) (lf 7315693613)) (node (lf 3490145) (lf 828744804203675660) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3309935) (lf 7969849200743446724620) (lf 155659)) (node (lf 26941055131661) (lf 13422362648) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 9150539923744552026166) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317645164718) (lf 138000118136840) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000833945388945089052676) (lf 1035913685262712860) (lf 972878684648833046) (lf 81000833945388945089052676)) (node (lf 1466531) (lf 7896026204447548293148) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 16107044922) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956054201) (lf 1130525562596212762) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117108525670547) (lf 1080973870792310856) (lf 909828291610361904) (lf 117108525670547)) (node (lf 106115691372719) (lf 11543085096) (lf 106115691372719) (lf 106115691372719)) (node (lf 104576584825608357357895706) (lf 954875277900152908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424537) (lf 138003205521488) (lf 3424537) (lf 3424537))) (node (node (lf 12953297041) (lf 1117019160485757030) (lf 12953297041) (lf 12953297041)) (node (lf 98531217821735768226848774) (lf 864785693166534700) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603345246266892356) (lf 123159664394326) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3227975) (lf 12348604424) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 3506553) (lf 828755799856988180) (lf 1204363)) (node (lf 4228259887) (lf 14227767320) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487368) (lf 100062672486454) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175177905) (lf 1130488178260787212) (lf 16175177905) (lf 16175177905))) (node (node (lf 385055) (lf 1105960) (lf 999881586957221910) (lf 385055)) (node (lf 11437512780695877238806) (lf 864776896402423836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568621101206) (lf 963875879414054976) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2105581) (lf 1130511270018580522) (lf 2105581) (lf 2105581))) (node (node (lf 118209782145171) (lf 1008922873824018516) (lf 104465953243198) (lf 118209782145171)) (node (lf 17248559295) (lf 954873077803057192) (lf 17248559295) (lf 17248559295)) (node (lf 14832804045) (lf 1035940071327170636) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 101165002031112) (lf 3260711) (lf 3260711))) (node (node (lf 1400995) (lf 85765799510040) (lf 1400995) (lf 1400995)) (node (lf 14564270277) (lf 7896161321232462676012) (lf 14564270277) (lf 14564270277)) (node (lf 1108016365720846502) (lf 1080990361923141722) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244369) (lf 999906875724562440) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 117656804573195) (lf 882786896194338836) (lf 13221601413)) (node (lf 16040452263) (lf 123152416636952) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 109957203165242) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 138001058529300) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 1008906381149601846) (lf 828759099599880230) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 954848888949997596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 8486421118188385828936) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 1130525564072607792) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 117656804737110) (lf 111063023091786) (lf 50031738724379)) (node (lf 14161633475) (lf 1117010363385823272) (lf 14161633475) (lf 14161633475)) (node (lf 15034212566) (lf 9150548947436481200212) (lf 15034212566) (lf 15034212566)) (node (lf 3522861) (lf 82468740972552) (lf 3522861) (lf 3522861))) (node (node (lf 56628540153895) (lf 954857684640038936) (lf 56628540153895) (lf 56628540153895)) (node (lf 113263389532298) (lf 123156845821996) (lf 113263389532298) (lf 113263389532298)) (node (lf 109412288176133265261609034) (lf 136354475212896) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391835) (lf 6124985642184786214924) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79790579942186610048679940) (lf 9328951320) (lf 7010456384819777716246) (lf 79790579942186610048679940)) (node (lf 106114751783085) (lf 85767947091996) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 14362001466) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 1130514567211335702) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 136348770959418) (lf 972868784883286054) (lf 12013707411)) (node (lf 94905178115550791936065562) (lf 1008892085149630492) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622493385) (lf 1035937872303833160) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162383) (lf 1130522266477199422) (lf 3162383) (lf 3162383))) (node (node (lf 10478164998020038557708) (lf 1035951068658057312) (lf 107757508804676) (lf 10478164998020038557708)) (node (lf 117111747289283) (lf 16643981352) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248821465) (lf 1035944469642133588) (lf 17248821465) (lf 17248821465)) (node (lf 3277119) (lf 972868784883023880) (lf 3277119) (lf 3277119))) (node (node (lf 162730472685576) (lf 123151745237016) (lf 162730472685576) (lf 162730472685576)) (node (lf 130305886822541) (lf 12214288438) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 137999045009434) (lf 15906480301) (lf 15906480301)) (node (lf 3391845) (lf 6272586616372495335436) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3441009) (lf 6493929535256949604372) (lf 548883)) (node (lf 11068532865974057410572) (lf 1008918473160097816) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16040845519) (lf 963870382527004726) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 138001863180296) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093893) (lf 10470088732) (lf 855766397941694486) (lf 112710479093893)) (node (lf 1515699) (lf 100066027552796) (lf 1515699) (lf 1515699)) (node (lf 103367511405016791359471638) (lf 900825484630753344) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007723) (lf 138001058676774) (lf 1007723) (lf 1007723))) (node (node (lf 14295474325) (lf 963882479503720524) (lf 1071957878195994672) (lf 14295474325)) (node (lf 105565935550638) (lf 963870381587218472) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241869909) (lf 8265105227498765598796) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 1130534363252768862) (lf 3195163) (lf 3195163))) (node (node (lf 12886179984) (lf 131950455947370) (lf 12886179984) (lf 12886179984)) (node (lf 48933166964805) (lf 7527172396562072010796) (lf 48933166964805) (lf 48933166964805)) (node (lf 56631493189671) (lf 14362116182) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424585) (lf 122058139484168) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597587) (lf 3375485) (lf 792714903646765076) (lf 1597587)) (node (lf 7449468971) (lf 1035945568885194776) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298454544) (lf 126456051843126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 138001058463756) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 963864887317676076) (lf 7969741122048971030554) (lf 1187979)) (node (lf 105015777091735) (lf 9150449837458353291292) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 1008911876090445888) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018097) (lf 1130522265135022122) (lf 17249018097) (lf 17249018097))) (node (node (lf 117659959222406) (lf 116557561544788) (lf 999903583229689918) (lf 117659959222406)) (node (lf 17248559281) (lf 13422362664) (lf 17248559281) (lf 17248559281)) (node (lf 1826911) (lf 13691027532) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 81369229328392) (lf 3408169) (lf 3408169))) (node (node (lf 12013854883) (lf 1116978477548142616) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 954857686116761644) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712081609) (lf 868442) (lf 16712081609) (lf 16712081609)) (node (lf 3424597) (lf 118753161953288) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 9060024344) (lf 999880487445512212) (lf 1105927)) (node (lf 26941189365801) (lf 126450683117592) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 112156897542202) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 81371712847892) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1035927978913873974) (lf 909828290939273254) (lf 5436219409)) (node (lf 136902151184567) (lf 9150539909450900865052) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287234073) (lf 954873078205808712) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 16845832262) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897477251082) (lf 1117010364392734806) (lf 122058139484240) (lf 85232590957989897477251082)) (node (lf 42336097181763) (lf 737320) (lf 42336097181763) (lf 42336097181763)) (node (lf 1843297) (lf 116555346821204) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 101165404733448) (lf 3309873) (lf 3309873))) (node (node (lf 88859811120682653817520134) (lf 1116987273641295896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 1116987273641754668) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194667) (lf 136347495776356) (lf 7584194667) (lf 7584194667)) (node (lf 3244383) (lf 7010429357724455305228) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1138699) (lf 131950455947288) (lf 7969741119849947774998) (lf 1138699)) (node (lf 132504104607917) (lf 774704901707366428) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330671253) (lf 136347495645242) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 1130494776270176282) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1008911878707740736) (lf 8191327237512327004198) (lf 14161207443)) (node (lf 4362575917) (lf 1035913683048103964) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627905638600) (lf 1035937872303915080) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3293455) (lf 138001863278660) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 15033171975) (lf 999906875724660804) (lf 86322065875085)) (node (lf 117111747289221) (lf 819749697295401004) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 14227947604) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 93463186325512) (lf 3408193) (lf 3408193))) (node (node (lf 58827831877675) (lf 1035933474257109016) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097464460) (lf 900819987072614454) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856929871) (lf 138001460928574) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539301) (lf 7969741114352389636108) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 7453160227091591118868) (lf 1138821)) (node (lf 11611234445) (lf 13690830872) (lf 11611234445) (lf 11611234445)) (node (lf 53331750395977) (lf 12214550582) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662171728) (lf 16844980232) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7526974222789667537028) (lf 116557292929064) (lf 7453367393773962166294) (lf 7526974222789667537028)) (node (lf 1499191) (lf 85767947239452) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 109964048269376) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007677) (lf 1130514568285077542) (lf 1007677) (lf 1007677))) (node (node (lf 30238247673875) (lf 112157300195335) (lf 882802289357127728) (lf 30238247673875)) (node (lf 1441187619047702576) (lf 6040272936) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321741) (lf 112156897656908) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 882782497342062600) (lf 3375389) (lf 3375389))) (node (node (lf 15033958544) (lf 868363) (lf 15033958544) (lf 15033958544)) (node (lf 48933166964745) (lf 7822338316140471222316) (lf 48933166964745) (lf 48933166964745)) (node (lf 65427854647335) (lf 131955757547606) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244363) (lf 104458973855752) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 3473789) (lf 101165002522644) (lf 872488965)) (node (lf 11879702699) (lf 14362001432) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 136351656640566) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 137998105182220) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 900819990092513334) (lf 882806692369694746) (lf 1433739)) (node (lf 105015642841255) (lf 900805693421453340) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 105560230625344) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952513) (lf 101166881923120) (lf 17248952513) (lf 17248952513))) (node (node (lf 48929945346057) (lf 14228217940) (lf 107764488208452) (lf 48929945346057)) (node (lf 5033730115) (lf 112157300195368) (lf 5033730115) (lf 5033730115)) (node (lf 52232909938719) (lf 1117004865827848268) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162411) (lf 747680004065902600) (lf 3162411) (lf 3162411))) (node (node (lf 1417379) (lf 105557411561496) (lf 1417379) (lf 1417379)) (node (lf 58829979607107) (lf 963864884968865836) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355549855944) (lf 1080987063388242016) (lf 136355549855944) (lf 136355549855944)) (node (lf 3359063) (lf 972888576092618760) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 112159246352408) (lf 972858889278717972) (lf 581639)) (node (lf 62125695672361) (lf 1080990361923141656) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632900) (lf 963886874261880890) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958549) (lf 1130534358286712852) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 1116992772206690358) (lf 1071957877524906022) (lf 1204243)) (node (lf 34638710399003) (lf 8855401011470265925660) (lf 34638710399003) (lf 34638710399003)) (node (lf 103972048137830297584074776) (lf 954873079279550536) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227913) (lf 16845832272) (lf 3227913) (lf 3227913))) (node (node (lf 85772310036618) (lf 123154631229530) (lf 1071978769453793374) (lf 85772310036618)) (node (lf 42336097181701) (lf 7114358824) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401457348696) (lf 1008922871877861460) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424567) (lf 84667764260872) (lf 3424567) (lf 3424567))) (node (node (lf 127005875364007) (lf 954863182198259736) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947140) (lf 1080958476085968940) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194661) (lf 16643981412) (lf 7584194661) (lf 7584194661)) (node (lf 3375457) (lf 666609716033650700) (lf 3375457) (lf 3375457)))) (node (node (node (lf 614411) (lf 819740903148535836) (lf 828759098526138390) (lf 614411)) (node (lf 1080969475564880044) (lf 774704904525938716) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990909030104334484) (lf 15033172026) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988264583256) (lf 138001058578458) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220629) (lf 954873081225707592) (lf 909828291207708714) (lf 1220629)) (node (lf 35738356244535) (lf 126454307012636) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117015867454554312) (lf 13422592072) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227925) (lf 138002265882694) (lf 3227925) (lf 3227925))) (node (node (lf 14832345229) (lf 9329000548) (lf 118753162035270) (lf 14832345229)) (node (lf 954873085387358340) (lf 918828887084318764) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6913024067) (lf 1008923970718351446) (lf 6913024067) (lf 6913024067)) (node (lf 3522881) (lf 101166881308680) (lf 3522881) (lf 3522881))) (node (node (lf 90068884532267570048622602) (lf 954873077803057176) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 7822338321638029361206) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 137998104625160) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3457383) (lf 7969786150348663422988) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 972878683977744396) (lf 286725)) (node (lf 95668988559498) (lf 1035937872303685656) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989323) (lf 954863182601158710) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058031) (lf 137998775795720) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 85770967400476) (lf 101165136658454) (lf 1155085)) (node (lf 1466419) (lf 7379517370382741323804) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 15435874362) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130745) (lf 137999044706330) (lf 16712130745) (lf 16712130745))) (node (node (lf 83418980732527781374738436) (lf 109960491728968) (lf 855785096081817648) (lf 83418980732527781374738436)) (node (lf 11732417495893935505438) (lf 136349911810076) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 50033349713947) (lf 131954818023496) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 138002265931850) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 819211) (lf 999910174259544138) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 7527136367765052981292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134604257418382426180) (lf 1008923970986836054) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342661) (lf 972874282441244680) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204359) (lf 3424633) (lf 747678906701889556) (lf 1204359)) (node (lf 1433647) (lf 116555346771992) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 9150593966940080570422) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952559) (lf 666609718919331852) (lf 17248952559) (lf 17248952559))) (node (node (lf 253963) (lf 126450682626059) (lf 909809593470238742) (lf 253963)) (node (lf 65424633159703) (lf 7379562406379015110684) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962176150) (lf 954868680830386240) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105595) (lf 1130500274902138922) (lf 2105595) (lf 2105595))) (node (node (lf 84022336846697872777953286) (lf 13691347020) (lf 972874282441506864) (lf 84022336846697872777953286)) (node (lf 12953575609) (lf 900825483422728232) (lf 12953575609) (lf 12953575609)) (node (lf 15101305045) (lf 1008918473831350348) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 675621309442588680) (lf 3162407) (lf 3162407))) (node (node (lf 3422904355) (lf 16644104312) (lf 3422904355) (lf 3422904355)) (node (lf 12101460469257547055112) (lf 8855355984270085161004) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577847527) (lf 7114358874) (lf 16577847527) (lf 16577847527)) (node (lf 3490125) (lf 909834881834975240) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 9060024331) (lf 7969849205141493235732) (lf 4630683653)) (node (lf 12819226795) (lf 737304) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 12885426234) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 1130494775867523092) (lf 2023635) (lf 2023635))) (node (node (lf 927837190414745734) (lf 963870384875814966) (lf 882790194058133530) (lf 927837190414745734)) (node (lf 9076653869361651925158) (lf 918820093004709916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 136352327729216) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 1130514568956166192) (lf 3219847) (lf 3219847))) (node (node (lf 1261056275853246472) (lf 1035945571099918422) (lf 118759604551750) (lf 1261056275853246472)) (node (lf 13624713411) (lf 116555346772008) (lf 13624713411) (lf 13624713411)) (node (lf 12913148743045081579550) (lf 8265105231896812109908) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326251) (lf 882787994900283400) (lf 3326251) (lf 3326251))) (node (node (lf 56627600613411) (lf 327704) (lf 56627600613411) (lf 56627600613411)) (node (lf 113813212455107) (lf 1008900881242652716) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076801067) (lf 126458870415456) (lf 61030076801067) (lf 61030076801067)) (node (lf 3227993) (lf 1071975465952673800) (lf 3227993) (lf 3227993)))) (node (node (node (lf 40133852209157) (lf 123154362794008) (lf 6125012669280108625942) (lf 40133852209157)) (node (lf 91882494582086001678942224) (lf 16107044888) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530437) (lf 117653784674362) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 138001058545686) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 9328951354) (lf 882796791798988838) (lf 5570224147)) (node (lf 32439015923739) (lf 85769021243420) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622509769) (lf 963880278534307912) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195149) (lf 138001460543550) (lf 3195149) (lf 3195149))) (node (node (lf 33537051025421) (lf 1106010) (lf 972881979022819390) (lf 33537051025421)) (node (lf 97926681079912863791333380) (lf 868392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321433) (lf 116555346903124) (lf 15101321433) (lf 15101321433)) (node (lf 3506491) (lf 882796790993436680) (lf 3506491) (lf 3506491))) (node (node (lf 8486322024707295297670) (lf 12214255640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 900819985864540214) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 16107044970) (lf 7315497005) (lf 7315497005)) (node (lf 3514795) (lf 7231799293808627335180) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3342703) (lf 7969903243938975268876) (lf 286731)) (node (lf 59926672416811) (lf 954875276826345496) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862223) (lf 116560447045686) (lf 7449862223) (lf 7449862223)) (node (lf 131957436039342) (lf 138000520839176) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81000834017446539126980612) (lf 85771235967004) (lf 999900282413105174) (lf 81000834017446539126980612)) (node (lf 1466515) (lf 819740900128636956) (lf 1466515) (lf 1466515)) (node (lf 65426780905495) (lf 16643981370) (lf 65426780905495) (lf 65426780905495)) (node (lf 16711884985) (lf 1130534358689366042) (lf 16711884985) (lf 16711884985))) (node (node (lf 14295408787) (lf 13422878792) (lf 101166881570864) (lf 14295408787)) (node (lf 105565935550638) (lf 900819985864507432) (lf 105565935550638) (lf 105565935550638)) (node (lf 104576584816600607743361050) (lf 8486457149184428113996) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3490073) (lf 138003608223824) (lf 3490073) (lf 3490073))) (node (node (lf 15100780689) (lf 15436144742) (lf 15100780689) (lf 15100780689)) (node (lf 98531217821735768159698950) (lf 864785693569187884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 117654858530902) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 111063023042568) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 3539321) (lf 7969759133148945661972) (lf 1335435)) (node (lf 7449485359) (lf 117653784674328) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 1080963973644058678) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248952497) (lf 1130494775330652172) (lf 17248952497) (lf 17248952497))) (node (node (lf 647199) (lf 1138728) (lf 8781623039076013375510) (lf 647199)) (node (lf 101717107957927) (lf 8265006121918684200988) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 8265105220901695832128) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105565) (lf 138000118366250) (lf 2105565) (lf 2105565))) (node (node (lf 100065692762246) (lf 1008922874092453972) (lf 909831590682116158) (lf 100065692762246)) (node (lf 12953526449) (lf 963880277192015912) (lf 12953526449) (lf 12953526449)) (node (lf 14832803997) (lf 112157300392012) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 855765297221763080) (lf 3309863) (lf 3309863))) (node (node (lf 1466531) (lf 900805692213133336) (lf 1466531) (lf 1466531)) (node (lf 14497161412) (lf 954857685043019820) (lf 14497161412) (lf 14497161412)) (node (lf 16712081639) (lf 15435874394) (lf 16712081639) (lf 16712081639)) (node (lf 3342673) (lf 1071964470836232200) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1220741) (lf 123154362793995) (lf 909808493555925012) (lf 1220741)) (node (lf 16040583343) (lf 1080987063388209176) (lf 16040583343) (lf 16040583343)) (node (lf 963886882651390098) (lf 1035937872303685690) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056371) (lf 1130507970007253012) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 1008906381418037302) (lf 855785095410728998) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 8265096193911231774748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 918844282260521032) (lf 48933972287513) (lf 48933972287513)) (node (lf 3350935) (lf 1130534360165761072) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 117654858416139) (lf 972888582535184458) (lf 50031738740763)) (node (lf 15235375299) (lf 14362001448) (lf 15235375299) (lf 15235375299)) (node (lf 15034212558) (lf 117661971955796) (lf 15034212558) (lf 15034212558)) (node (lf 3178801) (lf 972859988789870600) (lf 3178801) (lf 3178801))) (node (node (lf 56628540137507) (lf 1008900880973791256) (lf 56628540137507) (lf 56628540137507)) (node (lf 112163810721930) (lf 1035922479141126188) (lf 112163810721930) (lf 112163810721930)) (node (lf 109412288176133265261609002) (lf 1080990361923141732) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440987) (lf 6272559594774731063308) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760533807327459983364) (lf 126452897726488) (lf 8191048005539336503318) (lf 79791760533807327459983364)) (node (lf 132503030849709) (lf 1008892084880736284) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237829) (lf 6711623738) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130775) (lf 137998776270870) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 1105978) (lf 999890383050162214) (lf 14161191059)) (node (lf 4362575931) (lf 1008892085552283676) (lf 4362575931) (lf 4362575931)) (node (lf 136904298930389) (lf 13422510152) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 1130525565012131902) (lf 3211535) (lf 3211535))) (node (node (lf 10537361557) (lf 123154631311456) (lf 972885277557702724) (lf 10537361557)) (node (lf 117111747322053) (lf 819749694074175532) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942040) (lf 8855473099850629562452) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309887) (lf 999890383049900040) (lf 3309887) (lf 3309887))) (node (node (lf 162730942472200) (lf 6711361560) (lf 162730942472200) (lf 162730942472200)) (node (lf 1062970472097464516) (lf 7379562420672666271798) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957301805228) (lf 137999850315814) (lf 131957301805228) (lf 131957301805228)) (node (lf 3424613) (lf 828747003226963980) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 828744804740546580) (lf 548899)) (node (lf 11879686315) (lf 112156897542168) (lf 11879686315) (lf 11879686315)) (node (lf 130856783569098) (lf 9150548930943806783542) (lf 130856783569098) (lf 130856783569098)) (node (lf 62129856946257) (lf 16844898312) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112711552835717) (lf 10470121500) (lf 7969849206241004863510) (lf 112711552835717)) (node (lf 1466517) (lf 864776894657544220) (lf 1466517) (lf 1466517)) (node (lf 122610110882003) (lf 8265042170506912530496) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007707) (lf 1130507971215212582) (lf 1007707) (lf 1007707))) (node (node (lf 14295408773) (lf 1008918476045942860) (lf 855780690921766960) (lf 14295408773)) (node (lf 12819284142) (lf 1080963973643681832) (lf 12819284142) (lf 12819284142)) (node (lf 6241869901) (lf 963882477154910284) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 666609712007053320) (lf 3244315) (lf 3244315))) (node (node (lf 15033663632) (lf 131950724382826) (lf 15033663632) (lf 15033663632)) (node (lf 40136939708425) (lf 900814490185564204) (lf 40136939708425) (lf 40136939708425)) (node (lf 65428391780423) (lf 126458199326806) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490121) (lf 130854232637448) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597603) (lf 3391869) (lf 7969786154746709934100) (lf 1597603)) (node (lf 4228243495) (lf 117654858416152) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461164236816) (lf 1080963973644107830) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 1130507969470382092) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 828755800259641370) (lf 1187975)) (node (lf 101717107859607) (lf 105563585773596) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 12885639232) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018081) (lf 1130525563669954602) (lf 17249018081) (lf 17249018081))) (node (node (lf 963870385950048390) (lf 1080980467862077524) (lf 1071961177267748926) (lf 963870385950048390)) (node (lf 1153027620231119024) (lf 954875276826345512) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332690034775) (lf 8855473095452583051340) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424553) (lf 972858889278226440) (lf 3424553) (lf 3424553))) (node (node (lf 15235080355) (lf 10469212184) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 9150539918246993887276) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644964582) (lf 16107044954) (lf 16644964582) (lf 16644964582)) (node (lf 3473749) (lf 122052099489800) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 100064618266648) (lf 1071938082557181972) (lf 73735)) (node (lf 35737416622121) (lf 7114358808) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076869) (lf 112157300195386) (lf 51133264076869) (lf 51133264076869)) (node (lf 1126035161941164210) (lf 81372115501076) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1187981) (lf 1035927979182309430) (lf 101166210482214) (lf 1187981)) (node (lf 16711688377) (lf 116558702215196) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769369) (lf 8265096218100487585864) (lf 66526963769369) (lf 66526963769369)) (node (lf 3547567) (lf 138002266783818) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 14362402902) (lf 130854232637520) (lf 85232590957989897410068490)) (node (lf 55531042021443) (lf 123152416636968) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690051153) (lf 14227816532) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326257) (lf 855768595756695560) (lf 3326257) (lf 3326257))) (node (node (lf 88859811120685952419553286) (lf 11543085080) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 11543543852) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742821) (lf 868452) (lf 7315742821) (lf 7315742821)) (node (lf 3277151) (lf 7231790286609372577804) (lf 3277151) (lf 3277151)))) (node (node (node (lf 106507) (lf 136348502523928) (lf 8191102048734865047574) (lf 106507)) (node (lf 132503030833297) (lf 7084324429206577840156) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573217476) (lf 737338) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577650871) (lf 765696606900404250) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 12886007872) (lf 828759099868315690) (lf 12013756563)) (node (lf 4362575901) (lf 85769021325340) (lf 4362575901) (lf 4362575901)) (node (lf 1117015867454570708) (lf 109958277136456) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326223) (lf 1130522266879852612) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230797) (lf 15033491552) (lf 111056043720774) (lf 121506572230797)) (node (lf 954875284611965122) (lf 9150404810258172526636) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6778806339) (lf 9150666041026793046100) (lf 6778806339) (lf 6778806339)) (node (lf 3440961) (lf 93463857414152) (lf 3440961) (lf 3440961))) (node (node (lf 58827831894059) (lf 1080969471201902616) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854107422429315212) (lf 8265042165009354391606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856897071) (lf 16845283398) (lf 62129856897071) (lf 62129856897071)) (node (lf 3359079) (lf 828755799320117260) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 675621313334919188) (lf 1204357)) (node (lf 11879686285) (lf 963886874261880856) (lf 11879686285) (lf 11879686285)) (node (lf 62127843418185) (lf 1008906378800791606) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662171696) (lf 138003205521416) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7527046280383705464964) (lf 117656804573224) (lf 882787995705966614) (lf 7527046280383705464964)) (node (lf 34638307680295) (lf 85768618328092) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415255) (lf 8265060184905422045248) (lf 135804250415255) (lf 135804250415255)) (node (lf 893021) (lf 137999850012710) (lf 893021) (lf 893021))) (node (node (lf 47830433718291) (lf 112157300195339) (lf 7969876242132420296752) (lf 47830433718291)) (node (lf 175926223028284) (lf 6711361576) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321693) (lf 112157300310092) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 76970511663112) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 1138794) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 918828888023990316) (lf 48933703852101) (lf 48933703852101)) (node (lf 13208400242012121219110) (lf 136353804124246) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342667) (lf 972881979022753800) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 972878684514615316) (lf 1409359877)) (node (lf 11879702695) (lf 123151745499160) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 900825483422728250) (lf 5704933443) (lf 5704933443)) (node (lf 679987) (lf 1130525561656688652) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 918834388602028086) (lf 101165405175834) (lf 1695883)) (node (lf 105015642841239) (lf 9150485866255372320796) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348761) (lf 12885721152) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248821441) (lf 138001058758704) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945329673) (lf 117656804606038) (lf 972885284000301124) (lf 48929945329673)) (node (lf 6644342851) (lf 1117004865827602472) (lf 6644342851) (lf 6644342851)) (node (lf 12913153249393756520526) (lf 13691076684) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3195179) (lf 765694402843820040) (lf 3195179) (lf 3195179))) (node (node (lf 1417349) (lf 109955994943512) (lf 1417349) (lf 1417349)) (node (lf 99739700883462732043010058) (lf 9150548925446248644652) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16644964552) (lf 15033204832) (lf 16644964552) (lf 16644964552)) (node (lf 3408215) (lf 118753162035208) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1237127) (lf 112159514787864) (lf 999880487445594132) (lf 1237127)) (node (lf 62126769446957) (lf 15435874328) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 1008922871206674490) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1130488178931875862) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 12214919222) (lf 855775193363628070) (lf 1543675923)) (node (lf 33539064422427) (lf 9150548916650155622428) (lf 33539064422427) (lf 33539064422427)) (node (lf 103972048137830297449857048) (lf 9150539933640156676168) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260681) (lf 138003206307928) (lf 3260681) (lf 3260681))) (node (node (lf 10403070090) (lf 126450683035659) (lf 882809985267433534) (lf 10403070090)) (node (lf 55531042054213) (lf 131948912345128) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315920) (lf 8855446078252865290324) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522871) (lf 972862187813158920) (lf 3522871) (lf 3522871))) (node (node (lf 819750800901554310) (lf 963870381587218456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947084) (lf 11543593004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 1080990361923174502) (lf 7584194637) (lf 7584194637)) (node (lf 3408225) (lf 7969660049559096819724) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155211) (lf 819740903416971292) (lf 7969786155846221561878) (lf 1155211)) (node (lf 1080961229026328720) (lf 774704904928591900) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990910679573102740) (lf 7114358842) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 206716307161204) (lf 1130507970409906202) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46730922074131) (lf 954873081494143048) (lf 101166478917674) (lf 46730922074131)) (node (lf 35738356211759) (lf 1080949679992946716) (lf 35738356211759) (lf 35738356211759)) (node (lf 52233044189211) (lf 126457259802696) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277077) (lf 16844980294) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 131950455947364) (lf 122052099571782) (lf 990878240020267148)) (node (lf 954875284410613892) (lf 94564711350316) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913024035) (lf 117654455795798) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 855780690384781320) (lf 3547567) (lf 3547567))) (node (node (lf 90068884532267569981440010) (lf 963880277192015896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 918834386253217846) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143666798638) (lf 81371712356360) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3359083) (lf 855785093665898508) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 999900281742016524) (lf 548869)) (node (lf 1417261) (lf 1080973869248479256) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 954863183272247350) (lf 7449731147) (lf 7449731147)) (node (lf 131957436235982) (lf 137999044263944) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 42334217805837) (lf 85771235835932) (lf 909828289865531414) (lf 42334217805837)) (node (lf 3959873587) (lf 7527091322972686172188) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 131948912394298) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018073) (lf 1130522264061280282) (lf 17249018073) (lf 17249018073))) (node (node (lf 10182981044251920580612) (lf 1035937874518523976) (lf 882806693846089776) (lf 10182981044251920580612)) (node (lf 11732417495893667069982) (lf 94565113888808) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 104576584825608357357961290) (lf 136352864600136) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293463) (lf 1130525565817438282) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 1138788) (lf 999917870841004112) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 7896071249239915102252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603345246266892386) (lf 1008923971389489238) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3162439) (lf 104465953177608) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 3449251) (lf 747678907372978196) (lf 1335431)) (node (lf 3288719403) (lf 1080980466318344216) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 123157516910646) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194289) (lf 1130484879725854732) (lf 16175194289) (lf 16175194289))) (node (node (lf 385035) (lf 131950455947304) (lf 7969903249436533407766) (lf 385035)) (node (lf 11437512784544503578662) (lf 7527136358968959959068) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571222) (lf 954868681233039424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056429) (lf 138001058709546) (lf 2056429) (lf 2056429))) (node (node (lf 84023517438318590189256710) (lf 963886877550231636) (lf 8191327243009885143088) (lf 84023517438318590189256710)) (node (lf 141300197744825) (lf 12885426216) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305037) (lf 9150593979034708475980) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 747678904554258440) (lf 3211559) (lf 3211559))) (node (node (lf 6644129827) (lf 16644137080) (lf 6644129827) (lf 6644129827)) (node (lf 12101460473106039095304) (lf 9150503889449974857772) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911015) (lf 819290) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 107757508788232) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 100064618266635) (lf 882786895523250196) (lf 10000375941)) (node (lf 16040452267) (lf 123152013983768) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 918844280247222330) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1130496974890811412) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 100064618561590) (lf 828755801064947750) (lf 1187857)) (node (lf 9076653869361651925142) (lf 9150503880653881835548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 7822338331533634011208) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 138000521101360) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 1035945568885194763) (lf 122058139484230) (lf 1269787)) (node (lf 14161584323) (lf 1117009263874179112) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162959) (lf 963886875201421396) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391789) (lf 82468069883912) (lf 3391789) (lf 3391789))) (node (node (lf 30239724216359) (lf 864785690750451736) (lf 30239724216359) (lf 30239724216359)) (node (lf 113263389532354) (lf 8855446056262632734764) (lf 113263389532354) (lf 113263389532354)) (node (lf 61030076604459) (lf 15033253984) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277145) (lf 5534689831825006821388) (lf 3277145) (lf 3277145)))) (node (node (node (lf 22541666230281) (lf 123154631229464) (lf 6272586621870053474326) (lf 22541666230281)) (node (lf 91882494649641645491191824) (lf 16643981336) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530389) (lf 117654455763002) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 1130507970141470742) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 126452897726522) (lf 7969876236634862157862) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 1116978477548650524) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930391) (lf 9150548940839411433544) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244301) (lf 1130514569895690302) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 1138778) (lf 972881979022901310) (lf 33537050976269)) (node (lf 112713432342723) (lf 1117024657037197352) (lf 112713432342723) (lf 112713432342723)) (node (lf 17248821471) (lf 1117009263874310228) (lf 17248821471) (lf 17248821471)) (node (lf 3522875) (lf 91264163037192) (lf 3522875) (lf 3522875))) (node (node (lf 26940786663433) (lf 109955995090968) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 100062269489206) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 16643981418) (lf 16175177933) (lf 16175177933)) (node (lf 3539297) (lf 7453160222693544607756) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3375473) (lf 6124994653782087483412) (lf 548875)) (node (lf 59926403964941) (lf 963882476215304216) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 963870381855916086) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317645164718) (lf 16845832200) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000834017453136398098442) (lf 1116978478555529244) (lf 1071957876451164182) (lf 81000834017453136398098442)) (node (lf 12282388643) (lf 8264961085922410414108) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 7822320312737077985344) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315055288) (lf 1130496976098770982) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10537312389) (lf 13422911560) (lf 972878686393663536) (lf 10537312389)) (node (lf 12886466742) (lf 918834384642424872) (lf 12886466742) (lf 12886466742)) (node (lf 1810525) (lf 954875278302806092) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 138004682096720) (lf 3522841) (lf 3522841))) (node (node (lf 15101075613) (lf 15435874315) (lf 15101075613) (lf 15101075613)) (node (lf 1646665) (lf 9150449846254446313516) (lf 1646665) (lf 1646665)) (node (lf 61029808365639) (lf 1080981565830103126) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293511) (lf 12348686344) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 3187075) (lf 828759098391920660) (lf 1597579)) (node (lf 3154468903) (lf 1008923970718318616) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 12214632502) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1153054011731837104) (lf 1130496974353940492) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 647215) (lf 819749699241558060) (lf 828753601236353050) (lf 647215)) (node (lf 101717107957911) (lf 864776897073512476) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 963875880085143616) (lf 1777753) (lf 1777753)) (node (lf 1941725) (lf 1130514568553513002) (lf 1941725) (lf 1941725))) (node (node (lf 117657878806662) (lf 116557293060180) (lf 104465953325118) (lf 117657878806662)) (node (lf 141300197695665) (lf 109957203165224) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832738461) (lf 1080976068271964236) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 882786895388639240) (lf 3326247) (lf 3326247))) (node (node (lf 1859747) (lf 954848888546885656) (lf 1859747) (lf 1859747)) (node (lf 1663051) (lf 8265096202707324796972) (lf 1663051) (lf 1663051)) (node (lf 16175128777) (lf 131948912394330) (lf 16175128777) (lf 16175128777)) (node (lf 3375445) (lf 111055641034760) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 1105931) (lf 81369229738004) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 1117015860944044056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 13422362682) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 137998641971220) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 100064618643510) (lf 882806693175001126) (lf 3288473609)) (node (lf 12953526455) (lf 8486457122796149047324) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865689) (lf 112163608428616) (lf 66526426865689) (lf 66526426865689)) (node (lf 3449251) (lf 138001461477438) (lf 3449251) (lf 3449251))) (node (node (lf 85231410240267290920763402) (lf 117657073172566) (lf 999910180299456586) (lf 85231410240267290920763402)) (node (lf 1017928978064244931) (lf 123151745499176) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123160269340878) (lf 1008922871206723668) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211569) (lf 999881586956746760) (lf 3211569) (lf 3211569))) (node (node (lf 88858040197222780681601030) (lf 94564711235608) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113263322349706) (lf 94565114347564) (lf 113263322349706) (lf 113263322349706)) (node (lf 109412288167125515646877738) (lf 15435874404) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3473755) (lf 6493920523659648335884) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760605864921497911300) (lf 126453166161944) (lf 828753600967917590) (lf 79791760605864921497911300)) (node (lf 132504104607919) (lf 10469310492) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510599237781) (lf 126450683035706) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130743) (lf 1130525562327777302) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 1138746) (lf 7969903258232626429990) (lf 10403111059)) (node (lf 4094124077) (lf 9150593952646429409308) (lf 4094124077) (lf 4094124077)) (node (lf 136903762026697) (lf 1008916274808094792) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244303) (lf 1130534361105285182) (lf 3244303) (lf 3244303))) (node (node (lf 10537361549) (lf 1080987064931844192) (lf 999906875724578884) (lf 10537361549)) (node (lf 112713432342661) (lf 7084369473998944649260) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859683) (lf 126458065109076) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 101166478606344) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 475160) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 105565330604086) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 138000118751274) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 7453178237092054122508) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 7010438369321756573716) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 112157300195352) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 117659958689846) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 111058526748680) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112711552966797) (lf 100064618266664) (lf 8191210135125922136086) (lf 112711552966797)) (node (lf 1515669) (lf 900805692213379100) (lf 1515669) (lf 1515669)) (node (lf 119311441748119) (lf 900825485301841984) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 1130511269750145062) (lf 1007675) (lf 1007675))) (node (node (lf 954848892909928580) (lf 112159514984524) (lf 7969849220534656024624) (lf 954848892909928580)) (node (lf 1581121) (lf 12214255656) (lf 1581121) (lf 1581121)) (node (lf 6241869853) (lf 9150548943038434689100) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 675616911396012040) (lf 3277083) (lf 3277083))) (node (node (lf 15033958556) (lf 136348770959466) (lf 15033958556) (lf 15033958556)) (node (lf 48933703852103) (lf 900814490588217388) (lf 48933703852103) (lf 48933703852103)) (node (lf 65428391780391) (lf 14362165334) (lf 65428391780391) (lf 65428391780391)) (node (lf 3162443) (lf 882809985133166600) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 855785094202769428) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 1080981565829988376) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 12214681654) (lf 1728595) (lf 1728595)) (node (lf 1007715) (lf 137998105100300) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 11543863340) (lf 7969786158045244817434) (lf 1433745)) (node (lf 135802102669479) (lf 7527172387765978988572) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603545) (lf 1008911876358930496) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018049) (lf 1130534359763107882) (lf 17249018049) (lf 17249018049))) (node (node (lf 13745439023113) (lf 1117009264881107028) (lf 107764488126532) (lf 13745439023113)) (node (lf 1597507) (lf 112156226453544) (lf 1597507) (lf 1597507)) (node (lf 53332690001951) (lf 126457528238156) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457321) (lf 999880487445102600) (lf 3457321) (lf 3457321))) (node (node (lf 12013887651) (lf 94560953106456) (lf 12013887651) (lf 12013887651)) (node (lf 58829174300739) (lf 116559775957036) (lf 58829174300739) (lf 58829174300739)) (node (lf 16108011720) (lf 16643981402) (lf 16108011720) (lf 16108011720)) (node (lf 3490133) (lf 130849266253832) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 100064886702104) (lf 909808493958610964) (lf 188423)) (node (lf 62125695688745) (lf 131948912345112) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133264076821) (lf 1117004865827602490) (lf 51133264076821) (lf 51133264076821)) (node (lf 991349) (lf 137998642053140) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 100064887128118) (lf 972878685722574886) (lf 11879456909)) (node (lf 136352328261814) (lf 8265105201110486532124) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426767385) (lf 954873078876897352) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178761) (lf 12348989520) (lf 3178761) (lf 3178761))) (node (node (lf 85772310036618) (lf 14362001419) (lf 999917876880851032) (lf 85772310036618)) (node (lf 46734412161093) (lf 1117015860944044072) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 1008922871475208276) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 882790193923571720) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120685952352403462) (lf 900819985864507416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 8855473077860397006892) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 1117024657037197412) (lf 7315742797) (lf 7315742797)) (node (lf 3318163) (lf 666609715362562060) (lf 3318163) (lf 3318163)))) (node (node (node (lf 221195) (lf 1105944) (lf 828755799991205910) (lf 221195)) (node (lf 132504104607889) (lf 7527046286976412385308) (lf 132504104607889) (lf 132504104607889)) (node (lf 990910679573217428) (lf 123152013983802) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1117028512710705334) (lf 1130496975293464602) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161240211) (lf 12886040640) (lf 882806693443436586) (lf 14161240211)) (node (lf 4094009373) (lf 10469802012) (lf 4094009373) (lf 4094009373)) (node (lf 1117012018962530504) (lf 1080973869248708680) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178773) (lf 1130525565414785092) (lf 3178773) (lf 3178773))) (node (node (lf 10537312397) (lf 15033171979) (lf 999910174259494982) (lf 10537312397)) (node (lf 7822338331541218279556) (lf 100067101294636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778806307) (lf 131955623329876) (lf 6778806307) (lf 6778806307)) (node (lf 3473729) (lf 972870983906312200) (lf 3473729) (lf 3473729))) (node (node (lf 90067113590792198824411146) (lf 12885426200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472097415308) (lf 9150485880549023481910) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 61030076833871) (lf 138002266234954) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408231) (lf 7453250294686092181516) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 7969669061156398088212) (lf 1335429)) (node (lf 15906250925) (lf 1008922871206674456) (lf 15906250925) (lf 15906250925)) (node (lf 44535388905489) (lf 8486511180285328752694) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657386792527724592) (lf 138003608223752) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 7527046286980976582794) (lf 123154362794024) (lf 7969876227838769135638) (lf 7527046286980976582794)) (node (lf 30239992635415) (lf 85769020981276) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631447) (lf 918839883811356736) (lf 122609976631447) (lf 122609976631447)) (node (lf 892989) (lf 1130522264866586662) (lf 892989) (lf 892989))) (node (node (lf 30238650343447) (lf 112159515033676) (lf 96762392526896) (lf 30238650343447)) (node (lf 175926223028272) (lf 7114014760) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820749) (lf 1117004865827717196) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 909804095508938760) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 1117024658043895920) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 918828888695078956) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400238163494748198) (lf 123152013983834) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375437) (lf 999903577189629960) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 999900282278887444) (lf 4630585349)) (node (lf 12819243183) (lf 6711623704) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 105559827677242) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 1130534357749841932) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433735) (lf 918834388870463542) (lf 972878684917268506) (lf 1433735)) (node (lf 105015642742935) (lf 109961632350236) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 126456722931776) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 1130507971886301232) (lf 3162371) (lf 3162371))) (node (node (lf 1261056275853262868) (lf 1008923973335646294) (lf 999906881764573252) (lf 1261056275853262868)) (node (lf 5033746499) (lf 13690830888) (lf 5033746499) (lf 5033746499)) (node (lf 105784551419033653416149022) (lf 9150666036628746534988) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 792716001010696200) (lf 3244331) (lf 3244331))) (node (node (lf 11544051844) (lf 6040125464) (lf 11544051844) (lf 11544051844)) (node (lf 99740291179273090748661770) (lf 117659287601196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084331) (lf 1035951066711900256) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424599) (lf 122052099571720) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 116557292929048) (lf 1071938082557263892) (lf 1368199)) (node (lf 35737416572945) (lf 131948912394264) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974708232082422267924) (lf 116554944118842) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147495) (lf 1130494776001740822) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 12214951990) (lf 7969849215037097885734) (lf 1812111379)) (node (lf 34638576115755) (lf 117658213859356) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709622509781) (lf 116561655005256) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293449) (lf 138003608961118) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 7114276875) (lf 882809985938522174) (lf 1286173)) (node (lf 55531042086981) (lf 819240) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323098192) (lf 9150593983432754987092) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359035) (lf 792724797103849480) (lf 3359035) (lf 3359035))) (node (node (lf 1035923583015338118) (lf 100062269456408) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 131952938975276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 15435907174) (lf 7584194605) (lf 7584194605)) (node (lf 3440993) (lf 8191020978444014092300) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1269899) (lf 918820094950866972) (lf 8191147084731138834454) (lf 1269899)) (node (lf 8855301943827497320592) (lf 9150359765465805717532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761367) (lf 819258) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583256) (lf 1130511268944838682) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46731190542357) (lf 963880280480464968) (lf 972878685991010346) (lf 46731190542357)) (node (lf 35738356211743) (lf 10469851164) (lf 35738356211743) (lf 35738356211743)) (node (lf 51133398212635) (lf 1080973869248757832) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162391) (lf 138003205521478) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 131950724382820) (lf 130849266335814) (lf 2080595991)) (node (lf 954875284611965060) (lf 94565114003500) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15504007363) (lf 117654858448982) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 882802288551657480) (lf 3178821) (lf 3178821))) (node (node (lf 783720904639398026) (lf 109957203165208) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 9150503894947532996662) (lf 6376005711) (lf 6376005711)) (node (lf 13503521126143398363182) (lf 81372115009544) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3391851) (lf 882806691430170636) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p41592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc36286c90e261c0c0a881290a0611fc2a88eb48d83479c91080e91c8e49540af8059045a0c9493c830f1c5e0a6c02080890dc61b9436086c50e4a1d3c0ea82650be22f7296ec03d00d54b6e326864113820b2418a52d99d36166477d52d790621b9291ad23504c94b5614d923aa5a739cc2cc8e80a5a3034c74e519d8c7e1a8c8ce8818a59f161c924c63f24921fa2966c04901311c9e39392cb90621cf294ad2950e514b2674d8e192566033c8ee52c78162022c962c6eb105e1b8a961c04b01394b06203840b1df54a3e3c886cd81621b3437a46cb8e4a1cb436086cb0dae1e3c94752bf8d9236ae37780b099074a24116928b1cee3ab47588e0b081618646d58c83029a4af605886eb0dde1b0436486d70f164a3e947806ea577207c3c552b98436080295bc72d0fae1e3a6eec079045a4adc20086191bba36ac64181f304ca1d3436086eb0e4a02c4959814d1ce54ade74e8efd2566102c39686cb0f1e0e1c1c5833f08fe3c142078550a56b490476f52b3833e0742958c17703254abe19f848b07194ab69108245255700c410252a9848a081293dc40b1d8538ce93d926b23ce4a047198ea6a54b1c0c092529f81b603849108e769c674a7c4dc927b250249ac9528e32a54f01ac0018124a52f4a5c0585299a532100470d52a584164a8e35386a50c5e3b6c30c8bdea543022413186e510621d3a94fcebd2503092402f82b1244949ee124805f03524a0493d5287a50e02c294ec81f0e054a6e3819295903e1bba943c6f123a6049293dc24901aa01f493d805f13720c4418a80c5062e0afc93c9287040e4a2c94a8ebd045a0fe473280572536033c05886eb0d821d3413386191db54a6e02b83f9253308b49448e1b0162186494bc6f304ce1d4e3658752a52b39940bf8e7aa5274a4474581871cb94a460bf81831cdd4a3e0038386a51b171c735528b80ee01e473b528981a6033c70d52878c9a48c414c52859cee05fc730523180fa05dc91846ff905e1bfa919d2330dad4a0e2458128a5030ac40ee527f90121c5a93ec1f3164549ee0d88204a4ef0c8c938c2b1061d499614d831724e9492e1148059016248dc37783170d920c3c394829b039d48ae91587249dc305fc09249b9a4ee0a6c93889b9043a3b3471080cf00aa086c75b822724ca492c1888193049205dc7518e5b03ce48ec01e87250d821b5c0358ee1026e0acc738527982de495293bd24b061d49d613191db039d49ce4178724a4e326e4937d25924d549b64188712a4d71a9c934c22324cf02041229262a4cb26e435380b3016e0c4413880d50446498e0d58204a4c320bc3c3525f87fa016c0c180b10dd61bbc36086c90f4e1e2c216853507094976389925b90621bb292cc23f24af0ca418849b993723b8292ac07f02b148b6326864100ba017c164922ca4a7039c096472b8e0a20243955251824a01ac927c6ff245720bc36b49b99372270691f82cf062126e691f82b11d460acc738922b23ce3adc11f8ecd052e396c710813703ce26e40f989c0a49b20c437c522ba49a3b84167922b06294936188922b9616092411f8ea324563b32925c3251dc149264208818a393020c8e452478d961cb23ffc8370ffd4916159812ca4871cb405886cb0de54906159923f864a0c3a91ec01d006206fa91cc07f247102a605580a92477067c0e7523981de057291bc263246b02c43a69233905e1baa918c047013148be2048f02a45b02fc18a522b83ce3882914c0b70629489e02f8249244b06a40ee522380be092440ac1a903bd1b463688814a44301fc0ae475d86da1b5629584748da71b543ae41b589c61a3a0d9c1b3036a195233fc45d0f6e19fc369882aa43f14742ad47718ee20c7290ec65f0cf5486e0a58168a3f347e43af52198cca0e04247521785120a6290ac66f05a21a3a909c66f0d6e0b4c34747798ef20c72908d1cb006d483e22184e324154836221852d2417044c23b5209863a0aa4903c771240b21043ab52038186153a367c6cf0ee9480609182a88e3f1c7c3d9c8270f651f263e488410e351c36369870ca3ff01340df51fd90821f228fdc7c923f3210441051f78f5e1eee42087ba84df09dc13780c4a3eb00c40198582a3e719a425e91f1824612428f7c6a310721b3c3f68586a3db090c0ff51eb8cf615648f4c825104e1f7a8f3c0810356479612281fea3c714940ca51e18a4e06528efc6b50d7216f28eec26523b71c94417874ca3b302e42a651d7817206528eac78d23a7202438251d1817a030401b51cf8cb2162c8e6c6a30fda209c41c51cb835a06bc32a51c9881e0f3a8e3c66d0a95471634684faa387104c06251c18a4e0fca8dfc3fb08611f4641787d0a37b039c08b51bb8a4e0fda8dcc0b5033146de2f586b0a36b16f42db866b0d1e1a9432a51b381b20cb414051b18f0e46be41787a68957090430744a58956191425251ad9c32140c70f51ab8326065435e85630d6146a6351831b106a20dc3b951a78cc6135433f51a58bd6468e32591a18a5e1ac28cfc5070d461f248cec8411065466e32b867d0b0e466641187eb906e1faa3a4c2110d461d2440b883aa32f192c8cac5eb2327149c35851918d2a14541da850c82af03dc0ab518f8cae198c33f518d888a111c01b42e78d2e0a1c17d82ed05cd462e28886950a6a11042835189839607a233dc6570cf5) (q (ReplayFast.packedGroup 6 0x48e4739813d1d3e01a435486a7268e38b40be8161157e0eac74b83f71d3a0f6456452c5a58a02c29a3ce45026e397c91c8e7324823a540c08077027a3a7c9a3806700d201549a68e910092490474a822b01aa48e4739818100ee4d2c103821b1d1e0b8c9a781930336057c2b2814f1d3a3a8438983ff10624d4637680b0a69f48e4739807700ba0c5c167813308fe126c74c8ea1081202c494b86ef0c26207c2da878b0b1a0e2a9a5c0d500fa48e473992411d2a060403b805d013202740af83d12696066c167812d026600c424d82031d323a84747840924bb0b8c058925d029d4d2e2a985651d3a3a841ff80b1269610b29a6c0d5065a066c2a98565043a4c8c74e8ea1050608941ff8613016210cc9a5d1af0dd54d2637c8102a68f037c06e8e732472397a9a2cea505c63afa9a1c08126414d060409332a67b0154064933ca67f04dc725533d811201b499dc6db0dcd4ce60708124a66f0b8c0fb53358a22110429a8508a63b14d46de522580be489298dc23f06211cd603c81f68d9f0bcc12c832082b34c6c91c807f16ca1d5c0ac922124f205b4018801d263a33040df8c8905da193432086a724de0b340e09321044609440f483210d9e1cd2999c23b04091d8641b8760a6630924188532f859e0b1a996c7ad26571dbc374532381ae087413c531ba6464c6c72152cd80fa035c10e92cca653496473c53239cf6381c991875716ca4c945305327904a1dd2992c05501f61aa409b806900ce04f472e8e8705660ad473e8e73046a079c73c80d90336064c2b2817d1d163a1403e821d009206241ff828304f20274309823b07a210bc94586cd8d9a1eb2991c0fb263a1d5a990c1b10486081298ec64d059e0a62983c23d03b94c0e33e87718d46208c41b88348e6f205c39b4757986e4c743b88999260e4c0c35387571c8648e491092791c8200c471382a11c96391419681dd048639249908e468eaf1dc44cc930726062d943ab9239244249e4018801d14c24c8c1968e0f026e4c3a991c6a72646381473181e71cbe07741218223037d4c8e3538137054237ec7068e0903ba090c70593218446082c5ee4757a63a1aa432587571ae611dc99193208eaf1dc46449307260639ec530832d1cf237ac1438b6501fe2bfc16a818f1bce371c33191a71042381c42081e7026e1d5c155532394c22d942708d0100d2381a990ca61133204cc6cb81231cb94c7e1cc9233816248cc036531da4964c6e14b8e7aa60b1aa432593048cff195c21d84cf0a2619fa912c23d24494c5e8f4855aa6170c8c18752a38c9a4a8a039c0731d211f2e41b87ca8ee34c5c660899d2616298498d832526261dc4726531ba6360c9473e531b81d205b40ad530b8c9a4c2a98cc26106354c5e18b830f262639f403f815d01d239345308771826e38423afc75f10821dc2412c82710494c5637980b0a62739f491c8e66a62303ec14c530f9cca4c3691c8e7a8f6320dc3d8530b85324c269258e7aa60f0c5c97fd2ff1911321e30c8c86a60b137c23b5303a5fe3102980c3231cf54bfe61b82fb19814bf635286a70c5d4be603f92f8a5f706ac10152f984064bde018922082e701fc0b952f580fe00ec01e8e351c9a05ce074817302b54bce06a92308df31be441886d8a547492c14c522d9cee171c74140a5a45a26e40528251254548b6052922d16163a4c0f38e0ea35b46b4703522d849a0c54052922d23ce0afc2d386090c22077c30983f9082600c4910928b25260c5415f8311062e399402b8ea71db6089c0699296a53f089c1148e8ea507015c75a8ead253e061c94140a584a202948ee8072a50b0acc18a524b81d24882922c05d2489029605291dd849a2702362c6090c22184c1fc92968d8309341148059033e492c1fc86110c1a163430991dd256502965ee86c5014a028c4dc91e72482270405d80c325e64a1470581e70d814bce2e392f303ce2c2a979ce051c3205fc1e78e0700664882362c2510d894bbe417873aa4fb067c925927d16c91b1603986c513711b26040824504020814103819d24951b164e08325016e064c362840108163bf2362c325061e0a6c4e08245018602ec02c822d0d8a0f3c944803324424a2c05886ef0d921ca497781e71c163854978c19f0b32075a977c059247607542cc8eac8d8b0c94187829b1382091402c822d0d8a386475780cf03ce01e405892d1a52a48ea3a7c81f0e511b160af8325061e0a6c4e0824501864904116807b0e9e49e494492d103ce381470380e100b202c496892e70dda079c23f86c51c0e154438991ad02a11d3e03d815f00b208b496e80b10dda1bbc36286c90e7a1c0c39492ef1cc24a7c3a7816d25d94bbe03d8059045a067c91d85c703ce07e41058dfaa5db39847238e0b25bf04dc09252dd819e032c6fd52d1a516016405886ef0d921ca491d8e61253e1d3c75746db903e1b6a956c05903ce4b72039d2411c6601cc96889b90d4e1a9472f92df02fe39cc4e0807f244249e40618245006649ac716862f1d3a3a3c1e7820b0c323a6c2e38bda80e701cc03b80791ce64ab474752df9c66397c96f89b925d208b44e0832501860c3c14d92e725ca3a62975c5c71d354ba62008e9ca5cf015c058929b02514b7e06d80e125bd4b9623f848b0aa23a82971c0d301614b86420875ea5bf4884739474f80f64a1473b80b10dda) (ReplayFast.packedGroup 6 0x1dc02a80d107fe4f4474c8ec327ab067c9e7c1e724854e6602a86911bee3c147628e9b01a20ffc0cf81e70162490c37586ed0dde16344178831103e181c3a6873d0e52184c13281fd039e1764104857926d54e3604f8247017e4f3a04fc6a90d4e4e6404f808327194ee61ca8ef2813f4e64308809f0a063b9c9ec85a725b54e66011809f0a06104477d93d92731027e35486a7013e020c208938da7aa0f2a04fd38d04624f742818183004601dc02a93b91e0a038406883ff01621bac37686ef105e20c440f87a70e261cf43c5814f27d63c141ff80bd018202e477d839924b6027c0fb538d8a064e349ef8083082200a41e753dd80ba008c35486a727be08c49ee8503030601dc02a8f0501a20ffc05886eb0dde20bc40f87a70f164f9c9f5c60d0c22184c2c68efb27d30ffc0688055073210cc29a838aa7cf01dc2818f0501a2060c02a83ff01621bbc40f878b0dda20c439e871300ba02f405c8efb0732496c0fb809f029e036c00993e5870a4f8e23f812ea4b701540ce8015033e0e1c92d8e9a813f057c35486a7040e4f8c04c809f00960fb29f1c6a90d4e0fcc71c808718b14f7e281938d27ae4f3e9e78eaca71b1c5c757402380464e3412693df1dd94e369ef8eed13823b7a92fc61304d1008e0118077271a020c20883cb079e0f4419b93e3044a0934774925f1dc94f8e353938d010610441e586a927ab0f3c1a283f7004200a401a80c5012206fa9c6c0230a063b9c12689c11da9008e28182e327aa009c0118029017e0304102938ca7c34a1476f53df85c64f2c75a53dd810610441e583cf018a0d1406a83f6a7b33b9c12693d8a7b7035406253d9a50a3b529eac2e327aa4f2c75653d78102091c102803508220f3a9eac2e3279d4f4e1238eb0a79f140c35486a7279a020c20883cb079e0f4401a8337068a0fdc9e793d11d62091c10253d180ee497e068839924bd4f3e112822b018a081406b8ea4a79b3abc9e5c081048e498a9e4c6ef0db601ba9e3d3431d614f16789848b1ce14ece3258641095a4eca9e1c4011df94f0693b8ea6a77f0b8c63a53bd8dea02c29ddc2e3270d4ee673785031cd54ede1fd8f0ea76b4c1475482331ddd4ece7308eb52763122c6c153af98ea0b8c7308eb5091615129d6c29b06114eae23884faa7530f441e553a7873204dc03653a587a210b29d1c137024d4e86244919ca73f16349cec1e304f20a6c18b8302a737007c0ef53998c9614cc32084ad18ea31ac2819397891639aa9cac159245a3a329c9c5c707854c161189304a7230a6c0ee538f88160ff4787538d879e3aba9c5d2771dbd4e2636d87aaa70f171c644538585ee46729c1c23105c6004c00a8155077607f295ec05525794e0624592e6a54b207c952537f84b60974593537da5823c0c2018f08a6f71bac0585379a61208ac7545377a51639dc0cf9242a6eb0e642195373a6e608dc11c8e94a6e73a8c11a8eeea6e3498c75b536f8d8e3ac294ac59925294db62cc8e9ca6d70a8c14e919ca487490c0e84ed19da202c29b4c1d523b609a29b3c11308f5206e41b881b0c7d4d960cf82e3040e07da9b1cc1b05f631d23a8c6db0ea14d8623f85530a954d7e17d89eea6bb1634308535b8d8e3ada992d3231cf14c2611882271d7d05ce01d803d1c5a05cc722530584723ada953c48b18d54a561ca8386a4b716340ef5251860e184c18b8280a483169c308470780aa1c1c3eb872d039e004400292508e0f015436f8707254d48be206922e9dbb4a540ea4ed18de220243b54e9f840e09e2725cebf0542398a721c23f06290ede034806700c63a7c0f383b71d7a1b1c753822f033e0154326864124b23b3c1628e431cca0a8409b813b1c963b74984818500f203841718be507563b4476d8ed306720ff4764c0170162496c3614e438c9a01740968c4981ce0a623a1c7d70e852a663138608876f3a7c0f383b7044a08d411787190d8e1d0692c8ea88e333a9438bc08124c50ede74f8679076d1c5638a8e8c8d8f06ac9a0443580ba126c09743b783ce018c033806900aa193432083b724b20cb406c82d7059a046491c819303361b1c38b85530d520a5c0be8e4300fa012410e932300ee060404e828304820f443098e5b1cae100436684348e2f154c0af829b00ce01a402a86a901f605f4992807d0092087499180770302037c04e8283047609041e886130e2e3ac4171814f0e2620c43b483088e2f060403b84350f5a1dbc37a87190162053c200871585c63ada363c55301b20cb492c80550d524c4c03b82971c9a05f409e807d009208749918eeb013a0a0c120856507a2184c7778ee91dda103421a81830d990ede1db8ebf2482398c14b81371c910ede02a86a905f20a5c724813d026e3b24731805d247239e40c083b7010206ac1018205043602dc718817d032606540b08abf059e139409943b7a47239e472486a90d4e3a949a2819f076e38c40be8161152e0eac76083f71d8e0f6454c43b79c9248e473c80df00ee01f406a8c49029e1c543898717103e20c440486c70dda1d0400b80b103fa0cdc1fc83b7079e3b12624c05d02be03fc0c98195059e04cc272930518911e0e40f8782a6b3189c8d9535785c60c229aac76f0f214d4e191934f8c4e0a029a6c07d042e080274fce9f052e3a4a9a5c241268f189c3064e9f9d2619e472281371cbe))) (q (ReplayFast.packedGroup 6 0x202c377881f0e521e2c11980550d22067c2cc93fd03ae37cca00c29b06294f7611980551d3a3ba40cf8599062a0a6c0eb5371a4b23b929b5c0230c82172432485ab257e060c03b82e304624f74642936b01a24dc29b5cc890c8219242d58c850be2322c35286a70c5e48bc02a80b10dd61bc441788090f4e1dac1848305062e23b404186a90d4e4dac1e583cf018a4fe61a280d707ed4dae32086490b56321491780b926d616649fc8e9ca6d74dac74c53f9991217c41cc84330aa6066a9eed3dd01a23c3a9eecea30462190432485ab245e015405886f110121dac9cccc8506124dae0e58b22a57f008c9b592bf26864fcc75452bf80464dac77785c9010648bc0c18077257e4e640618225048a08ec1e78ee51d2a3afc1a28599019e079c9ee8ee2a7334afc9cc85c8a7a30c8c74953998106498a9b8ce9d0b323bf2777c9b91ddd4afe9b58023245e060c03b80551d6e3a3c754823726e24fdc95f9398a6e3008c75b8e8f046e3ab42e4808301860f2c1e783d1066e4dc29ccc703062a0a6c9418e61250a3a9a9b5c5c901064dac061822507960f3c1e8833727a24d0c9cc53d18b92020c9b580c3079e00d411293d10476080c9fc80cf01a23b1a9fcc0230c82172432485ab01060f3c1a283cb245e060c03b805501621bac41786d727fe1aa435286a707ee18bc04b93f90296322464285f119154ffe02a8ea31e063b3477c81e7007e0e5403753d18b92020c9b580c3079e0cdc1e583d1044a4e667569371a7a23ac29b5c5c900464fdc9b893431d5a4d0c982808309fa14042818eb1103a02e49cc481da6863ac41cc922f00ee060c02a930501621bc4404876b0dd620bc3d38eb70d4a1a9c40e8def0c5e4dac7524defa6864c141828317189e0a042d793fe903b4d0c7588399245e01dc0c18055260a02c437987d710161bc4404876b0dde207c3c586eb105e1e9c75b8def0d221a9435382e105b64ff42c6858f0b2a18fc40e881710064ffc3178ea50c32379421785d70b9d4ffe02f808303c6077c14d8035060e0f3418b83d10502184c21753fd8c0217fc2e993a0a7ef033c06480d11d623b1c9a68e3aa6e3008c2e4808326e2498c9fb53fb807602329fccb0315fe17c457d53f7804648bc03b818305f24dcc02a80b10de61f5c40586ef103e1e2c32086490b5613f428086911d5a37bc74785991bbe32142ff82e105b6174c75893a180aa0e649f5838b06864e829b8c08326e14fd623f8132a7b302c437987d710161bbc40f8729248607542ff81a30546185c8ce4ef7a7ea3c222e4c0230a0613f4280922f030601dc78280d10b923bdc75793d91dce092411f8e9b1d8a49f60f3927ca7b3140c7828f090d4a1a9c17193f7047a4f629fbc5031e120b8c9fac6490c8216ac9f6d2d919093bde917807703063c140688055044a02c437987d7101602ec7848df70d221a943538245264208ec7738e9b0c5e3b1430c81e70bfa322c2ff923505c20b6c2cb85910bb246722e4c5031e0a03440118f0909fa1404917818300ee01542e487171d5e08cc05886ed0dde1bc4418881f10121cf4394876b1dee017c9f68ee727e7496471953ed9e0a3c2435286a705c623bc06280d927b318bc762936b8c32322a77bc2331d363bdc773831506220a6c04f4ef79d36067c1198df7030601dc34882e303ee07f418283090bb20bcc2e2936a8b93008c20a409f80aa48ec0f38ed506463b12011c09f0046020c20883cb079e3c041e88337068a3bdc01f83951e1a01dc02a80d107fa08341128241049609347658ea11dda079c0c093c8841b0ff4068860d0c22184c2c6842f23624faa011c09f1e0e13fc2828df9004601dc02a86911e1a03441fd93d901860894120824b049a091c7658ea11dda3ad40f3819f0302490c058858d0dda1bbc3038831103e184c39e8729246a07f491d820d041217249b553d9813e3c34068805527b2183430987171d6a4fb4055818125223bb418a831124b20a6c15f83171d963a848edc1e704d2476c91d53ed8c22163404f8f0727e63bb49f68f0127c30fec02a833f27c14fce308858d07f6034403b8055046202c437686ef1062207c389873d0f164e0c78093eb80aa4f861cc8386a7b3027c7838f0d017a02e478093eb1dda498c75a93d927c24a429f8d23b0e4a1b2c92fc82f0b1a1d3492f8608a7b30c441cc809f1e0e0cfc1fd80d1004601dc02a93ed070e1634304861327b2089c76593ef86463b7a9ecc3fb01621bac376882f10621e9c39e93d8a7db3c1c1fd80d100ee01543c5881f0dde02c411392591d954fae04f8f0107320cfc05c80bd07f60344011807700aa06049318eb5046202c437586ed0dde20bc418881f0f4e1cf43c583870b1a182430993d9885e0f441da83d307aa07ec77b8e3d2587081c9614ec180aa102495f8ec0a71b033c0648e309d8301543c58729070e0e5474b8ec1033e079c0e8409f813e093411280c30176140c9c68ee51dce3ba49ccc3cb079e0f4419b93d0a71b027c1258241044a030c05d84fd0a02140c0c1802300ee01549c6939907960f3c1e88337068a4f642c686070c264f9c74e8ec71dfa3bcc0f380cf081200fc1ca93c9a79202c29f3c18300ee015406883ff27a202c477886eb073e20bc9efc7a7085d4f660c1807727b23a747638efd1de6079c067840927bb0e5495e53d98306) (q (ReplayFast.packedGroup 6 0x1542a8847f070a0e647585251847a0cfc9a1805f0472015405c8eb107324f841c2858d08fe152c2a981e308660a6c92852fba482008c95c86c725f6060403b8e99047201540588717017e4d3604086ef103e1ca4375882f0e9a08e402a8ec303ce4d341038203006206740e7829b054204b4734534d8472099430c8efca5f7020411c80770302015405886ef103e1ca43c592bf1d364b6476281e703a207540ce801505360a84102838d1cd602fc9fa52bf80ee015405886ef103e1e2c19f92bf0e2e030c2a8847f070a0e6474e52bf867e020402a80b10dde207c3c5859927c20e3423f855101860814763819d279d4af606c80c4a57308e403b818100aa02c4377881f0f163abc7478ead0b324f84758524180460c6478493b71d6e02049908ea305f24dcc0c0807700aa02c437586ef105e207c36b878b26b63b340f38f03067e490495ac3991e1d49060408055070a01bc23f803b0aa238fc06192b88633104c18c8df98496490218cc2e10b9237e418c526785421c1a6fcc8e71df637c61fd8efc91cf100c1fe8f048b9308ac11a8e9086330b84209818100ee015405886ef103e1e2c39483190b873ab427e824726b913f602a8e991d5a3b0c0408247040a079c0ce81d08633104c2a8847f00aa4f3419f838d070a16341cc93d30c210b86209934a85b703840a4c2a125cd008e01184fd02923c042e188e705b63bb417092b525210b8678983190466102c03b8055033e0b842cc85c924850b6e473807703020b8c16d48e781a23c3216dcf1305b63b2c78686178d4a1a9c30c862f19150b6e16d8f131e02102c119805501621bac41786ef103e1e2c394861700be1bc4404876b0f4e08f478688e727d616349d681e291cf08f40418337079e02e46f746179e2608cc780840b00aa19243208ea10b56067c2cc81d711ce0e2c14d82a108fe04cc73745c3804613f478981491e02102c04180771d6a4c8475082370b32185c9338eed0302170a30bc4fd1d6a033c9fb823b1d95170e04193211d420b6c78085c3257a17260f38eca85b70b6c78045c3810608ec93142db87323c320a4c02309fa3c4c7838149019e03247658e3d24b23bb418282da8b2f16ac2c8c59919010c1611d934c8293008c27e8f131e0e052477692671d6a171c18283199d424e2c719430589fa0b8476581e716c90b8611f93ef0621052601184fd1e2605249a182dba7763ad20a4c02309fa3c4c20380770302015411c80b10dda20c439e8ea102923ad42e382e3033e07f20a4c4fd1d42008c789840700ee060402a823901621bc4404876b09fe14146fc869102923b2c0f385c90c2e0b6c184830519120a8c14e83190b86467216dc61700ee060411c82e105b64f642cb8591233917260408239246a0ece10392fa8293020437688310d861bac41786e309fa01dc02a823b269a08041028e3d040e067401d93fb01120ecc0a4801689fb008c2e492bf1be24dac27e80d127e63ba227ed2bf004617246f8936b1dde08cc917818300ee015405886eb0dde1bcc417881f0fae1e9c3c5880b09fa38cc75f8ee51dd24dc630c8df30bf913f6011922f00ee060c95f85c91be24dac777823300aa02c4377881f0f161bac41787a709fa4ff464493711be7020c02a83990a0217c46f945018732020c02a93e889fb01dc0c1823309fa140417282dd27ba4ff677493e7a4ee3b6a9eed37100aa02c4375882f0f4e1bbc40f878b01060e649ee85950b1e18546f9c433085e14d41e88385066e0f3230ac6410d221a942f886151a02467432b865b1be6379c6b9927709de1a3a9eec05501621bbc40f878b0de61f5c405869127fa49646f9536b830601dc171936b1646019c4f7536b846248bc02a80b10dd61bbc378882f103e20243d3878b0ed64dac9f3830528061a94353862f27ba3b1aa01cc89010648bc02a86a50d4e18bc64585f10c323b0c1cc93e9a7d60e2c19b8535274b4e941e653e7a45e08c402a80b10de220243b586a50d4e3b34317830527bb322c1308b22a6d748bc02a80b10de220243b583090536489294ac05501621bbc40f878b0dd620bc3d3808327d64fa419b8613079e3b0605c82809be34afc2e480231be24dac76080cf01a23ba411f8ec69d83008c2e492bf1be24dac777808301860f3c1a28337044a48bc0c1807700aa02c4377881f0f164a5411f94051d821664a05529580463bbc02a8ee51d2a4a54771536b8106030c1e78345066e0f2c1e882250c8219242d5922f030601dc02a82e326d602c40688efd1e1e4e669b68c84a6d7089432086490b56060c37888090ed64dac1848c85191217c49f38b2303963a729b5c6f110121dac32086490b564e647514df1a6d637c49d0c0cf01a23ba492c8ec69be34afc011936b1dde08cc32086490b5648bc0c1807700aa02c4377881f0e52500ca0293dd245e01dc0c18eef0466015405886f30fae202c377881f0e521e2c375882f0f4e13f42808691281a166495993e9190a18040f385d305ca0b746f893a0a81b3a54a05c0731d2550167728e9924fa3b0aa01c023245e01dc0c192bf26d63bbc119805501621bbc40f87290c8219242d59405280632149b894098b32496474a540380ee060c1198055016213f428082e505ba500c9e854079dca0c441918ed2a80b4f7477e5403a8064dc29e8ce9527a20c42a01c6f30fae) (ReplayFast.packedGroup 6 0x1a9c39d84ff0c5e18547198ee71d7e171c30c8de48c2b008c20986a50d4e13fc31781a51dde1cec1198399081e0fe403b814700aa192432085ab0b1e171c0d380b1029a32222c7c0551d8a3a6c96c81e71bb9069e377881f0f161bac41787a70732015419f93e1070a166423f8e910a9618640d344ff834a008c2078c8109fe3b9c93b8ed489ff13fc0d2802308263bbc9c3873a89ff008c20781a509fe141692c8ee689ff0fe403b81a50046104c777873b046601540a680b10dde207c3c586eb105e1e9c16e82e519020e6428284ff067e4f841c2858f0b2a11fc2a585530c2a10ca640c1a500461cec20780c319063204773831106463b52640c0230826190432485ab034a3bbc06185c7190216649e84c83834a008c2098eef0e7608cc20783f9018601dc02a814d01621bbc40f878b0e524f440cf859927c2075ca008ee68e77008c20981a50e76320c9a18e331d51320e01184130d4a1a9c39d862f07320694777840f07f2030c05e81470c9219042d587410402081c641814d1d2f32142cc86171d21320e62c807700aa4afc7628e9b03ce186491a4c59845a08dc748474180aa3a9474781e70b32320a39dc1a50e764d0c9e08ea88e77069401184131dde103c32486410b561cec9f68c591d2e0c143a04c598d521a9c04283d507e6316239dc1a500460fe4061807702961cec2cb8e97060a3aa418883231d4d3a5e3638e2e8e77008c20786c71d5d165e01d833f07aa022c37386e5103e20c43c587a9248106960d280d11dfa008c0d280c901a238ec03e80cf1d8e239c17180c70c92190439d854d1bee4d2c2cb8f0f0b560f2c74e83e50aca166477a83ad189937de02f823d01891cee011840f0e75165e9a58f051e1e171c2cb48e79c760c14758473b834a034406480cf00464d347828ec71c760c149dd8eb08b2f192432085971d3906960118e9704620b8c0d2840f11ce37dc39d8efd1beb10046fc8f028e77020c011840f079e0d147788df5066e0f2c1e880770d223a6497d934b1d863bf40f3819f007e01541cf806f0dae1b6441788310e4a1cec3c081d103fa07dc1b183650af21764104851323dd37de4738023034a103c74b840b07fa3c3c6fc8083081e0f3c1a28337006600a49a58df69deb0e6c1ca8ef49bef08c403b80551d3a3b1c779819f03ce00fc1ca806f0dae20bc35f8725002e48ec070829b025a39b2473c023034a103c2a685530aa211fc04183cf068a0cdc1e583d11d2e08c40c0807700aa02c437586ef105e207c3d3878b11ce3bc477e8df1873e10b26f6c083079e0d1401483cb0d4e08f406280d72375239e02a924127720e120d2c1a511ce3bec0d288e71be1069674b81a51bda4eec77d4ded834a008c1708f031bf23bec01182e10a9a154c74b823100ee060402a80b10dda20c439e86eb105e1e9c1718e99033e07f41da8f031bda37dc3038613237e3bf26fbc0550b1a490c0f38ec29bdb09046f642db830201dc16d4ded85c24d1c78142e188263c0a0d2ce97046201dc0c0805501621bbc40f878b0dda20c417180230a661a4417093bb1bee06942a8847f1dee37b41c24ef787323c126f6c73d0e2601dc00980150682053c0fe81f70a2e0bdc2df919e834b3a5c11880770302015405886ed10621cf417093bb034a017c2f786ef103e1e2c17180c31e0a0e6492d81f7040e37b430b8ec49bdb0e6405c80c300be01dc0c0805501621bc4404876b0dde207c3c586ed10621c4c375882f0f4e37b49cf93ea9bdb02e406180770026053c0af827d0c26475c0d3c5530865069617085ef1d2e08c403b818100aa02c437688310f321cf438982e31dee17bc32086490b560b8c118818100ee1a4428284ff2706171c1df81fd190207ec2f28011033e069c0d28595029e37b49c242e180460b847858f09256b104c6fc4f0b9d2e08c403b818100aa02c4377881f0f161bb4418873d0e26008c9c193610186092c2a8847f256a0e12170c2e11d2e0b8c7858e9b1d8a079c5914f0b9d2e08c403b818100aa02c4377881f0f161bb4418873d0e261bac41787a705c6008c9c1936b269a15442a6847f070a0e6c2b28f0a85c33a5c11880770302015405886eb105e1e9c01182e1047a4d8478484130c1a15343098f050aa64dd29b0c05f1d2e08c403b818100aa02c4377881f0f161bb4418873d0e261bac41787a705c6008c9c1936107324f8492083850b1a0f441da83d508fe4e6c47481fb0aa2081c05c8413013a38fa170c02327160b84784538b9d2e08c403b818100aa02c4377881f0f161bb4418873d0e261bac41787a705c6008c9c1936b26c20904787536b80aa0e649208385076a11fc0fe8551033e104c751536180aa4d342a8847f071a16343088f0ea69b104c787524180aa0e641c2936108593a5e0c0802300ee490474b92c127ae4e3c97dd3c31e054b0675683fd1d613a5e207855108fe020c1e78345066e00a401a82f900aa4b0499093d7040a4dcc11d80b10dd61bbc417881f0dae1e2c9ff8e97269a3a6274bc055070a0e341ca85991d2d4b06207854d0aa6020c1e78345066e0f2c1e88ead1d564dac1ca8787105e1e9c2168eb0a4834904960924104720604011807700aa02c437586ef0de220bc40f88090f4e1e2c3b592fb26863abc7569251a686015419f936b24a23ac47528619073210cc9b08384a6d7)))) (q (q (ReplayFast.packedGroup 6 0xcfc9f08f110f123a5e4188798860b0c141e0c3f907fa10049a58f02860b13fc1e0934b26e60c1271bc08104760312182c55108fe4d2c03b818100aa02c4377881f0f161e4437688310f321cf438986eb105e1e9c2a685531d323c0c16d8e6909363bfc1d1842d07a20c1477d8c6f81060f2a182c02300ee3a5c1ea93931c6e0c14756479180aa0e643c843c1830213fc011807700aa104c207937301621bac37686ef105e20c440f87a70f321e2c1e08e991d363a8c19f8ef324810f0603b818100aa02c437688310f321cf4375882f0dc6103c06180bd004631bc1cc82e11df63bc41e083bd0b8e001c77c4c6f80ee060402a80b10dda20c43cc873d0e26190420986490b56103c060802318de3bec7788e97077931be03b818100aa02c4377881f0f161bb4418871300464ae4171815518de036c00980e10b320e149f18e70a5734d6c36392b8a4ef0ffc780525b80d229128dfc05501621bac41786d700de0014921427584ea0312641c0d9032913fe27f8c831dc93c469c983bd1d520f541828e34990713fc0118c7505c6320a77ccead060a080471b820701193bc611a80b9017a01dc1e883d307aa3bc471b830500963ab49b2809c9d2f060403b938319071b1c75644ff8046192432084ff269616ac6418e9515323bba641c4ff26964dcc1cc83fd004601dc02a818101621bbc378881f10121e2c3ea879108fe03646418083079e00a401980c5047604bc9d74c838dde207c3c586ed10621e6432086490b560ff4011807719064fac74b92d90b320ef4779d39307aa3a3c1828e2c9d2f0ff401186410c9216ac64186ed10621e641cc80771e263c249ad8481077a0b8c78883d318960eac77c4c83870636b23c8c38507160cdc19f8ddd25b23c2227fc0230c92190427f8eed1d2a060c3c88eef190316ac54cc5991b591e4606183fd004601dc02a84111dce0cfc3c8838927c11e463c4878b1062207c3cc86ef077a02c41ea822f1c6a0c1475444ff87320ff403b8055030213fc9b9841501621bac41787a7153211fc64080c1017a04bc3c880330aa64e92640c0770302015405886f110121f5406180bd0046498c9d74a998dde207c3c586ed10621c4c375882f0f4e060405c80bd07320ff4011807700aa0e1419b8013079a05441e8815f085a1d562a9819489ff060406180c1017a0ff403b80550eaa11fc27f80b1046208d47508e8f0916081472f8031025d1e4605c80c10c9a1904099819b065a0b123aac4110302030c05e839907fa01dc02a8617016208c411a93cd1d1e0cfc1828201070a38b4103879107aa4cac9fd461780aa1bb43778831103e1c4c3c581a5070913fe20880c307fa1bb43778831103e1c4c3c581a527d60e262c68a98834b0604011807700260cfc0aa82e32799008e0d293a10712008c77e438989fe0e246fc87551c66185a3aad2590c2d0e2601181a507123bbc30b92590d4a1a9c3178e991d861bd60f3861916d1185e01181a51dc91416058929b024d0e2601184ff26960e2476183c784523a621c4c1a509fe4d2c0118ee5034f01541268311062a183430883170536184c2c68ec31d32079c9b4402389fe069428281a7004637e47198ee88047069c28284ff034a008c03b805507123bbc2058c8118b21e2c40f86ef0162053432086490b564e621c4c1a70a0a13fc641875508060e241ca8ef701060f3c1a28ef2871313fc28281a70046154423f81a5078e320c02a860d0c22184c2c68ee91d3a3b1c30b831103ce0e2418b86f499073a741148ec68eab069c282802309fe154423f81a500aa3ba412683110c1a184418b86130b1a185c74e8ec7071a079c37ac79104d21dbc3aa4617866e0cfc6ee8f04878f093477441a78a0a008c27f854d0aa6154423f81a500ee01541fe8399034e4d0c1e38eef1c663aa475f82330c3210cc3d6876f0dea02c40a68616878f092c64141a787320ff4282802309fe15342a9855108fe069403b805523623bbc62c8e97029a02c40d383c69d2f190432485ab1d2d46c61cc83fd00aa320c112824d048e3aa474a8ebf033e079c30a8385066e0cfc6ee8ee68c2b1e1c3c7882f0fae1e9c396843303a2184c2c686068a0b069430a850527f93b5615f83148a0b185401184ff0a9a37b40d28505034a015427f80230aa211fc2a685530c2a08f41cc8c831dde0ff403b833f070a1e1c3c5882f103e1e9c377842d07aa0ed476a80b1029a23a4785c0d91bed3b569a182331c5e267406b8df699070ff430686110c2616346414615834a185492c8ee89903102c2a8847f00aa320419b833f1bba4b6477b838a9bbb020c1e74c818816154423f805526da0e3230ac1a509fe4d2c777940900aa13fc011855108fe15342a981a526963bbc1cc8c81078e102c32086490b5601dc30a8c8499070e2c8d88432878f102c37586ef105e207c3d3878b085a0e141c583d1066e0f1c96c4c818732069427f934b1dde102c011854d0aa6154423f807700aa0cfc1c287870f1620bc40f87a70dde10b41da8c890c2b05340588225046e4f4227fc1a500461a9435384131dde13fc7728efd0c2a3b0c3178e330c323a640f38b688c2b030c0d2940709ff069401184131dde192432084ff1dd218547638e331d3a16ac2cc873b83ce2d8230ac0c3034a13fc774831106463b6a27fc1a50046104c777840f0d4a) (q (ReplayFast.packedGroup 6 0x2a6476641a5813e0e6401181a5049a183430881f58b5e33b20d2c135013e37e40d281811d4e15442a6847f0aa646c20d2c09f073204d403b8055034a4c2405886eb0dda1bbc4178831103e1b5c389873d0f161ca40fa831905c63a540f391bf247601bc038858d0536001c3088385017e11fc09181331ccd0c66011807700aa312c0aa8815000601bc03685b3076e31ca0fac07700aa04d498480b10dde207c3c586ed10621c4c0f78023268a238c0aa80db002603841c293e31cc5069609a81f5034a17241148e94834b07d404f839900ee0154058831927ae091c9ae81a4863301dc02a80b10dde207c39486ed10621c4c375882f0e9a1b5c0118e8f1d52079c8df806f0b1a000c002860702aa073c30982fb04d107d609a8ebf1d4a4f5c12383191e223b2a04fc13500461a94353809f268607d4719862f0e821c640c08ea71dde3aa420786191dce171c6d74719804604d404f934303ea38cc35286a70c5e1d049da839900ee015405886eb0dda20bc41886d70e261cf438c881505c631662c78eee902b008c03b805502aa31c4001801100de096c0fb4741a68a31d238cc6a50d4e18bc75286179d6e163e30c8db483eb027c061841303ea3a9c76a929083eb1044209809f2686030c1cc813500460154320864b0b1e0c4418a831705360ac415f84ad0c2e1c6411387151afe07d46324719873204d403b805501621bbc40f878b0e06205438a8edf24be4e5a38acecb0916398a30bceb51d5e398419f928309161c249aa83848b1f1044209809f0172030c06080bd073204d4011807700aa185c98480b10dd61bb40d2882f106216343d387130c124e6c3098433085e0f442c78f071dda0f541718e3d02a6057c04d458f8732008c2ab8ef11dd63b9c1e9858f1dc5185e2088413013e4d0c1cc8135004601dc02a8ea91d6a3a94757822b067e02c43768617106212043cc8eb3077a0f4c755858f875633b204fc399026a008c0a386490c821a94353809f0c5e16ac38a818103063bbc6da86191d223b2c38c8599081e36a42e3858e8e2b04d404f8c59018601dc02a80b10e821bbc40f87290e2a0c544dc829b25e2502a38ac09f0e820e640f7813518b2008c75e8715277e3a5238ac07700aa02c437688310e261bac41786d70046051c0f391bf00de16640018eef0e2a055275ed3bf1d7d31669b98c5913711d0609a80c3017a051c1cc809f24c6190432485ab0d4a1a9c31787411d6d027e0618399026a0154209809f0156060c7538ea11d960c4418a81e7062e0a6c18293f11d690c1606180bd040a08040ce820724e9027e20980c3026a01dc02a8305062a0a6c04f8ea11d96079c11480b125a2490204fc135246207bc04f929f045e3a4204fd23101860c1418a829b06220c5c2088399026a01dc02a80b10dde207c3c587291d7a497c04f8e9aa4bf01dc02a80b10dde207c3c586ed10621e64011833f27c20f0c2c692518d8a07cc63a4ebd81860154762833f070a3af424592851cc548c6061830506220c5c05e8399026a01dc9319230a483030c05e839906220c5c9188201040e104402a80b10dde207c3c587190d8a48dc2c681e727c23a6a38cc0c30e3148c602a8ea51d1e08a40f380b1237e497c3754ded85c62c6a182c0c3017a0e646f6926306093c462f78399026a008c03b80550d2217249e680b1067e1bb40d286171062163424484810f3218241e183bd0af2175c2e687fd19da21042d988210cf636da6f6c4110172030c05e8399026a01dc02a930901621bac0d2882f0b1a1e9c3048613085e3bc41e88e951dce3afc1ea83d303ce48d471a92c31dc50c1605c80c3026a01dc02a8ea51d523a3c11581e7016246fc375858d105e182436b874d0c2601bc132803b007a081c71792311c8d04d618281351de63bf477983f9080610247868f051bda1532779c3f907fa0fec93b854d1bda3bea09ac135060a4f9c7794eff88263c32779c1351dd2008c9df8135278e0c1209ac135060a08f402f802301b2259c0624135a4b204d240ec33f272520561c28013067e04a4735479b83023b9209ac1351dca0c149a1813500463bca09ac815060a008c03b8055073220740c0817f1d4e3bbc733840f1dce0cfc788879b103e1e2c09a481d860a4d0c40a93b5004601dc02a80b1103a1bb441887991dfe3bb4777840f1dce0cfc7884eff860a4d0c40a93b500ee015405886f110121dac377881f0f161bb4418873d0e26207405c823d00be008c77f82e302aa004c00893eb03ee1634103939c9dff4d0c75a840f0de220243b586ef103e1e2c375882f0f4e4d0c9ad92511d5d20761cc8815060a008c03b805501621bbc40f878b103a3bfc09ac1351d9d3bfe29986410c9612b49d88e66903b01dc02a80b10a66105405c8023277e1bc440487d5075e0c1411e80230a8a15042438555103904d611e805f056a4c1c0f180310b1a04d423f838a9df33b94779d3bf1d593a9e0c081831dd9205640a830526863a9c7678ef180464efa40ac0b9060a08f402f832d0502180c40a4edd865a066a0d2c6ef103e1e2c37688310e264f849f581a51dcd0c1692c830499033b7405843c1845e48ea182c30507823ba227fc52323390f06182802318ea0b8c9b7430587820c1474a84ff00463bc49a58eef1dca19243208c809de3008c03b8413081e3b947778ee70b32) (ReplayFast.packedGroup 6 0x1e9c3c5842d1be614d473881491d45150675b85991d1d0e2632086490b564c140688055091201e41c444899d1e398416fc2a118650b661cc80d107f202e4061802302b201543488deb1d1a08e43a09343251639dc91685c50b7e103c09a8e8b01621bac37786f1105e207c40487a70f161dac3ea8df31bde15042a282d905be1554244848723391d060118e8d02b2192432085ab1ce61664363922d081e36b4392c0231d1a39cc2cc86410c9216ac11c80d107f2015409a84151d16263c1c4c0b10dd61bbc417881f0f4e1e2c28041a5804609041db81a51cfa3ba403f815d004a4af401193131cfa01fc0ae80e91c9a04dc97a805507f210442098ee71dda3b9419f8814834b09049a381a50046190432584130e4a0e247428eff24721d0473647258046104c09a83f9018202f41db824100aa1c647408079046248e40ae80b11cd2036c07486ef1c9e207c09b8703024a1c941508e988713008c2098411034a190432583891d063c1c91c8e6b0e8312b49d8438987124d0c0118413026a0fe406080bd076e090402a87412472057401880db01d2077c2c693e100ce1e3411888091d6a3984723870511c7122c9d1474187124d0c0118413026a0fe405c80bd076e09041288e770462027c03383d107a60f542c68e7f1c561824025809d04e64c921c4c023082604d420883f9017a0edc12083891d360c647418f07046a01e43a043898046104c09a83f9017a0904471815d006208141c48231046a3a3a1c4c3b704820e22471c023082604d41fc83b7048239cc11a83898712019a0d2c3b70482008c0d28e7d1dd201fc0ae8025257a008c9898e7d00fe05740748e4d026e4bd40ac805507f210442098ee71dda238c7724b5180fe057401292bc87770ed449241a5876e06949a543b7804603240688e3b24f23a120d2c023082604d420883f9018202f41db823100f2090402a80b10dde207c38183bb0e4a06947428eff2472057473680db01d22c6e24593a31cad1c9601180551d0248e40ae8e690062036c0748e4f026e049414d9306834b008c02a81a51d063c1c91c815d1cd6036c074848b274639421ddc3b700f208c40118413026a0fe402a80b10dda20c43618411017a09041dd89610e4a3c121ddc0790046056402a8e811d323bec0ae819f0776036c0748017007a393a4b0c023082604d420883f9017a06947418f071d361d0691c815d1cd6036c1509380876f09040118741076e4d0c7588e771de601fc78588e7804639dc91c8e6100fe05740748e47026e00f40ac80550822104c18c8eb50e32238e1dd88158732122c036879b870a1e6693086d6834f008c73e8ea900fe069a1dbd34b0e82090401180bd0822104c1db8719063204d411a87248e83032406888e68e4b01ec1fc82410046015405886ef103e1e2c0d28e851dfe0e2491c92af1cd91c660118e81034e3ab21dbc0231ce6069c747431980463a0c75781a7a55605720d2c02302b20ed404f4135830a062473792391d15027e03d839900aa019c058858d0dd61824417861327bd019e02a807b251e4f82011c023013e29140338b52813f008c09a81a5076e027c4dc8e33034e0c6497446c180aa476a04fc135013e06941db871907f202b401180771d8e37e474e81e70d822c6c0f98b508e33170c7634617a6c632d20d3d27b1d99069609a8023034e0edc30b8e33034a2d4a182c05503ce0c122e1ceb1048a170a30bc3b7034e027c12683150c2e089c38c829b00ee3a7415f8df91cda3bf477f80e102fe4e0238cc1a70c2e089c1db824d062a0a6c1888317013e01dc02a81e724761cb439287d7105e1bcc3a680b104d2060c3098eff0c19185e1db824d034e027c2e1c31505360c4418b80551d62020499091e7040a3a74103819d03ce08a493a43b7813e3ba477883b689fb11fc2a843b7813e4f1c1db43c7a5d63a8a1dbc09f1d3a069c011831983ce2d4a0d3c09f026a3b1a04fc135013e0fe405783fd08023c0c6fa81a71d8610041fe83fb1e06008c74c8ee51df6079c9eb8ded258106960f3940a813f0c6409a86a50d4e0694317809f0046163c7814319826a027c76141a5813e0694126831506320ac47694319826a3b0c18c83c7034d0c661268315053601dc02a84131d323c040f3822903061b2405892d11d59069604f8023034a4d0c77c41a5813e1e6c04f8ee500464efc09a807700aa027c0d2822b01621bbc40f87290b8604d4011807700aa02f406184131d4e3a64772823503ce02c437586ef105e207c3a68729063216343048613246a09a4103936304020a6c91d8eac86333a6402a92b309f9069609a8ec2813f04d401186490c821a9435381a50c5e027c71989b90b56163c54c8e90813f04d435286a7034a18bc011831926861d0404f818118b1027e0d2831926864ed401181350d4a1a9c3178741013e0e6403b805501621bac376882f10621e9c3cc83b71dde3aa430c881d12c210bc9d48ee6876f069418c9343276a01dc02a80b10dda20c439e87130dd620bc36b8023026a1a94353862f0e820e6430b82e310290c6609a86a50d4e0694317809f004601dc02a9373063202c40c08eef0b1e3afa18cd3730d4a1a9c31783990dd61bbc417881f0dae1e2c394879108fe154418c858f278a017423f80551d464f140f3806f000a073c14d81328633190432485ab1d22))) (q (ReplayFast.packedGroup 6 0x12b41068ec51d3639ac78381e709160a84589420d80aa01ec20180671d623a749ea8ec6834b027c0118e831bf20cfc2018149004639e411580cf1ce6079c0d282471cee067c106854d0c2a159474346158a9a154c2a8847f004601541cd83850c2a3a12106c0231ce6079c0d282471cee067c201807b0456033c0ac8055026a02c492186eb0b1a20bc303874d0f4e184c1328e8503e60e6421783b518e9069619f802302b2184430685af1d0a0e6410683b5165d027e0a4802300aa02f406080c307f2104c1db8135013e48e40ae803101b603a41028501034a3b0c77d8e691c9e01ec09b80b10dd61bbc417881f0dae1c0c956812527223a620d2c149018602f404f815d006203040d285c58b4e077a280d30926f23a92244c3b700aa391c7308eb1007a4e9a0d2c0c3017a052404f815d0062081407480db2472008c2098135076e0fe402a85c90b8a01e405886eb105e1b5c24481a51d8a3a6c735829d1ca112261db8e9d1cda395c763829d826e4ab20d2c33f07f205242e48023082604d41db8055018602f404f815d0062081491c80db01d2171403c80b10dde207c3c5864d0c820b340ac83990a0225841c2858d26c6494438a409f8046104c09a83b707f202e406180bd00aa39e47418e851d0208ac03d809f00ce0e6405883d107a60f542c686eb1cfe38ac304882f0096027430987a7040e10cc3628553062e066a0a4c02302b201540d281491cfa4c4c777807f02ba4bd401980e91c9a04dc14e80790466171c77383cf1dca0fe420783b71dd23bb41cc818724650a760a481a704763aa20a4c1a50d521a9c0a4829d268608f45a8854101060f2c1e793f91bed0a760a48023053a122404183cf1d0200cc0ae4489853a06949b98149004605642448b5104763c0c40a92391d5e39840c2869180fe057407480db2472008c0ac805500f6101c2e38e8f1c8e398409b82a1024a1c1440486f10162032421fd2791c5d0e26011813500fe057407480db2472015475b8f130e8201e4917870510121bc43c880b0854717c45b4429d834a4dcc0a4802300aa0e242a8847f18ca020c1e583cf07a200d40198337068a488473f8e8d1ce64b4c01f839508160e343c387890f1e20bc41887d70efe1b0c396836506c64ccc01181590baa15cc6f580550d224a2c73b819f25e2005c151829d087e4b3a632c149071215442a681a50c82192c24492390fab159425444898d8e15021c4c641034a19242d593730292008c02a81350712020c1e78033066e0d149108e7f1d1a4b4c1ca840b070e263c3c5881f0dde0edc05843898c82069432485ab26e6052401181590c9a192c9be83890faa48e45a882cd095a08ec170807918b2171c96c8f07091239aa62cc07f02ba036c91c8023026a39c49e28ea305424b9c3c8c0c90aa90e260d2937d004604d49b9814902b20154326864101a2316403f923902ba2d4416680db01d208ec170838900f202c4377881f0f161c0c3c8874109164a3262cc0d126fa008c7468e731d061664033454180464e520a4c1a50046052438c81350a824d0c9828efd01824d0c3ea9239017a057401880db0e320fe4983829b076e3c347368eb10916255e03c92e68fab008c742454182921c642a08efc8e33030c05e802302b24d342078e851e0a05742e38031040a3ac22a0c641034a19242d581490046192c7878e851d3a3c342cc92391cda12b4244c48b1b290b8632086490b561504244414987f2030405e81a500460154068814905c204d438c9343260a0b6491c815d0062036c0748ead1cd2393c03c813701624c1c377829b25491c66011814905c204d40d293730fa90b8606180bd00460564170840f0e3220562e38efa8fab03441fc80c3017a015416c923902ba00c406d80e9040a3ab474c8e691c9e01e41508137250d1dae1fc802302b201542e2807901621bbc40f87030e82171c74d8e6b05be39423a0c0551ce2396c16f8ea28b8b0fe406180bd00aa0c647478e6100f60a84058929b25d90b660118e808293030c06080bd034a008c0ac82d92472057401880e9040a4c1404781df0b1a052420785bf0a030e6406883f9018602f402a8067063239ac7288079007a04dc91941498c9a19040d282d92472023c06080bd02ba00c406181df260e0b1c14d858d040a4c14019839901a20fe40118055026a10541e683d102924ecc03c80b10dd620bc3d3842f0c2646ca0a4c415004604d406180bd05b205740188205260a03a406d923901a20fe402a814900f202c437586ef105e207c3d3878b0e06140473792df1cb1052606180bd05b205740188205260a03441fc8023026a192c91c8641095a105475a8e61065a122c4ab9294811f030c05e815d0062081407480db2472008c0ac864d0c820b34047840f029216fe0c28e711cd60f1e2e38e6082934c1406883f90046056402a81490a8201e405886ef103e1c0c1e380550b3239c472d82df85424b7a0a4c6410c9216ac06883f900ce3a6c16f8e6a811f48e43268641059a19242d580c3017a05740188205260a036c019925502be0e6406883f90046056402a8135082a0f341e8838902924ecc03c80b10dd620bc37187a7085e31d40f9808f1b5a17c42aad2791c7d0e2632086490b563c4c7508e6f0b320b7a0a4d30507320344011815900aa0e242a0807901621bac377882f103e) (q (ReplayFast.packedGroup 6 0x4b6a0eac149011e069c12281d500f201ec75741d58046056404f808f0292069c122824d05c226e402a80b10dd620bc36b829d0b8e49f474d41a7a4724b6c0474149813e008c73c8e831ce605241fd8e848293079c0118e8300f6023c02a80b10d921bbc2a08e77103e093439492d50629027e04780230c9a190411f8311062a0c8c98682c8811f008c02a8149011e39f475f931300fe48e40ae8705006200cc06d80e9013e3b9c1e783cd1dca030c1fc8411081e0f440d38205276a3bbc7768079030e1224058409f8046023c9898e7d00fe05740748e4d026e036c012803102921c140ac807b013e3a549a18ea90a02171c777824b041a07540c392b51dd9075602a81d5016108362018ee483ab0154377881f0e064e44092409f80f6008c04793131cfa01fc0ae80e91c9a04dc92a815f02921c1497a8ebf255a1b6441886e51dd249e471a83d50115023e0a4802300aa027c041808f00be4d0c28081a503aa028c0568135081e15446ee83cb102a11fc19b834507a248e424d8e791d023a3477a83851d0a1e1c8d783c683ab020c01180550c821a94353864b03aa3c0c7618e811d5a033c91c815d00f200cc1e783cd07f2103c1e880b11dfa18bc78084ad0dd618642c7882f1b361e9c29a843083ab020c02a86410c9608340ea925502ba1c1401980db01d20f3c1e683f9081e0f4425682d905be1224058807900ea10fa244c0550dd61bbc417881f0f4e1c0c1e38e6d16363c321e3c3990713186421742df80aa3adc7388e5b1e1e01e401e8137263d0b660af802302b23b2c73187151c923a9476392a7007a04dc03c839903e64cf45df80971c61075601180551cf239749458e8d019e102c05886eb0dde1bcc417881f0fae1e9c3c5880b03aa377419b83451cfe0e541c2847f09161544745420d8046015491c8e7925163a34067840b01621bac37786f3105e207c3eb87a70f16202c0ea8ddd00660cdc1a28e7f072a4f920eac0231d1a102c73c80cf0d4a1a9c2078e850c5e3a2c9b8858e834b10446fc408f813e05240118055011e028c0568135081e15446ee881508fe0cdc1a29239093639fc73c8e811ce63bd401f81e70f3601ba047c1490b92027c0418023011e3b0c7408e99019e48e40ae81e701d21c1a047c149013e17240b980830c9a190432581a5247205741668033079e023c2078e6d1d3a3c3425682a10916305a0d2c5c902e6008c02a8e8d1cf239cc969840b019e079c9bb81a51bba0d1473f8395237e1b2c00681d0834b008c746840b25a639cc32086490b56103c0d28e850e4a25720b9c02300aa10449eb8ddd00660d149108e7f1cf23a04739928b007e0e5406781e700de1b5c41786eb01620ff4742409f841a3bec04f8173041a008c0ac93431e06171c7564173841a0b6491c8173030a39a20b9c149013e08349b982d900fe05740748705247205cc5898ec282e7027c9b98149041a0b6491c864d0c820b341c48173080e4eda0b9d2f9040e01ec03f815d01d2036c92a815f0e0a48e402a80b10dd61bbc417881f0dc61c0c3a082df03aa05cc044821b1c59075603d805501621bbc40f87290dd620bc3a686e3040e008c0ac81e704ca48dc2f89363248607541da80050542023410d8e2885bf01547318e4905be3a421c4c6911e05083604f81490046056410693430a8248e438285bf0a8201fc0ae80e924724c149be805507120f1c7578e6b1ca201e401e813701621bac41786d71dee01b21e3d2390c82192c3c8930500aa01ec05886eb105e1b5c0118159247201fc0ae80e924aa057c38c84890b2e171c2aa43898a8201fc0ae80e901b648e49be802302b201541c4807b01621bbc40f8703078e18542e393c52746396a30ac0551c8e238c75a43c7878e39c21c4c0551d5e39ac7288f0700f204dc245850485c33b1475285c71d99083604f81490046083491c82e1026a2054047871885c3052404f9373041a01fc0ae80e901b600c432092390e0a192c39d8791013e4dcc0a4820d00fe48e4382815d0062036c074873b26fa01543b580b10dde207c38186c5013e05249b9820d24721dac03f815d01b6193432082cd0e0a4df4170838925f2081c30a476b8c96190425686490b5601ec7848e6b1e0e4b6424589468c2b079c32086490b56015462c92370b32321417d8c8087133b147258e630e2a01ec97342e1841a01fc91c870502ba00c406d80e90e764df402a861505c20e247628079033e4b649e7473b818608143b5420d8c8219242d580231d1a39cc2cc80230e7639e20d2c081004601540618205033a490c0e881350d960e6438c409f813e37e40a4809f034a0b6403f92390e0a0574074820c8e0f39a43838e4e841b17247618e99102a39a44b08e4e834b027c6fc809f034a48e440a81490e0a01fc0ae80e90c9a19042e482cd041a091c30a8ec516273a6c7358e5112c3079c383c2a1026e1c1a40ac0230c82192c09a87918aa21f542a64705a4f24e3230ac33f080601ec2e4807f02ba03a406d923900aa02c437586ed0dde20bc418881f0dae1b0c3818729053a1854362ce5f1c8a4b949d1461580fe057407480db247201540cf8017007a392472081e7054248ea14ec07f02ba03a491c8ea51c8e398414e8e8e841b01fc0ae80250062495491c8611018a08142c680c7041a06342a6420d8b92008c320864b026a) (ReplayFast.packedGroup 6 0x1fea396c8170f451ca640b87ee8c7f210431f472590821ff238cc8410fe91c563b7880c8e271dbc3ec47118ede1eb2383c76f0f091c163eb880a8e0720243e340179062005a37ec8310f011a8e41f86a28de720f435146f1906a1a8a377c8330d451bb641d86a28d8720e4351463f903218fa00bc6c3002d1afe35f801686070b8c0c0823106050f0602c83c08dd7038402b8ee08dcb017c98346c98d2a4cd2362c52d241d06d633681b48d8302048f6469181024792050c07d0141027603e809c83bb017c0ee43c981060f221e6c0830799079602f81e483c3017c0f041df80be077a0f1c05f03c50816040820483ff02040ff420181020802101c081040504ce02e8132813701f404d409980fa0262098c05d026104be02e812e82af01fc0ab415b80fe056a09ac1810269185e0118e1e8c2b008c70e45f78046386a2f9c0231c2917260118e128b8b008c70445c3804638122dfc0231c01165e0118dfa8b230174929458f819e4ab22aac6bd232504b602e812c8a831af48ca4501830201641509338861314e47688308891315a421fc56b0d610f3e2b28194879715940cb43c78fae1db21dbd10b03ce3e321d9d0d30542421a18cc76f0f390a7637181a5905e1c420aed259014f057405380231c32384403d925502da057c93c92390046383470292dd1bf638041158057030a010414e80890dca20c437681a51c350a76011820704164be4705415d853a08f49a1805f014e48e403f80230c9a190493c80d902b249540ae8b5102da00c41fc930703be0b1c19682790b4e081c9da8e151c32381470d8dfb1c02016c03d8185019a01041ea8148860b00cc1be429d814e48e43268641059a008c708925502da49e40a387572472193414e829885c3008c707429d865a185c01186a90d4e382470c8e0505420ed41f98c0084a7015c02c8e5e814f05cc0ac829d014e4d0c16f80231c1a386435286a71c4218bc12942df8352092c16cc05f0b890a7616c829d004638649dd8e2085b3008c70c80a7053a0b8c16c823d2646008c1968e0e85b3008c70d80d90d521a9c6fd83f307aa238462891ad082637da14ec0a72686027a0eac1a9037d029e05381738046381a053c0a702b3008c70840b1848e1842053c0a90046382403b8181014e17240b981590d4a1a9c31781d503ee07c402c840700464a2470d80b10c321bbc40f878b053a03540118e1b00b2101c70a819b067e16641c38565072e387214ec0231c361aa43538dfb07e60f546a041d5830201dc18b81f703aa07c404080231c1201641d9929883ab1a940fb86a70c5e0754129c0231c16386c17185c7190d05660b98158841b36cc2f88dac83ef008c71041f1804638320eac2e1268a32220b9d3cb004605cc70c41a78de202c20b9c0a702e506961fd92e282e717240c080770046382470d8e0b1c1a016406983fb05c6067c05886ed10621c4c39e81f7040e082c6fd807d00924bcc06a8e010132037c0af814e82b3190432485ab004638247108e15235a2a62053c6c7014d0526962808c8157048c73240a7813e029c9ca80230c9219047048e111c32388417185c70b56164470a40a7a696008c7038413004602a40538e1e8153008c70c40a7813e140c01193bf1c21027e0118e0a811f09049a74023811e496404f80230292023a04fc08f0046092418a82b12546023c0118249062a0afc9a180a725264ad42a04023811e02a404180232472057401983cf01864b6a011c0a90106027c05380a30156023c0118e731cf2056473b824506220c541028317053600d418283ce82b3027c0118e791ce6079c0548e81014e02b405180ab011e01540ac89b925a64acc36583991d09056605380a30156023c126841106220c5430683170536184c36040a9811e02a403f815d00624aa4054809f011e008c0ac820d13720b8493c926b014a05cc2e3820b1c7105ce03f815d01b649540af924b2472027c05380a31c8e0a74730803d026e4d22057c8090df902a604f80a7014602ac047802300aa39cc73c81e7015202048f38245040a081c1888315033a4992054c1e700463a0c05380a30156023c2a08e77049a0c4418a831705361b0405486130e5a18243eb858d0f1e3a149f08e80814f023c05383b7015e0b640a4c1a51c6502be0538083015e057401983cf0186069a057c0a7013e023c01180550c9219047398e811cf2079c1148173137216ac205859926ee229436440a7876e023c0a48249062a0afc188934300be075405782df00fe4954925815f05b238cc93c818b24d6031418c80a7044e029472385c311ce094c09b89be814f029c01181591c923a947188ec31d8e00f409b81f107324cf218cce63044e398216fc08f004639dc113932883ab023c0a482490622017c02a81d500fe49540ae924b01b6062c06283f905be02c403c807b06310b7e0478249062a0ac414d80550dde207c38182df267e049216fc08f04920c541588023261d0b6692c808e83ab023c0a48249062a0ac40118e7a8293023c32686410292075491c87052636390c19182c883ab033c0478023265105260478149044a075491c92da83ab023c1128311004639cc11493011cf10526047814900fe057401892a903aa027c047802302b2015416c89b905c2102c20392e90bee17cc75681e7164607cc96442d9829208360479239049a))))) (q (q (q (ReplayFast.packedGroup 6 0x23de17d88f68da7087c13e42a9855219ec369882c9e13067c35f4f078bb2235a782c03b00da4cec3cd4f0185da3c02781c8c3098e2332780c663050e0bec9044eff8cda1a3a77ec02b0259396672c86c29df739b422d4ef98cae19ec4118ef78fd61bc431b85869deb090c0d881de968708f47754b35809602720dccb43166a0d6459541b7836e06e432a4ef3a31612ec29a8ef18f963bbe3ee855a9ddb01e411393149dd706a40ef4ee98aca153a773c0d9065a09e2772c407067e16641c642178b320e2a06bc0d7042e0272771c52707c61ac2770d13d073e454276fc6e31c1a3b5610381be9da70cb419291149da300cc74d918d022d3b362ed8e909d97162c763d1990cf93b1602e84a49d8714a426f844324153afe2b985849d7b01444dc4eb787aa0f4c7ea4eb58c3a1b444144e019c023ad409b813d215a171c83c4eb59d6a04ec80885c720413ad681685c720c53ace7ee813b1f8d1be608186f900d93ac606a8fda9d5f00ec756c3d501153aae1d1839f213d1d1638a8744829f05fc070814e9d5308fc1894ea78f021bca40ec04510393a96040824501893a8e07a92209d433d442e38f488a0b015c2824e9d80a200da74dc57f0ce61952048c2710bd602441114e99848a0c32141c0d7013909ee14180b704f53a560bc86b09d2315c42c34e8f887212c422e4e878d6e1ac2742c6b51cff14943584e7d8a4a38ea73dc52508e939e61b6847c9ce3190435848018f2220021bfc6b30d610dd61ba802106fd39be02583e5068a0dda736c76d0de539ae35a86b09cd314442ad4e3d8baa38f2733c7b10fd6161431d845a9ccb19d42564e638cea0b1a730c44308f1397e35e856c9cbb110c23b47b38d721ac23b1c7b30ec5396e39086f28ab31f742ac4e598f66117272bc2450621394637e87a89c9f1aec3584e4d8fba1f7c3d8882508ba18d433d4e4b822211ea13ac4c708b60d441fb426d84da09d2724d3270639391e0c680c49c8b4b8438d4e418ee219ea71fc72d0f9d38f603d80790ae6173a71dc6bd0d6138e612283149c6b01643c792bb248e36ac00681d09c6301f49ed4e2f8096026a716cc6f1bba0d148dd4e2b9c5a05fc7154e2d9c5a41ac0c390c29c5b06140c0818920d938ae0c18181212d38a696b87889c43034406480cf1ff1387e1c3879900dd1ede02b848b0f6e47540944e1d807e0e541c3879900d9386e2f583f49c3301440df803502260df270ac0b9016e1832709c0f502b538460c282a10249383e0df828b05313836066804307b20232705c3290335382670483ff081245d2704d18507fa45da703c5830ca93816311827e9c03380409b813d214d380680d813b20b137ee03e817c9beb14b43584df3a6aa0e126f8c079046249726f7c52707d937b610e92f287670ecc8964deb86661ac2197c32f0d6136be91581ce9b5300ec1cf83d900da366e99d808a990f18b43584c818c5a1a1c2de4c73a40e0c6a638c23f06460acc1864c658482189c13e4c5980ba031239fc73f253a1402628c2331b552d462f386b0965f14ac3584b1b85c606040a74b1389c2110c3ae4a9986720e124dfc47f025d26e63fc837a92c3147c3514819882620624aec2c1057a19524a3c24d2385239e9268104905f20bc08148e387b2022a452c52b08ed210634682d6907f03540c9483d816e0c4241dc2210d6120e697086ee906f00d41bc48338f0e4ef436b9355106520d68e581be906701bc00383849063049c417c6ff0ded209e2458128903f1e1c9ef481d88b2041240cc24d0c1d0f0691583c0900b201409648178442027240ac339070d20363bd86a29017176c3784809a39a1612402c0f10531200e04486e70df6040a3fec6a30ef60c723fdc52703311fe61a483470ca91fd6024822107d602723f7c1830f0d1fb609782cb8cea0b12161c2c30c8e0b2a3f2d2b7070d1f8e03a92a0829301d40a447d980b2490a3ebc0591901019e20180668d97016c36547c780f24cda3e2c0d11be11f0603d881c85b708d416d47bf80b64bc23dbc405255d1eb603a933c8f4b14bc8f047a38a5a478a3cec3fd27d51e6e03a93fa80e738cc039406f80aa01ba035c05500d501b602a806c80e3015403845cf8d26173a2e6c6930b99172e34985ca8a171a5428545078d2a141a2c4c6590b11053e03b814e839f01640e7408d80ea02320fcc07903f1054603b815082ab01dc0aa438780b60e1a044c07501110efe03d83be870b016c1c2438d80b60e321c5c05b0715054e03b815283a701640e941d780b2075a0e8c05903a104a602b8128824f015c093412580ae04921dec07b0779022e03a808a88bf196c22f44638cb6118a230c65b08c1117632d845c83fb01e40fe43c380f60f0a33ec6570cf9143634a850c8a131a5428442eb8d2e0baa174c69705d11a0632b868088b7196c22d41fb80f207ea2c5c6590b15161632c85848b0f19642c34797904e1fe23cac8270f7d1e4e41387928eb7209c3ad470b904e1c2a3c8c8270fd91bc641b86f08e8f20dc3a3471d906e1c723c5c81f0f891bee40f86fa8f0f20bc9bd46bf905e1afa3c2c82f10091df641787968ef71df43bd47678efa1d9a3a5c77d0e951ce63be87388e471df4391470f8efa1c3a3c0c7e50fc51dbe3f287c08edb1f943db476b8fca1e923a0c7e50f291c863f287208e7b205c401473b902e) (q (ReplayFast.packedGroup 6 0xb4e8ce918700ba0b4c8554f6d8dfa0d8a4a2c05f00ba41d42d88853097a2276465896b0396227a429c85321c22152169c2d3090a45f2169c05d233a12948f18f6d113a479416988c5064a3e7a44ed19d23c63db402e84a523ca0b4c431889d118a01a40e588ff0b6225128f2c0b503353db602e84a500be43cc7b690750276218a8f1d1c322a547864a288c5039622728edc0c1016a01748ed91e30276478484651e3818202d48ab91e183361adc77f854ea3b7030405a819b0d6e3bfc8eac54f1f2546768e1919c8253075c3958128a38703042a651bf826e42227cfc05d1e9e0a847cf51b1816a017c86c91af85aa066a8cec68d22a543ee8a3859922b543860e5886ca1bb1ac4296852f06ed432610a8278a16b02d40148019032a14b408986b10532194c707847b216317ac1bc50ad90da21641c08862a14f214c44e8123112d425e02f805d05120b22838cf8b20d7079c88450658dba1e341cc8385000e01b2365c2290fb1074636581d09fcb481c18e429d819a060c0b0850311c60a747f2506386720e4c1c25059846e0742815c0b903353fd605c80b70c213fb61f28fe9868a0f227f2c0df02c20542789c1b303b9055628181549e0f1124781c34d0ca9268e11781d692b73924340494f8dda1cf42e54949825e0b324a1c05f03be00b4062493390461fac2c2492d888624a633a865491a317844684917888a0de248ac4ef0eb923561ae8ebe91a30d642c248b186ba399a229c63b08a61612437c3db0ed61fc2435c6750945219e2f5809704450c1600e8304876f012c05043b3915a083c49483b311aa2344766820f122a24a41d988d10bb623541db86b70fd6204444480bb062a0cd4128861c8767245435b820f230a22241d98861911a16da1d9cefd11120ecc43780bb11de020403f8949024641dc83482e3062a420242ecf61219e0e5486843b3839622241078915125202ec01681dd1dfa0ecc1079185017a02ec305888911de2454494802d03ba3bf4040866d062a1a0c430899d10ba17c48644861a0e2438486e90df0be212144a7485d80fe0b8c86b895920ca121485843b3a30a02f405d860b03961adc04180810d1e16dc27483ab09e213bc45885eb10d621741d990c720de436c2e3909690bb2174433886108420d7c87248b18396020c03e808104460fc4128886b1d9a24b43f9486b810601f44358917128622c41d9492d8e7207a2494d1851345245610791850b69235e86390d30b8e436a466c5f121b523263c88812876f17c446b43b3a1a60ecc19483b682cf059c8e748bfa0f6432c1509104841f23bc10788b7031e22544448967029641ac040807f216922c609188868777148407f8f50841f0eec10789a690a303ec22e43bb81660654458852f1112214446f8efd0176020c18a83b3133a0eec4b348b18d6e418c35888bf1161230e2b88659233922fe44480bb0c560c5419a48b18d6e222405d80b3062a09f419a488d89d23bfa443c8871fd20f4c7f2488787aa0f5c84e4851817600b40ee48398ca60a623b8c4e71dfd083e10788de8ecf149c789420f9dfa418c44488b70ee2214441c8895110e083c73e895a841f195c05d807d010200b403f851702960a1c1778697216a3fb4834820f0d461d9c17482a103ba42ba443c8b70ee23bf44448851112a0a1c17786570d2e006c03f85d112ce145c0a586a320d21d9c17482a103aa42ba41cc8b70ee222244288895133a24ec0f985d9050e0bbc03e802b0036020429088391fea058408b902a90a344f40c7808301022144297891512b625b40f983b521f5215e3b6845a90a3063c4968867119a198c03e807f02fa03ec33f895a8ee322dc44488b110ae1dc417786570d2e44f444388510a22469c41186f10bb222323b8c88910ae22543b885190a2224a23b8c55305de1a5c3b884c7117d1dc63b885d9126522fe17786570d2e020c03e918f10461bc42e885e520b221f629783f290af154c17786570d2e3c1c43e913d1e06230c28c86f30eda1e0442b8519010601f42af90ad0a5e22fc464843b214e116a856c51900fa01fc0be80fb20422322458c15f0aa622c2853c3d907a64002458c0b30329222616a89a7215a22c444488b69e27179c8434889865a01f404082230ba21abc2f58888923f13ac23a48898d2e195c78988890c66198c45f88d110fa161c17885232399222634b867d10461fac48f8995122e429c444491f8d2e223448f90a785e2429a8d6c5730cc6466a458c2d5134e22e433188b111cb208c33e48b1a15a22c403e80810fd623941968222a30b01f404082731e1d23962e888e9132a23928bac6af044544f603e807f0a5a044c0be512d8ce212a288ac52509be3972861c5ff0e0a4c52856c01b005a3b52853c52320f1425e091894ea10f020c03e83f2a0f3195c981506b83e62672831c0bb01060c5405347718cae2184461892d0ee2469a82cc5d9123d40b61da8506a043132480dc43b08b94046808813b054240a2808cf2d027641127fcc66924013d4621c84b708b93d262908669024612dc07f849123ee1172789c07d00fe0a5c0be4f118b42195273ac6ed0da2186a41cc697010201fc1758e7510713c3e2f4822291ef23dc46f4f0d844625fe05d897e932b15cc2c3497f81660a024bdc97b0bb617544ca497b92f6174c4bf42a98cc60aa2785c7610eb1) (ReplayFast.packedGroup 6 0x2d40c288bb1e5937f67958f491bfe017c793805d1e4a37f42df80531e5e0a9479c82851e213b7e79b838f1dbe0b4c87084f91e693d2602f8f27017e02d411b823504523ce479693531e5106860d181a10c7d0a966d592bb071a004c1a1834125ce0a947774f2f8b3208dc6d592bb071a004c1a1834125ce0a9414f8eef8cf618fc4104edf8aca387e79a8993872e3cca4b4cf332386072244cc553082e22644b48f3292f31e3495d91d31b56002c09349698aa60a5c20b88991f1d25162b985d50b0d24fe34088748d97193c32184a881cb18ac2de40e38452014c9a893150d96005c923859b0b26038c07281cf0c7e48ac410867b10e924ae2b88584920708d4933489991320a5c48149198ce242aa44cc4171132413a485c52b1cb9226620b838f11320b4c0148019004e0e541cd904b20b6242c2368379037e16f42f588a191421ac2485c38f072a470c8254903882e40ec20b8903082e454420b89078736450a481c38f05a613ec2388901a28623fe1ca913a882f0e3c1698873082e3e2c1d1920b228a23fc9d5903891ff21cc20b8f8b00ba4214467c13710ed109e10e81be882f105c46783a3071e0b4c06084f90a9e460220bc8cf073e0e8c4398417084e10941c7847f11fe226416980b500be01740148019032a066c0b6817906620c94358848f06f24264871915d05b6431247fc877119e0e7c1d18873084a0e3c169805d120204dc851909909f6119447f490190e6233c1d1839f084a0e3c169905320a2125427d88ff91320b4c05a8029003206540cd852d066211ec47dc6b106f2123e2e885e7091e267c4be857312661a02469c8450f0d233e16988cf09a2134c43a48cf90e63ecc02f8f6700ba3d1c20b8427071e0b4c05a84f908fe06540cd83251f320614150823505b63d640b7816d1e3a3cc403a80dd25cd23362f5809707ed21ce2128873134122ee192819a91470cc4358487390e6228635d91e4913b0c4c7ce487387220e6406088730a9a3eaa44dc52d26cd21ce1c7887311360b4c27d489b872e4822439c397113221cc90448998182153430b4873871e21cc44bc0290032179c1bc488b90861412439c46d0d6121c69058f8a8387070c46542d385a64792436c12310b3072c83748538a32156a3d7c015000a387a247c5e713250b4e16a811b0d6e251416987af09c613bc4328859083643b4247885b0a5616b485685f30d6121262f1858a8f7b0e7c84c47af8f5e046c16980c1017e017c3de85b30b6221cc436884910e2182c46648498236481c42947bd8052006442c8399073e0dec89b47af928a1ebc27480c123a91ebe08d8859023600a400c885f06f60d54434448f90ca43b420d85e710b5046e903811a8393072420cc399073e411a0e4cf3107223cba08dc1c9128a046c277868d0d6e008c85a4361822606520e4c9450d1a017c7b08945023613bc27181c911760d8447f41c9928a046c271868d05a60724212841906c223642d688d307023e2a1b0c12306c110664a885ad23c10d864a2868d00ba3d020e4c8cb0f7a24fa08dc9450d1a00a400c91b1091e07241bd811b120224ac1aa8968823725140e484f308fe00a400c82d306f61a3408d889911360d54450411b883216342d6811b1176070e21288d8823700a400c837b00ba014c0e18f411f123e2c08d83fd06720e441c5884911f6240c3c48361002d1066014801906f6233c4bc841903963e247c58391120d106645d835586ba3e220e4c2d3128a1a3427485b30b620eac8f088cf1dbe227421484190f5e25e43de884711a607240e2805d00a63d047c48121023a0d841aa8ec88f7b01740918f408f5f01748538f40891f0b4c8d889450d1a1adc257805301a2242c279838f0b6616c48f088cf08723b7c44e85190f5e108401f848f108a225c45088a300de47cc1aa81cd0dae1ef435f87b101fa3a3a247cedf0872008c4bc81e70bb6222c46986651d9a1fa43f587bb1022123c2cc861c911710e405f80b500ba048c7a481cb20f6222c48c827d043e468276fd1f7114d233e7cf889a8f5f10e428c845b0f6a1ebc39487bb23e6234c76688ce92170b4c8d889450d1a12bc014801908fe13a41bd920b120223ec48188bb1092034405f80b500ba014c00c80271132072c0e381c300c6079c48385ad121610642ed8eef06aa48ac842907b071609f4930821d1dbe3f8a915c11f02363b22777c5191cce3bba905c399073e44da8d8c9450d1a0b4c8d8847f09d2482c915805f005200641bd90cea457034405a805f00ba0e7c01f906f21a204dc1fe833920460e140ca81770f12057c7f892d711c5483e36b92610709482e02f8f60a3b738a404551c3805200641bd51b1a36203042a44945a41625148ed8858928b4794909894500be16c48ed8853238643ca8edd1e505aa476a905c94505a648268e191819f860e648c050ed90ca1094439494580be481c8f286b705aa1a3c77f91db238619ac870886310a6251424290eca40f19bc1689096a403098419051f791b2072c4c44e1d867238728f6c8f104c225428f1c05f072e0e8c7b34979919e072c4bc519d9f8a16647d942d3a3860b4a8c3cf3f02723ca279dc05f00ba461c79d813d201d461e02f813b02723c9a870d0e1230e24fc26988fea30f12f42608900a1c3219442c84b910c542ae02e844309513e7e49881cb1181))) (q (ReplayFast.packedGroup 6 0x6444b90b104fd1fee3fd832d0be602fc8d9862d110247942b48e1e91030e3c014801906f222041d183a122d522068b6839f22f51fee19685f312a202d429787fa9097113c082483180be41c486843cf88da0dda0bac0031f1625ac0ba42db80f2067c00b417582ea3ecc02e8f4701ba20c47d891e500ba3d1c1928f99030a017c7b3832d1f0208a415083cf01a6212c97382db00ea3d640b78f1c909703041ff854d1f6920c602e8f4701ba05d47d983cf0be602fc294818f0ad615947d88fb51062212c4408e1f1f01220602e8f47030e0ffc02f8f67017e08a406992e705360a841898f98906305d47d9805d1e8e15947da81871f620ffc2b580dd079e063c294805f1ece17cc05f84df10623d6403b88811c3e3e0406982db25ce3e6414d830e9c3f2284358488180be3d9c05f8229046e3e049ac8fb690633ec40af805f1ece17cc1c780bf00a605bc78e86b100ea010406691c31f46238c45086e31f0208a43c343cf80be3d9c02e8f47016a00941e781931f6a0cb41928f811f323ec406983ff05b6056c7ac4175871e05d4227845923863e8a0bac05d1e8e04e425780fb004a20c478e88811eb2056c0ba885f1cba218a440c05d1e8e04e407d88311e3a12bc06e85f3018202d400c817f024e1c049368e1f013602642f588811ca63954493893d08fa052c7f68faf02aa1ac47da85670a9139562f5805d094a1ac419885672371394e1f48fb1073a3e8a440c8831216220270fc05d1e8e04e425780fb10be218c2968e5c906301747a380dd1c3e3d640bf88311ca5387e012922092d701747a3847f12d63ecc2418e1f1f69394e02081610209387e06085509c0b00a400c85251e6d25ae7d88e1f00ba3d1c7c585f3071e21dc09181210ad215ac2b28fb50d1a1ac476e83ff00be3d9c05f80b51ca625ac1148235046e3e047698e051f6d25ae798805f1ece02fc02980271b561d3c4b58e549e6302fc01380791cab07fc7b94e53817e02d400c80cd01a63c747c0809d0bce0cb413f496b833e08bc1c7896b03ad0a76022829c9c3f3e2c23f838f016a43847d991af09f1321e79083911e3525be7bf83911f05228631591b281c701d411480cb2779000e0718003114225a67c58f8907223e3a47dc05d1e8a228e1c88f4a9143000c07182970393072479946cd9ece12567b283911ed1123e8d1852f08f503963d988a081c7123c1cf80e301ca0a5c82740e5891e0e7c072448f81c6000c89b8297208d0736414868081cb000c48040e387320e54001904b07320e5400182972275000e1c7802900320de44b48297091e3ccc70f89690d1a125447d848f01c6073424581870a4e10241c784af00be03943668fdb07ca409c72a8e532066415c03d833f00051b361c7840907a2149c0e681870d1a0394366903281cb16fc0728950839b017480e40e3891e23ec24a805d01c6122c80e40e3891e16fc24a88fb081225a470f84af00be0174799868d203a409c72a8e53030e228c7ed83e907ca0fac82b833f12a240cc03d80038452079c0678053000636ac03292bb01c60e3400881cd25cd25461978c871dbd228e2df838f0d1a0f4401d80c90d9a40cc07288a3065e017c81380bf016a014c76f82790c4e081c82f82370291228e23691c48d9b032401d805f204e014c00c802704523b540a444318d9a10c2247c8fb073225a470f868d092a0174792848b071e00a400c837b091e4104236868d0b7e228c44b84af1142137c4318953028a1c3c4168680914725bc26f8950891f387c0148019071e0dec23689690d1a16fc1a884af016a154c212848f1146066a47dc969071e0d4470f84af092a02d401480190be642b4827868d1e62154c212819b238a0cc423688fa9e633cc4812868d00ba40640c383ff01a20e3c0298029003241349de871106f20f4421890418c2616f2812c05f204a08a411a82372062410482a83230c4e3b7a826c0c100ea01ec7eb8fed209942b614b8968a15707cc17350a780ba193c32184aca07314d44aa49699c3e25a42388f2b20720e6481d45438e121c4c2a1505d8cc219ea70fcf2f052e387a80dc48b12a9000e06781e704521e1c28286d7000601aa7cfc0c1017e00a46ee89c19382029a79cc38f21c1387e70f8f3920a20e8c8274f3987360e6482d4e1f9c3e3cc2797cf2f109b21341cd839922a121368a283a32285125679c8f9f092a213480d5053833e1f6280dc39b07320a5c8a84f9f892a213479c8f9f07460a5c8a14f9f852e45127a4d11f0746448279cc84d092a0a5c7974f378a4e0dda797cf8b1f220e5c7c74f298bd21ac2459c95111e2097445948bb84160522426c8bb092a213414b8f929dbf02fc05a8280909b15944264edd8bd216f26ffcfb907ae3c826fec5e70b79264e289901a9177213445d839f072a15948be4969871e470a45dc495071e00a400c88bb1132482c89d48bb852e125244cc47106f5213644c89748933017c87591e321d1125624c84951e6222644264499892a3cc482783a320a615948284495892a226424c884c913f079c44f484d90ca01a444f4499892a0e6c1cc905d0aca416a24acedf092a0b4c2738e1e892b3b7c79b8899132611fc1c78f35092a1264426911512d12136795838f12e23ccc1fe88bb1bfe21344b5c58d0b7121364268dfd12d537fe05a80d31dba3ca245dc05d1e4a) (q (ReplayFast.packedGroup 6 0xc09b803d095e0e3c49f882b0f020492152c52b08f5070e2a9800301c604dc0ba8395024212bc06e80fb0812122c24c8863109a1c24273885f0e2621d429f81c30d01038e0ba88470242000c08d888b0aca0a940608029087e0f2407142a59f560a7e1c88fbe81c7000c0ba811b0242211c21f888b0ad215ac44b868d1f3e0e3c35880e30ce216e2071c1750812061c0018847079e046c090888b112e11fc2a980bf00a622844b78229102e321c03a80cb01c64d54389853f0d2a227c0ba8847079e061c00180dd0812046c090888b112e11fc973829f0aca429c34684af00be014c23685ab0b323b944c58e170549227e06080bf0c42183240bc0b50032205a21fc88b0ad21a347cf843e912f1a347cf838f09ee14942b2889707223eac245843f127a0e4406080b50052006448983c91f4a0f542818c871eae22760b7809a912f15940608029004a3efc7d3848b127a10fc48983c91f72140c1eb8f5b190e05bc0ad443f871e37f421f488b8d1a0e3c27c80fb071e02d434684fb088611ec440c52d03292196289843b08b5049625780dd10ca13ec2ae844f0abe049424c41c39046144c21d81c290e7176c30d4847871e046c43980b5005200640ca884706f23e7c00c80270a5e20c43584873871e048408d8e050ad61a3443988970b7921ce7cf86b090971a342de484786624792421cea70abd1fee16d93508e871cd43a18eec892b0c8c189446d9f820e447d643cf80be12520e1c7b108b5048600188cf0241049628e88e70e01048609081251e72030402e854d094904960ba812107260e5c7d380030272121407d838f10c644548e141218242046c0ba8003071e3ef41c883fd1f5211b43fd8e050386210c1e780dd00a60494943870100ea01ec000924d1e463eec1f2884a9087185405f80d31f0a22844a843cf871e05d47de83911f521fec702800301f603040c383cf2301070e0ba8fbd0236000c06e812107fa070c02f8f6b017e0a6c150889c8ff7046c0ba8fbd0006037409083fd03864792236c05f1ed602fc11482371f0a4d647e241c380be3dac029832d064a3e147ce822901a60a840c28843250d04860ba81211f520e447de41218006017c7b58615023603ec1c780b5005200647de8121032a066c19883251f3a0a8486e838f00be017435791c3112e11dc0e18645082f194c1664121871e000c07d811b0182381409083310ada0f3e8e18e5d0aa104861c78e0502ea000c07d811b1f7a0ff402f8f6b017e02d402980290032064c0af83cf0d5622848e188971f0a11dc72e83790452034c8d283d107d622cc791812100ea010496343cf82ea185435885671d8a406c7e1411b8006105c08d83cf026e04e47c843cf823605d402e8f410736422a08dc003082e05d402e811b1e820e648df411b8006105c0ba838f016a04dc4b483cf08fe122c7c985650336046c27c442789da16f21e7c417000604dc7c78417000604dc1e78f1900ea1fec02f8f61095e03ec0ba838f016a014c014801907fa03348e1837907a2109c8f281930aca4454276815f1f2623c44a9808b030e1a04371882d0f0e1dec1148235063d109e00c838f00520de48e1846d004e109c418c5eb037d109e170843f1c9e017c20b8003026e3d84170805d0d620cac21343cf80be105c00181371ec20b841c780b500ba0f3a3fdc05f082e000c09b8f6105c20e3c05a805d0082011478c8f89079f0f3c3fa86b11f1e15ac0cd832b0d76109e1618f870542070a20bc1750006017400c8027082e3d0406e8f8f07fa1fec0c3848b108e3dec4188041084e3c62418c417071e000c02e8f411f1e05d41c88f890ff6122c4188701249a470c02e8f4101ba03ec05a844f020a057c0ca884da22a218a423c05d1e82017c7b0822901a6222a3fdc41702ea3e3c3fd8f2e9063105c0ba8f8f1e5e000c02e8f4101ba12643fdcf930aca21cc4ba43cf805200641f483ce882f05d41cc800305c20e3c02f8019004e105c797890121aa163c88691c308da06fc10f8c810d61105e20b800302ea0e6402e908901ba1b64926803d071e3b4a3ded15b229e171c8804499830e122c093441782ea0e6447f417582ea126420b920b2285105e001805d0932421406e8175026e00f41c784170dee3b4a20bc49902ea000c02e9085026e03741c787bd2286034420b8565228e061c1ff87fb0ad615a42f9883122120ca444086b09063017c868805303ce08a4469441782ea1264001805d210a04dc8a180d100be43440298417228e061c1ff8847221220c4114858f11a61b5a423c49902ea000c02e9085026e03741c787bd2286034420b9147030e0ffc3fd85f3017e02d41948881238611b4358862d05011fee02e908500be434402982c3225608d41508847250d105e24c805d210a1ef48a184af00be434429982d3082e25c43fd884d05f20a8416188ca909b4424895832911e60c7c99386808ff705d424c91430a66105c02f889f21a11ef60ba884d093305d43fd8e531e92394c3de8003093205d2425c0b50052006404d837702be212a24cce5501ba04dc01e838f0932163c36c924d1da7470c22781069cab017485183a32141394e1c787bd0be6039634680290032470c23683790b7a179c07247bd82ea000c46787bc9c3f09744b5c2f306411ef602e87bd21411fee3fd80bf1141220605f80b50052) (ReplayFast.packedGroup 6 0x96c30e52eb88921952974d18f184d4b961d783eca5c70b4490b52dfa3fa142296ec4b3099a28ba96dc4b909a6287296ccc9b05e62e6296ad2c9009605f2969c4410a6a47ca953c41b254d203e12e861c8e331c6440752d18be23712967c40f07911afe35f877f06c94b260be80d501394a8634992a0a58f131c26584cf14014b0e6b084d119bd4b066b084d514554afe338854d082616aa95cc25906354ade331865f18654ad609782c2a567106c2ac4d818af217c42e64a43948612f46c052b189aa12ec26889fca55f4abc26184d719c14abe50084bf145d4ab605c85489bf701fc6fd52ab818602e413e52a982fa03540cd4db18d2a1a4c6d851b18dde47f48c851afa35e46c22acc5350ab2462a953c4d31085401e8a7913f07ae401a952c44309c611d2951c1470a194a8634a8db2a53f1dcc190529b8a3214446a952998a3a146c5625295868a0f3282ac44320a94a4e3ca87cc9ba337442ef85db179d4a463318c369ba337442f18bdaa51f011c04c5173825a12b27dfd17322fa0e547df528d8882141a945c535182d415627190549b4319cc2c0865495cf2b9c6d0851715dd2b9e288851d15cd4a0e0348144a4ef193c3229276a4fb14ac049837307ed49ee26892650b0d49e62888a6a95572aac2888aaca4ef07642d54e418cae390293ac35108f5499e1a88ec6a4cb466433d52638cc6039292fc65f1a6d49763388654a3f717548fd47798e421de2691cd230a3614745604d239a46148c5755253a4a634a42918af0a4a7146c28e8ac8a4a336f428d8d32a487355428a8d109e97175c2ea8d0a9a9f17a47a54acb9596144428b8acc9597353c28e8aca9d8f17547638ebea483178c378523b90ae3afa91ac35d11aa215e42b87f095c3148457052338a26147c68d52318bc20d7c77d4ae18a261464570522f8a26147c690522d8f221dd2915c05106f5486e1af8e66a413035404c51fb8bb22e2a8f4c5270ad943b687687f0a3c715c432f919aa3ab19cc16451c58ef61b3a77dc65b1df5470e3dc870f028946fe09187b90e1e04fa8dcc671094546ce02480a09e070d2c7814cf38b5a16cc67951af8baa46ba8d8d1b10bc617845d151b1979e179469651af8bb2175c5cf51a7810e1bcc3b583dea303012404d51478bae175469151218bae175469851018bae175456050ed8eda118a1a6c34d0b0543ae208862ea1c3178408d4e6d9cda118a86ec6930ae617548f750c5849a18ba4a7c6930ae617544a74dfd9bfa129285ac66b0b5542c633885aaa15b156c8f4867aa14f47ec2864e4b8a560dcc72550a380062432797c6611e5d41960188033040a030c6ee45598f96156213ac4c704ea1a0282fc449006d41661a68ddc84eb14bc41187b104e9239634985790cbe206c47250558cda128a826c461208f1db43f8504180820522819c0ef02b5409e3c0855ea04b104430650218de240764118680a03710944214f3389923cca80cc44b0ca93ede225812b1cc93ebe73388229f3f034c40f4ee19dc23e423edd1fd0fb53dce07f867e9ed3104442f4f67a3d21a027b2c4f10ad93d6e26284b119c93d661b783f69eaf39248c74f4b84e6217a7a4c5db0d453ce6411867a9e6f12e46a44f33898a12c44fe4f3189762872797c4bb1c813c1e26a895a9be306046f847e381961f8a083c045020d3b9606890648f6f061c3db4e8f84624d5a033c0d100cd24062ea8900912f0bc444b4e0b81b2382a16dc05905b53a36289902082ab060c0aa48d58baa235210bc40b042d238e06688e29d0708fc95e4da9819a36a23e3c2310f8d1f0620187c08f7f08cc3df47ad80761eb248fc525123d22ce02888b2909b0fec42648cd8a5e2332740c5d51d7d39de28c8e8e9ce703bc096479b81921e6a4afc07700f63a0c74080791cee4d0c73993d71d1a1924320895e9da702fc02e80290182377402f92db014d3a9e32b91a68ee31ad43b8498f8b3207424afc5990b56263a4a6c07b129a462c4af4e5589d615b2729c8250cf939460d481dc9c0b1abc3558e049c2f13b43474e0588ea19143474dfd90d6164269cc4e108e9321e2f18e90990308f40f149a38bc607ac748898b8fd61cca083c459020d25c60d481e092df176c2c2463d8c7a116a4b4c0cf03a11ebe32982c883a31ebc0e849518826153249fc19f134524ce56f82f118d524061af8ebe91f723ec48085dd0bb634b2480c8fb1ba2178469c48fb8ba6175c2ea8d2e91e7149423b48f199fa17c468048e786be0d7459448d399fa0d6469b48cf8bb6162c465c8c90c3922ce10a88a1835606fa44fca6700d22daa44bc5172435222e32a87f910c7160401b485f8d7618ba426c33b07a60ef2360c1b10d81211e07b9220902f03549584713881e1532304c0d90326066c13c82810c0f14a435c8f2888db0a24783443f81ce0abc09643cf8c0e030c30441c3847a077a0bac39d07b2010c06683fd067205d4831878925761bf43d58363099210b20bac39d07b2010c06684b7097a0d8c728842c824b12dc25e84c31abd04862f085848237197c2b889330cf903962f0919a81c7166482c400380ba05d400180e301ca0e6c1cc90a881cb01747a683971e95038e02e80030b86046c0ba838f01ca017447d839507324272001c1750242211c07183950732000c2b29173030e070a001c121023605d407183990d1a)))) (q (q (ReplayFast.packedGroup 6 0x14ac1fb546d8bde353aa35c2cf242d51a628b946785e21bc2810c6570a460bd48105465a392128aa31c05128095186178884292d308a44b44dd39ba6178469d545f8bce17ac13d438981a60e229e4c055279151760d981e0a0c71024831545b87fa1214831545988060cfc1c2545786561ac2413c187104d515686b82a12261514e067806ea8a3491c0eb544fa28a122c845544d8cea2552a25d13528931664895460b818202fc2f4860aa88f0a1c15351cda39a0482856c519098e42b2a22c5e30399510e3288643059151062908e40a87f3d842cc8f8aa87b0a1c17d82a6a7f719cc84b4f658a4e3d92772c3fd1dc93bce2888ef29d1f060474753938a664fea70dc0971c354dd62ea93928b9b17542e652878a564dd2565cae115954046073812e9da300d4768497980ae4a1a3f2c13720210fc602b897887df0fc435783ee81c716643f280e2a8770e7c01f806ca48319649204ef78cb23bda138c27104d60312a1cc5150d8550de3f5858aa86b09848d44377809e0ddaa19c28d05313926724867c8e3f145c21d80ff08ba1c7c44b543184824af281ed03d1f2204dc84543f580fa020c1fa542f82561b2aa16c12b095150ae09582c8a8534f049e7542785f60c6aa12c6510c860b1a797c51b1e5d508e1e680a6a84302dc0cd53e5a7ca3312a0fcc6f014d5076224834ea5d719d4975541b85123a6aa0cc2b90ca908460f98210814b07c40528596a82f411405345598a22156280cc6712031505641e819aa82702cc0cd540581065012a08c5190abd503e06c819aa813030ca04540d84b207b2a05c2ed1705502605c8278814b479c052820b013d238e02188e2a80f06ac10151238a9a21aa877d0ef1f76079c8915405868a00daa01c0dd024d4ffe126831493d3131c4f453fd99fa072c59953fb880a38229fccff510bd4fde1228204a7eb171c0fc53f39bba029a9f8c34b07914fbe09782c8a5730bcc95c53ed9f22443c0f390d6a7d70a5c17053e98492077a9f3c24d0c214f469e88be0a7cb323417d8c3aa7c7195c81053df85121fb2494c28912511fb63f682c2a23f3e0c88d8395223d41168758c6e9e673ccc82253dd85de0bcc62253db8ce64f0432a53d985f6322299ac03d00d9084e2f28212a5632c5c59182fb164d4abe95892aea6674ccc99a53d585924f4e0798654a7a3379c0f98c8ca79f19d480c53cd821200da9e3c28b051a00da9e0c28f27814eae02f80bf27554f161578654a787127424b865491cb195c47253c1852200da9dfc24b03bd4b1e28d92f0a29b3e5409d908ea17f45448a690d7226245147c89159217e08dc2cc818100cd4b0e69483b51b453d5e17d82ed1ead40e64ba903912c91ece29487b2a12b425496392c2a12b341c6bc84c51b953cce84a81371f3933467998cd0a777291429a8a3aa77305ec35853b7812e21f29dac66f275d4ece2948e6aa76303ac0768654a75f0a441624e1b8a5e386a645cc3905f6322a9d6c0f10951370e5ab81cb1b854eae02e831105854ea652284cd19d9490e9179242a74f0064014837d07594e96024809ca73b144c5224a35a73a12d42678a34a383470471683c523914e865db84cf13a9132e9d084cb2747133c50553a199be135c5154a1d8ae6466a4fed3a113fa132c26b8a1c93fb4e8466f84cf13f94e8625a84bf19bd4e766a484c3144942769ce93a121394e7e9cf93a1141612cc51d53a1899a12dc674539f99be35342608a2aa73b352c51484c119b9427650484b31471426684e8f45073242629cdc12d09514e662b988d0a72f14a41b6875d08fa11149cb86ab02ee0fda9cbc5290ada05dc8e483eea72b02dc18953938ae6172a9c8c11326794e3e3319360a3e310e48f8538d86a2046a9c5cd4d0cc24d8a96fd2df0ddd21463d88850a70f3a5c3d45385817215429c1c35910914e062968476a6fb291c2618d84a6f712ec26a8a309e5f195c7975379a5ea45ca8d8c6930a2a46c29bbc6710caa218e2bf8862a6eb179c1b683eca6e7368401b5371898629429b7c4cf14a14db63319362a6d70dac23d53698886397423d84e126cf01441bc9365806a06fa9b1c5730baa466a0e6c1cd0b0d4d862ea9344945b12ec26a8a2ca6bb3a041da87e923fa142a9adc4e11cb94d660288834a6af198c9a253538bce0fda3a3c7470ee54976224857f24b924061af90ed12014d3e2248e9a839b1ca40e6533fa67e1a023a1c2270e854d362f185d517654d1e26784b5145d4d1633d933f904626563f58994a67b0b5c14c533b89de33b299cc76d10c946263f98739231138fe71f83daa66f01a40f6523b8baa0d74266923a9197175413088cb13294cd66d185131ac14b469688dc8a66714642888d548e831d043f8532b89c63972994c3d302414c9e297931ea64b1ca44ca4ef18a6a3bc28c5c35d1a213bc628884bd1de2462a991c04d03a94c8609b907c9ba337442e985d90baa2f4298fc5e706fd17362b985cc9d7f1a4c8e68ebea627048c03481430abe1f9e38787e6a61f262c0f64bdb84c22f6a986c5790cce17c40e5859ca61310447818ddc88c311848238ebea60f0ed41ed53038ff20de2980cc071442048c6a350dd8cb2437296ec35f10ca411c2c552db86be48ea668d2db19a212f44fd4ce1a5ba338425b8a008eef1b443bb52fb8826152297ac40f18dd4bc620d855ea5db) (q (ReplayFast.packedGroup 6 0x3f640aa82e32a6d54f6a9c80ef1f920604a978fcb00b201dc92b81a72a773f6c1fe8fd6aa6354c4a9cd5231fb554de1028fccaa6b16647eb55319fc203bc7e481812a5e3f2c02c801d006208147e6819f2a623b5676a87c6aa6301dc92b92cb2a1a4d42a97c2db2a5d523e71381330ce2523a92bd5311fc2495c2d39257044a54ce01881deaa63495c112803103ba08e47e9923f24ad54be01881dca4af3f2c1148fcf046a3f4c1129256aa5b10446ee552b83523f2aa94c5c71f99549e14792771b41546620082391b5554267e981851f8e060491c8fc8aa0b102c2cc8386a8a7079ca295419852203cca0c54e5a9ca06247e99505047e389c30454e5881608cc03c950929ca1664a9354e580f208cc205950900b6548c98a9247277a4d541cc951907163f1c23f8b431f965394099550980b6548c98a9247277a4d541cc858d0f3a54641c580151f8e11fc099829b03ae54229fac23327e9549e5a18fca87e30fc41c255258e2210b2a91c0d11e2954860368007070d547e1c88a98aa3b06dc10242d983520b62a8dc52508f55466245838aaa2f003c7e6838d0b1a3bd2a8ac58d1685544e14d81dc86770fec19d83be825316347ed82431f9a01e411e8fcf04963f8402b822501a6100430c90c28023061402b82a1001636ac973874f0022075a005c00b001a04a2a88c2491e223f2a7cfc6191f3d4f4e07893d2aa1f11fc2459502aa1b10047ed550b80f208c46d555099fa20ad47e54e9d8ff23a72a83c0b70172183aa4ac225044e08a41168fcd1f9652547f0550586463f42a81c1311f8d54061968fd09ddb0344037480787323c52071cf111f9606a406987850f4e201c95d87050816016c1cc843301c6163477a8eeb1f9a09247768fd3030a3f1c0f082db856a3f42071c39908161e749f0838b01c63f6429b82db1fbd1d1611981f90e8a17ea864c23b219152de20794b6a47f0ac47e8505380f2414a8b8cfdb1e233c543cfc0d3046e079c1cc898e8e870ff47ed434381a63f6a0c6c3431fa606040c28fc91f8e40cc0c687128687103c9f342db8c32034c1fe82db070e4aec3d584330aa61c4a16dc337239108267888fd081c7003c116861901a60ff402d93bd103e1c4438a84330bfa146c19f83390686005400780d307fa016c7118e250bae0f7c3cf872d0e4a1bb42e78209252e0bb43a14061881616640cf8079046e016407183870f121e3c95d92470f7e0a6c0308f111b55018603082db01b604b2788ce731f92060491f8fd28fab1f5425649b38b4a3c424d8c9b11f520e648b849b187220e547de49af935e26c426389b2a9ff485ca7ec04d022d53ee50a8ac11a36342c38f8c52a9f3178c2f08ba89aaf133c26a8d56a9ef32fc64282fb186553d66178cbd05f631faa79cb9116ee0bec5c1535f93ca4d7c4fb54f1a31e30ba4e9c5710b3d272e4e589d2a9df14bc1f654ed9d6e412a82bd4ed20ae0f5c7ed54ed87b20f4c7ec54eb82ba1822a74c5ab0b71539e028837c9e0b032478254e585361efaa38c3d328e1538e06883a308664e2403654e1a65a10baa6fc50507e2004c1c254dd981a318c17d8ca898d731ac60b82fb19612a5e64d82f505da2a5a1f0c3e128f546c62eb91b0a01b0ed4043900ca9b710842af54d9887212d422e54d78de61c863908168a3f310ec07f845c85cf463c8fc82e69fef006c01681be9fd707cc041807d010201fc0438ff71fd60ed40a588e89cff1ae473f48f789d623ca45cc8f71171253e32c894ea9ab17ac8d04f0f80fa020478754d3826e40da3f1c03b0fc537ee059819b0a5237ea79ec0bb0621142622085089d433a8479e4e7989de39e2a68c5e906fd533e34985d70a461bc2932d2651d012b4e569851915dd32ce574851d1b452aae555851d0a2e32caa66c2f70a3a1bc2a65c5db0c3953268cc8588a98f176c76547998f325162a62d2490b09530e066945907aa476aa60c185280550ee068943a9d7f175475f4e498cc639226accd5909aa288a524c4c7099e2922a5fc4c7099e2932a5ec4cf14614eee9dd8a50a97719cc16654b985f646a634b82ed23514eb69d6939aa96f0d2c6ee54b585924f54496812e84230bbc10854b39cce3ce215dc6550b5606cc15d4837803e20da15dc24905760772a58c047014152be20e861ea23b0e7c88e5429a85200daa18c4132861511e0e59446a95b015402b805b1e8d52ae9f98345014d52a688a852509be013c23a502d888240b2a53c6630cf95296296847a9a73110c69c498f8816263a625c1f3188e0ed462554a3819201baa50c247040950f633381cb2879527e295847ca93b196c29086f0a937171c484549983ce41ca9aec02f06f1049e28a935c81c30384093549781c20542a4ac1b105b1524e0db8690a92319e42de548f8b461952a46c33f08060e1aa45c03b00d9522600e948885d30a1c174548980660de2a43d0d1054244aa383c7070dd152160d8824303b9520ea2e80f302595206077812ea8ff0754a3ec289059e013414c47d9801e00543ec44ab84823b04255547b868a4b3aa3cc05700b20aaaa3bc0e7026151d612581e2a883133ca2054738a6a39a2a38c3fb085d3be629286b91ca9118e29080ff08c52ed62ed86591df218cc31891ee975f044c90b49cda386118a4e5cbaf139a131c4e549d3976a2f2426489d2975f13542678baea8df) (ReplayFast.packedGroup 6 0x3f6a094c01701ee3f2c0d38fc724ae036c12682471fa63f340c282a112ad005ea9c8fd7034e3f1c2428fdd08fe03dc7e5800b1fbe00940158017030a3f4c2b283031e2a3f840948fdb0f3e3f3c95e8329205504a60618ee8802f03dc7e58fd7002e3f4c094823f049a3f3c8b88fe0825311fc0aa81a71f8e03dc7e581291fa2048c14d80171fa63f5c02b92571b561b6c0e1838305ba17021c1c0f71f96069c7e3805724ae00c48298fcd0d223a643638207062e48dc7e741c383960e040388f1482533f5c0d38fc7090a3f7423f800b1fbe04a41818fe0802f3f5c0d38fc708fe03dc7e5805724ae036c15081291fc207946d5935112f21b6c3a781c307020e0c00b81c58b263c5200bc0f71f96069c7e3805701b6071400b80631e29070e0d38fc724ae036c4bc80571b561d3c95d80f71f96070c7eb4129825203dc7e58fd7034e3f1c02b92570b3205546d592bb0e9e075c00a838703fb201c7ed415580163f7c012802b00f63f642079385018904a60058fdf0186154207bc0f702aa069c7e382491fa60614094415580163f7c07b82431f9a01e492b823d1f9e0d0c0d38fc704923f4c0c280c301b600c427e83c281ef05547e480f700660074012802b0062389c0ee81df0b464f6a0d0c40f0a91002e018800b1f960684124951300163f2c0d38fc7030e3f5c245925701b654e49738079079506867e98fd701b6069c7e381a1104e1c249aa929d00163f2c0c3848b00ae495ca9c92e72a16545a0d0c00b1f960a6c0d38fc7030e00c40f0812903b9002e0d38fc700160a840d08fd280173f5c0fe8fe10b32069c7e381870916495c06d953900164b9a0d0c1a11f9e3f5c0fe8fe10b320e3414d84951fa10e367eb81a71f8e036c11d823f1f9a3f4c15084ff104d07f60d08fcf034e3f1c0c38fd70916495c06d82412a720794973829b05423f4c194830c83cb00cc0fe41a19e2a0d0c0d38fc7030e3f5c24592570066079c0d085991fc207940fec07b2a5a3f620f2c1a71f8e495c0c38fd11fae122c06d850525ce3acc14d82a11fa60c9442041a19c6a1f641c641559fae1d0c0fe8fd303423f3c0f2940100ee05547e581a71f8e05fc0d08fcf0686121c2c6925705ba1f5a0fec1a11f9e05547e581a71f8e0a840fe41a183423f84012802b048254e495e81a11fc2069c7e3817f00ee3f5c02b925707f2104420993bd1fb23f7c7ed93550e55121e0d08fe1034e3f1c0bf80771fae015c92b8fcf068612349de9355090e10442098fd91fbe3f6c395c33f0916201c1c2448783423f847e781e500560094243448d9f9e07940d08fe1004a00ac1fc84879fea0312181c4131dd107f60f28343006254ec181953683cb0d0c0d08fe102aa3f2c0d38fc71fae09341238fd31f9a0a843a18302834305547e58fd703fa06840aa8fcb034e3f1c11f8fd3054254e40f241a1aa723f5c0aa8fcb034207f68b88fce8343069c7e381551f9607947e882a11fa6068424a41e59fae102c0d38fc702fe495c03b8057277a4d5498a924702aa3f2c2cc80db12f2070e3eb81d7002a0e1c0348f1483433f5c20581551f9616640d381471f8e05fc03b805724ae036c7118e2505360a4407c84372a724c549de897925ce1f5c9239355091a45c40eb801503420e1c398933682ab00c40aa81e50686070c7e741e5828e05540f28031090e090c1248fcd1fa607f4181448782aa54ca0f2cfd7034e0094015803107f2102c2048fe11fbe092c0f280c5052203e4225938482ab00c40aa8249247e07720aad5390b1a3f4c2d38fe102aa3f5c205830307974d0c7e643039fae069c7e3807702fe036c92b92e7090a3f742458fdf00ae4c541e3935124da2c6c181815f062e0f2a0aacfd71fc2102c0d38fc702fe01dc02b925701b600cc018829b090e3f3c1a181dd290a4d449de80c31f9a49b49aa82e31bba3f6419f8155071a13f47ef45c1892a3f3a2c9c59300dd166e0f394530b2700140e744ff8e5624fa243c23d0062544a1e1d2e703fb0a6c0f041a79fae069c0fe8fe104963f2c1208fcf24ae01641a183c301de3f2403b84870e864d42243c1a703fa3f8412680ef048e3f247e98fcd003a092c7e5819f00624b2c76a41fd834e121c7e7823d1f9601641e180ef1f9201dc92b81fd2a1a54e49a841fd81de3f240d384871f9e08fc7e9823b1f9a0b8c11e8fcb033e030c92b8033259607f42e38ddd1fb1121e2438fcb1fa203c40798031056a523c0f04487a2e23f5a1e1c1a7018602dc0778fc9004a00ac0c181811fbe3f4c4a38e8304923f8478a8fcf1f963f5c3cf8fda834f3f5c2438fe1078600ac01281a7018a54bc7e59257018e3ac4403898f1e29121e0d395311fa603cc0788e2713664f9a1e1cfd7005600940d380c52a623f4ca978fcb07863f848b88fcf1fa20acc1919394878754bc7e581a701e603c471389b30c1e189c172cfcf05bb079c78a41a7aa623f4ca978fcb00b203bc7e4807724ae036c7118e2507f254e4a9e8fcd1fae13fc7f0841308223f6c7ef8fd90306140c403833f034e36ac9de927f25760c640aa81512a7e51641e183bd05ba0b942c9859b090d13fe8b88fcf18e23f42243c4870b8213faaa0c40f1fb154fe3ce8f14aa7b00c4102553181de3f2406d80312a6254f493f954108261044a9f8fdeaa8354c407980f11c4e26cc3089530aa7f))) (q (ReplayFast.packedGroup 6 0x42000c01101c6000478a800b03ce54ac038400b8022031c78a8055002a3f1c7e98185001636ac3a787870dae00347e582a11206166c7ed806505ba3f5a006c001002202dc728400b80023f4c00a8fc7002202dc05a800b00f201ec0068fcd1fb206aca318fd500e2005c36b9273025239447e541298542073a038c011016e3c540f381dd1f95005e0088f1500ce3ac2000cfd300023f2c00b80711faa002c03c8fcd036201ec7ec8011016a518a07bc565034101c6008807101c703647e74071802e01ec7ec80791f9a004475880e324c201c477a40e39e2a0e7c00880b91c4e1e9c77a8fd10b4e168c33982ad1fc219541c483d127e1005e00a8fc7030a004406380b71e2a01546d592bb1fb6005c7ea8eeb00e33f5c2c681a6802f004405a80b30016389c7e882ad056e00160d48e9c80030a6c00a8fc71fa6061400880c71e2a3ac406c8fcf03ce3f5c1cc8005000200346d79452802b004406c8fd7038611fc00b86d724c207f47e780711f9608a478a81e724e6002c7ed83fd070a00540aa81ce802f002c0968f151f9e01c47e581e7038611fc00880c7016a02cc0058e27053619d40718fdf093e126c7ee839b00de00fc00b91cb1d3a3f52071c2291e2a079c00884091d62201c16e859b000e37cc397407180160b6c096401180223f5a033c03f073e3bb200bc00b025a0abc7e840119fb6005c0338fcb04523c540f383430f3e00441cc83fd1fc207442c680e31f9a020412380c500ba3f1c07b8845000b01543c38dab279220cc36b874f000a01c409181ce81ef061407b8fd281c7019c7e58f15002e079c11483fd06860e640e8858d0f3e3f8400880e327ce3f4a07bc00b1c4e05fc0c38fc91fbe206431286210d6205c40ad40e380ce3f2c0cf807907fa3c541cc80170452079c1a180550016038c6d588330e9e11fc1e181ce81c70ff478a8399002e019c7e5822903ce002c0c28fc701c6073c39792730dae514c003812f08fe37ca071c1850299019e00b8f1500ce08941258fe11fb6100430c8fd701c603dc2c685fe81ef3c5400b834300ce08941258fe104863f347ed8fd701ee100403c8fd102521a342dc40f780ce06a405d805f0016389c7e88fd701ee08242d4808e81ef3f5478a8fd100ce092c7f0838f1fb61004061805506720eb407b8971056a3f1c0c692bb070a11fc2458ee91fbd03de78a80550016389c2c685a30f3a03dc95d818d1f8d082602f800b1c4e3f440d48971056e023e1498e9c80cf3f6c00b8f151fae0ff4775858d0b4e3f84116861901c617fa00bc0171f9d01862f58e3a802f0b947eb82171e2a3f6ca91839907fa01847ec93e125761eac00b8fcd010238dc6fb8fcb00ce0e34309842f11663ada033c05d1f8e3c540478067046a0a8a047c1850545005e7eb82171e2a3f6c0308fd927c21e3c923808f002e3f2c117893f0646019c0a6c29b04123f1a00bcfd7042e3c547ed80611fb24f843c48e9705ca005c6fb8fe100fe08cc2e387c11f92019c0a688e8811f01847ec8fd71e2a3f6c1cc82e5011e3f2c11e8943002e37dc14085af29363f82047c2171e2a4f843c492cb033e08bc033808f1fc254249fa823f1d3d01867eb8fdb07fa3c541cc952305ca085c02a800b010637dc7e580612a020e347e68281011e08fc7f08fd32a12542c95d874f07161efc23f83c385360a84a81438d9dbe38da191c3fd1e2a548c02a8fd106463f4ca8482a12a161d3c49f406185ca020c6fb8fcb1fae0184137c27304de0e0e0138019037d01863138fe11fb618ac3168e270d623c548648fcd29ca3f7c7e883fd0732548c10b83e11faa0ce470e80611d6615840cd42e59fae085c78a80c307f20b941c69501011e0a047f08fdb0c260e0c7e58b430b5e0f0c7ec840f1fbe53948648fcc87873c541cc952327c24aec3d5843328e210bc2a98fd507a20dd429681988707081c1fc8f15042a3f34a72819f07050e36a809408865f51fc91242e58186389c197827d281218ac172432f843e030c713832e87071d147ef85c72a810cbe358862d05020b961978fd085bb0e6477642a386523f4a10bd501011e3f84a8a95351f9507961518b64836706cc0ef41c58f0a1d320e1c00b025d069e1fe8391102900467eb8fcb0452016ca9183f900163c447f0841108263f647ef807b067e201c00893150f0e36ac92386d725760e14a87829b0389004600581871f8e004478a94590f1e4d5492386e102aa164a0c6d5230492090c1258fd31f9a3f840c280792a31055614d812c82533f741cd928112e23f4c15a8fc71d6612140c294de81ef04bc0968497093a4f1200bc24b0b4e250a008c9bf00173f5c3a18fdb02aa00447f081e500163f7ca9c801701ee3f2c7eb81a71f8e015c92b8025005650c44038f151f9e20cc094878f26aa491c370859b023e01c2094cfd701ee3f2c403802b004a00447f0800b1fbe50c47e781551e2a25a42c681a71f8e495c02b8017025254e40f2883308260314a2c818d1fb105560088fe101ee3f2c0058fdf004a00aca1882e4802304a40058fdf004a05547e78fdb002e069c7e380f71f9654e492b8fd70b3200447e9802b257a0ca406c8807081e502414082171fb2184c3c78705042a54a42fd41559fae03dc8b88fca8253005c07b8fcb1fae069c7e392572a7204a47f0859900223f4c11f8fcf2a22) (q (ReplayFast.packedGroup 6 0x14ac0b2811d036214941ad8d9d1b961384683841b23ae31bc44f8fb886b714ac0b2811d036211bc29284ef09c64b8c6c58ce9083628ec0cb82d505320a3409882168363350c2718d18823b0594237852b0a4a12bc08e8d211a8634a4220853514364b8c60091f30f2a1f7ca39411d8a4a0f740b2811d03620ed41ad8dcb1de2299a1adc4ef19e23bc450541b1a67636da08ec3dd08fe164c23785250a1e12bc1c781b1075213e408e8da308364b8c60d812306b60b540cb435b85324224119c28d026104761da844107b614d429d85391b8a0474286814b18f5047633283810af225dc4b985d70f9a1f3c3c987950f2e1cf424985cb0b9e04741198b5900d20e941d3859f06a60d6c20f87fa87b7110481687cd0f961e543ee92191b8a106c2ae43a9895e11fc52293bb14ba11048169293243106c623f83dd0a56149428783a914a2106c52293bb14b20d640d843a9871e175c23f84af09f20ea49618dbd06b20f7c1ed841d0b5a37221efc5730f421e4446843a988360f7c6d3857306b22d4c03483a90e8204821efc3b50ab10f760b285930a5614942578dc71a7a36cc6f384ef09c634046cb841b0a6a15743ee87cb0d92052c64441658b264a8429585250a1e195c0b28dc71a7a36cc1ee87dd191251a42f08dd487bb12bc97894731a0213846cb41658b264a84237852b0a1e05941ef85611a6617541ee4561895e19ec292852b25864a841ef8d21095e20ac3c094731a3213846678d330ae6175493d43df876a29141da85d70a4a14ac961865708de143c25783df183651ac65a82f5254e3cbc2cd43df876a143c292852b25863a9c411882b0fd61e046d3855f0ae64ca20b2c5250a56164c0b283df0bae12bc2b08cf109c2362c3308525268a36f22b0d2a10b260594292852b07be175c237850f095e15842d484e127c60bd4658946b182e4d5c6c945a9895e11bc2eb85a90cc62fe4a359021193516a69a28cfa8b3733b42708d828ac3175c3308ef3268a369a1efcd211a52333c2708ef31a310596950852b02ca0f7c2ea8d3287bf14942958d2908de143c699857324f60f76257866318024f8c17a946b19450596950846f0a1e12bc1ee841b02ca15846d343dd8bae149428786ad0d5e0f7420e8dc91b7a15cc1ac88d10fd21fc4392876b0b960f7c2f780870c5e2f2c139902119710f762eb83dc8ac3175c2b043dd8a4a143c1ee83db06b236f21eec6570f421cb441286ed05ea32e4a3592e882cb4a8428784af0836175c32b85a907ba059431a859b0cf505962eb884302ca157c3ed91908b531cb43f0855e8b272bfc2928593160a14ac5648ae9076a2bc42d48abf09c23bcc56f45a98b262c14292852b15922bc428784af08361a042cdd0271055164e2958ac915d20ed42928af10a1e12bc27784e3157e4acc56f456186b215cc43788d08a9f4f1c9f9865480c3190403044ff898e390227ecf7b221a0e7c88344a78a564c7a24ac5e70d72464a246c2fb1c91121e1af812086e70dcc15243e18c6e466a1e5c6ad07ed0b6e1448e63037a04ac01b41f583ea0b6c6d143c38d0204fc386882a871b178c2c382e5a38a1fca16dc65d0cc2360c3318c1b0cbe36b46d3828905ca18cc16d90b112ca259c5228b531b4e0a24172864f0c9206bc6d985d5071a01a467684e5285e3a740e6891f099e35521c6cda716a636cc4a287f30e7217540d7896712ca07b41c68ced0b5e13946da942f04b600dc0de8bc2871b369c26b81cc85b7197c6d68a450b46369c5a981c105b6198c60d865f1b5a076414489670cc2360c4b28633125a4f3c6aa8037099e06f4a228bc285b7008c16d8db285cb15fc97585ab004607046d98b5305b725144c581ea83eb368c3318c1b0512259c32f8dad0cc2360c4b2865d05b636d430286031b660b941678a45071a3554267868110461fac6d388d503e90e3626f8443222a52a473d810d111652ac942883d128e129a172c65d0cc6306c32f8dad05b636d4302860305120b941c6896718b2169c164438d832220f2172c2890b4e0b1216dc6130cc6306c14486611b0617bc32b8e151b66174c52282db19da0e341678cb516a6098430e88111026209434084cf1aaa2c4c7618d2115d20b94a67438d8cbe36b452285a70cba25943308d830cc6306c4b384e50c660b144a384a30886355426781cd1b4d0b6e52284d70ba6197c6d68663183619846c185ef0cba1a0441486d10c3a0b6c1678cb504c22d4a16dc2510512169c1648b5327da0b8416d434385120b3ca35932305890c8e1a28ddc85cb0bd41768a9a847b148411e42db892e26ca15bc4e509490ab62908aba847b03fc72c4125824a08f426784d51a890a8e5248d5884f3020c20780c484871aac19a423d824a362409284c91a95085e844903b026e3e3a0fec1fd149e28a42588a38841340f41049015027a3d02104c13b02723caa0fec1fd268e287a0fec4c71e6107468eb854e839f09cc19a41c393620e7c7d941b18a2a175c1da8e3f2059001602f800483430bdc2f291a6831b174c6c0415586da527a082c6fb0209053621c835f0a3e116a094c3510b15038e179924080e32b4c290851d1abd019601b918d06d6529200bc5eb276d00561ff81890f0d004612680c4801b0f9494a400b847a4894a3582788003004406c8fcf292a54ec000800b064a3f42005c001107a) (ReplayFast.packedGroup 6 0x8564ed8c030986302a0fdc4011f3d058e6bc84c91b9502be02080cb0416037c0b0880280170a641469217025a02bc81d908900ae03740058215221a485c14c8353035a0a34103821b1c2643f485e8079044e05fc7c78217019e058c20f82e321aa017c4b881dd0b1a092c8aa81fb26a2102c8a141fba59607ec2e3914b28c6450c89d840b1c39058e067803d044e3b5c76c912f244e43540cf858f03ce1b5c36c86df25de49343a9873503f2040c132826305e2174c0b187fc842b002c05792cc801740ec801804121120374057800b040e0a64146815b217a058410a910d0196140210ac0af00160a64146815b217a485c1039089042a489410b90fd21aa496420f912e801740ec8018041211203740578691221a036400590d5042e49648978e110e02493448381028d2340ec801804121121b1c0d586c10d22435489782a1163642f40b0821701ba20bc3754b1b815e1be2363d003207602bc87e86c7120f058485e86f982b603d414c46c78416032c81d804121120374280c0890dce1bec10b810286a702bc0249208815f38fc81d8f8f007a485c0af9089042e03741a986f9020642f437b80af0dfe069436e86c721aa14042c7912f1d524432363d227290a44bc58d90fc86a740ec01e815f01ba040c05786dd0df61b9c37b80550532191c329921702de400c03a80c914e6022404582071c823914886913b0d8e48941a990fd1e12435237cc299051a194c90b815f2076063c096908901ba396485e816f2006010408186f70df602bc37f86e70dba3e3c37c80c91c9229cc044912f120e081ca6091511c8a11fca5284f29cb33e3c81d80dd242e057c01e81030dee02bc37f81a50dba3924897850116364354a4290fc9c930ca4886858f244e4352722c1ad00a206fa37cd0031f1e032481d804102be0e3c0968f8f2076422410b80dd0df1390606e80cb00823b6c08186f70df61bfc3738089041643f4360949321aa38448974e3f8532485c71bc28d025938d628f835f21da121a713c2f529ad2f4e7138d310bca2f4a713c5e30bc22e9a286c6590bb61432639c2fb18e650f26a6cd4d1e1650f2712c6591d7d0d6e34b835a8f3f176c3cf475f85f61d7c6a64e2389a64a0a3bcc779112d37ee26389928037006c9ae4daf819a36ba6fbcf2d0276405a6f9c311047e43126a2cd45156936be1ea8dae9bdf110c73d4daf87f60522037c38f00dd368628e87fc9b030bec3fe4d599bd22dac1308cc49a9b0bec1744d4585f62a4a61ac651036530b661685d5186934a66948a570baa297a694c5db0ba6295211aca150bb62862118c2350462431a670c6470c9a194ca8e4cd78cc6305a66ac52b16a131c63348c3a971b19846c1480f8bbe203a3e6c5e10f992e2628991f8823b14b408e4b3985aa37ea108c5d904212cc628a902c93a7197c4e9438988020e2258ec4eb272d0cee1e9833a8fb714943ed40618a4e0182569c3fd2a3d2aee2a981f4953714ac9b540a5a4d6029254ac52b1cf129d62f38dee94e70324a454a498076528a521c48120c528b635a8f64836305dc0d84a1f888652a24dfc02f1da111b633a846c93630a449ea498f8baa4b6a4bbc5e125b9240628f890092e728b4521496993fa4272147c28f1b41255e2f38f6892870354717489d81aa2272481c04d242103860bf80e091d3012c1a283e506f1239e12382008f5f19143d748d18312430a0e1c1c313620e6c1cb83931f4d070e0e188d107420e747d848d1a2d60e8c7d141c3838645b2438c87122850446088810b10c522ce35c91e8913f09240f148998a360d7c26394b2911713547b3921e90df3ebc34048538a36536a21fc4e3087e06d2422c5e91be9210e2b8857d0d7d210609183c290671bbc97082e8904f199ca23481ba62e417240cc52d1a71205633090ac85cb0b9464348138992214a403c2871ff11fee32d8e588fb713b423b40f389da04bc07380f311e51f6628b814b25bd1f3e75a867c8f9b147c90d423d8cb608f23e3c123096e407a3e0c6710886128a3dfc2f70bbe1b0a3d0c2f528691e7e17a86c28f3b048c7f141c3838645ea0e7c6bb039d1e5e3f587b10b0e1a747a84795a206402410591128f271fb409647918baa178c5c647858cb2196c66b474d9a9a133c51d474599a2338466a8a1f098235123a1c04f11311d0625480e7273506ce16382c9049206ca39fc14b05e20bec44b8e4505d11cf62b88486887f110c72e8475009e0de40198349068a12a4922812d087e029c49647318d2e0a1c40d472d8d6e0b54446472b87fa10ba383c04306c61c1c045470589764172364c6cf163918a66838cf1097633a2311c2890ca917fe14b82c88bf718a431186b08b9f169ca3a45c18b8229d41768a728b830bcc1778a948b530bdc17a8b888b3f0bdc1788b808647103c191459b8cb639b22c9cfa707aa3e9229cc887213506e629c81b916711586066803b23b64f822aec01f0062045a2acc0b7032506e60dc853906ae2cc229dc10f0212218a29cc8e70371143634b946689270bec64d42dd85ba0ff49074461809a01240be441f833e1cfc3e3418d83e606321efc35f08c10f7634a85170bb60d6a1edc0ed20bd0ea6144941b26e50e9e35981b4874b17842eb8dd486b70bc472d8896836303540b2c04701350476295816507ba04740d8835b076a36dc2718d8286b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c4a989410cc6085433e42218032009c41893a6842b46643e341679e9a0a847ce409b8442068c02e8123013608840d184c3133e0cb426184b7126e048c0b38297027a3cec0f388bc82cf3b4c0d186bd0a4a1ac42e8805d1c063cfc12d88b5052e20ec2f589810fde063c7928f1712420d444428167111d00a611081a30d7a00a47628255042a254a3e7c05d0fa63d3212acec5034601744aa84c30246026e7a6832d0fa500a625784e509d61f3c8c788230f6200a449381a3031e220c5c4893c805312bc8c788230f6213ac27281a30d7a3b4c00c802702460eac0c782550d6220c406080b500ba00a400c809a84ab030405a805d00520064293809b8792095404d85388f9f13941108953024613ac49b81a300be0174012801910fe1f3c0c7888f022e03fc807487f89d624dc0d1805d004a00640c7888f022e03fc79247cf89d624dc0d1805d03ce117c14b9013031e03fc447445f865a068a110c0bf016a017c02e87cf09ca21dc2b2822112a6048c8378f4103ce41ec13e821d07561c047f1908921060f644904221895e463c41187b109d613941c781a3017e02d402f805d0442048c8378f4103ce0eac83d818f2112420c13e821d0e023f8c1ec8254844320ac38688230f62154c02e892710fe117c4888221210a0a8447a4911823e04fa22fc1a301fe063c44142218aa6068c012801908be088481f48f583463924194907090ff017c02e906f21a23d8486c811f026e117e204845e8f9f21dc4d281a300ba009400c82090e6a063c08b874f294e208c3f589410f8e0d441d647c79d02252a3a7c9190b691cd676981a3003201741048025031e1af408b85250d62017c013812320de3d040f38735043e06fa110c18f022d08560d1818f111e017401280191c7e24dc43a811701fe1f1a0d1c21503461a344d2821503461a341108e1105f212bc00188f50d0220b43bd831f121a23d44558261044216bc4d0460984c2532a110c221016a064a12ac9111226343443f422184420e0c76980b50c0e066a110c98d134223d44558261042a068c34689a50f9e26620d1c8771156085447a8ed3017e02d400c80272146479449a8297032618247368261037e181c73c81a30b624ecc4c4860b125d068e49a8027042a22ac14b8e791e6a21dc05a8193044205bc791804102be23d405f80191da61824736825f04b20224373874f00be3dac13091e5037e181c4be825505ae16d44cf829b0b1a38440eb82f90346256c34f81cc844308540138019052e02fc76991e5016a064c0df86070a5205f411093b30b6a0c447084e7990ee24d410a88ab052e02fc76986091cda017c3e981e7026e40a2736c05d1f0a39569909034926b21dc10a8ed3017e017414b8609126a395472ec13d0276404a72ac05d230d24d643b8027042a22ac85182971e7600648f280b5032614a447a8ed304c206fc3038935133e16c416891f6926b23d4455826110ee130c26791ed26b624d23e9c05f00ba526483e453f87fa0e1222fc9930a7e1f4c95d8a99070a10f422f4d67921a16bc4c6493182263512497c05f233a3daa3e7c65f0ba617c43e748c58d2a50e2442c5230a2a2212051c0a300d922f602e90352026121481848998bc22262457c5e10ae2473210ac21510ed1ebea2a908a8cbb017c02e87af1cc9085672a89a50cba085447a8e6d0246255232ec215053602d40c98e7902da066c72e90a31da6030405f805f09ca3b142b38313075a4e9c24a8ee30c1a42fc2678938842b02d40c98e7902da066c72e90a31da6030405f805f042a13947628567075a4e9c24a8ee30c1a0c449d590bf099e230210ac0b5032639e40bb80fb0336397472a88f500be017410a82c3212e4fec17c865d115e133c2618926915f19ec411882d0f621dec18e869f0d4222bc33f94d9127922be49891e3125d08567698d67118a230410a867b0872208c41687b10ef6536422f851f06a222f43808495115e387c46c4e79816a066c851805d0412485c27288dd11ea395405f830d134a39b42c7812318d539b678088ec9cbb428c05a805d0336064c27581130411396e0898839294939569038e549c93017c02e8e489cab39548514e598cd61a3a72ac0bf0b6602d414088f500be017418989a111ba22ac13088be9c93521c8484e418d7218ba71fc5251ca938a6292856c932b17544ca4e1d89e20b4a2bdc57b1085384602f805d05ae0a24a5d4d678cc2198c4624ce185de0bc453f4a8380a2383a122c24519c11c665b682f71505187698687190c393516296847c9a1b148407f94d899af180ca554c1587aa1e6a601ce81163720049ba43f18b8e442a108c74b0421003ea6f800f07e1278e03a807b1fdd277620793f0920f2f7c12c8cc2910f102c1c546cb8cea12a4365864b0ca607f2417c6590cb6359a401c66119ad02361fd83d5085a4cb404647ef89d61da6292847c8ea7463423d41fda5d650a2092c12503f91cd636f910e82a7060474782e30ed249b40a9434b8696506a29cc8870a723f9c1ec90a48e0317ac8dd46dfa212121483d46c780820584756469188021864219427f81b20ca413f41f9833e08bc0fc458fa9a63e1a280cad31c52383220fc0770fdd0d4e24180e084cb332c686835d1a55098e6a28aa2849714d467442178a46147c55c4215842a085c4f184b513b9085e25b84cf1829) (q (ReplayFast.packedGroup 6 0x33a488a82a71bde03ec2b68ced0a66151c28b94ab02d21c6c8fe92e10a160bac79484951732312c68042e991322afc62782d305d233a2390ccfb0cc6240a174d115054e03ec1748ced0eca145c390490d99be4e8c55f8cdf0cc63ce43d88a0b171233b2398c1a317f22a5c3988c4e8ebf1754680473199362afc3af82a7829633b20d1c1a3121a0a9c32b8c4f19f62fe468086630ae619ec4118731086e14b4089847b06a24992486c1a317f2198c67d9095120719ec4148d010baa4c9242dc2ef2481068e0c7849317f2068c48142a98226216c47941a3989e326c1548cf103463d5a154cc4f14160aa4261890c85530a1c1548123121b3b0c674490397f2313c67d8cdf19360bb41b18d010baa105c2898cec91eb216c23b48ed8bde42c244ccc4f05e22afa22fc52f08bd0ab615688ed157115f62be889919ed23b6290851719a5124e1018bed0406124c61e4203989e0bec5fc41b7836e080a404c659101123768c48c868f3b021c3ce48db8a3a41e22c9c4bb0b2517363f487250b992366221884e918f1b7c23b48c181f20dcc01b48bd88f622d62238445115706f4453c1bb006d11962958655261211941f648998afa174c67a48938b4e1684a5a488f8172064a442c52d08ee111c44143d787ae22141ea83d31ffd221689c83d92001006600c8dff07a60f6478f43d7a006452c1eb913a910748840be488188f6351422184f890ff044c6a288f300a2245a43dccf91406130c671480785f63f944034877a9024aa243ac293150521a673992a890b7044c42d48638c9e16aa42dc65326791d4e64382592311000e00187528d97000c36541fd800607f242cc00312050446001811084f3000c13c42db80060b6a1edc00307b521560018862909f000c9bb453b800614ea2a7c0030a9d0ea600183a89087000c74e408f8006023a420c00328c50046001801080cb000c032483180064f6a138c00304e1206e0019430902b000ca02480f80064f1a3e9c00327811f3e0018ea48f8f000c4df477780064af23b1c0031d0509b6001826c8e9f000c71847358006391a382c003128d031600180c4806f000c01b46df8006463232ec2610c1b0bd4190460b86be27e22c9c535103515f62ea85db19fd15de290851f156d156e15981328243147c1af88990c6618d442b81208a931f3479c450786a223321c1c4cf0705117e04b8e1b02fa0ebc95144418bc617545cb42ad8a260ab2214c4cf0479108e0a58b890ec60ba2108c2111289105e3319078842308443f943b7876a300a1c1c7cd20390d8e3498d0086c302841db804708f50c9e67482d38986282a153ccf103471354505414d890e411c0a6411f9c3e1ddc40740b58d2a467a02fc36b0da90176001810f279900a69e9812e8033164c78d4003834600a416a8003121a00a4903805d0052006402f84f11c3a068c01486b7111a40e202fc1a300521adc44685b100be478486b405da14602d402e8876816b00a490388dc80bb048c01485b1131a22ac02f805d10b1009e178823c804b0e5487240198032068c257802905a614cc76280250d6e1a3c323829912ea02d443b84c9097a06540898926804b00a416a81a28033068c01482d5095e068c01486b71da6009400c80271dfe1a3c323866b031e0a6408b85250d6206fc08f821f0c1621dc4aa81a3005212bc90982a7114e1cd446c42a780ba1b7c15386192286121484442a780ba453212ac51d1769071e19c83628183130c4204029805222aa05fd14521ae16648ac40538bc22312014d0a310ee03040e3802912ea02fc25d847f00a6095415384f5118e0174091908b08be1f3a153c0b511010956382882b0f0220843dd84bb0a6a110490f91f3102a21ec29688c08183071c23f80bf005225d40d180c100be017443a88db0246258c2a485351e9e423483a81e7065a41fa0e3c9a5017e014c014897510ee255446e86631d4e208c41587b10f961e040e385331d8a138449c896509aa2e24449852f124625dc4c141c789aa143c8f5921f112614bc29689231272259421d886507a6141a05fc1a3059e425ca2689a503460b3c9fd946b00a600a44ba84bb01f6263490e88230f6239dc49c846f08e60eb2029c0bf00a600a405a81c7017e09540298029016a01741a8836d07560a9c1b08208854f21d4434885b0bc221543318eca84ab4fec08f85b4838f396c0ca40bf823e014c0e3829708f6193c322805f017e16d20e3c05300be0a5c1d5811f08ee16d4322864f017f16ac06080bf0c19047e0d186bb1da600640138f29037d014e43b89390052269402989750a3213540d188dd023e156c72680fb28d5047e0d1805f00ba14cc08f865d0cea39941928416823f068c02e84f512aa0b3ca274053805225d428c89a509aa195c331918f215a208c410882b0f6248143c0855f07fe23b434b8287038e047c0298964823f047c0c482a880a7213c1c7805308763a34432863f01fa040419e82551ace26844c184290aee3b2212ac33d0afa210c2118ec884430c9c35842158bce393a0e3c287038e0c04153402983463b4c35e802907063ca42f48ed31cfe149c2b493a68053068c01482cf00524fec2da40298052237204dc4cf01fe38d2014c877005214cc04d84af09ca13ac4d28663231e20843dd895523e224e204dc09b0052068c76980b5031e46ac1d683510442) (ReplayFast.packedGroup 6 0x13ec1d5834e817702eca758f0e90d30a6432886470ca6504c4348b9700ba13ec1d5834f0e2612b2316c6630cf219ec76888230f6203ec19b850f0c5a264c7ab8c6c8c5b1a4c7a58c5f05da105a19bc295021211fc0de81bb0bd20b5ca098b97061e53d402e84fb1d9e0cdc2bb83ab0d6225c4894912b1f0e44bc31690cd007e0b74769c1e722093b4633c82d709ea2e5a765c8cd102a005a629c7b11ad2264c6d3431d8cc619e433d882d0ef620ac3c088230fd60b5c89e93911cb630b40de864d101e0d441b581a329ea181c629831c9507044c5418e5a9c3b4e3c65e4d4d8a3a4f8a57ec2e11cfd297e52f80ff15f92b967478ae499573b2c63e4c7994d6105a633c2e705f63c1c5e24bbb8c8e362a4f6c9cf215627b25c3cbbb2156319a153c693170e2aa465782a70a2e32aa1b9c65306e5201e1768806834719e40d14c7785da3532090c4c702411b1e06686c68d23034c3484c718cc231c21f0c63107c10cbe139832e985b44f470e427f847e09fa4f1c07713c520be32b882e9537111454d42758a3209d23ecc6970fb110fe336843e87bf17841ef448d85da12320d0c523034113fe28c84fe83f708b40fd4c2b8c9e4afa16ec39905b90f8634c83e08ac30f542b0498f8a3e263a5bfcc2d0bb6174c6154a9fa8ee50cc0984a7d94fa0bdc1778a9e94e30bc45384a7d96fe0bc453e4c5385da31e47408c77258e314a63cc2ed18f24b1c76445a98b522ab2765c2ed0d421a7c63c8ca70242399c2838c54970b0bcc1768b7e954f3b2c55382f717093b2e17982f514ed3b2665082ed18a9329e63082ed194d31067618c4105e22ac2762ccbd05da31fa431c64510c53b0e17a82ed153d3afe2f48e7e9a130d9c8dd4a0d86ba0d645fd8a0d0246342275bc6710ca216aa75acc37198212346444eb38ca2191c329834f204a16aa758c7f9009e0df2756c35d06b22832754d2a127c53a9e0de93029d4b19c422184e127353a7e736891e8c7f30042918a92825304a472d44518cae15cc76384510c7d3a766ad851d15a13a666b4852115ed3a5e14b92750b153a3e94d8dc6996732cc288851715e130160538ae3864612b2546c5110a3a2b8a544ca890a42144c5464a89980a145c5444e8d8ca62a6c1b94e839522145c60c4e79882e30726f7c0331bdd0dce145890d06e6203a6a4d3d9063534766a4812314492b969508416958b347457285151589347628b85231a39343694c8d0d0a463492736c37106d2243436f88f69ccb200c83c4a9d8ce2110c3a08e6088bf0d4422f4a7b94f62a7417b8b7c94f70bbc1788a7a987f399454e82f5187d32de57582f5196d399617682f1155d39362928dfe9c8f4dec9be4c4b8a5a391a624cd7318c632a48558bb6966f0db445e42a989d6063c1544283843a0a0a597c13128ee111c47947c189c21f0240fc5d1165e23ea12fc25f103d29ae6258523189129a659b8a690a2a29aa59bc5230a2e2cda724cc130986277a6b2d08102763e1a6a8c4e11cc1329630382d71d9d301e9198d0b0a2a35425dacc5f0a3e314a4c1cbb513052ec66038d65176242ac6524e4782264d6a718cd69099e29625c5cd6f099e29724c4c98917162aba48ccd571231387e17b8b829c3b044c72d8e118532380e1b88369101d37fe33884e108861d049ad4def88924e6a6c5c65327592f8e61384c71819017602e880f05312dbe9ee940b17212db65b782f305da2db25b7cbe305de2dba4edc9db15aa147c56449db8a42148c68849a993b614844d44cbb8baa2f725bcd18f105a1dec41192a106362de407194f291a310344684b7399762dc42ea8b72997717642f18c2a8f231e448fd8cba9acf17646ea4d5d9a360a62566c4cf1599346e91e94fc9a1b4a645764cff86be328a67cd34d176217646b24cf799ee2fec2918a8899ef148428f8a86816302c44cf4cf581aa088a671c51d157d2e561b18cf1157e53345cc444188822e542ec8cf499a717ac5974c4b95c614545604b8b85ee2e2a624c5171a35300e2908a6e976b0bb41798b7c972f0c3ca7a913096f332f46ea8bd518fe0b9e0f982e696534ec408b49a18896268255cc6df08e9289ea5f8d5d09aa289a523c69316c926fe1eb8b28936324f405349a594de0bd459349a18cea50b24cfd1810445266629a8dc4931b04bc1634899913252f46a3498985e60bd453d498397160bbc61f498189aa12ec5194919948e131c51045c18b82246417882f716f125f601a8021037d25d65ec82ef1909259622184ac92c740441614955a8fa06fa4a9c289265d252ea3f894792460b224a0c6550d5211da49ec15d014924e60a591b0926f0bd4a674935874a34ca3e3c0210f8d24be14c876529fd249e991829892470a241598c49025d243608a890c924314b4327811108ed246617a85c08e9b135c67444b58e9a12d42618a2a922f245c6c584d51475245e25d9370922706440624911859e2eba42dc69710b524360868036847b10e411e4899898612d4510484f8d2637523b2c0e705911d7e4d893ee8e630bd4a4e45778892213a10bc577042e331a390c35f0b151c6e0d18d068a1748a40ca42d38a4a0b4a175c35105d3137c6f742d389be15b2153c2f72481068e5fc86630b7a1cc40d1836319f62afc44c890d054e33c428e875f20f10a9e627828711322afc35d85250e4212bc17482f905a6))) (q (ReplayFast.packedGroup 6 0x512535c3b70bb64a845358c8905e22bfa535c65b0dda1ca41ae85850c763bea4adc6b705aa256c4f64a3185aa287635b89ed8d1e19ac2db4989a11e422430c907a92b70b543b884ed12a62a7c4ad8a251812336c68e8b4500d23d024adca6115fe322438f8db292a70b54a3582890cde53fc2ae80ed01ce0b844a982c90caa24de2d193e8923b03fc48dc5711c6923d656a85171aa920fe41f85a890d327542618bbe9027364c2618a588f67135c25f8a308ec334542618a148b53470445944ff94da145c5a7448d9d362154418445f90ce233400b81ab20ca21020d0c3510341110612c8210876f3a7428c852115d90dce040807d1e190bae4c9886501f6117a153cd9f0a2e2baa12fcf8d1f2a171c7b741a38fde06ec736412986e60a6205dc12914c204a405d84cf1ae6068c05d84d509ae04a46e38d0105d20d445898e4d1a7a377c8708dd4834702ec2618d97025304a44f281290176133c606825f0176135426b84c3025212bc5f782a703462fe417483510cae2c4c72692b70cfa3b1c4118a91126e2ff20d1c693183a2a3c0d185d505ea143c712907906a2197c54e8c1e854f130c54582a70a2e303a153c2f51c9217543498e6484bf02ec267825f025230320d1cc1d18222fd42ea8dff1a724e3460f4129854e068c094869305d628ac4ea82f30bb24e7420b42eb93ee0a9e0d181290176133c331867d10461d8462441a383460baa12fc0bb095e19e412f41a38176135c09486630d2612bc33c86570cfa208c3f5825f076e0a9c17483511d02068c4c48b13235e29ac37842a78176198c153867d1046130c094936d0ec22e1a1dbc679017612bc12f8663054e19f441184d509ae130c0948657076e12342208b94891b1a4c58991af091a26246918e78891b198c33e88230d263b1c1a88d390a1e038c20b82f514f10ede34980bb1772391c56b80e30a2e35ea153c0bb09aa135c26181290cc612bc33c86570cfa208c3f583b704be0a9c17483511d0232f21dbcc95195a2c4c9068c9d0b52533c556431b86be0eda094c12905d74db452c4129817604a426782ea825302ec26b81a30cc604a433e88230fd6123432b831b05ea533c27f82e916260d447408d3289ff02ec261936d1b250c6e331867d10461fac05d848d09860c6c34984ff0f660ba4589835122023a0463c47b3a6c62b6227fc6630cfa208c3f5848d06361ecc34f80bb09860c6c3318a1d15b104a605d84d70346198c18d80bb09861234094867d10461fac32b8813299e13fc1748b1306a23a0464f44ff8176130c3318caf0baa13fa409c67d10461fac34f84ff0f670ba41a88e81187d13fe50e8cae82532aa40948aae891b02ec24684cf09aa3582246c0bb09aa135c261831b19e2198c349848d09fe2c4c8a384170a1e348c9338d3889ff4d8c6c2448d8d3e287465b431d8bae287218dc31d063619e405d84af091a13fc69491ad14b113fe30382d70c96190432687410531123633c80bb095e097c25a431d8cc619e405d84af04be4d8c48c431b8176133c33c84af04be0bae9b68d6884eb133c654425f8a5a044c47a412985d63b1a05dc0bb186e02ec530812912b602ec7618eb4825304a44ad86630cf620b43bd80bb170a097c13a93d925722f6c18d4275960e2d8c58f825d284d097e33c82d70176198c33d8823105a1dec4ad812904be2a0c5c285e7061e2d9413a87b315ca1a745bc825917b909d697f8ece84bf2a0c12f827516b62f3c95c82fb18f909d618e87cd1746315417d92b884bf2d145d992b905f63182094c0bb12b604a412f827485ff176c6ea42fd96b6176c5b1427596ca198c33d882d0ef637941308d4884bf04a405d895b0cc619ec33c82d705da123412f8c7d0176329c04b85eb05da1a8434f88231cce0d448dd8caa84bf19e416b80bb025212344ad82ed18fa02ec331867b1046097c3e68ec884bf02ec6534129817619e416b85e913da04a412f8dd50bc234f404b82fd1b8e09d421d8db284bf04a457e867905ae02ec4f685e90c26256c331825f012e0bf427f8dc685fb02ec6b9425f8cc619ec412865710d2097c69688c51b49097e331867b105a1dec415878110460c743e68d25123a246c78388130a320c842af82ff05fa0ffc458825e90d3195c68788c51aa50c765a287cd167504a633c80bb12b644f4434831d0252178469e4afd8cf20b5c05d89ed12b6198c33d88230d3e0bb40948caa93db181c97f830f1d9d04a6331867b10461fac33c82d702520c7227fc4ff0c7209d24adc0bb198121a60898e8d27211b262ec933e866f098461c40bb81760cda246cc2d29210cde34088230fd6251461742e789f64e6a05dd38f1c3a198c33d882d0ef602ec7628b5f04c253d418d40bba71e3764331938f0cf620b43bd80bb197a123419b40bb817619e49c7869305ae17a417386b915fa30fc364850f0a4e105c2eb94fa8d9317a4358830f29ea3b3a316c2f512b50b9e0cb80bb8cc619e49c7867b10461d8416b8e1d01762a0c31682e113061a4c3d984950ba2105c5da82e71762147c5cf462d8cc619ec416877b10461d844c189ed18ce0cde3648b7c817719e416b80bb05c2181a05dd38f1c3a0c7433c82d7037606f476880bb0a5e0cdc43440bba71e19e470e831d1da206f40dd82d70c5a0a643298647051a4de405d86510c8e194c02e8d8b0cf2) (q (ReplayFast.packedGroup 6 0x475c4ef861087d30fa40f38e5487d340a409b90728413009c104885f05860a4c05780ab051625a430a89b3247a25f4226437f86ea070a161c027015e02ac14589690c2a1aec1048335058618846ae85b90ca6191c32882ba8587009c05586bb04120cd442f824d1a3651ac18a428b8d760b5452540ab815e082401381bb037a0a2c4b485b90c2a353c2d285a101560b0c14989b9069f070c38d42c38d760fa419a428b804e02bc10486bb05aa484c1618334815f082401386bb0c260c5c25784f705aa16b419a9223069e0be416191e706fe35742f3828b052a384c8d98375062a06fc1db8225004200e41e480af07ae0cbc55b8b9317e2311c6638cc905ee108a197c3750c3502be1ba80af140627ec4fc897713fd0b0e9ff8d4e8413009c35d8273065a0ca4315832f13920b0c1bf8a4b12d21ebc4f28d1b0411292e34786471ab90dfe27b84f30ad23574326837e84d3255451c822904d128e688e912487d31aec38d93f707d2070a518ca311ed528de02688349463439c1cf90f087e30334218425f87e2079c12f43f1a1ea0fc48894a29a7da2cca3a8d1850022353a057c85d09fa09a47958f531ede02bc78c4269819e079c134875100d51b36899908d05424362012c0250d99050653e8ea8804f009c2de40ab859e0502013ca31004e0c5c25780ab09ed28965128a55148225dc50b4a1da6ca0dea506c3f718dd28269129227066927b60198021022d009ea48802693bf02dc0ca49c9953e0a242594947851219cc16282890ce6251a4d5c34506f526a65bd8b9d14ee2e6c38f89c8849733b41258cf092db337c67d8ccf12ee33b24adcb1b12890fa61ba91b707d245d2012c025073e0e648714025804a43a24aac03d007600024a9cf1b1e420e4478e45c79eee3f142e38fba929b3dfc1c88f8092973dc47d685c71f4923fe1cf83952141029605283348a17142c19a4889859e2222478c0270e1e16f246ac325014d21c62fb85c9072217ca30dc8710c3623fc7c7412988e20dac09447e18fc2134c25c8a388fc3293c2608d888e1f1f8438748bf91e234123fdce1503291f9e24591488fc313b4518470f8d6e0b544f682d50d6e1f7c16a870f0cd60b84285946b0512248c16484671126168c15d470f8d6e0b5438787df99060cd2387c34f0a151c2e144894a869f0b54144866f06163bac4a342278ca20d3a0dbc6510afe1604038c90d0531009e9cf8071004e16f20a0d46b29fe19cc9d84027804e33a44a98141004e337c21c8a0b0ba606dc5428be501fe1c2a0dbc6bd05aa254c54f80270b6e19ac66f843914160b840918f41036e4654667898f19f506de02a86bd05aa1a3c4a985531aba194c14681910ad215940db815b1d0e4224846907720d217b41ff80d1030601e41e8842d0f4e1e1c1128227062a09f478988be8cd3048c619402785aa254c0a087fb0cd22a7c0138d930e1e2b7a013c2e10ba61af434984390fc246543ef812319ee48ec5f3802715211f8621c85d30d261f840918a8924761f9a3f0cf4121120e648424669947610e433489df135248d2334c4390cd21f8452c47fb85aa254c54f86bd05c228ac46a91950ff523561ba87df260228347c480691622048c5a047fb94562a7c3fd8c5b1a8e2eac5a0881f84b608423fdc7fb024630323fdcf4100d22d223f3ca9114f608f2387c52101fe1c3a3f0c65b0ba61a4c2b9835d246a5314290828713551f7e1ba90831e8201a40dc41419a0a35dc0a08adb146e148407f8d8f0e1f0d7487688d482832c0c4a98d7714ca0eec07f87b90e1e04fc0a2812300d22c52038c7450fc20b3c16a87fb0fbe01c440f814114ce2c143f38b6a8fbf1d146738abd19ba28245fb83bb01fe46fa0a0ca4f15de2d5c3ef83bb01fe01a43dc870f028101c60388a291abe352c6058b47084a4c4a40fca391b122b743f38b4a8ff71d145b38d0314c62c046cc8d7500d203fc8e183ba8fc31f8468387fb0fc213cc3a29151084a372a3fdcde90fc313cc50e47df949e048c612461ba4160e447c443b781860c5217fccc105fe0eda259c299009a46f217fcde705aa16c435b888d05fe12bc34786450c82484c4b88a9f09661d745308d97097a186c2928e7b1c7617b40dd83b31cd912ce54f84b314c212dc6cb42ff85aa1adc44682ff24262a7c8458a61186e048c6cb42ff9bca2bfc16a86b7111a13bc6b982ff0fbe365c21c870b19111f7e07f8a608eaf048c4c444b3981212cc68e906e8e17148434b82f10ff512ce6048b45039635aa258c4b319ca336c2588cee89671c2c7ad84b31b0d1c2e79b8d5a876f33041db8de7095e28c230fc3d719990ede66080ab1bcd07460a587568157379435b82d513da340416a86b7076e06d44ad80ab28d651f4144866f08ce043423782e12396207c4aa8207236e16dc686848d025e07444b6461b949630846df8b5510da361a055c2d50d6e0edc0da8a9f12b602ac30d8dc70a3a2bfa055cb7f0bb6207c69480ab1b19186e4ad8dc7076e1c2c10382d50d6e06d454f895b03a310940e8855f0fba1f848a990891f1e1f2c3688057030e186c30f840d019e08b49dd894d00d248da385c2d512b64a8453e8dc7084a3b5c80d43b792b60b541db8a6b144a356c66d8b45084a157c3ef870b1c4603ec0054a6b9a02256c5358db916b6295457a87e7884a01a407f94110fce) (ReplayFast.packedGroup 6 0xf240b3871b146208bc0f38a3884a7007c221829705260b5416785b90b7a19c4234936908f6094c75344698d5e1aa44d9885e84d327940e58a5c823b047473041679ed627fc79a8167150e276407f8bfa845f11a451888a304d21f9409b822f161d228e4ff8167161d1c2e80c8577006d18a67c18f2104163dd220cc41920960e5482745ed88120ffc7d8429f873e0e6488c422fa0ae53b482441298baa174c5ae40af80660dea00fc01f015e08bc16a85ed053e44f40948e5a8bdb007c0c7801f045e1adc16a80af09e614b40898e5b0532522432686b103161fd4441455b82f23a1a057c22f05aa293c05785b688d342a47558f4c88630b3ca3f8946845f16f4057c0af003e10c4117829f05fe0b5489e811302520a649b3864d29a110c6057801f08621aec16a868f0c82191c993829902260dd2218c0af0d76007c234855b022610c423b455b815e1aec4b483750c2a2d42234c0af003e0bfe296852f06e902be057801f045e0b5472d829f831e13ca117c01f031e13e2057c6bb004e02bc00f8e5b031e1d1430a86b10c563ca40e1822f0b5a48544b8829e845f070c2f6871a815f007c296852909e6009c00f852d0a521d1435d822f242e0a64323868f015d08be0bc801e804f070c16a82cf0e35007e17f86bb003e0b540138297045e12bc314852511e611f4218c64b088a0144122ccd506f108be00f8293052e0bfc35d888905aa0b3c01385b9048a0144234822f037609cc79486df24aa094c1b588c125fa156c66b4253a52a029c9359229230108be013801f059e0b5444482ff048a01442dc86bb247a4d9c0ea88a1026221541e88cd504a6171404f815b12be05cc30a85c3045e05fc27c85530be617dc320861307fa16ac2188627251207c2234c5b90d5214ac23488a326cd091600f82d5059e1c6c013801f052e0b5417f86bb11120b3c47f847b117a192c222844719aa1ac41e6813102b6501c51481c123661c2c5b5824514cd1c2e401867b0e16208c41487eb0e6e07ac0348a189453193c32287fa848b01a400c8d3b17fe345c0918244943329644ea9383143523fe00f802705aa149447f48f18d5e06a447848ff89f2070a478c6e50b9e217a451c9b31a9d1c2e33d88230fd61c2a3f0c12316991c3e50389f908422802385cb5f16ca4e6459f45399f320e447cd442585aa16f220ec05101060d14038441b8836293420e8a1285870b0c7b042458a722b1c62b8ba71a3e07cc0a59066803f09142128027003e1c2c387805126ce383c97985a88e17007c35e870b1412109401387e11cf61914325864f0d1e39fc3fdc62129d11f8600f80270e1613b430d871a8143426447f80a08e171094013801f048a51ac979870b08e24d9c2d4c5e70b511c2e00f8245004e1f8473d86450e160d0a3f0c027003e13b412285eda8fe251c2dc4425848a009c00f842500a217b470781bf052a11ac0d791b48bdb1494238946b0532083c32681290b7717b471d4425804e007c2128e7b0c8a1af434785bc884f488c5a18334884b009c213801e8143228c7a3401f884a009c35d801f09f218a430a8cd5048a25f4050834f80a20de2050c01f0b72091401384f9145204540ea8947069d007e21285ad0d760914013801f0d1e1914320864712fa129c14c811506f202844508475238e0f340e1824b0fc1007e2128245004e1c3c34185bb0a96092c30b801f12fa185c25383cd0b5a06fc08a80491516501c3f0c7e11fea1e8a3f0c7bd200e333236ac5991995007e00f91cb08ce383a2ddc70f0c35109621285bb0daa298a314c7e10c511c3e02884711c1d1b5627c84258e1e009a122c027048a109435e86d50bd239fc3208e170b711b5612285b6884b09142db826b84e617a49fc8194848b009c122808304d61af421282730bd2073c87581910022217a212c1bd0376020c03883450dbe109c73d426b848a009c0dd81bd010601c41a2842504e64b341354425804e06ec0de808300e20d1436f842514961a9c3578a78884b1b548eb8c6e80e3203c038426b84d606ec0de80830dbe1094a358299054a1b9475983cc884b087c0dd81bd01061b7c0db829528de46d427c846f1d0e17cc2e485f725ea0e441258616848b06f40dd802711e210948c285e9039e1b7c1228e7f032219349fb899f05322a3c53a42458bd2277c8eb874f044649bc42f8245136510960138425084e298a212ca6311e229b453585eb0d56009c35381bd291206ec00d86df075228240db84f90ff642d220dc41b084a2862535c1bb004e29ac35e8e7d066a1934937829900fa250c547c36b121929b60138a6d0d4e1abc53c8a8f1c0a16f2547c427004d2a2e41c847a94f306f40dd8195016606dc45e86df052a11d432a866b09f129b647881bb004e29b435e85251cfa0cd493780d527ee0fb44cf4a6d91e229ae0dd8a4b14c716f4527c6b71cb1292e27c86b7066a277c8eb874f27ee088a3f0d2af0fc128a641c847891e309cc17fd491062e23c417f49ff9f523c8c1ec8fbc8413152c10449c9a1ae04ec83747af86ea3b822d2c6b7216a0aec3728334889b186c1eb8cce858743441cc90d4853f1d14514428b9f560a7c7da42098496455a0eec1dd13be1c6c24a837e815f3b8438d40ab809e0dea013c027015e02ac14582c3059e08242f38375069d08260138209015e02ac14585b88847)))) (q (q (ReplayFast.packedGroup 6 0x10965c082ed171d089e3298226872b0e542128dd688a71bb42cd8efb0e52114a226cc7b19720bec613420f841e3712224c2f514fd10962ed85e11a7d105e20b8c2e87af359489843b985ee0bcc55943958bba176c698436b8dbe3a7a11ac2350bba178452b43438cb247ba197cf9d072a4592173c43b11850b4e6df84c71ad509be98e8da682c7058c533425384a6177c2ee85db173d094e1298bd10bca34ba129c5e10bc62e92107cdad0a6a36520eec01f13a106ce6e58db70a6a3672052c4c309aa344a00fc5df0bc6295a00cc1dd03660064a35820f014a007c1398342803f077400f81b30032083ca3580a5021251f413782070376087416991d104a50b4e2cb82d3068a0572169c5f308fe172428085f684df4aac4be82539bba0572052c6a50149083e0d981dd28d6083c12986bb02f23ca2129c20f0d760774a35801f0cea0a24a3e801904a63bfc0ea8a37092e0b22129c01f03ba19d410781b328d651f40df81d5035e1fec0bc8e4e841f0774a3580fb003e19d40d98019175e0a24a3e820f1372094c0418e1b0b7a1adc77f84af0c3623e448288fd12022422129c1dd0512007c0d98019041e09249a785b6841f0774a3e8289003e19d400c946b146e075432782c92786484c2de41dd8366063c0ee40a582ee02920eec01f003206cc107864d05321aa432086a70c96094c0bb89b115c60fdc0ee420f83660064107826f0d763ca413981cf02f638e48ba426f8032007c2de81b3041e1adca6a86c506ea09bc197808300fa0f5c47c426f8366007c2de86c5041e1adca6a8375003219b412480350066008422485b710aa1694a0e8411031600441388334849306ec0de805c841f09bc00c836b0d760cd400f820f03660c54124818b076e00443e782e70d8a4c9c1ba83b91c1e25f402482d28773006435d8335041e06cc0c5801f076e00443628375062a09243e7817712fa0b4e30d82d285cf00640d9836b003e1c6c1dc82990ca6191c1468a8305cd0ee600c81b3022605e484a84fb042a1eba1b5c1b300320ee414c810f021209bc107801f0b7a1adc19a85b714124ffc1b543b984de083c0d98019003e16f42db86b7066a062c91383b700223ada169c3c9137e097c30f426f85a606cc00c83b9053209bc0878a1d003e1aec31591a10c36109438d43b985a600640d9820f052a25f440780490d76007c43a86530c8e18ac8d081dd08990b4e10792250366006400f83b90532042408785b705a60daa212ceff095e25b21dcd2250ca20ee21f8c58f21010ee60d985bd0b6e42d4169c18b18c909be0d98019150506ce00c801f03661dc413782d3077216f413981cf24d60c2c2dc874f0c064bf21dcc2d300320ee413742d3803209bc32682990c82192c0d9801f0b221f52137c1b30d7a006400f826f05a619d4144919507e253fc259844b0fa90fc675382e885a709bc00f867500320a24169947f05910b4e00f8675051251f42598443106909be0d986bd00320fc4137833503220b4c1db875085a706cc00c83f1092a094c00f936705d21092137c1b307e21af400c801f04e6083c137854705a6094c212cd5d0ca6191c3ea43f18366006400f87710b7906ce00c82e103650ee632682990d4a4bcc0528343a4b219041a143b18d521a9c05394ab141906ce00c801f03661adc33681b5076251aca3e82890aba2ca42599425126e0b221d8c1b300321adc641850a85ff0a246ae427799c2167c550425f84be235a0dbc5eb210d06ce2de8019003e1aec0db866d036a16b413b828929fe12cc22581b284ef0bfc139820f23ae09ba0dbc1b704ee06521b5c67110aa16aa0dbc6bb0032007c0ca80b306d613ec22182ff28d60a2433a892d239611bc0db85831e5225f21b5c019032a02cc8eb801f05fe51aca3e828906d646f4221912286d719d416481a90d950bfe35d80190a15094e2c88804804f009c12983a10746446a129cf83073a3dfa013ca391f09006600c818f04a6009c00c82d5003e0bfc27d884b0226192ca52836b1c9619243208889064a0cb405389570a9d0bfe90690950c29094e01386410c960b3c00f81dd11a9009e01380190a5e08542124027884a006401382ff0d763ca49b340278032009c16a801f045e063c27d422f8886226a00cc32d0031084e9cd803328c907769bc80330799059e17b80870425055e2a3826e80d7014450e403987ca4194111401980320b5416785bd0d76179c01c871b064a029c87594ab10e100e600c82d50b7a179c35d85b905260b3c00f849519aa1ac427d88f108d2112c0968c2b0949006619281670d7a0b542de80190d4e505a00cc2d50b7a16e41498889003e08bc00f816705aa16e42de86130ce20a5c88a8375032246041928553059e11fc91e897d025a1f54a56825302ae06a472894850b9e07540ee83cd13c6089438d8039095e15940508e2b00d6006420c8e2100d2037451285051c120ee41d88a10803300644a9828b13524e4c1f886288a73168429c8395073e458a035c37503721c2c20c8e21026e01ac92794028e1700644a58b3a8b43457c7cb839922b9094e00f82d50b7219c42de81910faa193c3fd8e3b235615a4252416785aa277c8eb825309f6425430a8253052e0a4c44482d5059e007c2dc85bd0c26059c117c1bb037a353c2d0870a82cf0dd47288325062e48f44be91b3025a) (q (ReplayFast.packedGroup 6 0xcc41998867037606f404082d300ba2eec2bb4429803210a427f83310666219c0dd81bd010201740198eca89ff025c2f5852f29aa4694738926f014e0e0c1094429831e00642fe80970bd6081c297831702be13d427f86150d620cc46f59457200a3e448878429226117f6297913d02262cda2e4c947258113fe2f5852f09ea18543588deb0662219ca4293ec88a3026c0c78450831b2d840c68b2288a3050441088230136006427f84af08a216761b6893088a319e44e58be304ce198c143885b254212ec2288e8e89ff050441087bb10461fac00c84ff162614664a28d9714c230dc6e392d31b6513fe0a08823097613fc2ce851916ed16763f5894510b6322228cc66326c22f7227fc5191d1e1b245e544bb8fd625146b942d39d22251416941418d0219f43318140885308ac3f1438387562332133c8d71182317212ac9ff1a7907166008383181905066138be309a212ec5fc8b13182d03962f183428137026c05d40c185ae01c204dc09b0032030431a866310062a4c5898a89181a03945f1868110461ec422e80ff13c903963318803162630344f28beb1576133c38f40c18cfa208c3f58945013603942f58019028214ac1b68b1307ea22f407d8c3714c203046cb414195fe35cc6d98f7314c103960e2814126c603920a0c6330c62198c5bb8c2715261c642f1851d068503960e280190136099c589891701ca29f457f8dc704aa3792072c267038a006404d8b13122e1aec66a8cb319122bfc072814084cf29f40e2826708520f8483c8ae115aa236c6b044298d321a742e442678cfa208c3d887eb038a006433c8acb0b5e2414133840b8bc624da133c9cb15022f0c5c489d4838b006404d86bd038a1a4c2ea81d126c618d43318a930e32303421489e483a30db471f891f0fde52dc97983ee838b006404d86bd0cb22f7457f92910bc60bdc1f081c51ae60db471f891f0a6610dc57f8c890fb236ca0e2d44114c103962ea85e303a22f02067c4ff0a3a49e204dc0bb01ca026c34f8a288137026c51885db0baa006418b863f040e039459f8c0113d6198c2d7867d1a6e20a40e585710e6e1cec2ce81e903d6274c11680cf081617f40e282668c7f039404d863f154e292a31fc0e511be28ac31f8253013628c246fc0e50136237c525d4f91461237e34f91e311bd039607280ba947332fc17a8afa9463494c49b4a0d8b8224da135c5af04d50c7617b834281cb026c18e8a0d01ca18cc2b9867d14c228c46f24a0d984e28346e340e58bc203940e6866309aa2792518c4d511350c7618e8a2b8b5e006218ec5e123c64adc18e8dde94533004331919b0ae634f204dc09b1802198c9b18d3c91bf2e8417b8ac28c7f2b2417b8ba88137026c05d436b89d60eb204dc09b0cc600642f080e50cfa15cc41187eb0b160d7c562893714fa06ec0de8d73133a0daa04dc0190bc218fc49b8719037606f446f836b013515de0198576944b0d7ca1b4a219c624f8a4a5c6570ee61dd44a586f0943b148c49b4a15942a28841ab8a028abb3ab42ae4a1985122eea508c41120b1017e222805e912719cc449477985e21de22bbc02f0aed08f625b823c91a308e446847d985e21f62491c92302650f7e28f83de941b15cc93149ff9b8e04846b949eb8bc2176c6a0493787c224da4f4c35f06b2337a4f1c2ef17a9276606c8280811b0334046474d8e9a130c25f8a0a8e9b1d3451d49bf81860c420c6c18d16c926be3278649186926a62a59157228a45447c88399049525b61d5856c92d3104c72f495f98d6124c1c094f6929b44ac89783991f0d252e3188e52928f131c9b745498cea195425482b3014d026e5498c0d13ca026c26786330a9124ae4958e1f154524de385907892570bbc1788a80920b35bc4828d68921311746314905990e2eda480d23d11f923fe91092a891fb488423042fd8ff223ca094c12905f9160e016802f0b051c9e3fc94e683f31c9c0fc48f985ea368247ac5f1119517362e6894491e7472c703446188c24b221b8d13d022622f41b88369114d23c6089852d247a220c0c593a48507012414148d789aa27a246ac2a90031230e8908dd29183133c4f548af935e135456648a39a6a17846e647198e320bbc538489b90561e04429487b85264fb2413c92b104e1fa243ac38f00311e8617d87a090bf0d7c4574071837a06ec0384593854e307460c85931825209e90288269097052c63b42a7951a0a9a402c11511b11c3e91092d48a9f1c3c55982f1188507762a781dc853f447c14f894c86b7145c1ad47e58ea238a23eac4e10886384423c470f85ea0bb4550441b88361c3a3e7c047022d1ece2f18a768f5f19e43d9887a8a0b043408a80370ff2141213ac27513ed1d469c281928e1718cc1a146cb8ae216722cfc8f50a42167a314c5210a2e2eb20eecdbb0bbe2f1200fc01f03b9187e32b84cf08763bba224cff51c810ee61dc8b8f07721122305c5e70bcb0db4a37448786be413424345dd943628ac0908a508b9319f441190792482176c5ef45a58a3e48c22d0c09706ce1c022cfc51315d1166e1b4890c8a03367453381231875109628084248abb27ec3058a02815727b4055454f8bc6176c5e3450b822a0daa282c11515710cbe2858505065d142e8ae8f970736458200fc01f0bb6273a282c3a107263e62280c2ef05e6310a234c0c30625) (ReplayFast.packedGroup 6 0x56404f922102e60b8c0968be50542170a43ec6490c8207dc2d588be83c31c6c2d68bf9006a07849fe85c490db00641874863803202ea426c5df25d920de16882168e6b0e64311470fa8f615b2311c95500d9058e2e481628c0b346469b8c0110da2cfa1e5c01905ad03d632a91cb01ea2102191c0d523010c463fc885884ab1aac1e5400d812619cc006415d8a5a4e046a284470e1d0036089800d0a5a2404089809328d60a245d7913d001a06ec43e81bd0dbe0d449c084af04aa19542b7815c84ab192494a80a724e2044612a8310801b0034327856f227a248408884af054a0d440aed4c90d01003641b8e4b01260574191800d002e06fa191c8370c46024a006c5e70c261634352860503b64d0c2d3862f013e17dc17081f700f20ac40ac800d119a3b9a006c5f300b60c8c00686170b2e033446846058b564f5c30186271bba219c4be415d806a0a3c0ec815d1bba180c2d5415d8d4a4bdc29685e7210e0574170862f052e0b3c30286030e6a4aa241bc0930bce49f429690870dbe076432591a10c4a218a403cf8d1f26140c7a9431d8ae2178c18e426f84de364a3d0c30f014d1e1618783f082ab13ac0aa4769893e12848e546d58daa4e1c426408f8036522441b808e8e57012441d81be8dab0fec1e987c488c30e4439542839076118211ac2350506271a2fed50703350a0e130825913a108d612d825913e9085e00c82d70d1a006410b830f0c9a192432582d7050619ac2fe8941046917f618794770b8605642f98615090a31aa11ac1590c2a124c9af84cd29b9085e14b801905ae085c11a852d0d121a34358938112621114223805106f20fac441423580320b5c141866b05263af400c82d70d1a0a5c0998019046908f610f827a842f006416b868d0032065c00c82d70d121f9400c8297042e48f44be8131245608d60e1830f0926228c505421780320b5c14182930b5a0a5c33581bd079226e40998019061e070c1ba8363152e124c3c2823d111a085c4518a07046a275c4d687a113cd129e0618ec0847b0d8c4f88c971932323c5528c910bb608f2141c01905060c3c0ac895f0be50a0e00c82d70506129c14b8b38894f0a0c00c832f8166064a141c01905ae16dc3598297065e4c9c14188450a5a2402141c01905ae1a342db801905ae0cbc99383750386006418784930b6e0b5c197932706ea0a5c4b884a70e8a201c8b08f9d21be45940f391170506189c805916722d20f6436a44a780320c3c249860725b204cc2fe4381892a0e02197c01905ae1a34149801905ae16dc1978769094e522441b868510851da61ba8495032d0cbe14b8019065e1da40cb432f8032065c14b80190b6e1254197813309262a5c18785fd8bfa228e4518f328bfb0d8c50189fb140a17f44fc48a39bee04f409c8f42911b2cac4de8b0d165a06e409184b7213d21f629688bc87931ad48ca40af803a02ba1c0cf0307910cbe187832f04c64d7ca7b94dd18d60e0407f84cd20a1201e4de8b0d164a2c644038b2c8c73191431c4857a1a2102486c4805875e256a12fc083010222a412f89968fdf14bc10a425d938626dc12e89ba8fc719bc36446438c8626ba145cfbf05160e641cf916e8ecb33d44cf42918cea0a420c6cb0b031a2da23afc81507e511de0d484768a33043440244ff8ce613fa214c6bb0b5e109a1fbc67528d60a24162842907ee17a40bb817924de515a1fbc019051219d416282c928d651f40df897d035e0fdc70c83cd0a3205dc49e451985124f0c1d643f780321aec2f391a302ee14bc43e83f707565192214c2890cea0b24162946b003251f425984e108862c4c214826b106a52c401a8518857710ec1ef40bd8cde02f435a8e16817b02f415d854d20a90aee016875f0cde0aea3afc75f28d51cee34b8b828d930a2439d921703761b223afc2890cde1adc00c888d0b621b22229c65908a51cee144923d0e3f4fbc911898c8e330a2490b810f021207549f746c98d924fa4380c76527dd1b2680882c68d334c9c1ba4419892e2572148c2912855072620c81c88c7f4ed495a46398c9e194c3af4637887616922fec6590a3e217a2eec8a506f211e2229c4530c6e18e442b85848b37350c1af8d788aef27a48c54519a8ca24f227fd1d501ce4fba247c08100fa088a15dc28900563cf44c642818ce60a24a7f84b301da475416381db0b4e168c15d8e33107a0a0223bd3bf168618ba1b7c09506de1c0216dc675051206ec90b89ed09660b6c228d223059110a6270859b07590b4e9fb93430589095612685aa84a7194c0fe41c58b12162c2b885db1145024e00180ba80bb14bc0498f588007026c0c780030d76006404d805d095e07142968113028211dc44288f10c9620ea0e2c5c900bb006404d805d0a5a044c9ad88030cf6208c41087eb0f7614620a0c6bb0bce0db4247405d8cf2026c001805d0bba09549c781c480bb1aec00c852f0bce08548d18e710c2a13d41c183ab247a25f4a7791c922e5000e04d818f00ba05040de81bb0032026c1698c2d227a14b408986df00064d6c1a88803298e19f441187eb04a63a5a169c5c900ba1a0441187eb128a0952129c5e11a81050604d818f00ba026c0a088f104a609548d68be28283026c02e8253039a15cc478825480bb19e404d8451031e050441187eb003217f421484af144e04942ed84ff0d4a))) (q (ReplayFast.packedGroup 6 0x1dc1848152801f003c00a40b387a23fa2007c00f0622194432380b91d263d8405980291dd22722059c0c7219e02cc05c80b70eee432c3a78ff11ec2435407583d107aa51ec86940eb85860c4405b8f05040e082c86381ad03fd031e05c80b70e9e3fc47b083110c8e194c16190d51d260f6406390af01d636a47828161040e28dc81140eb818e42bc05b80b90e9e3fc486a83d900ea3d8402a80b30eee432c00783110ca2191c1618e93005241bc4e4817f03f60c0c86d40c7816e02e43a78ff121aa0f64059877721963d8400782c3018e3c140758565255903ae1a790d6818f081c10580c6801f435423f800f219e03ac0a4cf6101eb50ec36b80f1a4c22b4c86840eb801e433c86a90d101d6126c86b817511ad03ae23f800f219e43547b090d115a61e2496b803f06720b7418886470ca602e405b84a90e9e3fc41ec8148801f435400780d587fa4342063d2f9218d003e23f831121aa003c06390d70936434483780d51ec23b948e9856501c242bc709818b2829035618880b71ec204dc81180eb009e11c408b818b05120c32063c00f095e0c44323865309520c443238653057a03c49cd400f88fe0c4432886470ca60b0c05c80b701663a4c86680d51fe21ddc7b090cb0456003c86b80c7030242bc868834f14e61b5c930945901ea434a1a7c13d2496408a063cf6100aa01d418882c3018e1e1c36b8a73027a0a54811400fa19a02cc05c80b70eee432c11580d51fe23d8402a807508fe0c4416180c7093643448378185001e4ef409b9355204651640d680eb1082434a188c8d7069e435c86a8311219e0e2c0ba90d087170ef405980b9016e1ddc8658f61058623747824311877a02cc05c80b70eee432c7b082c306220e2c782453787f6434a188c0b3002a3d841a790d71d26272409e90232022039c250849f06210ef600a90d507a20f541ec90d328f6433a1a7c015017215942a64149816602e405b877721964354063879b04b611843d592bb1dd203be23f8ad2802b005486880b70172435486c874f1fe2155c86b80ef21a605241e883d9219e0d141d5834e8717081c10590c700a222820a4c0b701721d3c7f880d92196237405b80b921aa1d3c7f88f610076015406c90cb0aae435c1ff82c3018e1e6c37386e925761b6c3888a49085e184c12b81490a6e2b4c1c590cf0b1a0eac2db40efa1aa036486580b701721d3c7f88f6107fe0b0c19f83d501de305437386e325761df4a2c8535077903be05b88dc802b436486880d51fe2036400a88df21a500567b080d92196005486a83ff0586031c077842d0f524b5c454879a81df435405c83d107b23fa48674015a1b6236c03a805b21aa0ffc16180c701723a4c128822d0d221ea43d392d70f0e005420f8187219a42bc7b088df20de00ec86980ef10fa0f441ec812d219e0b049f891cb1081086e025821b1141239e09e902291bf3d8401d90cb21aa0b0c05b808d11bb081c1058201218d236e06c90ca91af03547f848c19142431a45fcf051153081c105888d91ce431a43ec08b02be056a43dc49b20dd21861fe80d1085a1eac95d86db2a411f9e12d88dc8e5b49a419a46e58b6200622c2c5070b091b1e9e588668cef0b4417046118cde0b4443086c885971f4c16545cf8a5a044c45e4449a83e1ac2219d343051251ac16781ab05a64fdc33a896287030b44337801906fe16c4364437f8e5a0062191d15b0fce423a16cd3e5012653d215cd1332256120489842b78d7215b416c82b7057216b490a8019193614a455f8b3317f233b467e884b189d0ae615b82d90572341a182c66718750ade35c856d0a520adc2ac888f0b5e184215bc32305261ae42b688b3064616cc16785af0d5238a41d68727060a19dc09682b686471ae42b685291c5222cc1918299009a045c18283ac86471ae4313828906fe0c8c02883ac86ff4ffc19a43238d7215b431386470ca60ae429486a91c5220d414485b327ca0c3c787880f13da44c481b8f87027a299a16cc6b91c5222cc16c42b98d7238a445982d9057222cc35c856d0a520c8c3578e290c4e0dfc1c0809b1c610e0635c82cf05120cd49348d5c86ff22cc35c856d0a52189c35793cb0eca143c2e0837f0b5e11240c9437f99f6437468042b98c4e1ae44598e2905720b661c7837e85731ae44598e2905722cfc5af8b4912ee2d4a15cc6b90ada14a445986af05be0c8c309855305724fb42e78381052e0b3c710904521de0fec21987ab0db6188c1f4812d006248f4a50876485730b7c2e786b90ada14a445982df064619e435486130aa64fb443d829705b20e0471086c703ce3fec89383ff08661eac3d486db25ae29cc1f4888f05720b5a363c8b30d7215b429483230aa6184c1c08e2127da0a5c33c86a921e63fcc1ff84330f561ea436d92d714e60fa444786c705ad0e067c28f231f863dac065822900b201d41ff84330f4e107c3c38f5d030e40cc7a642b9a0660ae41c090b68d8f40cc15c90b307030e0436390ee8b9f43c489281e71f790b66000906120b63cd481a83ff019a255421987ab0db6514c814855905b10e4e240839314861e3438184da8abf14742af407980f231422e2c18b018907866b38bd4813f027c0f0886d014d07860108033006a2054438409f806a0784682809f0b9e1b940fb81f10c3217da04fc033006a171443e93ff2942) (q (ReplayFast.packedGroup 6 0x474c068839907fa011c0278031000e045c9aa81770dc229cc7f8400787a243440278031002a003ca2c838521a6001c737806d1fe21b6402192d7215e022c070815f237a41ba023c031015d010e0b68019033100c6868808d008e435c86a8015001e0e5c079847f0886060407381750aae4364018859109423d847f881950076010c0af81fb0316434a0c0c0f308fe4354837817d9ec2005477291d301c2492c8574175808e435c86a8397011a005450040f3808e435c86a8397011a0204674408d811a011c1d6408d81e60e3c02390d721aa113c1b683691ec24344046816f8102005453986dd0e06010c26c90d30aae4b3c86c40f3808e435c00a847f16264344079881906d23d840d88ff1008605461e690d281e7003c0ca4081890a40448374047a1aa113c23890cf01e6011c1e88f610102005401f943b0db21bf40e390d081e7435423890cf0102027600a8a0a808f011c23890cf21aa005400784e1141e0f647f8811302c9011e23890cf21aa113c00a847f008e0e3c868833901e63d8401f809d287503ce23890cf07b20232023d0d108e2433c23790d50722011a04ecf6d0db1011e00a800f1d2627e427c841b07b23fc402394d1013902360d88ff080870e6c3cc8a72802b43547b0808d0086005400781950ad2149c86b816511cd02360078043032602342a9804321a20ff400a8f610586034407992f32366482481183d1003a012c09b842d219e41bc3d58339025e4aec23f838481e73a4c00a808d0d7a20ea046c00f032a010e86883fd00b600540078e9302be05dc0b7817b204642bc06f8f610586034409b813d20de435c021819b01e602248678339011a43640ba90cd02a20e1423f81330c7218fc23d84f482a301dc3c492bb24da36aca8c8151044a436c281874f0822434a0bac17b0656248c24e8497009220ec41a40f383064364046c49b0a9502267b080d11d260224a2b90cd1be2086c8634089801e1fd2021c01502ee408c7b0813d21ae05ec0078e930ad61ac402187f5219d010e00a816f215e05dc8118f61027a435c2b290d90ad6154c02190d30a061b52021ce93002a05ec358817702de0f9c14140318032205a00ac01502ea27247b04015811a010c8678ff1019a003c0449011026604bca409023053600c4857816121a2016c7b082c3027a060467490d701e613dc27c85250aca43640c1817d058243349a0801482fb4ebc194817d032503ce0978033003a04cc31f8e0b01e60dea0c0c0892022408c02190cf027a0eac86b40899fe206b4046812d0056031c06690d100b6164481180411ce642bc0b0812d01b600c411890cd030237c4863823b011108c6096802b065211a43b142198482104462c41ad9fe2010c867808d035a08640af9023008211fc86882c32986434c041834524b201441654219801e51ac0c941ad852211fc0468043219e3fc400781ff035a020c869821902be064c19482890f2508667b080cd1d5e1b9c95d90d1058651620ffce93068e0d2449441ad809e4964165408d9fe23d8401d808d02be05d486b89c9074604f481190110b2206b40fdc47f1d2611b486994c321a106b60468043219e3d840ba90d7027a408c0b690af139240442c8867508fe013c07383a302be3fc401d8055219601d474990d12986434c04187d30316110c24f90d929ce060c1e881fb2612436a0c5c0831d2621620bac2c302ea023402190cf0316434c041834500a20924707418b811a057c7f88043219e3d8401d80cd07aa0fec75781710dce184c95d83ab0b6e43442c693e082eb05d4837808d02be3fc402190cf1ec200ec749901101ce013c23f849d092e472c86882c3102a530c8694175811a057c02190cf1ec204dc81184711fe23d8401d83ab21a20b0c0ba83fd0c260dd41e8817082eb0eac7b08ff121a21d0c2db83450b1a1584869408d9fe2003c02190cf1ec200ec7498175071e0eac86b89c9027a408c0ca81932022164402791bd0aa61af422186750f460db4387883521a6081c0464175801e00640c94171819a53840454043808602061cf8f6080873fc41ec8351008605c492c808082e3031c7b0805507b249640ba82071c1a1ba438887c50aa6503c6418333040e383437190cd018e3a4c138818b046208e410c90db0d623a5440d841102e2408c86c90d3053a42ba0c5d0cd019a01d40c54175a4b243340638f6100aa0f640668075001e05d40af88e30dc61ba4388842f0c2609f4112818b8f0e06140c0906f247242ba0bad259219a031c7b0805507b2033403a800f02ea1e9c641818b04fa08940d6418b818e033403a8e930316436c11c81ad8f0e06140c0906f206642ba0c5c81b0bf615a415b41758eaa1f12040d0cd00fe020404190af218e0fbc17188e080873d847f890cb02ea1e0c7b090cb1fe2010c0bac3d90dce1eac3cd8389040e082c44690da8087432c7b0805507b2010c03a92bb02ea408c026818b21a2408c19c83fd070e071c56983650cca113c23f8571022e40443cb816d20de1fdc857817f03f61b2a0c5d02300aa036c07380e920de42bc0bf81fb21a20ce41fe8387038e2b4c1b286650af61b2c3cb87f682eb03ec09b906f21a22b4c23f8153a42e04ca075c12f20dd031e20083ff21b6206c86c40b787b21c1a00ad0c704620052044c07503fe528410390db011208e4962401585c6) (ReplayFast.packedGroup 6 0x434423f848b090a436486b82c30aca001c811803d0012434c868833f0806005486a80d100da1b5c37092610efa1c44a4683bf085e17c497d90da801f41bc00790d480271e349aa91d30dc2028ca01400f87a20024869800f07aa0f4c7f890cf0096250c59a889d02be05ec857801d01a6004a00ec0072046037400490d321a2100c02d807b002a3d84161803d00da022404686d6802708748654009a1aa434400a803b219e3d84a1d86e10e221b5c93086db01a2015402180091fe2004c0d3804720de04bca40801d215e01dc02781830061013e1fe803b219e020c0078dab044a031420890db00f217d411690c708c2432c1e880d6808f004c0218047002a00ec8678f6128761b5c37f84990061011e003902301b6037407540438076433c00a80430dae50ec7b0404388fe00ec07890ce801300240428f6101923d8423f803b219e004c0039023002a434442e86230dae498437f8a99015a215ca01887a8013001c81180090026520483780f721b2001c81180dd0076433c00a90d521a20e441fe849909161c249aa8a988077011c009403181ee4362009c03100264362018c007204600c47f892f507ca433c86a8043215e037c003902321ae005401d4043800e010c0af86f88087435486b80311fe2004c86c840f1fda433c0039023002a48e483780dd103a1bdc930945b21a1004e1d790d51ec203440094009a15e05840044031a1a2435c0039023002a4354004815f02c242bc819906f00861c4c86c85570061010e0039023002a154c01890d902b600cc8e4403187fa061c0214013a1ae434c00390231ec200f402a801521aa0e8c2ab83ff00da538c36b86dd24c21c0c0188013219e290c86840318fa249841ff855721a6001c81180150822434486d8481110e165429f84d909b617d433e853d0682115c20f90a68027435c86a85571ec20e8c1ff8015000e408c01e806d0dc21c44059842c801300248658f61009e014400a82c30f5a081c10588c080130b0c04082071ec2013c0288007204601d406f90af00fe0374837800901b6004c86a80cd00820054007803114e60f441ea86db21a60d1440a92cf0356436486383ff043209fc86d90cd031201e2040cf61002a0b0c3d640759ec24354066800720460104042801521a24d2439a404fa1aa433c47186e70df64aec00a80072046010408180072046037406f906f215e520407790d08027435406680072046010400a804f21ae01d4867839d08b2238c05b86e70026041203ac04f21ae184c86a800720460104868839707fa05c41e883d521a651ec86a90d107fa435c309801521b2155ca718f60809f435400a8f611b52433c023c3ab05860272021c0dd0916150c24c403b9ec250ec36c924d020d001e003803b0086433c03a906f01ce4354023804f1ec2022c3e78ff080eb010c867803b000e003c749807521b2159c86a80471ec2022c0408ff080eb492c857807521ae00541a991d30dba3d8402190cf002a50ec86a4081a51e46540b2404f85d24042021d0d521a201d486b803b002a003c1cb80430f561b6c04090d3009e3fc45398f60809f0f940b24043a1a2010c063807521ae0e5c1fe804f000e154c7b080d1085a0f441be40c7807627b2040c07521ae0e5c95d808128b1010e03a803b001e010c1a2805f21a638bc7f883d501163d82021c44f21a201d486b83970076001c2a98015001e3a4c0638f6100861eac36d878b14e613747f8867902ca0db424a85bc8087034403a90d7072e0ff40038553008610b47f883d102dd031e235844f21a201d486b839707fa001c2a9801508fe13643e1878b24c21eaca2c90d31bfa103c9678fed07a23fc4066842c8117005403a90d7074629cc37087110192001c2a9842d08020fec86d90d3010622fc06390ca808700ec86a800f02ca01d486b80070aa603441d1804280eb001c7b08553002a3a4c868808b21aa0b0c1fe80d100ea433c23880d507a22184216858d0f561b6c5398ff107d6149c73585b881ab01d486780d10076001c2a98015001e38bc1bb8ff1068a29cc86986e107aa5492045d0d121aa3d841fe808b00eb00ec0038553002a011ca1d93890f8900ee01d81771fe1010e1e883e50a6e10b201dcf610076010c867815f000e00540b6818f215e01d48378591202243540ff82c300620f441ea815080eb3d84064805500ea435407980d5011903ce7b080150dae0b0c539408d82fe005437f81a50f0e1bac0a7822506020a6c18690cc8087057c00a8f611b524352018ca730192366a003ce930086433c027803121b2001c0738591202219d414487690ff247442a64007a0de435400390d721a212140be408188fe0202018c00f0062023483780e701e6001c86b90d50aae010c867804f002a3a4c0b681790b224044857828903fe1fb40cd8a3d06fa515c28183e321a5023600390d70906046486a85570a66005404640f3a1aa001c86b85570a66010c867804f006200548de906f090602362528a2e8087003c86a80431ec1011e00783d107b205947f84007a1aa001c023808b8756433a023cf61001e010e0ca801502be05dc02340078062005400390cf00863d84279847f01ea4352023cda91fe1010e86b80310e8a001c867801508fe052486a4007808600c4003874521ad010e01884f3000f00c41ba8f6121aa0054868847f1dca))))) (q (q (q (ReplayFast.packedGroup 6 0x47412a824502560b342f5852b0522088401c9115032d00e62f5852b021600e212ac0bd023a17ac2958289210e236208ec24508860a2405e8e9b0cea01941bc811d08f6043476e8254823b110c14480bd1d36091433a86af023a043412ac859052e123c00c931b0589047605e828908863a6c1bc811c848b0a2405e85a3125902f603284430d520b8405e825d052e11ea05ec4430d520b8405e8297056252ac23d40bd88861aa41448065048a00cc17080350c921a9c33a85ab2696528414b8223222a11ec474895101790916221864904aa09746ee824509be1524170425d8c9219d4170825b05620ad4602425b8b56180c2de42558d52110c9f5847a848b19d46ee854d1f6e02f605e8964847302f41a29464817b0b8492280a680cb0194144932b09c619d433b82d1017a0592032c06509c60a2433a84430d5211cc3fc88f30b6201442ee406589c64a9435692148073110c23d9115012e504c032940f00720fca11ac3ab1341086e9e18e62838b15c4072418d8ce237ba0bfcc711b3901ee16a8171038a086c35b868f0c82293c77f9213046a00641d9897102fe01ec0c79195010608e44ed8ecd0fe21db40c680d5182e2a4c4f283bb181906365a689c51ea22d2203dc6b7046a071477f921300f62d7c58b8b4d16b23b343f487bb138a4b4c5a9407b949e484c4b881c5031a01ec613418d949e484c4b881c504721adc3478a4f242608d40e2821b0c8a3bfc76687f101aa1e043b689710032305c73b8c0d0eba2a7c4f28605097a214a0bfc235038a293c909818d185e2c5c5bb807502fd0636527921312e208d40e282391d9a1fa4392807b031908e6617807b16bd08d69098a4f038a30e44b8807b16d1071652782351ade1adc00c85b30d1e191c14c9213149e0ecc122818f0472191473d8255010624541a894b104ba07146148af314a62f343ce8d2a838b07143f9874b16c234dc57d8bd904b6059a12ecc311a6a2be452d879d17ad095635b8eff24262cba122ca4f1b8a1adc11c8a4f1dfe484c6198a9f14ba048c25e908a84731adc5278eff1b2908d635b8a4f1dfe3654527821b0472373c6e2818f15f6148411a87f10eda3d4452e42399cee1ed43948dcf046b25146ef421b8d6e1a3c32393108237227c6408334814b4f944a6400d9026029408d84b5122e003410d874d046a130c43c8082846b25640d181131265086e2ea8936823715cc349800d10d2039443484b501260bcc08d89111255046e4fb84c31961029653084c31b2d003600682550472145411a84af043602942618d18814b285c5078661048a3b1a006c235095e086c12280a5043608d412a8b1d064e135c25f869d0cf2046c519800d0b79095611a80a50436095458e87ae84ab08e428a8760848b0d4449842398472029455d867d10461fac4a28d7f0986290211ccd7d098628fa11ac899146a02949c584550a262aec76342319aa6145c568421b8436130c4da85170986291210dcadf0a2e360a052ccb3255e4ccc10d84af0462130c6bd85150b3a0292118d333147a14542ce8a12843719e4288897284332bc456f853515d1082e29291151df213ac4b4855083ff07fc8c38f8483ff39741f441fb8a4a149ca73416d846e01da075c2ef0d2e03aa074c0e902da53f20e3c4e309de20da0d6c69705da36020d5c2f5101a18320d2c4430e810666176920083172dc40018b7481a744f42e74027871e13f441b84e7004d032e71080d301963c820c1c659101506062f08a24803b174c00e417f990e2324426404785a2011a0bec6b509da1494347843f106d05ee276817b10fe29a20bdcb3f0a4629bc0bcc4ed227a044c0d1815c82eb4cac35681b482e316cc00c416f85a21f8a0b2c44323961412039d30b00e5058648888d482b714b41b841058a2a0412022c29b012500f601e804482a705fca4b40398bd600e20a8c7fb0b79053e32c885e82931a5430f41078bce20fa082c5d7260d040e28f848681ef01444d540f589e2006204fc09f284503ce6e18c2480e74ffc03940f18f621f2c03c40ef929e39d41e9880881d7177c37940df86da0744979825481b7241c5b440d7846a097206ac97100f5031e3468f7a816f0b44337828905c23af2022c041008a3c6a059c617042902b62b98808814714ac2758113247a23fa04ec28f1219023607f89cc8117022c202840d22f1022e8bb8407230502267698f868107068c0dd850a810320e447b407b8396001a03cc43b05d501dea82859928a21e3a03acc39186617c461b406d8d663bfa02ac5271cd5013e122922a80973e540f39112808f19bc6b08677008e012c02a804f0d91015614481bd0cee485c0239413037607f42db853b032d012e2d8804a809f06f40dd921705120a04a09853b03fa334427989a88097011c30886870fc606f40dd921728260f6c435902b0a99011e33b866f242e1acc2d694d1242a1f8c0238f0f02f20b6a023c1bb0512189c5a182c505920a4420c8435069a160c20a826c808750fc7ca403b92e2001a018c2cf28d605dc396401d8be2098430e401587822922009c8311e25003e32f8304801313249af40078586435400380d11ec1001e00490d3001e4344a2c93550dc2001c8118015266a3d82007c47f001e001c0a9400fa0de434400490d3000e408c00a8f61007a003c161801328b1003e7b0800f20de) (q (ReplayFast.packedGroup 6 0xbf41c781ed1836072c00c8cb50076048410b8d550cda1a34221861528ba3daa0f6c1ed1786369c1c7825f05a202dc1aa8d5483db369c5a98dad071e321c3f9873903da096418040c7818e3e12180c01919690bf6257838f148a4ea426b84d3098235546db8da31b060bae3b8911505a219b40d24121824208361068db682432d4c090844f060233b41ae82fd05d62ba46768a4500d21a3417086991f110c062d9812085fb04845a9835d05d60bf43da87290b1215c42d68dac85fb12bc1ae846314890bae35985ad242a36b460d8571039616243f9873924b607aa106c2e31b46131c106868085c72aec33e820d90461fac091c9451b6504862278db5024636dc5a981210d424ccc55d867d105a07d63bd9200824336d45a98261024636dc2ed81211a42083457482f512961832090c1231b6e04841af81f504233b1c6d9420d9b6a2d4c13081231b6e176c52284cf0d0221bc41683510ef623344b58bc282474a846da8b5304c2176c091820d15d1048e6da8b531b6615cc13081230bb6113c17193330d6a31d41088bc3232a1614011930e85c736cc86e82ed18e90b2e1308183253d083617a949d0ee61832091cd21245e36d42ed812319da2d4c13094af10224ea445841239b6a2d4c1308d2106be233c2d8820c804f32d4103827b1b6a009c2ef82f316a6096419087730246065c1798b5304b2009c19087730fd6177c1658d552666196c16dd2a10de10b2e08981c70a5a11f41a8858b1b4d048e75d8eb90de2065c5419332804f2d4c12c812316a609641688c1b004e36b400e8db2804f29142ef8b530b6233b40348da703da1ccc3f5858b06a2009a091ca450d6a2d4c3b881231b5a19ac2d8868f19da01a406341238b1a1f8c6c18a451836048c099907a85872d4c14d82c31b6e1b9416081cb1b590b0e14d80031b4d0b0616a86e500750af615e840d07fe45fa15ed17d0802460a0b9c40907fe10348bf802308120ffc850914322f64e4c0b98497093a0abc5088654855f0abc71b4173942204cca0c812e82d3072c4f240f58a2e1a5403289a7029603d42998ddb0366196429284eb1df2068c6f480fb0bb6389c72f8cc481eb052c17885170d2a01944d382bd0a96068c07d81731d7e05a444b8d911b321c8c07a42bd8296057c4d38e8b1d120af46ed81971d7e068c6f480fb07b90af60a590c100ca0b3c099850120d90a8e32d8960853b006414482cf0cea10a449741c585e60712147c2730d8e353a141c4cf13dd059e0b3899a85030d44069416782ce261213fc67327620d2c01b4167928a200471e40f58cb23d22067c0f500f5005613685b9002a033c1b58baf032d033e00a836b175e09b46f18317190a373c0678dc4802b0e3c90b8baf0d921904322826d1bc60a6c239847106d20db40b386bb0852393c7948007086600341b08f9121fe401431593ed0029059e13f8167132201c213fc6b90fc9059e0b38d36805700ac0198071247909c66f98477058909b63f186b3242a19bc17083a70512485c026827f0c9e190c41a826d096614bca68426d8cde1acc90a82e104fe15bc90b80fb074e12bc138826c84ff0a2410d841908a109c62d983a7016e186a136c5b319e6336471a8cca84bf00e40b741cd80722e2a067cafb0aa6026c0678d6f197e0a8c340882328d61ec407d8dfb1b59033e2a980a301362f6401c898105e21a5c6a685d51bbd028e0e68093019e244433c80cf04be07342f1820704da208c3f580a2819f097c04981cd019e178c10391e315f619cc13885c1196624da138c289003248f4167947f16264fba12fc5e3040e097c929892b126d09b634084af241a245a12fc1cd022614b41038900814714b4089858b06a224c40518880839b4ccc2f1809304da51ac07d825f05de099c34081cd104618ec3d8890884db4f7412fd3330815033e0af809b05ee178c10389370a2e147414480cf003251ac167947f04be07d48cd425fa666143c04d91e30c6619f441187eb0b160d4469c84ff1b89033e17b85e3126e147428b80cf03ea19f2067c82d0ef6033c3678aaa82cf059c2f0825f04da0bdc50e426d82ce2bc42f0851b1419097e0b38a810bc2148c506416797aa2d7c65e8af704b21b3c3a3816682d305a43e4850884bb40bc83d81371ef5031618580c484ab179c31742458072019426f830f0e3602ec9f282d722623e1c1d1912e8473065c052c11300ca006401c806501490886a0794210e2e219a052c52d265602ec16b911528420c4c052871a821737040e58c2280cb00e4625806500563a941d9832e80cb06ec625810b06d20194221890d1d3e4d6c35782210f8247648d542218376042c1b4890d26b61ab435787d508863a7c7018c4b00ca00e4479866d05ae088413984230c5d0886085836900ca110c70188f30cda16d208ec5e904e61d92032c4e100721904221864d0c9206944a04039888619d4144803916261384085836900ca19244a083cd014e04ac33a92230bfe19d408e412b8cea44b408ec12b0471019601c8c4b051200e408586750886472c27082fd225a04ac421805106d247443e0892d162601942a691150a4a03ec14b86750b5e26cc2d188fb058a3cf471d821f04be195c44a88ef06b6259a085c4e1075902f635d8844807300e403285b8807306f4122825500720a5c1484039851202f433a84432396) (ReplayFast.packedGroup 6 0x4608880390222043c00886b90d02033406541178222043c00886b90d0219f432f8c85039a0332088c00d0d01043e33e865f0cc2043c6ca85af0009043e00985af00221ae433e865f0c6218cc3408cbf1b9e377c64285d505da004c0138b8b00720ba40e8835124be145440440118d02245c06e80390d0219f432f80f709a200442d78bd90146373a07bcdbd01462f2a06ec5c90d01036e41e83b0819b0b3c25780cd0512063c01380db112a267445b8feb1249036e257818f0026037406d86af0486397c1858547122503760ab8e3f0539036e25786750c5e0adc16f82c503221c12066c7671166055c0c882550e0a0cd2065c28928d60b3c47784af031e003433a829d05c214940b240b78506318a054c1670d7d02860b393bc80db059c9a8404f82ce36aa023c167262900f60b39296804b036c9bf8b9104c22c2a002c025000a33ec009800d00da33a2012c03d05a20092009c0051a02001467d803d05a22ccc00c89450e5220a468380130d0200e4265403d807a013490b403d807a16e43398289008e0b8400281a9121e168c32a86df009e00f40028cfb19d2341c4fe806d8cc2240a027c005121e011c144804f03520b8490b810f007a07f42d185b8809f19d4023803d242e013c01c85b9037a168c1708b28809f485c991804785120a6402780190512011c33a82c51e7a0a4401e82e129fe14642dc404f80320a240238675058a3cf401e92170b7216f429d90b102a218946f94047a42e00f414484ff0b7100f60028289003219bc01e829901f6013467d81bb009e0b2416280e71e7a0b8401b88431e0602843b8803903fa497402381170ade16dc70d806d095e38d466740a1851219bc14c8701009f00f417082df03760a2414c804d0cde001400c804f0d561ab48ef86b30d0e0dcc28285b70b4607f413f82d30412152c12587bd0961013e33782890032013c99882c6809f19bc347803d05c20a2414c82bf2022086c2d185b70bd211da01ec66f003200f413d86b30b5a006413d862b051209c201ec00516660064027803d04b2326a01ec019007a19bc14480a126620b22050c005247a006401e883d05c226fc7fb866f05120afc62c80071cae093487a9113033e0284889829b2212549c0b688430672441a050c5b704da1664884404f800a2e6201ec66f0512249c162402b8032326a012c0051a0d006e2ed865904c206aa008c01119f5004e5cc8d010ae60e3464d401181462e62002c011052e006c0158013091202a42c68011003600ac00982d1000a0a6c35586af0b7a184c31085e90c56549c0e4829f0e56032c01282b525021b04a5680a10a7215940b3822b030a037401e828b11a2033409b897908120af2012c167000a004c054802b0d5e1aac00882d10b7a1884a93872b0c560a7c06581c9007a17a4309858d0036013c257829b0b56009432780590452546c27b8565051612b405b81190566080429c88d1031203340f381730fad03364a985ed1f5a3f047bc83d9117502de25682b3280e093a054c01105a216e2027c6450cea546c27b402b800a21c2009c013003700140e1401380220b44002801909f213ec11781968023186c002c011000a19cc01582d105660ad4009864904b652aa009c02b05a216f414b80510ce60a243fc8ebd011e004c00d852b092a1894a9381bf009e231a015c0510ce60a2417087f91d7a224c0159527003600da027c03909f1004600885b68027014402740118b720b4435980b7036a1f8a002c00505a2004433985b88023001416885b900a2001414b82d10512006414d858d00220dec1ba806b137203dc01785eb0d4a17cc2e185bf014e26c42de80a9107a037410e862f0e0a1edc30b4011800a014414b94ad0512006c08882070376050c008884111d20d14a4483d123920484a5d81db002616fc9f981590b2e17dc9a183f9082204d498280cd208104862f5801927ee4c6c111411180a20a240ea81bf059a16048ee85aa8023001400d8051052e0a2400c81bb022252244218855014e0ac441e89bf002216aa088c1430032048415881230c920442091c2d10072229427c91df19a5048654d82892976029c0ed80138b46004a00dc051005a006c0df852b036d00161448019024219cc8ea82c71e7a19cc1708289000a00ac75e412185120484163866f0b7104862dc82890cde1142063ccbd19fe32a2022c4ed00f5009e0638db7008a33b40918381196a16c40638db70246011467685b3062e009c5e18da704be04846aa41238246031c6db80450b6233b2091cb53183636b41618cb5018e36dc0228ced18ea0bec176943d0eb61dd498c85b31b69031e06381231786028c6d341238246198c60d8b8d0c6a031c6d1804519da01946d38d55266604842638cb50d0251ac4288822828706f436f41238cfa208c3f581231b4d031e1718da6808b2d4c0638db705fa1a04416877b071e006465a80450d9e2f0a022c0c7071e006465a804518360a245a98db705fa1a04415870d10521cdc5228069038e2ba4316814305f204640f581c1297616e20e3c0c71b6e011460d8da7041a355401c8b8d01a60d4410840459b4e031c0228db6818f0e3c6d38875196a04846aa80c7106e071c36282eb032d031e5a98a4500d2369c43a8cb503da36d40908d5504c20bf47c880c709da503a0f6c5ad16a6496c6d38b531b5a))) (q (ReplayFast.packedGroup 6 0x44c277807b16261d4200fc02f00be026404980eb004e0db42958b13100602cc72382a7019a19ec41187cb003e17ac1f683af251a364a00fc8031c8e19ec41087bb104a208c6ec8085054e195c013869514f603743788d93003e4b4c0ee40b39626017c2a5802f0132024c075852b010a0334059409980be03ac013836d0a562c4c5738a670366372c6ce84bd1b3a03042e885eb04ee026432c8dda81834b94778405f80be1aac2f581d080bf14ac1b683f5123e192c275805f005e155406080de81d700bc154852b06da044c23d8447086e11f4257802f1626009c2a580cd021a050444180970246372c288817f1b3a37a46ed850117c2323424886590ede03aa091c09329e220ac3c08e691b790436187810c819b03340d9410d85ae0b6489940cd812609ba04cc6950de21f746e5921f16090216091859280fb25146f3402f805e17ac2f2836d162601f41d684eb09de02142a585b50a56233404c8617042a065a04cc0270a5617ac1fa88bd01f606cc107826f0432004428b88230fd61c74748869f02d501f601785eb0bca0254295836d07ea22f403e88b508e901f6086828908ce4fac246402f8a56037c017807d0c164a1c6ee80b9247a012404c8911022623fa03ec02f033e037c1b6852b162601f46ee85b5025e40ac04ec28928fa0b3c0ea91d480fb00bc0c4836d0a560fb406686a70d5606ac03e852b24ee1caa03ec36d00fa027415241ab833e16d2017ca9b25e611140108033005e067c30585e50d4e0ea42da419f962616c40b74189831216cc2d883ce83130624a3581891626067c1e785a703170a2416784fe831306240c5819f8c1616bc0898ff5251d062e0c4836d031617941f786a70b6a10441a58ddc83173854089928e8313037c1b6852b08fa11ec322864b0c9e194c23285e71c2a066a097d011025e111c23d41738c9e094a0b6c5770055059e05284f882cb186c015415786a20d641b5802a82ab001410b415180e6001208ec5070b1503b61ae802a81bf037c0aa40e783960b02018c2730d7617a401840c5818a46144bd40c5837651f40738037018a0b3ca35828905c21f1a062c1bb28fa039c01b82cf0ba2001408e843306ce02440a881cf04e603144ab87a507d9039e1c082cf28d651f42e88005006603b4073811d05c215541358157106216d20abd1f50b46510a0a8c3810b690476219811d11f5053e3d98ac082570e9469989451a79048e14d80ba824316c4002411786be114a087d3e5061e329200bc18f012e17ac00b8e2d08be129c039c097070616a2015c123157e006464d802b021e01cc2d68d0519f6048435a811716660b84358850f06c6006a015c019000a124c00c8005021e20dc08b81210cda139c0958e85141600640918a97021e00ac1b182ad19be196c0a78c3d189a16b42be87fc829f00640918a9702ae053c0a880ff157d055e0878019166600ac1b18ceb192616b467d82cb1a090546091801919361cfc55f414f8246001400c8bed150a2fcc07f87788257192c10987a08247001400c8121022e043c9d98493061e0562090c0050032326c039810f0b5a048467d865916662fe468282610bb652e4627412182460c5c99982030241048e18b81968243043c3628113141620dc099878480e733f4015c0191936048c095800517f200ac68081210b1a045c08783631666072c00e803b1a0a20dc35980a500e633ec8d08cdf029e333a095c01919360bb4627402b957e04ac17a802a825734042bc812106c633ec2ea83428247048467d802b06c607145cc41218b1a00145998bf90396001400c850f022e043c01d883700e61ac4735868b266633c49068ce280e701cc2498158822f2ccc08b810f0d4e1abca688d05003204841308c9a8243045c00c8005092633ec32c85eb0ba200ac6678c4f2352145401341178032326c5cc8d01166633ec2208c4e81df15cc07741118032001405d410f800a1c6a07bc9cf0bb22952072c6950a2e1bc206eca9103163a0c3df40cd86da0fba065d02b18b102de0fc893e816b16cc00240138022208c32b82da80231a04006867d0cbe004405b80b5222a00e431a86570026044c5898afb190a25d4013925f1272377a05ac011016e0ba488a8a1f0072110c34084af016a22dc086812b075102d600880b51626004a05ac011016e445401380130f8214cc06580b50a2e14540898ac881970bbc17b8113154502d600880b7004e00e48d782e906a219f431a86310c66195c40480b51a660ed46ea40b7802200e407b801100721a0426a89d501462962008c10f0026009c06580110d020334267851314ca27dc05b8e30819b00446bb80dd019a19f43198d6901ca490c2cf85eb06de025c2d091bb06a225bc3f588111ad224ec0658ca9002235dc34084af13422d2442a80370c12076447640e5819600446bb8d6919521a0405bc0e505da02da072c5db0cfa18c438540cd819619f43198681019a009c2898ca9176e38c41c68b48819b033407280cb0d0203341798274821f19f432f8b8b0d01039633e86310c661a040728e30819b4e8434040cb81ba0b3c065818f05fd032e33e865f0d022e2c35e80110c6a063c05b8027095e195c06684cf1aee35cc56a85d30fb20bc449c853301963442066ca6514c226d42e987d905e224e42998a1b0197465c8dc40118d02045c00885af0995) (q (ReplayFast.packedGroup 6 0x31fc6b482ed00f204ac3784095800632f2049d13d01a614b408983ab118d017600184af001a483448c40178176009c04a8003185e375463f8d69050e10ec47285af1b9d00560018111071e005404985d10d3a46bc00b8b7301ee0f4400f805d0cc60a1c6ab918f004e33e40a48823104219fc08080fd08761ec4902845b28f20cf40df819d0151024e00a81110006213c0169333082e014e00189e318fd00b691e852d0226007c47e40158222000c0088823005a244400f8983002900b60298011104619e4001884f0026195c99989190de2260ca35947d059e0424a3f81bf27be00b41fb84f524b24fb2029c011105a1dec00985d1235e14bc84380530f221aec1678e7128fe0fdc38c405380061b3c5ea401798fa17645be40158006213c32b91af24a21bc2009cb5f0007000c049801110461fac04d8945104a009c00986571882014a001c0930022208c3f58945002e00542228003133a01c616780708137004c0498011002e000c41187eb0bc20a042c540158126004c2f08017000619e4008803910461fac14485871d2215bc051809b002a16d2051c0170026178400888230fd602bc05185870ade3a441448e970d52143c32a89370ce628e2057c52d1d2e2eba051c0130bc2004441187eb128a161c2b78e911bbe027614482cf013719cc17086548027024c009809d1a79025601e80bc802f005c049403784c22d2200bc01110461fac4a28013002e04d469e4017802212ec41140138126000c2f581110512007c009803713da51ac00b819706ce00cc6848495020e29d4966864109ca0f1472085af1bf24f9c4a440178126004c088801f000600dc4f6946b07c2004441187eb128a209400b8026806f0d9c46640138126004441187eb128a004a00bcaff0a2e379406e8cc08027044400985270006007c04980111046038c00b81bb015e025401b92a10bd6009c04d83ed239237747db8411259a390405b80fb28d6310405185130306297a051c2310145026e01381110022208c3d8800306a2026c00688651ae5004e0018111003e024c0718017002502be088801f000617ac04980e3002e03c48dd8013832e009c999867900060444008882328d609ac06280af002622bc178826681e3000c0de81110022208c3d887eb06a2026c2c4858b001a18ec34e845b1ae5005e1248017059e0882071c01110461fac4a2899c816f003441187b1004e264c6b940af81f61ec44c980a398c22b442868d70813708d445340778a22131c078400381462f7405180770136000c00888230fd6178c0888e910b5e377a051c09b000602760088995104501de04d80030022208c3f589450146176c03b809b0006004441187eb053619e4a35947d059e51fc0df88a11d9a162c003819d035e02dc2da809d015e1cbc9aa80e30bde42c480840e3802220a43688873034e43e2057c01110461fac76688290da21cdc14d81d303ae095c05794ca81472f7c03bc0e30146178c04d80030022208c3f5829b022251f4167838f28fe06fc76689450b0e001c0ce8575046e01dc0eb872f0e2a1804200914281c7028c04d80030022208c41487370fd60a6ca3e8b69059e51fc0df8945190e02bc003819d03ae1cbc38a85f88147026c001801110461fac05189451bc9028e04d80a30d7a000c00888290da22134a658251022251aca3e82cf0512038c45692f31142063c6ae81910f2a1c1471f40e3859e0a24a3f923d0fd9026e0498011105a1dec04d80e316de009419040e38126004441187eb02cd026e04d815102ba024c5b780e3004e05045db415182ba024c008882d0ef605ac3f580a302220e3c0c481510d9e2cfc0c08b488313028c24a884907a2028c2a985e30c2617dc2f983fd067210ac3d592bb1d220e1a0aec15d033e0624013419f829e028a0c4c093002220945b7865700a62ea20bfc52d022624020b5c8230022024a0a8c1110176004441187eb012e32a40c089451941053e0888097a27a025a071c5d50bc62f7204dc09b16de0444071801f029e53e400888230cae0394013414f8222038c00f81510bc2053a0a8c65716de026c008882501c6044400f81511591038e04d801110461fac071816b128a2ac20b5c0e31502026c008882d0ef61b3c53740e381360044416877b104605ac0bf86cf0312291c07141898a422d220bfc09b0c521cec008882316de195c65d86f082d732a42908b910022208c42d8c4482cf2514660415d803e04420a8c8c5004d05062898012826b1784390409789d60472045c357005501b6936806c80b73824201808a807b0b8418b832502b2029c19685f300b6081c0f8822b2512025c63792f50bee0fe42088135007a18640fb40978d52025c4339065052e220a097c4f100f5048e14d80d51bc504760899381116a0572086c5630ad20adc6a740eb804e09bc59840dd8cb21e7a066cc8d1bb6037406f8cc505da033206fc151021d037601380df198a03741768c8c81bf025c00f811302ce221206ecdcb0a2233146bc816301e21dcc190825108bd03366628b6b1bd2176c08e80c183ea1fca059c027160a006400f8d791bb6299c0b18b890f6a1ca403e40af845a08dc0f44099a27e44e428190ba810b070c1d6802a80a30dd402880af0a4e17ac3af405f803e4cca017c12102dd007e00f84ef00f600bc5168a950226065a017c01f152a) (ReplayFast.packedGroup 6 0x18c27280a718de0f3406185af006a00cc0ef894883934bd46f980a682c70434013812b033e045c05d80a3019a058c05b82ed0c6d0436013882f02ea028c039810d06b5053e013882f02ea0b640a780b302d6004c0e48072829f04ac417810f01764ccc0ba82d9022e0bb43fe412b8176053c4178011018a0964051811702ea04ac0e3c513004d04ae0958748834b17840cf4175833e04562ea801680571a3430a85b10be600ac2fb408f93323652032c017022e02b201cc11500ca08e401c4065807201940478019048900e6047819f00ca00e400c83cb150602cc0b38174822b0064032c1150072019491e8ea4822b023c032819f09c2064490681a50d3604520d2c08f09c24834059819f032215c400f80650282009c34a834282eb437400b41158166004418e8072811f19b42718039034a19b4271932b02ea398448586a9011e4cac35484e31cc219b4221806526b100e633a80390886071c08a93eb1069071e33a8039088600149ad8d510d524d620d1c0270a5a028c21d85290a5e02dc0d18695033e028c0b185a4834702bc17680ba825f02e421080a481b7071c8a540818876040a022c55d142900a60148019025e028c00c812f031e067407f8072805301140ce80db0102018407d9115003213ac47b820b1df21914325864f13ba00a42a880170186080470085c702723a82040c0fb0032020429280fb0032222400f88f70346192c2dd41c9829606820e3d1530a0642f20e2c0a50a6a02a2071c5110a2a038a080c38f020100ae1cb802a83870e6401541c1873600aa0dfc39f005506f61d0802a80d301a401541b7899a00aa0dac3a3005506ce260802a835f12e401541ab898a00aa0b9c17310d5062e0c5946a8197508406541a785da31ca0b9c64b02e50586022816080f3144c03c41a18d2e20ca016c02d0031065600282d8821b03fc0ce40db803e0062059c0270a2e01ca058c3590055024605280bb11f201ca031c06300c25052031c0610d7217a46f940618032018400b403181b6018c01885e1002901860cf82730d7617a4058862f0bde01840d0809080c302c4147810d04e6255c35d8195003e16bc1928427037a0edca358289237a0b2403080b2832b0a3c0538541032904360cf85af01620a3c13986bb0bd218bc9f385ef032a125440280a68163353c05883250d7617a413985ef033e0b84358810d04d64ee48ba81a183de1732058c5af1fea073c35d85e904e616bc05880c321d62704358810d032a1ac49dc917503760812058d18504e61aec2f480b1007a17149dc8449048e45d2091c0b70a56028a001c0030245067e0018dda819b000c06640df8006037a059c003016501f6001807c821f000c08740f5800603d20cec00314cd03ce00180f28323000c6f1418980060e4a0c1c0030b35060600188c282d7000c2a7416780060ee20aec003072905460018500829f000c2124149800609da0a2c0031ab105060018bd28257000c9e84117800636c2088c0031121041e00189a68203000c26d40fd800631a207bc0031b1103c60018bfe81d7000c68b40e38006349a06ec0031815036e0018b56818b000c5b540bd80062f2205dc003198902e60018de8816f000c6a140af80063232054c0031b3902960018dca8147000c6bc409b80062fa204ac00311d5024e0018b7480ef000c590407380062c12031c0031679017e0018bbc80bb000c584403180062d1a00bc0031bcd005628d84c9022d004e0018c3a8023000c5f0400d8172036a001c003002a2bdc009800317aa375400b800d088600544278657004e00448d98d3312fa021c1da8111079a40042708297034211e2008c0530062005c009801f0022218a029c517004d00360068110802300444128003109e195c0f086c2801b00340188017002600544be8003109e007c8d78d4d2366009c1e68dd517aa36f469984eb201900c60098052802f004c00a800314f6000c00b8031109e000c5104031802a000c74c40178026000c0f04013802a004c018801110461ec40018d6915ee296471880168063000c0098d69002a2bdc617866314b238c433d88230f62005e5c480268027005400980170006261c0418110802f005c0018dbd15ee2964445800302220194137401780062bdc6de851d1baa195c6b484c70d02208c41587b10ffe1e0400b8d33126a533c61f8a5901fe118c2af885308ba0f4c6ec863b28da172a00bc0031b7a35a4088838f15ee0f4452c84c70d0220ac3c0870d10461ec428e800311162e2407f84630776157c0a283c308ba0ffc0318187087a0d942a287d10efd005600b8003002a00c46ea8dd900ba000c61794a710461f2c0c78dbd0222009c02f8d69003e029469980eb1b25017e0018c2f294e208c2638077113634ca02ec003002e063c008946b1222208c02e80fb18a500c60018c7f00062f541778dd1031e0444001884f00ba4f8c02f9250802f005400980bb002220b43bd8003197a37640cc8c7e802b000c63f8017031e005200bc017002a00c400180111046213c32b811100e6053c60380930de20bb465e4093800624d2018c003004e260c01881e10222007c00181411ad100c600888250006195c8d7814f118a05046854017802a063c05d40158222000c6de8015002e00c4013801110461f2c3d887eb0006213c32b8511037606f402e8093012a)))) (q (q (ReplayFast.packedGroup 6 0x81c6fa872b047a3d0412e8f8d295a3c647c78185045601046d740518016065a01ec00b089a00240078c6b035e4ac49af84f300d23e42007c0092562003c00094f5001200e4a6e80ed001611340d582e11f223e243438375032e00eea6a806a802f000400482e129ea4ac4005858d0b6e1acc00b803929ba4d7c07680691f120dd42f391a1032d005e2c68009002d003e034935e8013002c226800f18d600e4a6e8009000216c4a7b897109d216cc01d84ab017d00ee00085b1256225c427493ec806b0cdc5f7400f88fe003c01a800101f616c42d98971256200ec005844d26be12f4a7b803d09564fb427794dd1cee1ee45f58bef18721dec0cc403d807a012c024c59920d650fa01ec00b281d00d6000935f0b6253dc2d992b1001625c414c828d026217f4a07800704ba079c021400f800216c4a7b80d52561002e0008035005216c44b885b30016003c95894f729ea001c0e5803d29e62db45f78c39008b0304643403d800200a4007800b006a16c4a7b92b112e2001c0e588b929ea15c43b88c6b0d6a13c434786470c82465414c80fb0106537421c8103180100d6000800b001e00a43b886b518d64ac4170935f036601a47c884ed29ba53d40768f8900d646541ba400b801e002a018c1e516c1003e0678000801700a4187800105c2003c01884ed1f0e00d414a800b038644aa01ac0010d063e1c75e9129037e44ba018cf8722620704895400f800200a400782e10ee21ad42a984f10d1e16cc32384a712fe08f413d82990266020c9d986b107ae44c44f681fb0aa244a48958189226500a600086b5242a13c4002400f80021dc4014800f00430a6411983f0801f0004014802103761dc435a947707ae13b427882e1232a06c40288031001d00a600080210d6a27147679195005200c600082951d9e022401d866b0b6205f475881648053000401086b51d9e465414c86530c8e1f6c34784f106ea0114894402180021dc491e813100420fc44e28001220a035c2d68971005100868ff81a9004200a60448006804300044be8771247a04c44e283d709e21d0c00084f102c9005e00280192562257c9af80691f15004e5a6853516b1003e0dc9128800714b4000807b0a4a065a000c013000600e4000800f1505000605780030026045c0cf800101a60d44010801f012e02ec1768027002e060407180ac8043004c0018113227a06ec0a19381007213e40098001000a043c2de400f82aa48f40074013815e004c05b807300520084001802724aa03d2014c013004200c40008117033e19640d2800300520014187809f1d7e0242018c013006200040b5815d033e196405981170d461dec0008145064100c600080ba8043004c0a0800102ce02cc0cf8065016e067c0018157004100a60008194802702bc0148003003e00140098073000205ac0cf8659022a02cc0d0802d8296009a014c0010006007c0ca40218002065a008d20304f1000600180390032007c0cf8001059e2ebc08b8011086205040c88571029202cc1a1401180c200040018011088a16d42bf809c802300041678003175e0064038802700fe025407a8110801f000c00f815b02fd00060018019003e000400b800f005a02cc0cf8659022e06040a486ef23fa00e40548027000600e40e28b31016d003e0018019003e060400b8001033e19640ce803900c206ec007913d02b630b408980d30266050c14980f906a2051c01381c5024e02da007c1170166000c01c80a9016e01cc05280af025e12f4a304001800600e400c8133020e0544041800302c201cc00c801f016e00a48d98011010e000414b8fe28007000c0cf8017001e0044062881f015d003e051819f0006003c05b81350fe21dac28f8183015e1a5c309806302ea473c1788073031e04bc00b8105004d005621d8026801f20bc0078073016602bc178811702ea1bb4394807d033d003e2f58063007a5354198800f049200d401980211d95003e199848e8007031405c80cd00be000c07880de8007000c092800300c651ac07d933300c200546b080bd01ee10e40cf947f001e117200ac0a30006018ca3580fb00c200440548e77033e51fc007c7b50e52321c0c581908007018c0308ff700c60184001947f07ed000e0cf806300c2045c999801902ea25f400a81491aba0a142d78e45101e06440018049001e0f44013935305ce048a00ac06305c200643f785af0007018c030819d033e00c435d8a09000e05d4079800301ba024c00a809a8063018c030805d00ee0bbc01840df8006004a02fc0cd00c602e4030805f003213940c78a191ab9017e05c806300320184051805f053606742d780de80bf004c06680b900be0b8424a405f80c602e4030897d28fa228400b80cd0146067c1be810d00be03f407581f306be43da086c017033e018c014843907be02da066c0a3019a02e2078ca2b00c5037e0cf81910ae2004406280130152072c25b814d134602dc0118494819b196c03182cf003205d408b8013015e0a1c2d7819f004e06442b88e910876003c924401585de0054078406380c602e405180cd00e602ec0ba81170e621dcc32e80c4819b05d406f80cd014602dc05d80af022e0bb4151877b24020312066c0af01be067c0668017018a207c00840df8172018e057812b0bd2053c0028289021a068c0b186b90c0e037c73881c90ada) (q (ReplayFast.packedGroup 6 0x176003827a80b71a340004059800e2e4202bc00717dd014e0038cc280a3001c65e404f800e32fa025c007197100960038024802f001c00b4049800e03640654047800e066a020c007001e21b44e292b11f36459c09d813d21261644821403f807200be0aa800480532d7c0038b270052003c58b865900822cfc0219333005e00fa020c0070cb22c9c0148b59001e2c5c28d85e1007f06b45914029948e00a2018c297000900a6000800716be010401f8b3f000a00a44e28031016220dc436803925622d241ba81b722c100c6000800716ca00fc59f8b5f0bc219642d880491692011c0bc803d134a2da401880ee809300fc5af8b65167e00042d885b3004e00c418d4047800200fc0bd40418002139c5a684ed169210e4257803f167e2d944c78b5e807f001c0008b270052010c01f8b490b62010432d80471646291c18792b105da05643fe93b31805011e0038b270bce17ac5b48b0b0062047a01fc001000e010c5a489c50052001429386b5036e20dc43684e7256218548ca803f0bce517c0129116807f001c01492b110da00fa021c001000a00e400f8836808300042d98128807f00040ac8e6a805f17545b24021836e3e7200dc0070ea1006600394dc802f15644ec400b80a6002c6b4400f80020b44002400b9692001c654800b004e1a5400d400b801e3584000800b05a2009c0038001195230346bb85ad1ade212c63140138002001c336864b0f424bd4251400f8aa600260cb800780020b54002c001003200040098007001e02d400285b1002e002452e8a6513ee296447a8a60802f000400380050b62004c005800f016a37246e38dbd19724b444654009800200240038017016a00bc2648d7680130004003800509d2002489885b12446004c0078020805f000400380050b62004c00b800f001200bc6548d691ade0984766922d063d00be0008007000a16c42748013001e002426491312446008698d93ec8027000400b8007000a02d4144866f00122da40099217138a03ec01084e90b622d24264913124460b2408c8b5f16c23b3409f870d0fe100860008019800e0a2400c92170212001433785b10e3d0066003800f00a1005e0008007007200ba009c00b16b100467d08f7d0c323e6a003c011062a001c00c801700122974010801328ee4202009c019002e001c3348d94800f00fc008801903c6001c00980010b660dfc00489d9011100fe00c801716c1006600085b10025005e00b801390da00240098f86802f000400b837f061e163401f801103c6010200bc0010b1a00440048017003201ec2d980430c1e11a420982b880870064000807b002216340f1800700120c4ca254019802e00442c681e30016006409980410756010c2a580110b1a078c003805921f60c8c20682370b3242148a19137030e034402786db00ce079c72191088083001c004944a802f006400b403f879e00f62d98000803300042d9858d079d005e00080110b1a078c00380090b66512c00b83ab00860024a2580192292450c92c86f5221100662cc914122aa496401f833900960b7200bc00100f60c4a008c001002221b4126823f002e0dfc0998019138a00041bf85b316d226243f0803c8033004411f9227000e09340258049000200449138007002e0dfc372886d047e09342d982690266365461987571bc10046005801100325082009d12b038644ba008c0010b620004004800b0082480c89981332102061c02b8011044a005c35b82c10fbe0cd40af8f87048244d420680130b1e05dc9258ffd21720324036815280270024a248a5c8023000400580110dca5082008c0410026011c008800b01aa023a026c9f704c22992009c04700160104009404780020044061800b0a9a0024899823f244e4444003942106fe04cc8468f9303ce1f844e2401180220106000837f002f002ca1040118186002c2a68047001244cc9138007047e44447c981e7162d0026000800b05f2002435b837f0dca0cd406c800f002e0ebc00880270082011c0268241058243ec02d404d8002002c004837f0dca1adc17c800f002e0ebc19a80d90022009c020805b008e0134160405b9b2a27847788c1e809b43ec31384110c1d011e9458c2680830004005800906fe1adc17c833501b2005c0088027001e04cc372811b0d9a004c073808e807b003c58b40178002002435b82f9066a029c00b801900f613bc005803d0a621ac44ef80d90b661b4a01ec0010012006403d86b705f20cd401e8ded07560fba01ec0010012006403d86b705f2002c00b89df0dca003c1d9833501b20a6414685b304fa0eac11388aa802f0004004801900f613bc00b80e91d460a6200bc027000200241bf800b002e480c35b801900f6003c09982f91c560cd4120823b044a1b9418b82c100b20eac403809900b6036c01f80d1008e013c05083c70db60c64037803d011e072c183403d8f7a0cec8a740178002002435b82f9066a036400b817104f9005e00082f9014e0024372800f0766006403d8249002e0eac11340178002002435b82f9066a0a6410f855a801f0e04000400980020024090800100120a2417c866f058a0004002800b02de13a40d48eeb28264b8c061804d0a9a05ca004c0012562002c226800905c2005ca7b85ad001e31ac0d7803d26be01a47c8868700a2044c72d8a830a5a06ec43b8f2b083a) (ReplayFast.packedGroup 6 0x309c00e8dc6800f00a42b8800f010e0054081800700e2015c2f587e700b1001e0148007003217ac04f40198052003c600801d1a79004600280290ae2003c001802300220064010807d187229943a9813d17be033400dc0270102350200cc017000100460008011002f00f40294013807a2992008c0050052000c01182e5004201f45ef80cd1a82379400a898e800b000c00280211bc1001602780290022004c0028773240100160148dcf000a02843e68d3700b62f646ef881f1909004e02782ed190900460148dcf000a013c0508a5d004604f400382f317b203340138ddf057634da003c0270d2a144c1654005800202840278dcf005202a457d8521007a37842ed92011dee1dca001c021002e004c0028553001e006c01480031efa001c00d8017002200ba00bc0050aa6003c0234013800a154c05b4011800a154c0078efd009200040028553001e006c03c80031efa00f40008011138a01e40028553001e006c001815900be010ca41803b00c2098452d4011800201e40028553001e006c0018efd0992012401e80371ef90016000805f007a001400780af017202dc0f18001000a00f4014800f00be01e40528f630022042a002c02d006a005c00f8025000a003c00d84af002601e40398f430062031479280d11e8a116400c4005800200b401a801f002e0094007801b095e004c039805f017a0014019844b11e500960008079007a003c03f8547005600e40128f3e807348f4096402b817e003200bc001007a003c02e8e430166005c05f8001007a005c007801b095e004c05a8086803f000402f803f0056000401e82510052003c01c8093003e0252015c001007e006c09c8119007a00a400784af00be01dc0188f2703fe0a84015403f823201e400d802f895e00ba01ac001005a11fc00d81010f861bfc01a403b8052003c0b48f631c86001c7af4035800200a4039800f00be019c0488159006a3d0ca4182691ec500d6007809100ce11fc08c80e11eaa01cc00d84af108e12a2016c00f0036019c0168091147604cc7a184851f3100b60078067003612bc0168119005e006425b80a2805f00c4451402d801e019c00d802f096e028c016402f801e019c03580191e8500b60998f42803f176c00f4021807a000200fd30f1d21006e01d80290002003c02f89710002006c02f804f1ed6006c007803e8037000401e801b00f23e7200dc00f000200a402f8039012609847c2808919023f147b585f1039630da000c01b0c2600042db401b805e003c00d806d003e00a401c802100c9007e031806d005a003c0568091006a06dc034808b0192007c04d80ab01fe00ec79a401f80aa020a00dc001005e003c00d801f01260564020804d0106029a020c00f0036007c0498a5d005b0214014401f801e010400f802900720214532401f8052003c00f80ed00f6179c017800f02b2032c04289ef136a27940168c76810b00bc010401f805e003c04a801e80f7024403481b700f6023c0e3808d0136033402ac03b0c290106017800f003201f40ac85e70196002a00dc01b008200a40078019010a026402a809d01a617844134041801e032402080ad012200d403481b7011700ec7d44041819200bc014808b01da3e5c01d9161036a0102045c02f003f00ec00f8a58803700a40078093005e006c0638069018203244698f968037003c049802f0192006c7cb806914b9006e04580ce8007000c00d40bf817e030a020c003008100d6001803481a7000c0b640bb800602ea068c0030e4d02ae00180aa819f000c132401980060062066c0bf29a9032e05f91a08193000c1ba406d800601b2026c0030099031e0018a228183000c6b140a7800635b2050c0031add02760018d108133000c6064097800635ca042c0031ad101f60018d7680ab000c631400d8bd6015404e80990e9e0034050407b9092262ca064079801e019a03bc00f12e100de001806d006e35da005c003001501ae007813280b71f2c3d88079004d00fe0e580568073322c0294003807e00ec00180c0804301a40db803b1f39007e03480208037024400c84c90149000e0018009014e007c08e40038006007c01c807b12da025c00d4005855e0012021c077000900ee02d80048003017c01f80050002017c02d8375010900be007886c80030004002804300be016c01d800f005e002404e8099031a02c43a7805f1bba01ac1f7403b800a010c02f80c100fa00ea000c00100090316149800481872334a5594d48183001402d8084808f48a4023400b80162b5205fc07d000902f6007812c809b002c5674041801e0104436804d22be3e9c0348090809b003c033803522ce06f47cd4035803203b404a4007800e0132015c007006900060158000801b001c00640bb800e031a05cc0072841015602a8000816f001ca0740b5800e08f2059c007094d02c61e48000815f001c2fe40ad800e4ac2054c0071471029e0039412814b001c22640a3800e31aa050c0070325027e0038b6e813b001c447409b800e098a04cc0070ab1025600394f48127001ca7b4091800e4d7a047c00729e5022600384aa810f4ecc0004083a64e000203fca2d000101f6344800080f71ad400040778d0a0002039c66d000101c60038ca280df001c55a406d800e32a2033c007061d019600389f480c7001c4fb4061800e27ca02fc5b10001))) (q (q (ReplayFast.packedGroup 3 0x3456482f50c1a009c0728772802b002c2b880150205007e00580290ae2003c031805700de1f9c07f8059003e1324025800d004e0204038401f8052018c00780570fce0164037800b123a01c4008c0b10011001e0028029001e000c0118011003e001c012806d00ae199c0e587e700b2033403880bb0a3e246c39e87cd026e1fc43ac876d0c7a0aaa012c02904c2009401582f3008900ae014800f16ee069c5c140258c2600a400780cd004a026460087cd102201d430440258052098400e81a71911007e014800f00c600664f2801d14c1001e011813d000e00a4007806d0132007404b40078052003c26480070096) (ReplayFast.packedGroup 2 0x38d40088d40802b000401480150ea600f45ef40158002003c01e8c388013001c0028029001e000c011801f04c2002400a82e516ed005601487530055002600280290006008c003801f001e006401482610bb6002c32c80150012009439e835f0fe24ce40134015805209842ed8659000604f400a8009004b)) (q (ReplayFast.packedGroup 1 0x376400e8dd4800700040048017000200240098009000a001c00080150ae2000c01e8b028007002c001802301fe008400884c91b92003400d40118016) (ReplayFast.packedGroup 0 0x100be000400280030052003c6178051007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41592 : (runProg 6 (evenMask 217) (s41592,get4 s41592 0) p41592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h63 h64 h68 h76 h79 h80 h82 h84 h90 h93 h94 h99 h104 h109 h114 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s41592 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R Z6995 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4842 u76 76),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2851 u63 63),(R Z5960 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4082,(R Z7248 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1233 u84 84),(R (R Z4936 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2194,(R (R Z5577 u93 93) u117 117),Z2194,Z2194⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6268 u99 99),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z455,Z4486,(R Z7649 u28 28),Z455⟩,⟨Z1564,Z5054,Z1564,Z1564⟩,⟨Z2308,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2308,Z2308⟩,⟨Z3424,(R Z6644 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R Z4686 u114 114),(R Z7827 u99 99),(R u7 Z719 7)⟩,⟨Z1773,(R Z5233 u93 93),Z1773,Z1773⟩,⟨(R u121 Z2548 121),(R Z5794 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R (R Z6832 u68 68) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3858,Z7052,(R u65 Z23 65)⟩,⟨(R u82 Z1121 82),(R (R Z4862 u76 76) u114 114),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2044,(R Z5490 u117 117),Z2044,Z2044⟩,⟨(R u116 Z2905 116),(R Z6028 u68 68),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z298,(R (R Z4166 u84 84) u114 114),(R (R Z7273 u99 99) u104 104),Z298⟩,⟨Z1358,(R Z4977 u93 93),Z1358,Z1358⟩,⟨Z2234,(R Z5604 u117 117),Z2234,Z2234⟩,⟨(R u62 Z3193 62),Z6440,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z500,Z4546,(R Z7714 u99 99),Z500⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5113 u84 84) u93 93),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2367 62),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3456,(R (R Z6726 u68 68) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4726 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1833,Z5263,Z1833,Z1833⟩,⟨(R u116 Z2640 116),(R Z5821 u109 109),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3674,(R Z6855 u68 68),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R Z7138 u99 99),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R (R Z5517 u93 93) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2954 121),Z6104,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4330,(R Z7359 u28 28),(R u71 Z329 71)⟩,⟨Z1386,(R Z5006 u114 114),Z1386,Z1386⟩,⟨Z2251,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2251,Z2251⟩,⟨Z3318,Z6504,Z3318,Z3318⟩⟩,⟨⟨(R Z570 u28 28),(R Z4598 u114 114),(R Z7747 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1674 1),(R Z5148 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2425 u63 63),(R (R Z5751 u63 63) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3522,(R (R Z6754 u28 28) u68 68),Z3522,Z3522⟩⟩,⟨⟨Z917,(R (R (R Z4764 u76 76) u84 84) u117 117),Z917,Z917⟩,⟨Z1895,(R (R Z5288 u109 109) u117 117),Z1895,Z1895⟩,⟨Z2729,Z5844,Z2729,Z2729⟩,⟨Z3722,(R (R Z6877 u68 68) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z153,(R Z4012 u76 76),Z7167,Z153⟩,⟨Z1200,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z1200,Z1200⟩,⟨Z2161,(R (R Z5547 u93 93) u117 117),Z2161,Z2161⟩,⟨(R u57 Z3021 57),Z6188,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4380 u93 93),Z7604,(R u1 Z398 1)⟩,⟨Z1459,(R Z5029 u109 109),Z1459,Z1459⟩,⟨Z2270,Z5673,Z2270,Z2270⟩,⟨Z3359,(R Z6568 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z657,(R Z4640 u109 109),Z7772,Z657⟩,⟨Z1732,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1732,Z1732⟩,⟨Z2481,(R (R Z5773 u63 63) u127 127),Z2481,Z2481⟩,⟨Z3591,(R (R Z6808 u28 28) u68 68),Z3591,Z3591⟩⟩,⟨⟨(R Z967 u84 84),(R Z4808 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,(R (R Z5312 u63 63) u127 127),Z1955,Z1955⟩,⟨(R u62 Z2789 62),(R (R Z5867 u63 63) u127 127),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3761,Z6900,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R Z7000 u28 28),(R u1 Z9 1)⟩,⟨Z1078,(R Z4847 u76 76),Z1078,Z1078⟩,⟨(R u7 Z1995 7),(R Z5469 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5980 u68 68),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z268,(R Z4100 u114 114),(R (R Z7252 u28 28) u104 104),Z268⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4956,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2206,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z2206,Z2206⟩,⟨(R u116 Z3115 116),Z6281,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4500 u117 117),(R (R Z7690 u28 28) u99 99),(R u90 Z472 90)⟩,⟨(R Z1579 u63 63),(R Z5071 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2318,Z5708,Z2318,Z2318⟩,⟨Z3430,Z6672,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),Z4698,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1789,Z5240,Z1789,Z1789⟩,⟨(R (R Z2584 u18 18) u52 52),Z5800,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3644,(R (R Z6840 u28 28) u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,Z7103,(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),(R Z4866 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2050,(R Z5494 u114 114),Z2050,Z2050⟩,⟨Z2913,Z6036,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z311 7),(R Z4184 u84 84),(R Z7283 u104 104),(R u7 Z311 7)⟩,⟨(R Z1364 u28 28),Z4982,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2239 u99 99),(R (R Z5616 u63 63) u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3198 126),Z6460,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z519,(R Z4560 u109 109),(R Z7733 u28 28),Z519⟩,⟨(R u80 Z1640 80),(R Z5127 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2390 126),(R (R Z5737 u63 63) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,(R Z6737 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4736 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1844 u52 52),(R (R Z5267 u63 63) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2648 116),(R (R Z5828 u109 109) u117 117),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3690,(R Z6859 u68 68),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3927,Z7146,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u71 Z1172 71),(R Z4884 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),(R Z5522 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2958 121),Z6128,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4340 u109 109),Z7577,(R u7 Z335 7)⟩,⟨Z1391,(R (R Z5011 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2255,(R Z5655 u109 109),Z2255,Z2255⟩,⟨Z3322,Z6520,Z3322,Z3322⟩⟩,⟨⟨Z606,Z4604,(R (R Z7753 u28 28) u99 99),Z606⟩,⟨(R u65 Z1695 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5757 u117 117),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3531,(R Z6758 u68 68),Z3531,Z3531⟩⟩,⟨⟨Z924,(R Z4773 u76 76),Z924,Z924⟩,⟨(R Z1920 u117 117),Z5296,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2738,(R (R Z5851 u63 63) u127 127),Z2738,Z2738⟩,⟨Z3733,Z6885,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4026 u76 76) u114 114),(R Z7178 u28 28),Z161⟩,⟨Z1207,(R Z4910 u84 84),Z1207,Z1207⟩,⟨Z2167,(R Z5557 u93 93),Z2167,Z2167⟩,⟨(R u57 Z3034 57),(R Z6208 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4408 u93 93) u117 117),(R (R Z7613 u99 99) u104 104),(R u65 Z418 65)⟩,⟨Z1470,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1470,Z1470⟩,⟨Z2276,(R (R Z5679 u63 63) u127 127),Z2276,Z2276⟩,⟨Z3380,(R Z6584 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z675 u16 16),(R Z4650 u114 114),Z7793,(R Z675 u16 16)⟩,⟨Z1740,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1740,Z1740⟩,⟨(R u80 Z2493 80),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3608,(R (R Z6813 u68 68) u104 104),Z3608,Z3608⟩⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z4816 u76 76) u93 93),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1968,(R Z5429 u93 93),Z1968,Z1968⟩,⟨(R u126 Z2813 126),(R (R Z5872 u63 63) u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3775,(R Z6912 u104 104),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,Z7041,(R u1 Z15 1)⟩,⟨(R Z1098 u18 18),(R (R Z4851 u76 76) u109 109),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u71 Z2019 71),Z5474,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5996 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z289,Z4116,(R Z7258 u99 99),Z289⟩,⟨(R u121 Z1277 121),(R Z4960 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z5589,Z2212,Z2212⟩,⟨Z3124,Z6408,Z3124,Z3124⟩⟩,⟨⟨Z484,Z4514,(R Z7694 u28 28),Z484⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5092 u84 84),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u62 Z2351 62),(R (R Z5716 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3441,Z6700,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4708 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1819,(R (R Z5246 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2626,(R Z5805 u114 114),Z2626,Z2626⟩,⟨Z3651,(R (R Z6844 u28 28) u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7121 u99 99),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R (R Z4870 u76 76) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2054,Z5500,Z2054,Z2054⟩,⟨(R u57 Z2938 57),Z6060,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4200 u93 93),(R Z7325 u99 99),(R u7 Z317 7)⟩,⟨Z1372,(R Z4987 u117 117),Z1372,Z1372⟩,⟨Z2243,(R (R Z5624 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6476 u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4570,(R Z7737 u28 28),(R Z543 u76 76)⟩,⟨(R u80 Z1651 80),(R (R Z5132 u84 84) u114 114),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2396 u109 109),(R Z5741 u114 114),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3508,(R (R Z6741 u68 68) u99 99),Z3508,Z3508⟩⟩,⟨⟨(R u65 Z849 65),(R Z4744 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,(R Z5271 u114 114),Z1874,Z1874⟩,⟨(R u116 Z2700 116),(R (R Z5833 u109 109) u117 117),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3708,(R (R (R Z6864 u68 68) u99 99) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z3976 u76 76),(R Z7154 u99 99),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1182,(R (R (R Z4888 u63 63) u76 76) u127 127),Z1182,Z1182⟩,⟨Z2141,(R (R Z5534 u93 93) u109 109),Z2141,Z2141⟩,⟨(R u121 Z2962 121),Z6148,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4348 u114 114),(R (R Z7590 u28 28) u99 99),(R u7 Z341 7)⟩,⟨(R u90 Z1424 90),(R Z5017 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2259,Z5663,Z2259,Z2259⟩,⟨Z3335,(R Z6540 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z621,Z4610,(R (R Z7759 u28 28) u104 104),Z621⟩,⟨Z1712,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z5762 u109 109) u114 114),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3547,(R Z6763 u68 68),Z3547,Z3547⟩⟩,⟨⟨Z940,(R Z4781 u76 76),Z940,Z940⟩,⟨Z1924,(R Z5300 u114 114),Z1924,Z1924⟩,⟨Z2772,(R (R Z5857 u114 114) u117 117),Z2772,Z2772⟩,⟨Z3750,(R Z6891 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4034 u76 76) u117 117),Z7218,Z166⟩,⟨Z1222,Z4922,Z1222,Z1222⟩,⟨Z2177,(R (R Z5563 u93 93) u109 109),Z2177,Z2177⟩,⟨(R u121 Z3058 121),Z6232,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4434,(R Z7623 u104 104),(R u65 Z427 65)⟩,⟨(R u62 Z1510 62),(R (R Z5041 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2285,(R (R Z5692 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3386,(R Z6604 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z682 80),Z4666,(R Z7808 u104 104),(R u80 Z682 80)⟩,⟨Z1753,(R Z5216 u114 114),Z1753,Z1753⟩,⟨(R u57 Z2509 57),(R Z5783 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R Z6821 u68 68),Z3614,Z3614⟩⟩,⟨⟨Z1027,(R Z4826 u76 76),Z1027,Z1027⟩,⟨(R Z1973 u104 104),Z5443,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2826,Z5910,Z2826,Z2826⟩,⟨Z3782,(R Z6961 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R Z7046 u99 99),(R u65 Z19 65)⟩,⟨Z1106,(R Z4856 u76 76),Z1106,Z1106⟩,⟨Z2038,(R (R Z5482 u109 109) u114 114),Z2038,Z2038⟩,⟨Z2888,(R Z6008 u68 68),Z2888,Z2888⟩⟩,⟨⟨Z294,(R Z4142 u84 84),(R Z7265 u99 99),Z294⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4968 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2221,Z5595,Z2221,Z2221⟩,⟨(R u62 Z3181 62),(R Z6424 u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z493,Z4534,(R Z7705 u99 99),Z493⟩,⟨Z1608,(R (R Z5103 u84 84) u93 93),Z1608,Z1608⟩,⟨(R u62 Z2360 62),(R (R Z5724 u63 63) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3449,(R (R Z6721 u28 28) u68 68),Z3449,Z3449⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1825,(R (R Z5257 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2632,Z5814,Z2632,Z2632⟩,⟨Z3663,(R (R Z6849 u68 68) u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R (R Z7130 u28 28) u99 99),Z35⟩,⟨(R u7 Z1149 7),(R Z4874 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R (R Z5507 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2943 57),Z6080,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4316 u93 93),(R Z7353 u28 28),(R u71 Z322 71)⟩,⟨Z1377,Z4992,Z1377,Z1377⟩,⟨Z2247,(R (R Z5637 u63 63) u127 127),Z2247,Z2247⟩,⟨(R u126 Z3304 126),(R Z6493 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z550,(R (R Z4586 u63 63) u127 127),(R Z7742 u28 28),Z550⟩,⟨(R u1 Z1663 1),(R (R Z5142 u84 84) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,(R Z5747 u117 117),Z2412,Z2412⟩,⟨Z3515,(R Z6747 u68 68),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z5278,Z1885,Z1885⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R (R Z5839 u114 114) u117 117),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,⟨Z3715,(R (R Z6869 u68 68) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4002 u76 76),Z7159,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1193,(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127),Z1193,Z1193⟩,⟨Z2151,(R (R (R Z5541 u63 63) u93 93) u127 127),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6160,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4358,(R Z7594 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1449,(R Z5023 u114 114),Z1449,Z1449⟩,⟨Z2264,Z5667,Z2264,Z2264⟩,⟨Z3352,(R (R Z6551 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z4620 u63 63) u127 127),(R Z7765 u28 28),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1724,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1724,Z1724⟩,⟨(R Z2475 u64 64),Z5769,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3574,(R (R Z6772 u68 68) u99 99),Z3574,Z3574⟩⟩,⟨⟨Z958,(R Z4802 u76 76),Z958,Z958⟩,⟨Z1937,(R (R Z5306 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u62 Z2781 62),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3757,Z6895,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4048 u63 63) u76 76) u127 127),Z7234,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),Z4930,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2186 u122 122),(R (R Z5568 u93 93) u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3071,Z6252,Z3071,Z3071⟩⟩,⟨⟨Z436,Z4472,(R (R Z7645 u28 28) u99 99),Z436⟩,⟨Z1553,Z5048,Z1553,Z1553⟩,⟨(R Z2293 u76 76),(R Z5696 u114 114),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3413,Z6628,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z691 80),(R Z4674 u114 114),(R Z7822 u99 99),(R u80 Z691 80)⟩,⟨(R Z1761 u114 114),(R Z5222 u93 93),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u57 Z2518 57),(R (R Z5788 u63 63) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,(R Z6828 u68 68),Z3618,Z3618⟩⟩,⟨⟨Z1046,(R Z4838 u76 76),Z1046,Z1046⟩,⟨Z1977,(R (R Z5453 u63 63) u127 127),Z1977,Z1977⟩,⟨(R Z2847 u63 63),Z5942,(R Z2847 u63 63),(R Z2847 u63 63)⟩,⟨Z3787,(R Z6987 u104 104),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R (R Z6996 u28 28) u104 104),(R u1 Z5 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4843 u76 76) u114 114),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5464,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,(R Z5963 u68 68),Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4086,(R Z7249 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1234 u84 84),(R Z4952 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2196,(R Z5578 u93 93),Z2196,Z2196⟩,⟨(R u116 Z3105 116),Z6272,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4490 u114 114),(R Z7651 u28 28),(R Z461 u26 26)⟩,⟨Z1574,(R (R Z5055 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2310,Z5705,Z2310,Z2310⟩,⟨Z3425,(R Z6652 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4690 u63 63) u114 114) u127 127),(R Z7831 u99 99),(R u7 Z720 7)⟩,⟨Z1779,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1779,Z1779⟩,⟨(R (R Z2556 u114 114) u117 117),(R (R (R Z5795 u63 63) u109 109) u127 127),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3635,(R (R Z6834 u68 68) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3859,(R Z7097 u28 28),(R u65 Z24 65)⟩,⟨(R Z1126 u94 94),(R Z4863 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2045,Z5491,Z2045,Z2045⟩,⟨Z2908,Z6029,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z304 7),(R Z4170 u84 84),(R Z7274 u99 99),(R u7 Z304 7)⟩,⟨Z1359,(R (R (R Z4978 u63 63) u93 93) u127 127),Z1359,Z1359⟩,⟨(R Z2236 u99 99),(R (R Z5607 u63 63) u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R u62 Z3194 62) u64 64),Z6448,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z503,(R (R Z4550 u63 63) u127 127),Z7719,Z503⟩,⟨Z1637,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z1637,Z1637⟩,⟨(R u62 Z2368 62),(R Z5732 u114 114),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,(R Z6727 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4728 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1836,(R Z5264 u117 117),Z1836,Z1836⟩,⟨(R u116 Z2643 116),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3675,(R (R Z6856 u68 68) u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3895 u76 76),(R Z7140 u104 104),(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),(R (R Z4881 u76 76) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R Z5519 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2955 121),Z6108,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4332,Z7367,(R u71 Z332 71)⟩,⟨Z1388,Z5007,Z1388,Z1388⟩,⟨Z2252,(R (R Z5651 u63 63) u127 127),Z2252,Z2252⟩,⟨Z3319,(R Z6508 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4600 u114 114),(R (R (R Z7749 u28 28) u99 99) u104 104),(R (R Z571 u16 16) u28 28)⟩,⟨(R u1 Z1675 1),(R (R Z5151 u84 84) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2426 u63 63),(R (R Z5752 u63 63) u127 127),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3524,(R Z6755 u68 68),Z3524,Z3524⟩⟩,⟨⟨Z919,(R (R Z4765 u76 76) u84 84),Z919,Z919⟩,⟨Z1897,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1897,Z1897⟩,⟨Z2731,Z5845,Z2731,Z2731⟩,⟨Z3725,(R Z6878 u68 68),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z155,(R Z4014 u76 76),Z7169,Z155⟩,⟨Z1203,(R Z4901 u76 76),Z1203,Z1203⟩,⟨Z2162,(R (R (R Z5550 u63 63) u93 93) u127 127),Z2162,Z2162⟩,⟨(R u57 Z3022 57),Z6192,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4390 u93 93) u109 109),(R Z7605 u99 99),(R u1 Z401 1)⟩,⟨Z1461,(R (R Z5030 u109 109) u114 114),Z1461,Z1461⟩,⟨Z2271,(R Z5674 u114 114),Z2271,Z2271⟩,⟨Z3372,Z6572,Z3372,Z3372⟩⟩,⟨⟨Z659,(R Z4642 u109 109),(R (R Z7777 u99 99) u104 104),Z659⟩,⟨Z1734,(R (R Z5187 u84 84) u117 117),Z1734,Z1734⟩,⟨(R u80 Z2484 80),(R Z5774 u114 114),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3593,(R Z6809 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R Z968 u84 84),(R Z4811 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1956,(R Z5418 u93 93),Z1956,Z1956⟩,⟨(R u62 Z2790 62),(R (R Z5868 u63 63) u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3762,(R Z6907 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,Z7005,(R u1 Z12 1)⟩,⟨Z1079,(R (R (R Z4848 u63 63) u76 76) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5471,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2874 u117 117),(R Z5984 u68 68),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z269,Z4102,(R Z7253 u28 28),Z269⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4957,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2207,(R (R (R Z5585 u63 63) u93 93) u127 127),Z2207,Z2207⟩,⟨Z3116,Z6284,Z3116,Z3116⟩⟩,⟨⟨Z473,Z4502,(R Z7691 u28 28),Z473⟩,⟨Z1584,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1584,Z1584⟩,⟨Z2319,(R Z5711 u114 114),Z2319,Z2319⟩,⟨Z3434,(R Z6676 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u80 Z798 80),Z4702,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1790,(R Z5241 u114 114),Z1790,Z1790⟩,⟨(R (R Z2586 u18 18) u52 52),(R (R Z5801 u63 63) u127 127),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3645,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7108 u28 28),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2051,(R (R Z5495 u114 114) u117 117),Z2051,Z2051⟩,⟨(R u116 Z2917 116),Z6040,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7284 u104 104),(R u7 Z314 7)⟩,⟨(R Z1365 u28 28),(R Z4983 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2240 u99 99),(R Z5617 u109 109),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3201 126),Z6464,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z535,Z4562,(R (R Z7734 u28 28) u99 99),Z535⟩,⟨(R u80 Z1642 80),(R Z5128 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u126 Z2391 126),(R Z5738 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,(R (R Z6738 u28 28) u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4737 u76 76) u93 93),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u116 Z1858 116),Z5268,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2665 u99 99),(R Z5829 u109 109),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3691,(R Z6860 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3939,(R Z7147 u104 104),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),(R (R Z4885 u76 76) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R (R Z5524 u93 93) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2959 121),(R Z6132 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4342,(R Z7578 u28 28),(R u7 Z337 7)⟩,⟨Z1392,(R Z5013 u109 109),Z1392,Z1392⟩,⟨Z2256,Z5658,Z2256,Z2256⟩,⟨Z3326,Z6524,Z3326,Z3326⟩⟩,⟨⟨Z609,(R Z4606 u117 117),(R (R Z7754 u28 28) u104 104),Z609⟩,⟨(R u65 Z1703 65),(R Z5163 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5759,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3534,(R (R Z6759 u68 68) u104 104),Z3534,Z3534⟩⟩,⟨⟨Z926,(R Z4774 u76 76),Z926,Z926⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5297 u63 63) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2740,(R (R Z5852 u63 63) u127 127),Z2740,Z2740⟩,⟨Z3735,Z6888,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4028 u76 76) u114 114),Z7179,Z162⟩,⟨Z1210,(R (R Z4913 u84 84) u109 109),Z1210,Z1210⟩,⟨Z2171,(R (R (R Z5558 u63 63) u93 93) u127 127),Z2171,Z2171⟩,⟨(R u121 Z3046 121),Z6212,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4416 u93 93),(R Z7614 u99 99),(R u65 Z421 65)⟩,⟨Z1472,(R Z5036 u114 114),Z1472,Z1472⟩,⟨Z2279,(R Z5682 u109 109),Z2279,Z2279⟩,⟨Z3382,Z6588,Z3382,Z3382⟩⟩,⟨⟨(R Z678 u16 16),Z4654,(R (R Z7798 u99 99) u104 104),(R Z678 u16 16)⟩,⟨Z1743,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1743,Z1743⟩,⟨(R u80 Z2499 80),(R Z5779 u117 117),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3610,(R Z6814 u68 68),Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z4819 u76 76) u93 93),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1969,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1969,Z1969⟩,⟨(R u126 Z2818 126),Z5890,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3776,Z6920,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,Z7042,(R u1 Z16 1)⟩,⟨(R Z1102 u18 18),(R Z4852 u76 76),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u71 Z2023 71),(R Z5475 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2878,(R Z6000 u68 68),Z2878,Z2878⟩⟩,⟨⟨Z291,(R (R Z4118 u63 63) u127 127),(R Z7260 u104 104),Z291⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z4965 u63 63) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2213,(R Z5590 u109 109),Z2213,Z2213⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u90 Z485 90),Z4518,(R Z7696 u28 28),(R u90 Z485 90)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5093 u84 84),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u62 Z2354 62),Z5718,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,Z6708,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z4710 u117 117),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1820,Z5247,Z1820,Z1820⟩,⟨Z2629,(R (R (R Z5806 u63 63) u114 114) u127 127),Z2629,Z2629⟩,⟨Z3654,(R (R Z6845 u28 28) u68 68),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R Z7123 u104 104),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R Z4871 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2055,(R (R Z5502 u63 63) u127 127),Z2055,Z2055⟩,⟨(R u57 Z2939 57),(R Z6064 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4218,Z7328,(R u71 Z318 71)⟩,⟨Z1373,Z4989,Z1373,Z1373⟩,⟨Z2244,(R Z5625 u109 109),Z2244,Z2244⟩,⟨(R u126 Z3301 126),Z6480,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4576 u117 117),(R Z7738 u28 28),(R (R Z544 u76 76) u79 79)⟩,⟨(R u80 Z1652 80),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2401,(R (R (R Z5742 u63 63) u114 114) u127 127),Z2401,Z2401⟩,⟨Z3509,(R (R Z6743 u68 68) u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z851 65),(R Z4749 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,(R Z5273 u117 117),Z1876,Z1876⟩,⟨(R u116 Z2709 116),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3710,(R (R Z6865 u68 68) u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3978 u76 76) u84 84),(R Z7155 u99 99),Z88⟩,⟨Z1183,(R (R Z4889 u76 76) u114 114),Z1183,Z1183⟩,⟨Z2145,(R (R Z5536 u93 93) u114 114),Z2145,Z2145⟩,⟨(R u121 Z2963 121),(R Z6149 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4350,(R Z7591 u28 28),(R u7 Z344 7)⟩,⟨Z1427,Z5019,Z1427,Z1427⟩,⟨Z2260,(R Z5664 u109 109),Z2260,Z2260⟩,⟨Z3337,(R (R Z6544 u28 28) u99 99),Z3337,Z3337⟩⟩,⟨⟨Z623,Z4614,(R (R Z7760 u28 28) u104 104),Z623⟩,⟨Z1713,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1713,Z1713⟩,⟨Z2454,(R (R Z5764 u109 109) u117 117),Z2454,Z2454⟩,⟨Z3550,(R (R Z6769 u28 28) u68 68),Z3550,Z3550⟩⟩,⟨⟨Z941,(R Z4782 u76 76),Z941,Z941⟩,⟨Z1925,(R Z5301 u114 114),Z1925,Z1925⟩,⟨(R u62 Z2774 62),(R (R Z5858 u114 114) u117 117),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3753,Z6892,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z194,(R Z4038 u76 76),Z7223,Z194⟩,⟨Z1223,(R Z4923 u93 93),Z1223,Z1223⟩,⟨Z2180,(R (R Z5564 u93 93) u109 109),Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z6244,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4442,Z7627,(R u65 Z428 65)⟩,⟨(R u62 Z1515 62),(R Z5042 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2290 u76 76),(R Z5693 u114 114),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3388,(R Z6612 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z683,(R (R Z4669 u63 63) u127 127),(R Z7809 u104 104),Z683⟩,⟨Z1756,(R Z5218 u117 117),Z1756,Z1756⟩,⟨(R u57 Z2512 57),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R (R Z6822 u68 68) u99 99),Z3615,Z3615⟩⟩,⟨⟨Z1032,(R Z4833 u76 76),Z1032,Z1032⟩,⟨(R Z1974 u104 104),(R Z5446 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2828,Z5918,Z2828,Z2828⟩,⟨Z3783,Z6967,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,Z7047,(R u65 Z20 65)⟩,⟨(R u82 Z1108 82),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2041,(R (R (R Z5487 u63 63) u109 109) u127 127),Z2041,Z2041⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6012 u68 68) u104 104),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z295,(R Z4150 u84 84),Z7266,Z295⟩,⟨Z1341,(R (R Z4971 u93 93) u109 109),Z1341,Z1341⟩,⟨Z2222,(R (R Z5597 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u62 Z3183 62),Z6428,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z496,(R Z4537 u117 117),(R Z7707 u104 104),Z496⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2362 62),(R (R Z5726 u109 109) u114 114),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,(R Z6723 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1827,Z5258,Z1827,Z1827⟩,⟨Z2633,(R (R Z5815 u63 63) u127 127),Z2633,Z2633⟩,⟨Z3665,(R (R Z6851 u68 68) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R (R Z7132 u28 28) u104 104),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R (R Z5508 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),(R Z6084 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4322,(R Z7354 u28 28),(R u71 Z325 71)⟩,⟨Z1378,(R Z4994 u109 109),Z1378,Z1378⟩,⟨Z2248,(R (R Z5639 u114 114) u117 117),Z2248,Z2248⟩,⟨(R u126 Z3305 126),(R Z6495 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z555,(R (R Z4588 u63 63) u127 127),(R (R Z7743 u28 28) u104 104),Z555⟩,⟨(R u1 Z1666 1),(R (R Z5144 u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2414,(R Z5748 u117 117),Z2414,Z2414⟩,⟨Z3517,(R Z6751 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z4755 u76 76) u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1888,(R Z5279 u114 114),Z1888,Z1888⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z5840 u114 114),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨Z3716,(R Z6870 u68 68),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4006 u76 76),(R Z7163 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1195,(R Z4895 u76 76),Z1195,Z1195⟩,⟨Z2157,(R Z5542 u93 93),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6168,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,Z4362,(R Z7596 u28 28),Z387⟩,⟨Z1450,Z5026,Z1450,Z1450⟩,⟨Z2267,(R Z5668 u117 117),Z2267,Z2267⟩,⟨Z3353,(R (R Z6552 u28 28) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4624 u109 109),(R Z7767 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨Z1725,(R (R (R Z5179 u84 84) u114 114) u117 117),Z1725,Z1725⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5770 u117 117),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3575,(R (R Z6774 u68 68) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z961,(R Z4803 u76 76),Z961,Z961⟩,⟨Z1945,(R Z5307 u117 117),Z1945,Z1945⟩,⟨(R u62 Z2783 62),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3758,(R Z6896 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4062,(R Z7238 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1230 u84 84),(R Z4931 u114 114),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2187 u122 122),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6256 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z440,Z4474,(R Z7646 u28 28),Z440⟩,⟨Z1554,(R (R Z5050 u63 63) u127 127),Z1554,Z1554⟩,⟨(R Z2294 u76 76),(R (R (R Z5697 u63 63) u114 114) u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3415,(R Z6632 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4680 u114 114) u117 117),(R (R Z7823 u99 99) u104 104),(R u80 Z693 80)⟩,⟨(R Z1762 u114 114),(R Z5224 u93 93),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u57 Z2521 57),(R Z5789 u109 109),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3619,(R (R Z6829 u28 28) u68 68),Z3619,Z3619⟩⟩,⟨⟨Z1047,(R Z4839 u76 76),Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z5454,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,(R Z5956 u68 68),Z2848,Z2848⟩,⟨Z3789,Z6988,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R Z6997 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4844 u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5465 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2858,(R Z5964 u68 68),Z2858,Z2858⟩⟩,⟨⟨Z247,(R Z4090 u109 109),(R (R Z7250 u28 28) u99 99),Z247⟩,⟨Z1235,Z4954,Z1235,Z1235⟩,⟨Z2198,(R (R (R Z5580 u63 63) u93 93) u127 127),Z2198,Z2198⟩,⟨(R u116 Z3106 116),(R Z6276 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z462,(R Z4492 u114 114),(R Z7688 u28 28),Z462⟩,⟨(R Z1577 u63 63),(R (R Z5056 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2313,(R (R Z5706 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3427,(R Z6656 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4691 u63 63) u114 114) u127 127),(R Z7834 u104 104),(R u7 Z722 7)⟩,⟨Z1787,Z5236,Z1787,Z1787⟩,⟨(R Z2581 u52 52),(R Z5796 u114 114),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3641,(R Z6835 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7100 u99 99),(R u65 Z25 65)⟩,⟨Z1129,(R (R Z4864 u76 76) u117 117),Z1129,Z1129⟩,⟨Z2047,Z5492,Z2047,Z2047⟩,⟨(R u116 Z2909 116),Z6031,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4171 u84 84),(R Z7278 u104 104),(R u7 Z308 7)⟩,⟨Z1361,Z4979,Z1361,Z1361⟩,⟨(R Z2237 u99 99),(R Z5611 u114 114),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3195 126),Z6452,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z514,(R (R Z4552 u63 63) u127 127),(R Z7723 u104 104),Z514⟩,⟨(R u80 Z1638 80),(R Z5115 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 Z2386 126),(R Z5734 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R Z6731 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4730 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1842 u52 52),Z5265,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2644 116),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3677,(R Z6857 u68 68),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3903 u84 84),Z7141,(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z6120,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4334,(R Z7370 u99 99),(R (R u71 Z333 71) u79 79)⟩,⟨Z1389,(R Z5008 u117 117),Z1389,Z1389⟩,⟨Z2253,(R (R Z5652 u63 63) u127 127),Z2253,Z2253⟩,⟨Z3320,Z6512,Z3320,Z3320⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4602,(R (R Z7750 u28 28) u99 99),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1692 65),(R (R Z5153 u84 84) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2427 u63 63),Z5754,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3525,(R Z6756 u68 68),Z3525,Z3525⟩⟩,⟨⟨Z921,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z921,Z921⟩,⟨Z1898,(R Z5292 u114 114),Z1898,Z1898⟩,⟨Z2732,(R (R Z5846 u63 63) u127 127),Z2732,Z2732⟩,⟨Z3727,(R Z6880 u68 68),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z156,(R Z4022 u76 76),Z7175,Z156⟩,⟨Z1205,(R (R (R Z4902 u63 63) u76 76) u127 127),Z1205,Z1205⟩,⟨Z2164,(R (R Z5551 u93 93) u109 109),Z2164,Z2164⟩,⟨(R u57 Z3032 57),(R Z6196 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4400 u93 93) u114 114),(R Z7607 u104 104),(R u1 Z402 1)⟩,⟨Z1464,(R (R Z5032 u109 109) u117 117),Z1464,Z1464⟩,⟨Z2273,(R Z5676 u117 117),Z2273,Z2273⟩,⟨Z3373,(R Z6576 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z660,(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7778 u99 99),Z660⟩,⟨Z1735,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1735,Z1735⟩,⟨(R u80 Z2487 80),(R (R Z5775 u114 114) u117 117),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3595,(R Z6810 u68 68),Z3595,Z3595⟩⟩,⟨⟨Z969,(R (R (R Z4812 u63 63) u76 76) u127 127),Z969,Z969⟩,⟨Z1957,(R Z5419 u93 93),Z1957,Z1957⟩,⟨(R u62 Z2792 62),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3763,Z6909,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,Z7023,(R u1 Z13 1)⟩,⟨Z1080,(R Z4849 u76 76),Z1080,Z1080⟩,⟨(R u7 Z1997 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5988 u68 68),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z270,(R Z4108 u117 117),(R Z7254 u28 28),Z270⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4958 u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2209,(R (R (R Z5586 u63 63) u93 93) u127 127),Z2209,Z2209⟩,⟨(R u116 Z3117 116),Z6292,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4510 u63 63) u127 127),(R (R Z7692 u28 28) u104 104),(R u90 Z476 90)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5090 u84 84),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2320,Z5712,Z2320,Z2320⟩,⟨Z3437,(R Z6680 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4706 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1791,(R Z5243 u117 117),Z1791,Z1791⟩,⟨Z2613,(R (R Z5803 u114 114) u117 117),Z2613,Z2613⟩,⟨Z3647,(R (R Z6842 u28 28) u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,Z7114,(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),(R (R Z4868 u76 76) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,(R Z5496 u114 114),Z2052,Z2052⟩,⟨(R u116 Z2922 116),Z6052,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7289,(R u7 Z315 7)⟩,⟨Z1369,Z4984,Z1369,Z1369⟩,⟨(R Z2241 u99 99),Z5618,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3202 126),(R Z6468 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4564,(R Z7735 u28 28),(R (R Z540 u76 76) u79 79)⟩,⟨(R u80 Z1649 80),(R Z5129 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2393 126),(R (R Z5739 u114 114) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R Z6739 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4739 u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),(R Z5269 u109 109),(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨(R u116 Z2697 116),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3696,(R Z6862 u68 68),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3947,(R Z7152 u99 99),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u71 Z1175 71),(R Z4886 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u109 109),(R Z5527 u93 93),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2960 121),Z6136,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4344,(R Z7588 u28 28),(R u7 Z338 7)⟩,⟨Z1393,Z5014,Z1393,Z1393⟩,⟨Z2257,(R Z5659 u117 117),Z2257,Z2257⟩,⟨Z3328,Z6532,Z3328,Z3328⟩⟩,⟨⟨Z615,(R Z4607 u117 117),(R Z7755 u28 28),Z615⟩,⟨(R u65 Z1704 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z5760 u63 63) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3545,(R Z6760 u68 68),Z3545,Z3545⟩⟩,⟨⟨Z932,(R Z4777 u76 76),Z932,Z932⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5298 u114 114),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2741,(R Z5854 u114 114),Z2741,Z2741⟩,⟨Z3737,Z6889,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z163,(R Z4030 u76 76),Z7185,Z163⟩,⟨Z1212,(R Z4914 u84 84),Z1212,Z1212⟩,⟨Z2173,(R (R (R Z5560 u93 93) u109 109) u114 114),Z2173,Z2173⟩,⟨(R u121 Z3047 121),(R Z6216 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7615 u99 99),(R u65 Z422 65)⟩,⟨(R u62 Z1504 62),(R Z5038 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2280,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2280,Z2280⟩,⟨Z3384,Z6592,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z679 80),(R Z4660 u117 117),(R Z7799 u99 99),(R u80 Z679 80)⟩,⟨Z1749,(R Z5208 u93 93),Z1749,Z1749⟩,⟨(R Z2501 u104 104),Z5780,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3611,(R Z6815 u68 68),Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z4820 u76 76) u93 93) u114 114),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R Z1971 u104 104),Z5431,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2821 u114 114) u117 117),Z5902,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z3778,(R Z6922 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R Z7043 u28 28),(R u1 Z17 1)⟩,⟨(R u82 Z1103 82),(R (R Z4853 u76 76) u114 114),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5479,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2881,(R (R Z6004 u68 68) u99 99),Z2881,Z2881⟩⟩,⟨⟨Z292,(R (R Z4120 u63 63) u127 127),Z7261,Z292⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z4966 u93 93),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2216,Z5591,Z2216,Z2216⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6416,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4528,(R Z7698 u99 99),(R u90 Z486 90)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5099 u84 84),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u62 Z2356 62),(R Z5719 u114 114),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,(R Z6713 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z4712 u117 117),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1822,(R Z5252 u114 114),Z1822,Z1822⟩,⟨Z2630,(R (R Z5810 u63 63) u127 127),Z2630,Z2630⟩,⟨Z3658,(R (R Z6847 u28 28) u68 68),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,Z7124,(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R (R Z4872 u76 76) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2056,(R Z5503 u117 117),Z2056,Z2056⟩,⟨(R u57 Z2940 57),Z6068,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R Z7333 u28 28),(R u71 Z319 71)⟩,⟨Z1375,(R (R Z4990 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2245,(R (R (R Z5631 u63 63) u109 109) u127 127),Z2245,Z2245⟩,⟨(R u126 Z3302 126),Z6484,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4578,(R Z7740 u28 28),(R Z545 u79 79)⟩,⟨(R Z1654 u94 94),(R Z5138 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2402,Z5744,Z2402,Z2402⟩,⟨Z3510,(R Z6744 u68 68),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5275,Z1879,Z1879⟩,⟨(R u116 (R (R Z2714 u84 84) u114 114) 116),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u116 (R (R Z2714 u84 84) u114 114) 116),(R u116 (R (R Z2714 u84 84) u114 114) 116)⟩,⟨Z3712,(R (R Z6866 u68 68) u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3990 u76 76),(R Z7157 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1187,(R (R (R Z4890 u76 76) u114 114) u117 117),Z1187,Z1187⟩,⟨Z2147,(R (R Z5538 u93 93) u117 117),Z2147,Z2147⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6151 u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4352,(R (R Z7592 u28 28) u104 104),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u90 Z1433 90),(R (R Z5020 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2261,Z5665,Z2261,Z2261⟩,⟨Z3339,(R Z6548 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z625,(R (R Z4618 u63 63) u127 127),(R (R Z7762 u28 28) u104 104),Z625⟩,⟨Z1720,(R (R Z5174 u84 84) u117 117),Z1720,Z1720⟩,⟨Z2456,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2456,Z2456⟩,⟨Z3551,(R Z6770 u68 68),Z3551,Z3551⟩⟩,⟨⟨Z942,(R (R (R Z4783 u63 63) u76 76) u127 127),Z942,Z942⟩,⟨Z1928,(R (R (R Z5302 u63 63) u114 114) u127 127),Z1928,Z1928⟩,⟨(R u62 Z2777 62),(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3754,Z6893,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4042 u76 76),Z7224,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1224,Z4924,Z1224,Z1224⟩,⟨(R Z2183 u122 122),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3060 121),Z6245,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4466 u63 63) u127 127),(R Z7633 u28 28),(R u65 Z430 65)⟩,⟨(R u62 Z1516 62),(R (R Z5043 u114 114) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2291 u76 76),(R (R Z5694 u114 114) u117 117),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3390,Z6616,Z3390,Z3390⟩⟩,⟨⟨Z687,(R (R Z4670 u63 63) u127 127),(R (R Z7818 u99 99) u104 104),Z687⟩,⟨(R Z1759 u114 114),Z5220,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u57 Z2515 57),Z5786,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3616,(R (R Z6824 u68 68) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z1038,(R Z4835 u76 76),Z1038,Z1038⟩,⟨Z1975,Z5447,Z1975,Z1975⟩,⟨Z2832,(R Z5926 u99 99),Z2832,Z2832⟩,⟨Z3784,(R Z6972 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R Z7048 u104 104),(R u65 Z21 65)⟩,⟨(R u82 Z1114 82),(R Z4859 u76 76),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2042,(R Z5488 u114 114),Z2042,Z2042⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6016 u68 68),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z296,(R Z4154 u84 84),(R Z7267 u104 104),Z296⟩,⟨Z1352,(R (R Z4973 u93 93) u114 114),Z1352,Z1352⟩,⟨Z2225,Z5601,Z2225,Z2225⟩,⟨(R u62 Z3191 62),(R Z6432 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z497,(R Z4539 u117 117),Z7708,Z497⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z5109 u84 84) u93 93) u114 114),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2364 62),(R (R Z5728 u109 109) u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,(R (R Z6724 u68 68) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z811,(R (R (R Z4720 u63 63) u117 117) u127 127),Z811,Z811⟩,⟨Z1829,(R Z5260 u109 109),Z1829,Z1829⟩,⟨(R Z2635 u52 52),(R (R Z5816 u63 63) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3670,(R Z6852 u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R Z7133 u28 28),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),(R (R Z4876 u76 76) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R Z5509 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2947 57),Z6092,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4326,(R (R Z7357 u28 28) u104 104),(R u71 Z326 71)⟩,⟨Z1379,Z5000,Z1379,Z1379⟩,⟨Z2249,(R (R (R Z5642 u63 63) u114 114) u127 127),Z2249,Z2249⟩,⟨(R u126 Z3306 126),(R Z6496 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z561,(R Z4590 u109 109),(R Z7744 u28 28),Z561⟩,⟨(R u1 Z1669 1),(R Z5146 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2422 u63 63),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3519,(R Z6752 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z4756 u76 76) u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1893,Z5283,Z1893,Z1893⟩,⟨(R u116 (R (R Z2718 u84 84) u114 114) 116),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u116 (R (R Z2718 u84 84) u114 114) 116),(R u116 (R (R Z2718 u84 84) u114 114) 116)⟩,⟨Z3718,(R (R Z6874 u68 68) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4008 u76 76),(R Z7164 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1197,(R (R (R Z4897 u63 63) u76 76) u127 127),Z1197,Z1197⟩,⟨Z2159,(R Z5544 u93 93),Z2159,Z2159⟩,⟨Z3018,Z6172,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4366 u63 63) u127 127),(R Z7598 u99 99),(R u1 Z389 1)⟩,⟨Z1455,Z5027,Z1455,Z1455⟩,⟨Z2268,Z5670,Z2268,Z2268⟩,⟨Z3355,(R Z6556 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4631 u109 109),(R Z7769 u99 99),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1726,(R (R Z5180 u84 84) u114 114),Z1726,Z1726⟩,⟨(R (R Z2479 u16 16) u64 64),Z5771,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3579,(R Z6775 u68 68),Z3579,Z3579⟩⟩,⟨⟨(R Z964 u84 84),(R Z4804 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1948,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1948,Z1948⟩,⟨(R u62 Z2786 62),(R Z5863 u117 117),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3759,Z6897,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4064,Z7244,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1231 u84 84),(R Z4933 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2188 u122 122),(R (R (R Z5573 u93 93) u114 114) u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6260,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z444,Z4476,(R (R Z7647 u28 28) u104 104),Z444⟩,⟨Z1558,(R Z5051 u117 117),Z1558,Z1558⟩,⟨Z2299,(R (R Z5701 u63 63) u127 127),Z2299,Z2299⟩,⟨Z3417,(R (R Z6636 u99 99) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z703 u94 94),(R Z4682 u114 114),(R (R Z7824 u99 99) u104 104),(R Z703 u94 94)⟩,⟨(R Z1763 u114 114),(R (R Z5229 u93 93) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2522 57),(R (R Z5790 u109 109) u114 114),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,(R Z6830 u68 68),Z3620,Z3620⟩⟩,⟨⟨Z1049,(R Z4840 u76 76),Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R Z5458 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2849 u63 63),(R Z5957 u68 68),(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨Z3801,(R Z6992 u28 28),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R Z6998 u28 28),(R u1 Z7 1)⟩,⟨Z1076,(R Z4846 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5467 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5968 u68 68),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z267,(R Z4092 u109 109),(R Z7251 u28 28),Z267⟩,⟨(R u57 Z1248 57),Z4955,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,(R (R Z5581 u93 93) u117 117),Z2200,Z2200⟩,⟨(R u116 Z3114 116),Z6280,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z464 u26 26),Z4494,(R Z7689 u28 28),(R Z464 u26 26)⟩,⟨(R Z1578 u63 63),(R (R Z5069 u84 84) u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2316,(R (R Z5707 u63 63) u127 127),Z2316,Z2316⟩,⟨Z3428,Z6664,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4692 u63 63) u114 114) u127 127),(R Z7843 u104 104),(R u7 Z723 7)⟩,⟨Z1788,Z5238,Z1788,Z1788⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z5798 u117 117),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3642,(R (R Z6839 u28 28) u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R Z7102 u104 104),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),(R Z4865 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,(R (R Z5493 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u116 Z2911 116),Z6032,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4178 u84 84),Z7279,(R u7 Z309 7)⟩,⟨(R Z1363 u28 28),Z4980,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2238,(R Z5613 u117 117),Z2238,Z2238⟩,⟨(R u126 Z3197 126),(R Z6456 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z515,Z4554,Z7727,Z515⟩,⟨Z1639,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1639,Z1639⟩,⟨(R u126 Z2388 126),Z5736,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R Z6735 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4732 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1843 u52 52),Z5266,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2646 116),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3689,(R (R Z6858 u68 68) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3915,(R Z7145 u99 99),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),(R (R Z4883 u76 76) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z5521 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z6124,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R Z4338 u109 109),(R Z7568 u28 28),Z334⟩,⟨Z1390,Z5010,Z1390,Z1390⟩,⟨Z2254,Z5653,Z2254,Z2254⟩,⟨Z3321,(R Z6516 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z599,Z4603,(R (R Z7751 u28 28) u99 99),Z599⟩,⟨(R u65 Z1694 65),(R Z5155 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2432,(R Z5755 u114 114),Z2432,Z2432⟩,⟨Z3528,(R (R Z6757 u68 68) u99 99),Z3528,Z3528⟩⟩,⟨⟨Z922,(R Z4771 u76 76),Z922,Z922⟩,⟨(R (R Z1918 u109 109) u117 117),Z5295,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2735,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2735,Z2735⟩,⟨Z3729,Z6884,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z158,(R Z4024 u76 76),Z7176,Z158⟩,⟨Z1206,(R (R (R Z4903 u63 63) u76 76) u127 127),Z1206,Z1206⟩,⟨Z2166,(R (R Z5553 u93 93) u114 114),Z2166,Z2166⟩,⟨(R u57 Z3033 57),Z6200,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4402 u93 93),Z7608,(R u65 Z415 65)⟩,⟨Z1469,(R Z5034 u109 109),Z1469,Z1469⟩,⟨Z2274,Z5678,Z2274,Z2274⟩,⟨Z3375,Z6580,Z3375,Z3375⟩⟩,⟨⟨Z669,(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7787 u104 104),Z669⟩,⟨Z1739,(R Z5190 u84 84),Z1739,Z1739⟩,⟨(R u80 Z2490 80),(R Z5777 u114 114),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3596,(R (R Z6811 u68 68) u99 99),Z3596,Z3596⟩⟩,⟨⟨Z976,(R (R Z4814 u76 76) u93 93),Z976,Z976⟩,⟨Z1960,(R (R Z5425 u93 93) u114 114),Z1960,Z1960⟩,⟨(R u126 Z2812 126),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3764,Z6911,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,Z7040,(R u1 Z14 1)⟩,⟨Z1086,(R Z4850 u76 76),Z1086,Z1086⟩,⟨(R u71 Z2018 71),(R Z5473 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2876 u127 127),(R (R Z5992 u28 28) u68 68),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z271,Z4114,(R Z7256 u28 28),Z271⟩,⟨(R u121 Z1276 121),Z4959,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z5588,Z2210,Z2210⟩,⟨(R Z3120 u122 122),Z6404,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4512 u63 63) u127 127),(R Z7693 u28 28),(R u90 Z483 90)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5091 u84 84),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2348,(R Z5713 u117 117),Z2348,Z2348⟩,⟨Z3439,(R Z6688 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4707 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1818,Z5245,Z1818,Z1818⟩,⟨Z2625,(R Z5804 u114 114),Z2625,Z2625⟩,⟨Z3649,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R Z7118 u28 28),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R Z4869 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,(R (R (R Z5498 u63 63) u114 114) u127 127),Z2053,Z2053⟩,⟨(R Z2928 u104 104),Z6056,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z316 7),Z4194,(R Z7322 u28 28),(R u7 Z316 7)⟩,⟨Z1370,(R Z4985 u114 114),Z1370,Z1370⟩,⟨Z2242,(R Z5619 u114 114),Z2242,Z2242⟩,⟨(R u126 Z3207 126),Z6472,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4566 u114 114),(R (R Z7736 u28 28) u104 104),(R (R Z541 u76 76) u79 79)⟩,⟨Z1650,(R (R Z5130 u84 84) u109 109),Z1650,Z1650⟩,⟨(R u126 Z2394 126),(R Z5740 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,(R Z6740 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4741 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1871,Z5270,Z1871,Z1871⟩,⟨(R u116 Z2698 116),(R (R Z5832 u109 109) u117 117),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3707,(R (R Z6863 u68 68) u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3971 u63 63) u127 127),(R (R Z7153 u99 99) u104 104),(R u65 Z70 65)⟩,⟨Z1177,(R Z4887 u76 76),Z1177,Z1177⟩,⟨Z2136,(R (R (R Z5531 u63 63) u93 93) u127 127),Z2136,Z2136⟩,⟨(R u121 Z2961 121),(R Z6144 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4346 u114 114),(R Z7589 u28 28),(R u7 Z340 7)⟩,⟨(R u90 Z1421 90),Z5016,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2258,(R (R Z5662 u63 63) u127 127),Z2258,Z2258⟩,⟨Z3333,(R Z6536 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z620,(R Z4608 u117 117),(R Z7756 u28 28),Z620⟩,⟨(R Z1706 u99 99),(R (R Z5165 u84 84) u109 109),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5761 u109 109),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3546,(R Z6761 u68 68),Z3546,Z3546⟩⟩,⟨⟨Z938,(R (R Z4778 u76 76) u114 114),Z938,Z938⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5299 u114 114) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2744,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2744,Z2744⟩,⟨Z3738,Z6890,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z164,(R Z4032 u76 76),(R Z7217 u28 28),Z164⟩,⟨Z1217,(R (R (R Z4920 u63 63) u84 84) u127 127),Z1217,Z1217⟩,⟨Z2175,(R (R Z5561 u93 93) u109 109),Z2175,Z2175⟩,⟨(R u121 Z3048 121),Z6224,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4420 u63 63) u93 93) u127 127),Z7619,(R u65 Z424 65)⟩,⟨(R u62 Z1509 62),Z5040,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2282,(R Z5689 u117 117),Z2282,Z2282⟩,⟨Z3385,Z6600,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z680 80),Z4662,(R Z7800 u99 99),(R u80 Z680 80)⟩,⟨Z1751,Z5209,Z1751,Z1751⟩,⟨Z2507,(R (R Z5782 u63 63) u127 127),Z2507,Z2507⟩,⟨Z3613,(R (R Z6819 u28 28) u68 68),Z3613,Z3613⟩⟩,⟨⟨Z1023,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z1023,Z1023⟩,⟨(R Z1972 u104 104),(R (R Z5442 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2825,Z5906,Z2825,Z2825⟩,⟨Z3780,Z6926,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7044,(R u1 Z18 1)⟩,⟨Z1105,(R (R Z4855 u76 76) u117 117),Z1105,Z1105⟩,⟨Z2035,(R (R Z5480 u63 63) u127 127),Z2035,Z2035⟩,⟨Z2882,(R Z6005 u68 68),Z2882,Z2882⟩⟩,⟨⟨Z293,(R Z4130 u84 84),Z7262,Z293⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z4967 u93 93),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2219,(R Z5592 u114 114),Z2219,Z2219⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6420,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4532 u114 114),Z7701,(R Z488 u76 76)⟩,⟨Z1606,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1606,Z1606⟩,⟨(R u62 Z2358 62),Z5723,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,(R Z6714 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R Z4716 u117 117),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1823,(R Z5254 u117 117),Z1823,Z1823⟩,⟨Z2631,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2631,Z2631⟩,⟨Z3661,(R Z6848 u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7128 u28 28),(R u65 Z34 65)⟩,⟨(R u7 Z1148 7),(R Z4873 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R (R (R Z5505 u63 63) u117 117) u127 127),Z2083,Z2083⟩,⟨(R u57 Z2942 57),(R Z6076 u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4252 u63 63) u127 127),Z7349,(R u71 Z321 71)⟩,⟨Z1376,Z4991,Z1376,Z1376⟩,⟨Z2246,(R Z5632 u114 114),Z2246,Z2246⟩,⟨(R u126 Z3303 126),Z6492,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z548,Z4582,(R (R Z7741 u28 28) u99 99),Z548⟩,⟨Z1659,(R (R Z5140 u84 84) u109 109),Z1659,Z1659⟩,⟨Z2408,(R (R Z5746 u63 63) u127 127),Z2408,Z2408⟩,⟨Z3512,(R Z6745 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4751 u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1883,(R (R Z5276 u63 63) u127 127),Z1883,Z1883⟩,⟨(R u116 (R (R Z2715 u84 84) u114 114) 116),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u116 (R (R Z2715 u84 84) u114 114) 116),(R u116 (R (R Z2715 u84 84) u114 114) 116)⟩,⟨Z3713,(R (R Z6868 u68 68) u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3992 u76 76),(R Z7158 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1189,(R (R Z4891 u76 76) u114 114),Z1189,Z1189⟩,⟨Z2149,(R Z5540 u93 93),Z2149,Z2149⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6152 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4356 u117 117),(R Z7593 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5022,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2262,(R Z5666 u114 114),Z2262,Z2262⟩,⟨Z3351,(R (R Z6549 u28 28) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z4619 u63 63) u127 127),(R Z7763 u28 28),(R (R Z647 u79 79) u109 109)⟩,⟨Z1723,(R Z5176 u84 84),Z1723,Z1723⟩,⟨Z2459,(R Z5768 u114 114),Z2459,Z2459⟩,⟨Z3572,(R Z6771 u68 68),Z3572,Z3572⟩⟩,⟨⟨Z943,(R Z4801 u76 76),Z943,Z943⟩,⟨Z1931,Z5304,Z1931,Z1931⟩,⟨(R u62 Z2780 62),(R Z5860 u114 114),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3756,(R Z6894 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7228 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1228,Z4926,Z1228,Z1228⟩,⟨(R Z2185 u122 122),(R (R Z5566 u93 93) u114 114),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3069 u127 127),Z6248,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4468 u63 63) u127 127),(R Z7644 u28 28),(R u65 Z431 65)⟩,⟨(R u62 Z1520 62),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2292 u76 76),(R Z5695 u114 114),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3412,Z6620,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4671 u63 63) u127 127),(R Z7820 u99 99),(R u80 Z689 80)⟩,⟨Z1760,(R (R Z5221 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u57 Z2516 57),(R (R Z5787 u63 63) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3617,(R Z6825 u68 68),Z3617,Z3617⟩⟩,⟨⟨Z1044,(R (R (R Z4837 u63 63) u76 76) u127 127),Z1044,Z1044⟩,⟨(R Z1976 u104 104),Z5452,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2837,Z5930,Z2837,Z2837⟩,⟨Z3786,Z6976,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z7049,(R u65 Z22 65)⟩,⟨(R u82 Z1115 82),(R Z4861 u76 76),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2043,Z5489,Z2043,Z2043⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6020 u68 68),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z297,(R Z4162 u84 84),Z7268,Z297⟩,⟨Z1355,(R (R Z4975 u93 93) u117 117),Z1355,Z1355⟩,⟨Z2228,(R Z5602 u114 114),Z2228,Z2228⟩,⟨(R u62 Z3192 62),Z6436,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z499,(R Z4540 u117 117),(R (R Z7713 u99 99) u104 104),Z499⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2365 62),(R Z5730 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3454,(R Z6725 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),Z4722,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z5262 u114 114),Z1831,Z1831⟩,⟨(R Z2637 u52 52),(R (R Z5817 u109 109) u114 114),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3671,(R Z6853 u68 68),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R Z7134 u28 28),(R u1 Z39 1)⟩,⟨(R u71 Z1163 71),(R (R (R Z4877 u76 76) u109 109) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R (R Z5515 u93 93) u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2948 57),Z6100,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4328,(R Z7358 u28 28),(R u71 Z328 71)⟩,⟨Z1384,(R (R Z5001 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2250,(R (R Z5646 u63 63) u127 127),Z2250,Z2250⟩,⟨Z3317,Z6500,Z3317,Z3317⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4594,(R Z7745 u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u1 Z1672 1),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2423,Z5750,Z2423,Z2423⟩,⟨Z3521,(R Z6753 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R Z4760 u76 76) u84 84) u109 109),(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R u82 Z913 82) u84 84) u114 114)⟩,⟨Z1894,(R (R Z5284 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2723,(R Z5843 u117 117),Z2723,Z2723⟩,⟨Z3719,(R (R Z6875 u68 68) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4010 u76 76),(R Z7166 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1199,(R (R Z4898 u76 76) u117 117),Z1199,Z1199⟩,⟨Z2160,(R (R Z5545 u93 93) u114 114),Z2160,Z2160⟩,⟨(R u57 Z3020 57),Z6184,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4368 u63 63) u127 127),Z7601,(R u1 Z392 1)⟩,⟨Z1458,(R (R Z5028 u63 63) u127 127),Z1458,Z1458⟩,⟨Z2269,(R (R Z5671 u63 63) u127 127),Z2269,Z2269⟩,⟨Z3357,(R Z6560 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z652,(R (R Z4635 u109 109) u117 117),(R Z7771 u104 104),Z652⟩,⟨Z1729,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z1729,Z1729⟩,⟨(R (R Z2480 u16 16) u64 64),Z5772,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3589,(R Z6807 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4807 u76 76) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1949,(R (R Z5311 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u62 Z2787 62),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3760,Z6898,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4078,Z7245,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1232,Z4935,Z1232,Z1232⟩,⟨Z2189,(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),Z2189,Z2189⟩,⟨(R (R Z3094 u28 28) u64 64),Z6264,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z453,Z4478,(R Z7648 u28 28),Z453⟩,⟨Z1559,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1559,Z1559⟩,⟨Z2304,(R Z5702 u117 117),Z2304,Z2304⟩,⟨Z3422,(R Z6640 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R Z4684 u114 114),(R (R Z7826 u99 99) u104 104),(R u7 Z716 7)⟩,⟨(R Z1764 u114 114),(R (R Z5231 u93 93) u117 117),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u121 Z2547 121),(R (R Z5792 u109 109) u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z6831 u68 68),Z3632,Z3632⟩⟩,⟨⟨(R Z1072 u117 117),(R (R Z4841 u76 76) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),Z5462,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u63 63),(R Z5959 u68 68),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3803,(R Z6993 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41592 ok41592)
