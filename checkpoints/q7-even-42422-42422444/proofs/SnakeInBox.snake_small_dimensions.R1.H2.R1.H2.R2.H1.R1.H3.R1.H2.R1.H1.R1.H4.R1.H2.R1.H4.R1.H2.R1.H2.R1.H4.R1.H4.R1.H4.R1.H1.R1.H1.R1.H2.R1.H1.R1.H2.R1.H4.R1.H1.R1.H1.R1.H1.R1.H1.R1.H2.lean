import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28305 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1106010) (lf 1071975471321563224) (lf 90117)) (node (lf 1333091880732491784) (lf 8486322014807327686684) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6376005711) (lf 8634112164368642523208) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 963870384875814966) (lf 352267) (lf 352267)) (node (lf 12953460909) (lf 136347495383080) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568621101206) (lf 137998104789004) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3383707) (lf 765693303332274196) (lf 3383707) (lf 3383707))) (node (node (lf 5570224147) (lf 105563585773596) (lf 5570224147) (lf 5570224147)) (node (lf 175926223011888) (lf 8486421102795223040044) (lf 175926223011888) (lf 175926223011888)) (node (lf 6376071201) (lf 138004682096676) (lf 6376071201) (lf 6376071201)) (node (lf 3424567) (lf 882790194729222170) (lf 3424567) (lf 3424567))) (node (node (lf 120956816408724) (lf 136352327729216) (lf 120956816408724) (lf 120956816408724)) (node (lf 1646665) (lf 954873077803057210) (lf 1646665) (lf 1646665)) (node (lf 13355938164705535475786) (lf 675614713043927048) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3539303) (lf 6494019617145101828134) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1204359) (lf 918820095219302428) (lf 1204359) (lf 1204359)) (node (lf 1053936882281627786) (lf 9150449837458353291292) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12396576851988690042896) (lf 9150611993433217990732) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 7453178237092054122508) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552868493) (lf 136348770959418) (lf 112711552868493) (lf 112711552868493)) (node (lf 1507506) (lf 1053954470104891432) (lf 1507506) (lf 1507506)) (node (lf 1117012018962530504) (lf 1130525562193559572) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195157) (lf 81369229738004) (lf 3195157) (lf 3195157))) (node (node (lf 14295408787) (lf 14227767336) (lf 14295408787) (lf 14295408787)) (node (lf 5570650179) (lf 9150611975841031946284) (lf 5570650179) (lf 5570650179)) (node (lf 15369789603) (lf 1130514568553513002) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 972874282441244704) (lf 3195205) (lf 3195205))) (node (node (lf 14966841503) (lf 117661971955796) (lf 14966841503) (lf 14966841503)) (node (lf 13490495625) (lf 117653784674362) (lf 13490495625) (lf 13490495625)) (node (lf 7315497005) (lf 74772159660040) (lf 7315497005) (lf 7315497005)) (node (lf 3424633) (lf 999903582021730342) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 3892641803) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907596) (lf 8634031075386093895708) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632900) (lf 1035953265466703962) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958573) (lf 828753600296828940) (lf 958573) (lf 958573))) (node (node (lf 1433745) (lf 954875280517398604) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 7822239236948668891180) (lf 101717107859607) (lf 101717107859607)) (node (lf 761947) (lf 765696606900404250) (lf 761947) (lf 761947)) (node (lf 3391773) (lf 104465953898518) (lf 3391773) (lf 3391773))) (node (node (lf 7896026205551422750854) (lf 126455380754476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926090784102505085681668) (lf 7527172402059630149686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 16845832272) (lf 15906676933) (lf 15906676933)) (node (lf 3178833) (lf 5369282592) (lf 3178833) (lf 3178833))) (node (node (lf 12013887651) (lf 128658162139236) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 8633977051981774651456) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927759) (lf 8191102041038283653128) (lf 7449927759) (lf 7449927759)) (node (lf 3408255) (lf 972881984928546864) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122439) (lf 864785690750451723) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 94564040146984) (lf 16040452267) (lf 16040452267)) (node (lf 990909030104334484) (lf 137997836386312) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 25636487262) (lf 972881982512627724) (lf 25636487262) (lf 25636487262))) (node (node (lf 5435957261) (lf 1026938372113596502) (lf 5435957261) (lf 5435957261)) (node (lf 1414163272302936090) (lf 7527136367765052981292) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6376087631) (lf 16845832224) (lf 6376087631) (lf 6376087631)) (node (lf 3162411) (lf 104463939698714) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 13690830906) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 8486466144289054965814) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 138004682096710) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539291) (lf 104465416192036) (lf 3539291) (lf 3539291))) (node (node (lf 88859811084653856798556166) (lf 774704901707366428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947084) (lf 8486529200181396406336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958515) (lf 972881982244192264) (lf 958515) (lf 958515)) (node (lf 475143) (lf 999906881764573252) (lf 475143) (lf 475143))))) (node (node (node (node (lf 155659) (lf 15435874315) (lf 972885277557784644) (lf 155659)) (node (lf 58827831877675) (lf 954848888547131420) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 8412670172889455689804) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 7969660049559096819724) (lf 958565) (lf 958565))) (node (node (lf 1400971) (lf 1035927978913873974) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 105559156588584) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 1130500272888872972) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 81369229426708) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 8412670155297269645356) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585318752055656528) (lf 138001058676774) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3391803) (lf 93461307228192) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 13422510152) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 954875276826345530) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 7969669054559328321544) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457387) (lf 792724798580326438) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335435) (lf 963856091493089308) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 8633977032190565351452) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 1026937269984641108) (lf 6107619411) (lf 6107619411)) (node (lf 1117028512710705334) (lf 765688905285763084) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6346382602072256233604) (lf 1035933476472012864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 1117009263874179112) (lf 1499191) (lf 1499191)) (node (lf 136354006221000) (lf 1130496975025029142) (lf 136354006221000) (lf 136354006221000)) (node (lf 3162391) (lf 972858889278717972) (lf 3162391) (lf 3162391))) (node (node (lf 14295408773) (lf 15435874344) (lf 14295408773) (lf 14295408773)) (node (lf 15235326147) (lf 900819985864540214) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 1130534359763107882) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 111063023042592) (lf 3227975) (lf 3227975))) (node (node (lf 2214830097) (lf 128657088397396) (lf 2214830097) (lf 2214830097)) (node (lf 50033081294923) (lf 126450683035706) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726061) (lf 765686706262540296) (lf 15906726061) (lf 15906726061)) (node (lf 3539321) (lf 972868784883286054) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630814725) (lf 112159514787880) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 1035913683048022044) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400518164) (lf 1117021358502264922) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1711431637323710524) (lf 855777397084340236) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1695883) (lf 1026932874555457612) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925158) (lf 8633895976193365557292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761941) (lf 138001461231642) (lf 761941) (lf 761941)) (node (lf 3244321) (lf 972881983183716374) (lf 3244321) (lf 3244321))) (node (node (lf 50029725442067) (lf 105565330604086) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907571876035) (lf 8633977046484216512566) (lf 125907571876035) (lf 125907571876035)) (node (lf 65428391780423) (lf 16845881414) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375445) (lf 999917870841004064) (lf 3375445) (lf 3375445))) (node (node (lf 55528357437477) (lf 774704900767809564) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053955576127045770) (lf 918839883140268096) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 792708305905909768) (lf 16040943823) (lf 16040943823)) (node (lf 3539327) (lf 972874282441424944) (lf 3539327) (lf 3539327)))) (node (node (node (lf 40134926016521) (lf 918828891312324652) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 100059450884136) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 138001058430984) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 909804095509413900) (lf 3162371) (lf 3162371))) (node (node (lf 3288604689) (lf 126453166162010) (lf 3288604689) (lf 3288604689)) (node (lf 4094124077) (lf 8486367059599694495788) (lf 4094124077) (lf 4094124077)) (node (lf 778319) (lf 16844980256) (lf 778319) (lf 778319)) (node (lf 3309867) (lf 6494019610548032061466) (lf 3309867) (lf 3309867))) (node (node (lf 51129505521691) (lf 15301640250) (lf 51129505521691) (lf 51129505521691)) (node (lf 8412670170696942895236) (lf 1053942375477100598) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040039) (lf 138004682096720) (lf 2040039) (lf 2040039)) (node (lf 3440993) (lf 107764488110116) (lf 3440993) (lf 3440993))) (node (node (lf 127005875298467) (lf 7822194192156302082076) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 8412634141893413404744) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 7969876220142187741192) (lf 811091) (lf 811091)) (node (lf 12886007872) (lf 118759604551760) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 548899) (lf 16643981323) (lf 999917870841004102) (lf 548899)) (node (lf 90068884532267570048622602) (lf 1053928081825677340) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 963882476483821644) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 693631310576697356) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217674757) (lf 117653516009483) (lf 42334217674757) (lf 42334217674757)) (node (lf 3959840803) (lf 918844280247222312) (lf 3959840803) (lf 3959840803)) (node (lf 5973385289) (lf 137998105182220) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 7969741118750436147220) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 128653330300956) (lf 14161240211) (lf 14161240211)) (node (lf 140750441922736) (lf 963864884297777196) (lf 140750441922736) (lf 140750441922736)) (node (lf 1859683) (lf 137999850012710) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 104464745021472) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 136352864600136) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 1035940071326974010) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 8191047997842755108872) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3482023) (lf 101166210400294) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 1053928084040663068) (lf 1597603) (lf 1597603)) (node (lf 59926403915789) (lf 918820091930968092) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 9150621005030519259220) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 909804095509102604) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 253969) (lf 109960223211592) (lf 253969) (lf 253969)) (node (lf 1396180759362289702) (lf 126450683035688) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 52232909905947) (lf 1130511268676403222) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 693636811356061718) (lf 3293463) (lf 3293463))) (node (node (lf 47832447049751) (lf 11543199788) (lf 47832447049751) (lf 47832447049751)) (node (lf 1613893) (lf 1026920777309962294) (lf 1613893) (lf 1613893)) (node (lf 59930162520133) (lf 1130514568956166192) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457353) (lf 12751257632) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 126458199326806) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 1053967664244621370) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 74772159692808) (lf 15906676941) (lf 15906676941)) (node (lf 3391869) (lf 7969786166841337839658) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10000375941) (lf 126450682626059) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 9150611967044938924060) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 16845881461) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105581) (lf 8191120057635816423436) (lf 2105581) (lf 2105581))) (node (node (lf 1433759) (lf 116554273030155) (lf 1433759) (lf 1433759)) (node (lf 12953526455) (lf 954857684640153644) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 137999044706330) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 972859988790345750) (lf 3309861) (lf 3309861))) (node (node (lf 50031738707987) (lf 117659958689846) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747322053) (lf 918834385582129206) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219110) (lf 122058542325854) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490133) (lf 91264163037220) (lf 3490133) (lf 3490133))) (node (node (lf 1368103) (lf 918820090991149084) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 8486457142587358347328) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958125) (lf 882806691161735176) (lf 1958125) (lf 1958125)) (node (lf 117656804573195) (lf 107764891713604) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 9740205152083120300038) (lf 1026915282369413164) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 91880723694654925561987088) (lf 1116992771199516712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 1130514566271811592) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 8781559983183671934988) (lf 3227907) (lf 3227907))) (node (node (lf 11879456909) (lf 1117018061242564708) (lf 11879456909) (lf 11879456909)) (node (lf 4094009373) (lf 8412616112101741101100) (lf 4094009373) (lf 4094009373)) (node (lf 122609909481630) (lf 138000118136868) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522861) (lf 792718201510559770) (lf 3522861) (lf 3522861))) (node (node (lf 85837127663781805736280084) (lf 109964048269376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56629748359235) (lf 900825483422728250) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876169) (lf 630578716770140168) (lf 1876169) (lf 1876169)) (node (lf 3375461) (lf 118760007204900) (lf 3375461) (lf 3375461))) (node (node (lf 1035927981531652230) (lf 8633850931400998748188) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 990904631520952460) (lf 7896161336625625464904) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056439) (lf 999873890375745544) (lf 2056439) (lf 2056439)) (node (lf 13422362635) (lf 107764890861636) (lf 13422362635) (lf 13422362635))))) (node (node (node (node (lf 1204357) (lf 819740903416971292) (lf 1071975465952673872) (lf 1204357)) (node (lf 129204361715875) (lf 7822284264148849655836) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465225) (lf 1053954470105006156) (lf 5436465225) (lf 5436465225)) (node (lf 974935) (lf 6493947545257412608012) (lf 974935) (lf 974935))) (node (node (lf 81000834017446539126980612) (lf 126452897726522) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466515) (lf 954875276826345512) (lf 1466515) (lf 1466515)) (node (lf 119311441764553) (lf 137998641659924) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244303) (lf 101165002522644) (lf 3244303) (lf 3244303))) (node (node (lf 10182981046450943836164) (lf 475176) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5033730115) (lf 1053936877918961708) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 138001058709546) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 999890383049900064) (lf 3506497) (lf 3506497))) (node (node (lf 12819095707) (lf 125358016593996) (lf 12819095707) (lf 12819095707)) (node (lf 12101460469257547055112) (lf 116554273030202) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315742797) (lf 101164196823048) (lf 7315742797) (lf 7315742797)) (node (lf 3506547) (lf 999900283486847014) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409359877) (lf 94567060045864) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 9150503880653881835548) (lf 97318390292621) (lf 97318390292621)) (node (lf 963886882651390098) (lf 1053959967663145046) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 141303956054201) (lf 104463000174604) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 81605370723245044590002182) (lf 1053952273028038728) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 819749694074175532) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955624935450) (lf 1130534358420930582) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244315) (lf 82468741087254) (lf 3244315) (lf 3244315))) (node (node (lf 118209782145171) (lf 116559775957036) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530505183301) (lf 7822284278442500816950) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604253569890156580) (lf 16845881528) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293515) (lf 122058542137376) (lf 3293515) (lf 3293515))) (node (node (lf 3422904355) (lf 15435874394) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385855918090) (lf 7527172407557188288576) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960551) (lf 7231871349203642138632) (lf 7449960551) (lf 7449960551)) (node (lf 3506557) (lf 972881984525893674) (lf 3506557) (lf 3506557)))) (node (node (node (lf 73735) (lf 819749693805658123) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 900814488306286632) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 1130485978969063432) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986864223) (lf 909828289194442764) (lf 7986864223) (lf 7986864223))) (node (node (lf 1187857) (lf 1117009265149542484) (lf 1187857) (lf 1187857)) (node (lf 33539064422427) (lf 1035922479140782124) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832738461) (lf 137999849668640) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 84667093221402) (lf 3260711) (lf 3260711))) (node (node (lf 711654513434574986) (lf 128655075131446) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907571875973) (lf 8412670160794827784246) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 1130525565414785092) (lf 16577847527) (lf 16577847527)) (node (lf 3391835) (lf 909820588183601188) (lf 3391835) (lf 3391835))) (node (node (lf 56628003266595) (lf 1035913683047612444) (lf 56628003266595) (lf 56628003266595)) (node (lf 59928820162629) (lf 1026926274868363328) (lf 59928820162629) (lf 59928820162629)) (node (lf 2105521) (lf 999900281473581064) (lf 2105521) (lf 2105521)) (node (lf 1138728) (lf 122058542874718) (lf 1138728) (lf 1138728)))) (node (node (node (lf 109960827576454) (lf 100059450884107) (lf 109960827576454) (lf 109960827576454)) (node (lf 11215908654132547092496) (lf 116553870164008) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1108007568621101266) (lf 1130534357481406472) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3350935) (lf 6272586620770541846548) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 10469310492) (lf 1543675923) (lf 1543675923)) (node (lf 105565935485086) (lf 7822338316140471222316) (lf 105565935485086) (lf 105565935485086)) (node (lf 122609909481630) (lf 16844898340) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260721) (lf 909831588668850202) (lf 3260721) (lf 3260721))) (node (node (lf 86322065875085) (lf 12885639232) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 1026926274868150330) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 7231790284410349322248) (lf 1925227) (lf 1925227)) (node (lf 3506533) (lf 5369282596) (lf 3506533) (lf 3506533))) (node (node (lf 26940786663433) (lf 7527091322972686172188) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097415308) (lf 9150548940839411433544) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056419) (lf 1071931485487497224) (lf 2056419) (lf 2056419)) (node (lf 14228185172) (lf 122058542137414) (lf 14228185172) (lf 14228185172)))))) (node (node (node (node (node (lf 155653) (lf 1138778) (lf 107757508804676) (lf 155653)) (node (lf 1400875) (lf 864776894657544220) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 9150620998433449492552) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 855765302456254476) (lf 1728691) (lf 1728691))) (node (node (lf 614411) (lf 100061598367755) (lf 614411) (lf 614411)) (node (lf 11879686289) (lf 900825483422728232) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568553951382) (lf 137998104821772) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 101165002129428) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (node (lf 175926223011872) (lf 8633995055385167888428) (lf 175926223011872) (lf 175926223011872)) (node (lf 6376005665) (lf 1130496976098770982) (lf 6376005665) (lf 6376005665)) (node (lf 3473719) (lf 909811792090808346) (lf 3473719) (lf 3473719))) (node (node (lf 120956816408716) (lf 112163608428616) (lf 120956816408716) (lf 120956816408716)) (node (lf 44535120453701) (lf 109957203165242) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164705535475754) (lf 828744803935240200) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3359083) (lf 828755801064947750) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335431) (lf 954848891969896476) (lf 1335431) (lf 1335431)) (node (lf 1053937981793255562) (lf 7527172387765978988572) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 9150639015030982262860) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 693631313797922828) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293049477) (lf 954868679756480523) (lf 95118293049477) (lf 95118293049477)) (node (lf 12349489300) (lf 1117004865827602472) (lf 12349489300) (lf 12349489300)) (node (lf 119311374647496) (lf 1130488178931875862) (lf 119311374647496) (lf 119311374647496)) (node (lf 3227925) (lf 972858889278636052) (lf 3227925) (lf 3227925))) (node (node (lf 10537312389) (lf 14362001448) (lf 10537312389) (lf 10537312389)) (node (lf 6644392003) (lf 9150620983040286703660) (lf 6644392003) (lf 6644392003)) (node (lf 15772475619) (lf 138000118448170) (lf 15772475619) (lf 15772475619)) (node (lf 3227973) (lf 12752191520) (lf 3227973) (lf 3227973))) (node (node (lf 999903581552459926) (lf 14227816532) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14564270217) (lf 1026938369496236090) (lf 14564270217) (lf 14564270217)) (node (lf 1941739) (lf 972852292208558088) (lf 1941739) (lf 1941739)) (node (lf 3449251) (lf 882796791798988838) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 9328607272) (lf 4630618117) (lf 4630618117)) (node (lf 129753983303820) (lf 9150539909450900865052) (lf 129753983303820) (lf 129753983303820)) (node (lf 102762974726248130400632852) (lf 1117018059967332442) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 893021) (lf 7453232280287582666764) (lf 893021) (lf 893021))) (node (node (lf 1695889) (lf 112156226453511) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 7896026213243641315372) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869909) (lf 1130496975293464602) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 882806692101259286) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 128654404042796) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 7822320307239519846454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129757741859012) (lf 138003608961118) (lf 129757741859012) (lf 129757741859012)) (node (lf 3211601) (lf 118753161953312) (lf 3211601) (lf 3211601))) (node (node (lf 15235113123) (lf 136354743648356) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 9150485886046581620800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927727) (lf 6494019600652427411464) (lf 7449927727) (lf 7449927727)) (node (lf 3441023) (lf 882802289357127728) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1237127) (lf 900814492534374444) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 1026915279751708712) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573102740) (lf 1130494775062216712) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2105593) (lf 999903580276899852) (lf 2105593) (lf 2105593))) (node (node (lf 2214731785) (lf 1053959969877868630) (lf 2214731785) (lf 2214731785)) (node (lf 11584825526706189451290) (lf 7822284272944942678060) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 778331) (lf 16845881376) (lf 778331) (lf 778331)) (node (lf 3195179) (lf 6272640667264605274138) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 14227767354) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172896167502018) (lf 8634040096878999814198) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 1130525565817438282) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 96761721258020) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120682653817520134) (lf 7084324429206577840156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114897932) (lf 9150620994035402981440) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974947) (lf 999903580008464392) (lf 974947) (lf 974947)) (node (lf 1105978) (lf 12348686406) (lf 1105978) (lf 1105978))))) (node (node (node (node (lf 548875) (lf 15704342535) (lf 1071964470836330564) (lf 548875)) (node (lf 58827831894059) (lf 85767947239452) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 8486457149184428113996) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 5682272791614206427148) (lf 958549) (lf 958549))) (node (node (lf 1663115) (lf 1053942377691824182) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 1026926274868150312) (lf 3959873587) (lf 3959873587)) (node (lf 5973401673) (lf 138001461116940) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 972858889278324756) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 10469720092) (lf 10403111059) (lf 10403111059)) (node (lf 141300197695665) (lf 8486457131592242069548) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585318752055656480) (lf 138001461329958) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3440955) (lf 4697915424) (lf 3440955) (lf 3440955))) (node (node (lf 2214846491) (lf 125357748158536) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 963882476215304250) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207851638955) (lf 8191029983444245594120) (lf 129207851638955) (lf 129207851638955)) (node (lf 3285391) (lf 7969786164642314584102) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 85767946993675) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 9150485866255372320796) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 1035944469373599828) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 101164465258508) (lf 2039929) (lf 2039929))) (node (node (lf 7526974222789667537028) (lf 954873081225707592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 30239992635415) (lf 1026938369496236072) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354006204616) (lf 1130500273559961622) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211543) (lf 1071938082557263892) (lf 3211543) (lf 3211543))) (node (node (lf 954848892909928580) (lf 15704342568) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161633475) (lf 918834384642457654) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 138001058758704) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 12348686368) (lf 3260743) (lf 3260743))) (node (node (lf 4362346525) (lf 136353669906516) (lf 4362346525) (lf 4362346525)) (node (lf 58829174317131) (lf 128649974726714) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941733) (lf 101164196855816) (lf 1941733) (lf 1941733)) (node (lf 3187075) (lf 972868784883367974) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 117656804573224) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 1053928081825939484) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 9150639028225121796196) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105595) (lf 765688907164893196) (lf 2105595) (lf 2105595))) (node (node (lf 1302663) (lf 1053954472319729740) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925142) (lf 864785690750566444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761933) (lf 1130511268944838682) (lf 761933) (lf 761933)) (node (lf 3277089) (lf 882787995705966614) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 109963377180726) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289283) (lf 9150485880549023481910) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 111063426048074) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 1071975465952673824) (lf 3391829) (lf 3391829))) (node (node (lf 10773096719422698307588) (lf 819740897712603164) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1679437) (lf 8486421113790339317824) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 792708306576998408) (lf 16040943791) (lf 16040943791)) (node (lf 1105931) (lf 972874282441506864) (lf 1105931) (lf 1105931)))) (node (node (node (lf 9740061023700435124228) (lf 954857688331354156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416622121) (lf 918834384642424872) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106488855) (lf 138001461084168) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 972854491232124940) (lf 3187075) (lf 3187075))) (node (node (lf 5436088337) (lf 128652189450330) (lf 5436088337) (lf 5436088337)) (node (lf 4094124061) (lf 9150449846254446313516) (lf 4094124061) (lf 4094124061)) (node (lf 778271) (lf 138003608223776) (lf 778271) (lf 778271)) (node (lf 3326251) (lf 855777398023864346) (lf 3326251) (lf 3326251))) (node (node (lf 15944730714125) (lf 15435874362) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 1116992771199811638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892553) (lf 1130534362850115672) (lf 1892553) (lf 1892553)) (node (lf 3490145) (lf 12348604452) (lf 3490145) (lf 3490145))) (node (node (lf 819750800901554310) (lf 774704903854850076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 8486421118188385828936) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 8191237149027105013768) (lf 811059) (lf 811059)) (node (lf 12885426187) (lf 122058139484240) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644137080) (lf 1071975465952673862) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 1116978477548388380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 8412679180088710447180) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 693631310845132812) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217805837) (lf 6040272907) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840787) (lf 954873077803057192) (lf 3959840787) (lf 3959840787)) (node (lf 8120901717) (lf 1130525561656688652) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 792714903646765076) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 136349911810076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441873584) (lf 8412679162496524402732) (lf 140750441873584) (lf 140750441873584)) (node (lf 6913040483) (lf 1130525563401519142) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 91264163037216) (lf 3375425) (lf 3375425))) (node (node (lf 6375596059) (lf 116561923440716) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 1053954470104891450) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224435015574619766954) (lf 74769206870024) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3359091) (lf 909828290939273254) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7158066364012550996100) (lf 1116978478555529244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 8412634117704157593628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916691) (lf 9150639019429028773972) (lf 14295916691) (lf 14295916691)) (node (lf 206716307144792) (lf 76971182915596) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 385055) (lf 109960491647048) (lf 385055) (lf 385055)) (node (lf 1396180759362289686) (lf 128649974726696) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 52232909840411) (lf 1130514567211335702) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 101165136347158) (lf 3326231) (lf 3326231))) (node (node (lf 10256632915856606773254) (lf 105564659515436) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55530236715075) (lf 1035927976698921014) (lf 55530236715075) (lf 55530236715075)) (node (lf 59930162274341) (lf 138000521101360) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490121) (lf 111063425695776) (lf 3490121) (lf 3490121))) (node (node (lf 2617548835) (lf 128657222615126) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 1117018059967332410) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 972852292208590856) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 972878685991010346) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 128652189450280) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 8634112140179386712092) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 138004682154094) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105565) (lf 855780695619272716) (lf 2105565) (lf 2105565))) (node (node (lf 1695903) (lf 116557561413716) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 963864884029112364) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 1130525562596212762) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 999881586957221910) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 12214550582) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840344261) (lf 8412634131997808754742) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400238163494748198) (lf 138003609010270) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359063) (lf 972868784883023908) (lf 3359063) (lf 3359063))) (node (node (lf 30239321546787) (lf 954848888546983964) (lf 30239321546787) (lf 30239321546787)) (node (lf 51132458688525) (lf 8634031095177303195712) (lf 51132458688525) (lf 51132458688525)) (node (lf 2105583) (lf 101164197134344) (lf 2105583) (lf 2105583)) (node (lf 10470088732) (lf 12752191558) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 79174032212100) (lf 1035922481355735084) (lf 79174032212100) (lf 79174032212100)) (node (lf 11215841098488869093392) (lf 105557411708968) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 137997836746760) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3252619) (lf 972854491232206860) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 1053968765702455398) (lf 11879456905) (lf 11879456905)) (node (lf 864796144030826654) (lf 8486403088396713525292) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967029918) (lf 138000520839204) (lf 14967029918) (lf 14967029918)) (node (lf 3178801) (lf 909828290133966874) (lf 3178801) (lf 3178801))) (node (node (lf 85837127663781805736280076) (lf 112163071557696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 918839882200645690) (lf 47834058006599) (lf 47834058006599)) (node (lf 16711983305) (lf 7969624018563054534664) (lf 16711983305) (lf 16711983305)) (node (lf 3391845) (lf 122058542137380) (lf 3391845) (lf 3391845))) (node (node (lf 8486322024707295297670) (lf 9150359765465805717532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062962225558880396) (lf 954873078205808712) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023651) (lf 8191264170624869285896) (lf 2023651) (lf 2023651)) (node (lf 13422911560) (lf 972885284402954308) (lf 13422911560) (lf 13422911560))))) (node (node (node (node (lf 1335429) (lf 85765799510027) (lf 8781650096957661364312) (lf 1335429)) (node (lf 783720904639398026) (lf 864776896402423836) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448841) (lf 1117004865827717196) (lf 5436448841) (lf 5436448841)) (node (lf 974903) (lf 828747003226963980) (lf 974903) (lf 974903))) (node (node (lf 81000834017453136398098436) (lf 126453166161978) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12282388643) (lf 112156226453544) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 1130494775867523092) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260687) (lf 104463537405972) (lf 3260687) (lf 3260687))) (node (node (lf 1243039678052057092) (lf 12885426216) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 5033746499) (lf 1116987273641672748) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 138001461362730) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 104465013489696) (lf 3522881) (lf 3522881))) (node (node (lf 14966579355) (lf 126457528238156) (lf 14966579355) (lf 14966579355)) (node (lf 12101460473106039078920) (lf 1026937269984591930) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315742765) (lf 882780298318970888) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 1071957877524906022) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 94560953106443) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 954848888949997596) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1117010363385856086) (lf 1744981) (lf 1744981)) (node (lf 16711884985) (lf 76971182948364) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187979) (lf 1053952273296474184) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 7084369473998944649260) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765561280206010400794) (lf 137999044313114) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3277083) (lf 828753600967917590) (lf 3277083) (lf 3277083))) (node (node (lf 118209782210711) (lf 117659287601196) (lf 118209782210711) (lf 118209782210711)) (node (lf 55531042054213) (lf 7896071254737473241142) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 16845832262) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342667) (lf 107756837699616) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 15704342618) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 7822320312737077985344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 747672309632122888) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539325) (lf 999903582290165802) (lf 3539325) (lf 3539325)))) (node (node (node (lf 188423) (lf 94561892663303) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 918828887084204072) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573217476) (lf 1130488177992351752) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 210014640652382) (lf 101164465651724) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1140957193) (lf 117656804606038) (lf 1140957193) (lf 1140957193)) (node (lf 32439015923739) (lf 1053936877918699564) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510263619740) (lf 138000118136864) (lf 121510263619740) (lf 121510263619740)) (node (lf 3309863) (lf 972862187813208090) (lf 3309863) (lf 3309863))) (node (node (lf 86871888846986) (lf 136351656640566) (lf 86871888846986) (lf 86871888846986)) (node (lf 125908377247941) (lf 8486457137089800208438) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 138002265882694) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 972870983906312228) (lf 3440987) (lf 3440987))) (node (node (lf 56628540137507) (lf 1053928081825529884) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388872717) (lf 1035933474257322048) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753462198448) (lf 882809989696618504) (lf 140753462198448) (lf 140753462198448)) (node (lf 11543863340) (lf 107764488126532) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1138699) (lf 100064886734902) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 6040272936) (lf 11879702701) (lf 11879702701)) (node (lf 999917878962176150) (lf 1130484879725854732) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3449251) (lf 855768601528057876) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 94568469331996) (lf 1812111379) (lf 1812111379)) (node (lf 864796144030826654) (lf 7896125292435443646508) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376104025) (lf 138002265882660) (lf 6376104025) (lf 6376104025)) (node (lf 3309873) (lf 972881983452151834) (lf 3309873) (lf 3309873))) (node (node (lf 121506572230797) (lf 125357211287616) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 1035933474257109050) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084331) (lf 666607516339306504) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539301) (lf 118753161953316) (lf 3539301) (lf 3539301))) (node (node (lf 26940786647049) (lf 7822239228152575868956) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 1026930672914874440) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 8191327221019652587528) (lf 2056403) (lf 2056403)) (node (lf 14228217940) (lf 118760007204944) (lf 14228217940) (lf 14228217940)))))) (node (node (node (node (node (lf 286725) (lf 15301927012) (lf 972885277557702724) (lf 286725)) (node (lf 58827026571307) (lf 900805692213379100) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 9150639012831959007304) (lf 5302214727) (lf 5302214727)) (node (lf 1126035161941164210) (lf 666609715362562060) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1155211) (lf 1026920777309929483) (lf 1155211) (lf 1155211)) (node (lf 12953460881) (lf 918839882200645672) (lf 12953460881) (lf 12953460881)) (node (lf 1777753) (lf 1130494775330652172) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 104463537012756) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 112160655638556) (lf 10403094675) (lf 10403094675)) (node (lf 175926222913568) (lf 9150503889449974857772) (lf 175926222913568) (lf 175926222913568)) (node (lf 6241853473) (lf 1130500274633703462) (lf 6241853473) (lf 6241853473)) (node (lf 3522871) (lf 84667764621338) (lf 3522871) (lf 3522871))) (node (node (lf 990878240020267148) (lf 116561655005256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964805) (lf 1053952271081603130) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355929156955920744490) (lf 7231799291609604079624) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3391851) (lf 855777398829170726) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597575) (lf 954848892238331932) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 7822320292945868685340) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 963886874530332756) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 7969687071156861091852) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479093893) (lf 963875879145439243) (lf 112710479093893) (lf 112710479093893)) (node (lf 1458324) (lf 116554273030184) (lf 1458324) (lf 1458324)) (node (lf 136354006221012) (lf 137998775877654) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277077) (lf 909808493958610964) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670533) (lf 737320) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624713411) (lf 9150638997438796218412) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 972870985852846122) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 107764488110112) (lf 3162439) (lf 3162439))) (node (node (lf 2214846493) (lf 125358553464916) (lf 2214846493) (lf 2214846493)) (node (lf 118760746287240) (lf 1117010363385823290) (lf 118760746287240) (lf 118760746287240)) (node (lf 15906726117) (lf 999873890375434248) (lf 15906726117) (lf 15906726117)) (node (lf 3473785) (lf 7969876236634862157862) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483200005) (lf 109960223064104) (lf 2483200005) (lf 2483200005)) (node (lf 129754184654988) (lf 9150548916650155622428) (lf 129754184654988) (lf 129754184654988)) (node (lf 102762974708232082422267924) (lf 1053968763756265562) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 892989) (lf 747674509326467084) (lf 892989) (lf 892989))) (node (node (lf 1302667) (lf 112156226453515) (lf 1302667) (lf 1302667)) (node (lf 135802102669463) (lf 819749696221659180) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869901) (lf 1130500273828397082) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 101165136658454) (lf 3522845) (lf 3522845))) (node (node (lf 50029859676187) (lf 136350985551916) (lf 50029859676187) (lf 50029859676187)) (node (lf 112713432342723) (lf 900819987072614454) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 138004682702958) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 111056043720736) (lf 3244369) (lf 3244369))) (node (node (lf 1017911383730471075) (lf 136354877866086) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1053955576194228362) (lf 7822338327135587500096) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13503516619794991923246) (lf 855777396815904776) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3473791) (lf 7969876242132420296752) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1368199) (lf 900814492802809900) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 1053936877918584872) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1130496974085505032) (lf 1761367) (lf 1761367)) (node (lf 17249018049) (lf 882782498147827724) (lf 17249018049) (lf 17249018049))) (node (node (lf 3288473609) (lf 125351037190155) (lf 3288473609) (lf 3288473609)) (node (lf 1414162721943142426) (lf 7896071249239915102252) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376054863) (lf 16844898336) (lf 6376054863) (lf 6376054863)) (node (lf 3244331) (lf 828753601236353050) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236557) (lf 14362001466) (lf 18143888236557) (lf 18143888236557)) (node (lf 7822338331541218279556) (lf 9150548930943806783542) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 1130534361910591562) (lf 1892581) (lf 1892581)) (node (lf 3375457) (lf 972874282441244708) (lf 3375457) (lf 3375457))) (node (node (lf 88859811120685952419553286) (lf 7379472334386467536924) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793849541) (lf 9150639008433912496192) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 882780298453483528) (lf 974931) (lf 974931)) (node (lf 475147) (lf 122058139484230) (lf 475147) (lf 475147))))) (node (node (node (node (lf 286739) (lf 16643981319) (lf 118753162035270) (lf 286739)) (node (lf 58827831861283) (lf 1026906483658801180) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 8634031101774372962380) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 855766401967898636) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 105557411708939) (lf 1155085) (lf 1155085)) (node (lf 3691405347) (lf 1053947873035026472) (lf 3691405347) (lf 3691405347)) (node (lf 8120901719) (lf 137998105100300) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 81369229459476) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 125354795368476) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231119024) (lf 8634031084182186917932) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585318751787155488) (lf 137999849930790) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3506491) (lf 5369004064) (lf 3506491) (lf 3506491))) (node (node (lf 2214846487) (lf 126457259802696) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964745) (lf 112156226453562) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234498250) (lf 693629111553441800) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3309935) (lf 104465954029606) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335443) (lf 85771235835932) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 7822338307344378200092) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 1053958868151517268) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583256) (lf 104463000141836) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046280383705464964) (lf 954873081494143048) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 1117010363385823272) (lf 65424633159703) (lf 65424633159703)) (node (lf 52233044189211) (lf 138001058545686) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227927) (lf 8191327227616722354196) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 16643981352) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 954863182198292534) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 138001461411888) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293511) (lf 118759604551712) (lf 3293511) (lf 3293511))) (node (node (lf 4362346513) (lf 14362034262) (lf 4362346513) (lf 4362346513)) (node (lf 50032947060803) (lf 136347495645242) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941709) (lf 882780298319003656) (lf 1941709) (lf 1941709)) (node (lf 3219847) (lf 8191327237512327004198) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 9328869416) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 1116978477548650524) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 9150639029324633423974) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056429) (lf 7453250294686092181516) (lf 2056429) (lf 2056429))) (node (node (lf 1433735) (lf 1117004867103031372) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 900814488306401324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761885) (lf 137999044624410) (lf 761885) (lf 761885)) (node (lf 3195173) (lf 82468741365782) (lf 3195173) (lf 3195173))) (node (node (lf 50029859659795) (lf 112162400469046) (lf 50029859659795) (lf 50029859659795)) (node (lf 125907840311491) (lf 7822338321638029361206) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427854647335) (lf 138002266832970) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424597) (lf 765703198936973348) (lf 3424597) (lf 3424597))) (node (node (lf 88255274378863047984037892) (lf 85765799608348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921925) (lf 7896161332227578953792) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 7969786148149640167432) (lf 16040911055) (lf 16040911055)) (node (lf 85771235328007) (lf 8191327243009885143088) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 9740205138888510980100) (lf 94564040146951) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416605737) (lf 954863182198259752) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 1130511267736879112) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 909804095912099852) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 136348770959450) (lf 5436219409) (lf 5436219409)) (node (lf 4362575917) (lf 7527172396562072010796) (lf 4362575917) (lf 4362575917)) (node (lf 6376087639) (lf 138004682096672) (lf 6376087639) (lf 6376087639)) (node (lf 3391789) (lf 765696604417376282) (lf 3391789) (lf 3391789))) (node (node (lf 18143888187405) (lf 15704342586) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172896167501956) (lf 8634103147273783115830) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16711999689) (lf 1130534363252768862) (lf 16711999689) (lf 16711999689)) (node (lf 3514795) (lf 12348686372) (lf 3514795) (lf 3514795))) (node (node (lf 1035923583015338118) (lf 8412490002516081475612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 8633995070778330677320) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 74772159971336) (lf 679987) (lf 679987)) (node (lf 13422362631) (lf 999917876880851032) (lf 13422362631) (lf 13422362631))))) (node (node (node (node (lf 1106053) (lf 85771235426332) (lf 8191327257303536304202) (lf 1106053)) (node (lf 96218878664867) (lf 7379562406379015110684) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 1026932871938129996) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 125351036928011) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499315) (lf 1026930672914726952) (lf 1499315) (lf 1499315)) (node (lf 66526426865737) (lf 1130534357749841932) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 7969786154746709934100) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 11543085096) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 1026915279752085548) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1130534359494672422) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 91264834125856) (lf 3408193) (lf 3408193))) (node (node (lf 6375596055) (lf 117661435084876) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852041) (lf 1117004865827602490) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 747672307484590088) (lf 1941613) (lf 1941613)) (node (lf 3391859) (lf 101166210482214) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1089541) (lf 1116978478823964700) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 8486421093999130017820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134467) (lf 1026938369496268886) (lf 14430134467) (lf 14430134467)) (node (lf 16712130745) (lf 972854491231813644) (lf 16712130745) (lf 16712130745))) (node (node (lf 647199) (lf 1026930675532202056) (lf 647199) (lf 647199)) (node (lf 1396180759362191382) (lf 136347495645224) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 12765570287955625001034) (lf 137998776270870) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162395) (lf 82468741054486) (lf 3162395) (lf 3162395))) (node (node (lf 10256777031044682629126) (lf 109962706092076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55530505150531) (lf 7379562420672666271798) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134604257418382426180) (lf 1130525564072607792) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195211) (lf 12751339552) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 136353804124246) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1053968763756265530) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 6272640657369000624136) (lf 15906480301) (lf 15906480301)) (node (lf 3441021) (lf 909831589742592042) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221666949) (lf 136348502523944) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 94561892663336) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237781) (lf 1130480481410842632) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 7969786150348663422988) (lf 1941725) (lf 1941725))) (node (node (lf 1695919) (lf 1026937272601968724) (lf 1695919) (lf 1695919)) (node (lf 16711688377) (lf 94564040261676) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 1130534358689366042) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 765696601867157530) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 125356540198966) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377215173) (lf 8486421108292781178934) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911075) (lf 138004682752110) (lf 16040911075) (lf 16040911075)) (node (lf 3490135) (lf 792726996127137828) (lf 3490135) (lf 3490135))) (node (node (lf 30239724216359) (lf 85767947091996) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 9150539929242110165056) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958065) (lf 101164197216264) (lf 1958065) (lf 1958065)) (node (lf 10470121500) (lf 12752191568) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 900799099506311300) (lf 1053936880133685292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11215908654132681342992) (lf 109955995090984) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 1130522262853320712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 8191327223218675843084) (lf 3260675) (lf 3260675))) (node (node (lf 96766755176584) (lf 1053968765970890854) (lf 96766755176584) (lf 96766755176584)) (node (lf 105565935550638) (lf 8633977040986658373676) (lf 105565935550638) (lf 105565935550638)) (node (lf 14966964382) (lf 16845832228) (lf 14966964382) (lf 14966964382)) (node (lf 3211569) (lf 101165405175834) (lf 3211569) (lf 3211569))) (node (node (lf 85837127663780156267462668) (lf 116561118134336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56630151028807) (lf 954868679756480570) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040009) (lf 666607513789169672) (lf 2040009) (lf 2040009)) (node (lf 3424613) (lf 107757508788260) (lf 3424613) (lf 3424613))) (node (node (lf 26940786663461) (lf 819740897981153308) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097464460) (lf 9150539933640156676168) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023635) (lf 972852292208951304) (lf 2023635) (lf 2023635)) (node (lf 13691314252) (lf 12751339590) (lf 13691314252) (lf 13691314252))))) (node (node (node (node (lf 1597573) (lf 864776894657298443) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 8412580074508629049372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448785) (lf 8486529206778466173004) (lf 5436448785) (lf 5436448785)) (node (lf 7986798647) (lf 855768600991186956) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293082253) (lf 128649974464523) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 1026932871938015272) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043081) (lf 1130496974890811412) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293455) (lf 999903580813770772) (lf 3293455) (lf 3293455))) (node (node (lf 10182981046450943836164) (lf 13422362664) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5570617411) (lf 8486529189186280128556) (lf 5570617411) (lf 5570617411)) (node (lf 15772459235) (lf 1130511270018580522) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 96761721258016) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 128656551526476) (lf 12819095703) (lf 12819095703)) (node (lf 14564270277) (lf 1035944469373550650) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 74771488571400) (lf 7315693645) (lf 7315693645)) (node (lf 3375481) (lf 882809991709884454) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630585349) (lf 94567328481320) (lf 4630585349) (lf 4630585349)) (node (lf 96768634470540) (lf 8412670146501176623132) (lf 96768634470540) (lf 96768634470540)) (node (lf 51132995625029) (lf 8486529212276024311894) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315055288) (lf 972854491231846412) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1187975) (lf 1117002667811340360) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 7379517379178834346028) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 137999044345882) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293467) (lf 747680006884605974) (lf 3293467) (lf 3293467))) (node (node (lf 819742003734659206) (lf 11543461932) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042086981) (lf 864791190053584950) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604257418382180388) (lf 138002266783818) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391821) (lf 107757508788256) (lf 3391821) (lf 3391821))) (node (node (lf 12013854883) (lf 16643981402) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 900825484630753344) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960527) (lf 747672310303211528) (lf 7449960527) (lf 7449960527)) (node (lf 3359103) (lf 8191327239711350259754) (lf 3359103) (lf 3359103)))) (node (node (node (lf 319495) (lf 94561892663307) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 954857684640038952) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573217428) (lf 74774642688008) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 25636552814) (lf 104463000453132) (lf 25636552814) (lf 25636552814))) (node (node (lf 2214731789) (lf 117653784674315) (lf 2214731789) (lf 2214731789)) (node (lf 1414163272303001642) (lf 1116987273641410604) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1826911) (lf 138000520839200) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 765696601867190298) (lf 3424553) (lf 3424553))) (node (node (lf 85772310036618) (lf 12885426234) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111747289221) (lf 8634031089679745056822) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 16844980294) (lf 16577781927) (lf 16577781927)) (node (lf 3473755) (lf 1071950177184858148) (lf 3473755) (lf 3473755))) (node (node (lf 56628540203047) (lf 1116978477548240924) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458639373) (lf 1053947873035239488) (lf 51132458639373) (lf 51132458639373)) (node (lf 974965) (lf 104462732017672) (lf 974965) (lf 974965)) (node (lf 12214919222) (lf 107764488208452) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 106507) (lf 864791188308672523) (lf 106507) (lf 106507)) (node (lf 12953460911) (lf 125351036928040) (lf 12953460911) (lf 12953460911)) (node (lf 9076798002144061571222) (lf 1130485979237498892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 693635711173345300) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (node (lf 105015575691422) (lf 918828888023990316) (lf 105015575691422) (lf 105015575691422)) (node (lf 6376103969) (lf 16844980260) (lf 6376103969) (lf 6376103969)) (node (lf 3359031) (lf 999903581216423962) (lf 3359031) (lf 3359031))) (node (node (lf 121506572181645) (lf 126456722931776) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768226848774) (lf 1116998268757737530) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076801099) (lf 666607517010395144) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424615) (lf 118753162035236) (lf 3424615) (lf 3424615))) (node (node (lf 1333091880732508196) (lf 819740900128636956) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465227) (lf 1053952271081750600) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 8781623031379431981064) (lf 2056371) (lf 2056371)) (node (lf 14362402902) (lf 122058542137424) (lf 14362402902) (lf 14362402902)))))) (node (node (node (node (node (lf 548869) (lf 15436144742) (lf 909834882237677636) (lf 548869)) (node (lf 58826892337187) (lf 918820090991296540) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 954875277229064268) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 666609716033650700) (lf 991349) (lf 991349))) (node (node (lf 1269899) (lf 1026920779927552054) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 954868679756480552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973401685) (lf 1130496974353940492) (lf 5973401685) (lf 5973401685)) (node (lf 3227913) (lf 81368558338068) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 116558702215196) (lf 12013707411) (lf 12013707411)) (node (lf 1441187618913386528) (lf 954857685043019820) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 5973352481) (lf 101166210785318) (lf 5973352481) (lf 5973352481)) (node (lf 3359035) (lf 8191327230915257237530) (lf 3359035) (lf 3359035))) (node (node (lf 120956816359564) (lf 117661166649416) (lf 120956816359564) (lf 120956816359564)) (node (lf 40136939708425) (lf 1117002666804314170) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900137643) (lf 675614716265152520) (lf 130307900137643) (lf 130307900137643)) (node (lf 3441003) (lf 828759099599880230) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204363) (lf 963856091224653852) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 900805693421453340) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 9150548947436481200212) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 8191048000041778364428) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552966797) (lf 105559156588555) (lf 112711552966797) (lf 112711552966797)) (node (lf 1507476) (lf 1026937269984591912) (lf 1507476) (lf 1507476)) (node (lf 1117012018962530504) (lf 1130494776001740822) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293461) (lf 7969903248337021779988) (lf 3293461) (lf 3293461))) (node (node (lf 14295474325) (lf 15301640232) (lf 14295474325) (lf 14295474325)) (node (lf 14161584323) (lf 864791188308705334) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1130525563669954602) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 12348604448) (lf 3211591) (lf 3211591))) (node (node (lf 4362346527) (lf 126458065109076) (lf 4362346527) (lf 4362346527)) (node (lf 1663051) (lf 125351037190202) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 747672307484622856) (lf 15906726093) (lf 15906726093)) (node (lf 3506553) (lf 91264834388006) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630683653) (lf 112159246352424) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 1026906483659063324) (lf 1433647) (lf 1433647)) (node (lf 102762974726246480931749908) (lf 1117019159478976602) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 761917) (lf 828755799320117260) (lf 761917) (lf 761917))) (node (node (lf 1433739) (lf 112159514902604) (lf 1433739) (lf 1433739)) (node (lf 105015642742935) (lf 8412535047308448284716) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869853) (lf 138001058578458) (lf 6241869853) (lf 6241869853)) (node (lf 3178785) (lf 101165136740374) (lf 3178785) (lf 3178785))) (node (node (lf 32437539397651) (lf 12214288438) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111478853827) (lf 8412616117599299239990) (lf 117111478853827) (lf 117111478853827)) (node (lf 56631493189671) (lf 138001864179780) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 118753162035232) (lf 3342673) (lf 3342673))) (node (node (lf 24741763391493) (lf 136355146301546) (lf 24741763391493) (lf 24741763391493)) (node (lf 1053954476615417994) (lf 7896125303430559924288) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943847) (lf 828759097586614280) (lf 16040943847) (lf 16040943847)) (node (lf 3506559) (lf 96762392526896) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 918828891043889196) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 1116987273641295912) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1130500272620437512) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105537) (lf 7969876222341210996748) (lf 2105537) (lf 2105537))) (node (node (lf 5435957257) (lf 125353654517850) (lf 5435957257) (lf 5435957257)) (node (lf 4362575931) (lf 864785692495446060) (lf 4362575931) (lf 4362575931)) (node (lf 778327) (lf 138002265882656) (lf 778327) (lf 778327)) (node (lf 3260715) (lf 747682205236772890) (lf 3260715) (lf 3260715))) (node (node (lf 33537319477275) (lf 737338) (lf 33537319477275) (lf 33537319477275)) (node (lf 8412634141899923931268) (lf 1026920777310224438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023753) (lf 138003608223824) (lf 15504023753) (lf 15504023753)) (node (lf 3408225) (lf 12752191524) (lf 3408225) (lf 3408225))) (node (node (lf 88859811120685952352403462) (lf 7527046286976412385308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 7822338331533634011208) (lf 130305886871749) (lf 130305886871749)) (node (lf 974899) (lf 882780299124572168) (lf 974899) (lf 974899)) (node (lf 1138746) (lf 111063023091786) (lf 1138746) (lf 1138746))))) (node (node (node (node (lf 548883) (lf 16644104312) (lf 122052099571782) (lf 548883)) (node (lf 90068884478223274941366282) (lf 1035913683047759900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 9150539935839179931724) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 675616915288408076) (lf 991351) (lf 991351))) (node (node (lf 42334217707533) (lf 112155286781963) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691405331) (lf 1116998268757737512) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882121) (lf 1130514566540247052) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178765) (lf 747678907372978196) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (node (lf 140750441922744) (lf 9150539918246993887276) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585317652275527712) (lf 1130514568285077542) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3522875) (lf 101166210138144) (lf 3522875) (lf 3522875))) (node (node (lf 6375612447) (lf 128656283091016) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852101) (lf 1026932871938015290) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234498218) (lf 6272586614173472079880) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3342703) (lf 882806693175001126) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597587) (lf 1026906486276390940) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 7896125283639350624284) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 1117009263874228308) (lf 14430150867) (lf 14430150867)) (node (lf 206716307161204) (lf 76970511826956) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7527046286980775231620) (lf 963880280480464968) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1396146124410372118) (lf 125351037190184) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 51133398278171) (lf 138001461198870) (lf 51133398278171) (lf 51133398278171)) (node (lf 3277079) (lf 693636810684973078) (lf 3277079) (lf 3277079))) (node (node (lf 47832446984211) (lf 100067101294636) (lf 47832446984211) (lf 47832446984211)) (node (lf 1017928978064244931) (lf 100061598400566) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1876069) (lf 138000521019440) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 122058139484192) (lf 3342663) (lf 3342663))) (node (node (lf 10625612834976808796176) (lf 125358687682646) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829040083011) (lf 1035953265466703930) (lf 58829040083011) (lf 58829040083011)) (node (lf 1941677) (lf 74771488604168) (lf 1941677) (lf 1941677)) (node (lf 3375485) (lf 855780697632538666) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221568645) (lf 125353654517800) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 8486529180390187106332) (lf 3154468903) (lf 3154468903)) (node (lf 121510330785941) (lf 137998776573974) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056413) (lf 7969759128750899150860) (lf 2056413) (lf 2056413))) (node (node (lf 1695879) (lf 963886877550231636) (lf 1695879) (lf 1695879)) (node (lf 9076653868811560468630) (lf 918828887084318764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 1130514567479771162) (lf 6241820749) (lf 6241820749)) (node (lf 3260709) (lf 909809593470238742) (lf 3260709) (lf 3260709))) (node (node (lf 50031738740763) (lf 116560447045686) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182403) (lf 7896125297933001785398) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 16845881424) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473749) (lf 101166210138148) (lf 3473749) (lf 3473749))) (node (node (lf 10773348921001831055364) (lf 900805692213231644) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162635) (lf 954868680159297600) (lf 59928820162635) (lf 59928820162635)) (node (lf 1076488969238724782) (lf 104465953783816) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 9060024331) (lf 8781623053369664536624) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 79791760605864921497911300) (lf 94567328858156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416572945) (lf 100061598367784) (lf 35737416572945) (lf 35737416572945)) (node (lf 47834326425623) (lf 137997836664840) (lf 47834326425623) (lf 47834326425623)) (node (lf 3219847) (lf 8191264172823892541452) (lf 3219847) (lf 3219847))) (node (node (lf 9731940489) (lf 1053967666459263076) (lf 9731940489) (lf 9731940489)) (node (lf 4362575901) (lf 900814489514475564) (lf 4362575901) (lf 4362575901)) (node (lf 14967029966) (lf 137999849668644) (lf 14967029966) (lf 14967029966)) (node (lf 3457325) (lf 8191120065332397817882) (lf 3457325) (lf 3457325))) (node (node (lf 51129505521677) (lf 16643981370) (lf 51129505521677) (lf 51129505521677)) (node (lf 47833655337027) (lf 9150611981338590085174) (lf 47833655337027) (lf 47833655337027)) (node (lf 2040037) (lf 5682227753418909384712) (lf 2040037) (lf 2040037)) (node (lf 3539297) (lf 118759604551716) (lf 3539297) (lf 3539297))) (node (node (lf 1035927981061849222) (lf 8486276978811053899804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097464516) (lf 9150503904843137646664) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13651122103079349665842) (lf 972852292208869384) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 13422878792) (lf 107764890779716) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 1138821) (lf 774704907143184412) (lf 999917870841004112) (lf 1138821)) (node (lf 129204227498147) (lf 7527136358968959959068) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465229) (lf 1035940071327088716) (lf 5436465229) (lf 5436465229)) (node (lf 974951) (lf 6272586616372495335436) (lf 974951) (lf 974951))) (node (node (lf 81000833945388945089052676) (lf 125353654517818) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466531) (lf 1117002666804314152) (lf 1466531) (lf 1466531)) (node (lf 8120901705) (lf 1130488178797658132) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 101165002440724) (lf 3211535) (lf 3211535))) (node (node (lf 1243008891726479364) (lf 12214255656) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4765294659) (lf 1035922479141044268) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 1130500274902138922) (lf 6778806339) (lf 6778806339)) (node (lf 3440961) (lf 972868784883023904) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 13690945612) (lf 10671579287) (lf 10671579287)) (node (lf 12101460473106039095364) (lf 963886874261880890) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315742821) (lf 792708304429383688) (lf 7315742821) (lf 7315742821)) (node (lf 3424627) (lf 972878685722574886) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 94560953106439) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 8633995046589074866204) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134419) (lf 1035945568885227606) (lf 14430134419) (lf 14430134419)) (node (lf 17249018073) (lf 765688905285795852) (lf 17249018073) (lf 17249018073))) (node (node (lf 647215) (lf 1035937874518523976) (lf 647215) (lf 647215)) (node (lf 105015777091763) (lf 1117021358502264872) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287955625000986) (lf 1130525562327777302) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195163) (lf 765694402843934742) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 112161729380396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412161093) (lf 7527136373262611120182) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382426148) (lf 1130534360165761072) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244363) (lf 118760007204896) (lf 3244363) (lf 3244363))) (node (node (lf 2886000675) (lf 15301640282) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1117021358502264890) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 828753600028393480) (lf 1957999) (lf 1957999)) (node (lf 3473789) (lf 104465013801002) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1105927) (lf 136348770959400) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 864785690750451752) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 1130484879457419272) (lf 119311307415701) (lf 119311307415701)) (node (lf 140754267504860) (lf 104465953816588) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 7600842271574581133446) (lf 1053958870366240852) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 1026915279751823404) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 16844619808) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 104463939665946) (lf 3227943) (lf 3227943))) (node (node (lf 87421711769747) (lf 126456051843126) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111478853765) (lf 9150503894947532996662) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007335) (lf 107759991914564) (lf 15504007335) (lf 15504007335)) (node (lf 3359067) (lf 104465013489700) (lf 3359067) (lf 3359067))) (node (node (lf 56628540153895) (lf 1026906483658653724) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140421) (lf 963875879414054976) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941681) (lf 972878683709308936) (lf 1941681) (lf 1941681)) (node (lf 1105960) (lf 118760007991384) (lf 1105960) (lf 1105960)))) (node (node (node (lf 109960357789828) (lf 1116987274916986924) (lf 109960357789828) (lf 109960357789828)) (node (lf 11215908654132681310224) (lf 112155286781992) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610110881943) (lf 1130525561388253192) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 675621313334919188) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 1117021359777448042) (lf 1204243) (lf 1204243)) (node (lf 105565935550622) (lf 9150485875051465343020) (lf 105565935550622) (lf 105565935550622)) (node (lf 122609909481630) (lf 16845881380) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244337) (lf 999900282681540634) (lf 3244337) (lf 3244337))) (node (node (lf 85837127663781805736230924) (lf 117660629778496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687899719) (lf 105559156588602) (lf 56630687899719) (lf 56630687899719)) (node (lf 136354878750920) (lf 828743704423596040) (lf 136354878750920) (lf 136354878750920)) (node (lf 3457381) (lf 972885277557686308) (lf 3457381) (lf 3457381))) (node (node (lf 22542605918217) (lf 7084369465202851627036) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 963880277460566088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 999873890375827464) (lf 2023603) (lf 2023603)) (node (lf 13691347020) (lf 118760007204934) (lf 13691347020) (lf 13691347020))))) (node (node (node (node (lf 1138823) (lf 900805696709787676) (lf 1138823) (lf 1138823)) (node (lf 1053937981860438154) (lf 8486367050803601473564) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436416017) (lf 8634103159368411021388) (lf 5436416017) (lf 5436416017)) (node (lf 16712130775) (lf 693631313126834188) (lf 16712130775) (lf 16712130775))) (node (node (lf 112710479126669) (lf 128652189450298) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416606357) (lf 1035940071326973992) (lf 12416606357) (lf 12416606357)) (node (lf 136903762026697) (lf 138001461182484) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326223) (lf 882786895523250196) (lf 3326223) (lf 3326223))) (node (node (lf 10537312403) (lf 13690830888) (lf 10537312403) (lf 10537312403)) (node (lf 6644359235) (lf 8634103141776224976940) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 138000118366250) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 96762392346656) (lf 3178821) (lf 3178821))) (node (node (lf 14966579351) (lf 136353133035596) (lf 14966579351) (lf 14966579351)) (node (lf 119310502109321) (lf 1117009263874179130) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693613) (lf 909801896485847048) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 972881984257458214) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409392645) (lf 100064886702120) (lf 1409392645) (lf 1409392645)) (node (lf 129754184655018) (lf 8486457122796149047324) (lf 129754184655018) (lf 129754184655018)) (node (lf 51133264076869) (lf 9150611998930776129622) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056427) (lf 6272640659568023879692) (lf 2056427) (lf 2056427))) (node (node (lf 1302673) (lf 1117002668079775816) (lf 1302673) (lf 1302673)) (node (lf 135802505339063) (lf 7527091331768779194412) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810525) (lf 1130494776270176282) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 792716003158392854) (lf 3375389) (lf 3375389))) (node (node (lf 963857191810515078) (lf 125355869110316) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55530505150469) (lf 8412580088802280210486) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789637) (lf 12348989520) (lf 15369789637) (lf 15369789637)) (node (lf 3457357) (lf 972885277557686304) (lf 3457357) (lf 3457357))) (node (node (lf 15235080355) (lf 126459138850916) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 8486403099391829803072) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960495) (lf 7969741112153366380552) (lf 7449960495) (lf 7449960495)) (node (lf 3383707) (lf 972878686393663536) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 94567328596012) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 963864884028997672) (lf 12819226795) (lf 12819226795)) (node (lf 972894631594852500) (lf 137997836353544) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 25636552798) (lf 909831587729326092) (lf 25636552798) (lf 25636552798))) (node (node (lf 3288473613) (lf 117657073041494) (lf 3288473613) (lf 3288473613)) (node (lf 1414163272303001626) (lf 7379562415175108132908) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6376087639) (lf 12348989472) (lf 6376087639) (lf 6376087639)) (node (lf 3457321) (lf 792718200034066458) (lf 3457321) (lf 3457321))) (node (node (lf 86871821664394) (lf 13422362682) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311429) (lf 8412679167994082541622) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 138003608223814) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 101166881308708) (lf 3490139) (lf 3490139))) (node (node (lf 88858040197222780681601030) (lf 6715389547731715719196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947140) (lf 1116998268757950528) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958547) (lf 104462732099592) (lf 958547) (lf 958547)) (node (lf 12214951990) (lf 972885284000301124) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 221195) (lf 900819990092513334) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 128649974464552) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108004270019068054) (lf 1130488178260787212) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3547567) (lf 7969687075554907602964) (lf 3547567) (lf 3547567))) (node (node (lf 3422740499) (lf 10469457948) (lf 3422740499) (lf 3422740499)) (node (lf 1581121) (lf 8412634126500250615852) (lf 1581121) (lf 1581121)) (node (lf 6376071249) (lf 138003608223780) (lf 6376071249) (lf 6376071249)) (node (lf 3408183) (lf 882790194058133530) (lf 3408183) (lf 3408183))) (node (node (lf 86321998758028) (lf 128655746220096) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768159698950) (lf 918844280247222330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 7969660047360073564168) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 999917870841004068) (lf 3457383) (lf 3457383))) (node (node (lf 1333091880732508168) (lf 8412535038512355262492) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5436465223) (lf 1117002666804461640) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 8781650052977196253192) (lf 1859795) (lf 1859795)) (node (lf 14362435670) (lf 999917877283504216) (lf 14362435670) (lf 14362435670)))))))
set_option maxRecDepth 524288 in
private def p28305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43a63d586a88cdf016c33750e780b600ec07190e580d642f605c90afa15e1a0a6a2c471026d1aee3c586ba992b192c05f8d6a841b193431f820d192a021413f82631a8a08fc0dd82229a8b09fc6a2883b86120aec17a427f9a02325413f8d15107607dc872483ba17a20ea871c2a905fe436241dcd011a2a06cc02e8c95010a09fc10690e31a6e096411c8d290102093c873883b05fa0be4154830903be1b5c3cd90cd0d32035c1fd80b89077083464a82391a52093c040805d034235b485480b90d3219cc36b8681055220ea873cc9519da09fc07190e598f2012c825483b90760bd2871cd011a2a06cc64a8085041a0894326863f04d208fc12f8223005a431466a807f21c643840748ceca1c7097c31f8c95010a088c011827f07f642a406b81a11ad94386125805d017242cc34c82ff0ce60bd436b82a903bd437e17f82a905e943760c88132a1b7098c16650d984e2418c0ef50d78f561b4a64acc95018a0834856825910760be264ac20d192a42e632682429acb1eb435b4c95992a08348568ced01ba42e412c807d044a18fc1118d01005a00c402090c519aa059404a868f0cd61ad486b82f901a606840ce83c91ada32e46b280fd0966055286bc20d107642b6326824484ff083432680bf01820be413f8245041a02fc06082f904fe34dc17f90a5018602ec112864b0c7e028407783c51ad233b41898c791aca42e415d80590106345412581f9215943563d58724a1a70ffc02f819301721a64339872909be0de2868c7ad0d2d08361068d44a19f0be406b82ff07f606bc05c90af0d8d056e043815aa19b17f42f8806300ca0b3485350cb817e0a1a337c0fd01721a5c34c866f0ce61adc356815509be04d2862c19920594306081813ca17f01740fc813303be1abc85ac78b0db14156099806b16231aa43d58682841b42d482a82d1041a20e469482f9017e0a1c58850b5841a20e469482591621415610688391a520bd41848b119a6e089c68042f78f5a1a82106c2f716223514168820d05f92c4617b820d05f10bde17b8b10841b083413182591a2a34dc0fa8d00962317ec2f881a1033a35b465c8d61090611c4588483b8612351241cc63f106f022485f454f8116415217bc1a109c635b2106c5fb0be2298417b820d034235b4276848314bd083631f8a6514aa20f48608d29041608342a7893f0b2e145441b88391076298485e90b505ea0be415480c104c6096468a8d3703be1b5c3398699218a02e406f80e5192a31e4864c04b00e5431685483b30cc216043e087858f661e1285acd4505fe18fc5328a55107a4304694820b106e20ec85e83091a6e42b46b442f78c7e299452a883d218234a4105820d106e20e441d8a61217a193c325819d216a33540a589c919da060c0c0810305ee431418990c7857a04f2862c19d04b203c417e80d705520b1c1fd8d151ad2077c07590c38db602e433b869c85ef0bdc17a50c18c7e42fe12f821ea17b42e467650bb873e424285cc1890316063466a8cb9216f021c85a4681836e077a2a7c54f214e1a0285ac10b02bd42ce13890b181721bcc857c7ab0d2942b607682710de619ac34a80b907fe3582855c051015142a62058d60a14f032c06682fc8d03153c85282f50d0231e448a8d45061234dc0fd8d008d031a0403950a5817e030417e509180c201da2a7d0910a9e18ec6a25091928a153c242867a9ad70c4c17c46818c9a17e402785428cf7183c32e902b203d153e340863f0cf6153c592467b8c9617c4848454f8d0215c46b58af70aca2c8c30b85190cba1f0c33d877d0a9e0e246b4502d810e057a629c60f20591a06307868085ef0af46a242f585ee034417a46818cba1ef4340879d18a618ba851c63f04ce173c06982f88e0b0d4426a845a8cff19fc38250a1893618f284fc1bd037e181283ac4d920e919f633e87a682e3052c0b8509d8f3a1a043de909b8c1e197a83cd0790e0d42663d0867b0e2e0c0284bc295054542563109090a1271884331909185a618f2389c713211f1a043de908aa11b10bc24d9086a117186c32f5089885e135c843c12708b9421618182b321071c4c37ec7bf0df94206284874b0f661d9a809c48b06ee404a83fc5ad0cad1e5e3cb85ee8e9b1e8c3a6507d8ebe1db438647578f7e1d5a83dc75720f31efc3ce47538f7e1d4a83bc28504fa035a83ac09f030541ce12f821aa0e3097410e506fa03e41b6284906b8f421e8c3b450698c360ac2833c019005e0d92733ce67045a3f12832c27320c71b4c3d586f2a0c302fc06184f4a0bf1cac82ec78b0d5d416e06480cf0065416632487750f461ed282bc08b0c7e31dc82ac4110791414e30f84eea0a318ec255504f882a035a826c1090871412e0308072a09301841d0807489031c943d5874088f712042fa847a89e731c42598c7689df13cc06984eea08f192418087b10f661c52822c5fb2087136432b5041898a0ec42cc903f896a19243ab903d8f7e1eba81dc261043d40e60dd821aa06f181c3178537206b1e7c3b9c7b30ee51bbe32486ef0f221eda819c4c5076212ea818c4c1096d40be303860f0ac616dc816c62f0cba40ae3ce90298f7e1ef2318c6070c2a18c2813c431086600ca812c28b20470b9c16e41f3837609740f950218982137c21484b4a03b122c20d901c83fb075c0fe501f8c0e18b280ec377072d) (ReplayFast.packedGroup 6 0x1a2c3589104a1eb43d40f251a381c6039c67451a181721a543d586f304ed467e200840b1ab942a612781b7010218fc34d86d90172079c2a285bb0b9e42a46b6513384b244ca8ced0fb0d71434600980b921a219b28cdc2bd22c546661e48d308e471e6c39151978206431a397c7110e5d345612391951a06094468a5195810a18fc11c821e9a2b175468a50efa1de02e28c9c69701711a8601c805901c6058c03686a1022d46460c4815b225d463e04490fca31b45d4183518b81e20a1a8c4d13d035d461e89d8692a30b03f40995183898210a426f84b6a303066412c82f8a2c3181c8b0517f85da09b4183517d85ce0c028b7c64d0c7e0914121915984aa088a87ec63f22dd26ce4d9915905a243f28bdc7c10e131ecc384517980b2038c0c681af026643ec36450fd80ee42dc4d985fd0be243f4165515980ee42dc4d985fd0be2456416582cd22e7066413182f8a2b326cc31f896d12fe0b9c8ac830104d20b4c4e3860718a616dc88051598c7e26ec4b687150e361ecc38e87090f920b7c2f38c9789c6197a03bc9b322b245e4662807718b607e46638cbf0576332203bd17922e6325c325864d00c2013403980c100ee176a8bcd173192e45e48adc06122b545e662d89b322b2332466382bb197e45de0fb8cbca2eb1e8438b5173822a45c62fe82a4a2df06ec12e8222a2db095c0f5516b8c5e45a6324879f0f661ec236fc7910dbd42be05c90af00d9459e00c804b030e05728b2c0bf019643fa33ec67d0ea141ae835850aa2c70c2417a49b38c7e26cc4b651618c1e18ba853c5fd21f926ce8b091590bfa0a841529163136641948538309197a33140fa9101197e099c2ad81f0936717f415285f10c7e17ec8af8cc9025a0414816819b1aa626ec27684831365458e16b863f05aa25fa3acc7b30eb14586173916105160b7c387871d0f92422c31f84e31375458631f89588f431e8c3d0515f999242dc657515da16e331a3a5c7b30e95456e07990fea2b318fc4955157879235328aac2231a35454e1848cc6a2831864273865ea267066417e50b7832e42da883c087220d447e04380370072322c64f9107820a05e40ae510385160b7a350c6a10f5a1a1287ed065054535ae661857f199d055e0ab914a89e713cc62d4157a1fa099c0ab864b04d235aa87ec157107209a42f8864b0bf606240cc819d034243b418982f509060aa487e8d3b1a86440c53084ed14bd440e205826b04de32b4663847101fa44d287ecae715ca13b46a14d458492092c6814c7b882a13d2339c05b1a4e347c88381951a89055e13481572202099c48a867318f643f415d807718c607ec6774077809a01da87ec15704d244043398267215644bc41c90ed0c7e0bd417e82ff01a606842e7855b194e340c8998d1300b6092413a8c9b8816343263dc2670c9e060464d80650576429417e81eb018a006c0548c7b11f5326e327818119b232fc64d816311f542ae0ce82bd05f919ce134910104ce06643395065820a431264cc0bf018a42aa63dcc9920ca31ec0b18c7ea0cb05b40b28c969933326465d816b1901055e0ab914b04ce01dc00c90c5122a07d4832407780c218fc0398077018615ac2e75065926224f43698cbd029623ea0abd153229620e48758157003243148769064a18f018c0ce90c682af20e40ab90c521da452c875915320cb41948a083b2a1c318fc88185cea0cb31940fc89148767099c125805d0c7e06dc87083fb0b9e1514832911282af452c13390eb22a6092c0e8805d107218fc013802f22aa02fc069819d0342173c1e4854502ae066405490ed228243f431f8a6114ca42c41d9911e82af17f42fd8157023e044a8aad14b04ce19ca8a9d14b04ce0624339515199ce063465946738ce60bf2897d12f1946062c652514f8312336c0c5818d198642dc654514d80ba1a6c36c80b90b82079a8a5c269220144de10780b921a21b8a370c7ab0dc119ce16882f88cd7017412680b90d3219cc36b86950cd61bcc89b51498112097c31f821f044608940d890e0a26f44dc34051478172451687a8680a2871e6c36b514183ea07e4630513f845a08a4678513d8d9244ee3cd8686a25b01740fc912ca26703640728c6300c244ca89cc0ef00e544de15482f505fe09da89ac05b017243dc09b513381ca037c63190c919091c1e3df8706a263034c17e512f831a064465d46f58dc61bd4139512d807201aa348c7ad0d2142c68588272a2570aa43405129997e449e2a58ccca07b17bc324903d0f25449632f91238c9240f43de5121a0521dc287ad0f50dad447e6878c712226039483250ef8d2a1eac347472d80a602b2369c64f009601340c246798e5e02e433c869e8cef1b4c36d866b0cee1a0c39690eea23b1a6405c50efa1de01ba88dc31701720dec34c91198f361ca288bc05d00be343288ac1b10445444e0db81e0a223152c1bd510f805a088a886c05d0c7e077c34081b11a2e442e12f8222a21315fc18d84b30775441e07b80fd218a330a882c06b000604ca881c3fb04e94406326864b0bb51bd63d686f4a1ff013403950fd8c9e060c6438cf11986336c6908d27045a059425989eaa1f71e6c35650f988e232b287bc6ad21eb1e6c34c427581721a7413a86770df543ce8788cd3032a328a878c191032632da877c00706f543b603f8081198543ae07680e518e5)) (q (ReplayFast.packedGroup 6 0x1bec6a946f38d2a02e2345d1010cb3469c0f143b9a366346a0f1cd29033a078c6854273a1da330c0db8cf083c70ee406980d10c7e09cc2e785451a52067465081e3031201648af8ce31a02354c03f80e3233e33c40fc8658877309cc694819d0772092c32cc5d51a590ee6694819d1a1509ce694819d04e60b666aa82531a1509ce694819d1aaa34a40ce8ca11aa6468c694819d07720b6432c8d0b04e607e40fb8cf284e7103c0c4805900fe02e434a87ab0de6067406880c50c7e346c696821f044a09ca32ccd29033a46b466442d99a5206748d682d919910ee620791a3235a062406980c500b218fc1dc89b3197e19648768d6b01720f2434c9129199a0c54192879b19961ca48d54659a35a062406880c500b218fc1119195036231fc65e807d03ee449c67843b99a520674671840f2346062402c807f01720b6434a87ab0d1e34a40ce807f01a2031431f8d1b043e4654112868b19150b668d180c501a618fc694819d081e062402c807f01721a5c3d686b70dc61cd416c83c9062a1a643cd8729077233646748ce5071644421dccd29033a46ba16cc07f081e062431f8ce31a1634046288d4d096615fc5d5820f07720eec16c82db0cb2335a694c1e3194232dc6528503196933c686181e099af16840078321064640f40b481549943078c0d086fb833e32ba37cc40d1ab916ee06880c50c7e06c40db82231951079633881e483c7078c2dd8ce28ce3418c13b45bb83c6328467586f90b7646b465d86fb0ce2335c125824f19ba336c676c2811071335e8d68cbb00fe062406980d1018a016431f8ce1061233740728cd719da173c2a282770dee1e6c36b81e12226441266bccdd081e45243358cda8df3078c8d68ca10df232ea650c1a119c51be62dd81e30df21bee0fb8cd68df303440f18ceb05fe16ec06980c50c9e193431f86710df2092c1278d2d1a36088c8ca803119160f246a783f51a9a0f442598a9a8df3340403f818901a6034402c863f1a9e039c20080b90d321e6c36b81e10a8a173c6aa854b1a911b2e09384608d631ecc3ca85ee8ce303f42dd81e301a20164327864d05ea0aa43388ce709661ac4125824f19ba336c8ca8c8119d20fd41e88a9a8d6301640c491150db61d8c35891848ce3062406980d1018a18fc1e48ce5006211c4111813719b61abc12790b50d0116ee66c81e399e206842dd81e31a26140c68841e38342038c8d6818901a6031402c863f03c634a437d86c90d961e6c3c586710d0e1ab434d86f9194201ac0fc81d503a6331469a807f01fa02e40098407062a4662650c0e3031201640008003026a32840fc81d51a6a02e423884011ab932866508d3508e234ba650c0e321511bee69481a101c61bec35487ab0de6415465090a9849609da82ac1a103f2328669a85031a651bee0c48d29034246b402c86fb03f2331469a80fd09ce04d237dc18901c606bc82a8d29034246b402c8cbd00fe03f465081350dee1bec273879b0ec634d4343869d049601c405c84191acd415669480e3235a062406880c500b218fc0fb8d150d061a1c3d5879b0d521b2437b81af194233141258271044a089c10f8cc2994305840d0818901fa058c0b2813509ce34d46498ca1049609c41128c989a53078c15481a122c6350c2818d4083c746b40c486d91a523314663830903c534a60c486d901c601648c286a90f56078c3418d1519e60c2467a4d1580b207dc01d806a99e333c46854c89a2761bda35cc0fd00fe1ae40a945bb85fe16ec15482f5191233c66788d011a2a00ec67b4d15a35a332407e807f01c6034c06280590c7e01b434187ab0cd2004c18a83c91a9a0c6c6a44d0181a2031431f81b1036e4552678cd490716353a35cc6b90f361ab409a8c9b88ca13ba644c2ff0b760aa417a8d0a8b770bfc07191ad031202fc068805903c632fc03f91850d521abc3d5878b0d1e1a0c34d85bb017233bc01d806b03f634141438d15044a42a4642468b806e42a22ddcc9b236d078e8d685bb197a038c8d6818901a6034402c863f03ee06cc82a868b04a61d8c66a86db03c516ee0c486d919e2038c02c91850d521eac34185bb191233cc01b81f700d51b6607181f9049641522ddc05903124614357878b0db21aa43d586830d1e33c407180d301a218fc2dd8d2920aa01ac1298005007634040f1c1e322ef15142e74d2981c602fc068805903ee0a1c11291771a52094c2ea8d00a2ef01fc06880c50c7e06c40028223190e42a60b280949a5301fc0c486d901a6034431f81e70a8a173c8a68d008b7701640c491850d5e1e2c37386d90d3601fc07180d3017e034431f81b7049e02e40f38545050e173c112820f215216ec0d08d5499e3038c0c480bf01a201648bb807f230a1aa435787ab0f161a0c34d86d90dce34a40fc81f719e64654143822519e206dc12785d5041e02e40f385bb1a0134a6071818901a6034402c863f20aa01ac125824f04a6001401d8cf303c646542a285cf1a5145de07191ad031203448bb90550496093c6629195198545de8d69176a36f344c0d08d0aa36b020466d85031a4546ce1248d2ca35b46b40cc91b199c646be2818d4ea35b066c0cc8d52a3570e1c1bd51a98a8a07b28d3c0d301a218fc8d2c55b0b9d445606880c50c7e1a040ef9105a22a336a82ac0590d161d8c36d81df001a001482a468b80b2) (ReplayFast.packedGroup 6 0x3394678466b813e138c6b68d5f081a349c340866b1aa51a062718d2701ca1a0412a8d3499cb07e469a4cd781ce359a37dc25523291b6e6898cd722011a760a382590df60be2335c07f028e016431f808921fa097c689822305fa094c0d882a919fe07dc0ef86db0ec61a7464980b8875b19ac04a83ad029305240094cbd90763502658cd4919430be41848d3a9933051c648cd0b19220be264ac2a905f932461848d088e5b08346aa46af81ca039c699468181ca036c0738d231a664654648466b806e0262240c1f90cd5053602c868103f234f41848d30813f18fc271809f0116104c1e283c91abe0f2c18a83251ab20e1c6b38c9507fe039c31f85cf0a8a1084240872c813f138c64a84e31ac6359c1fe814d013e349c3578c93831633aa628c1f90ce11abe31f85cf0a8a138c6b181471aa60bf43578d5f04230ff402c831b04211cb602c821187160dea04fc63f09c6359c073809f00fe051c02c864d011243f410f82231a26089401180d719fe0a0c0fb8d35048a092c858809d028a27320a6c4e31ac6359c06480c31abe0c6c1c58d53029a349c1088c5121e119c633886808423051c17c838b09c6358c073809f00fe016410882491a6a1bee1848d4284230ff410846af8552358c1fe80e700fe0164394872b0f361e2c34c86af0172093c68982c7230a06220a6c14705fa0aa46b380e700fe016431f90fd0446344c0d88cff03ee00ec03786830f5619a4009814d02921bea108c0b90d2a1a5c3d587ad0e821b8c21083cb07620f341e882111ab2324c112872c8d171a2c05c46b7828e0bf41548d310ab6092468781b7217d1a7e83b83092199027e0a581510d6e027c34f8c9584ce354a34fccb7028e354c17e82f905520bfc8bc8cea813f01fc31f8c950116104c1e48315013e091c1338d4f0d3e352204fc64d0c7e32540458413078a193c1e4832507f20c5401286b90d6e05440a781470b9e035c2a280a101e2027c2b58ca11962326467e8d4f195a34ca658cd4919f234bc656c22702ad328668f8d231952102c1c58ca0992b12cc35b81510296051c0c48d4d04ce0bf417c82a905fe45e467346b78d6e354c1338c51a156350a37dcd6700fe0ff437d8d27049e451a37dcd6707fa0e9c03f81430c9e19348a48d35232a324c1fa818307a2274235bc0630d6e3524133814705f242ac25986fb0116104c06b828519291ade2598c510c7e1bec045841307920c54656824704ce1adc6a74cad8c9a18fc25986fb0116104c1e2864f07920c941fc831500c6051c06b85cf01e2027c2b58c991a9e42ac64a4c9982960e2c35b820b14511bee6a682670df5314603181470c9e193431f8c510116104c1e286b90792346c192826721560fe406b80f1192931466908d4d04be1bee8558d3c8d73022431f8261044600c420983c88d6f01fc34fc0e70716434a345c699227601ba0a3d1a3028d196641d8d188b7f463c68c41e38d3e02e20c4ccb7096632ca0a3c1890342051c6a441a387fa35a20c4c1890d16078c8d681a31076051c69d4189828e06746a44147a35a078c8c790ed0312016432c8ce5028e3354661903d04a202e20a3c65903c6463c31f81470d722eac2df81a11a36355485a857f1a9916fe0a3863f0d722eac8828ce50cb246b40f1918f21da062402c81a30b7e083405c85b90d6e2ea4656856b01fa2e0c1c58cb48d73051c882818900b21bec62881a10d7232ba628d10519ca19648d681e3231e43b40c480590346083462880b904a2340407e8ca898a332c437dd10519ca19640a48c510342340464c4147828e44146728659235a078c8c790ed0312016437d86b70172437c2dfc5f10c7e17ec24181a30b7e083235bd1050d1646b40f1918f21da062434b87ad0d6e055407e8cbd195d1bee0a3910519ca19648d681e3231e43b40c4805902a21bec05c8d0121bf068468ecd1b04a23552680c1e3231e46b40c480d3018a016431f81a3041a09446548d2708e212cc8318d210d5e0f243c58315064a1cac1bc83871a391bee0c486990f361ab465884dd03421bec64d906299631a643cd86ad0d2a1eac36391050d16078c8d6818900b2068c41d8ce1196206bc86f91849963441467281e301a6034406580c50c7e32dc2598cb3079234041928cb0a20b339432c91ad03c6463c876818900b204b40ce86fb1a36355412880b90d2e1eb439a90b52212353285ad1ad03c6463c8768ce50312016432c8d551a36094405c80d301a2032c062863f1a8f0f2468083251a8d051e0a58147195b31440d0865918a208340ce81e3231e17c431f85fb090632642dfc2511952349c23885bf18713266628819d0d16078c41d8ce5235a463c876818900b202e434c879b0d5a32b483184711a8531460b08ce50cb246b40f1918f21da062402c8d1b1aaa338c128816302ca02e464f8c8b0d2e32643d68cf7044a19b43718c50a07b339432c81e3235a034c06880cb018a18fc81e83c91a020c9466550a988ae12aa831c0590269417e00d81eca0ab11c4659503d83c6463c8d68d6b936635ac66a4d298afe0eea680c6990f361ca418a803100b20e1c8d4837a99d30aa40f54ce58cb210341ff8d6899af20ec6a14cbd907632b2650c05908e204d482f837c98ff11c489a4c5183c6463c68d91ad21da034c06280590c7e00ec0da8013041e0c542bf91568df7))) (q (q (ReplayFast.packedGroup 6 0x1eb439a838b013e0c6c10883bb06f2151423290e1041232c2200c0d500b234c418d83791a5611c48558caa84f303540a3814f05f20bfc20980c90716050403f80590c7e1004111821f005a08942df8681049633bc01d81fb00de1a1c3cd86f704f11a060678141028e01646828d3119e60c6c01d81f700de1a0c3d5872506f21194238813f195516fe31f80d50192051c17c82ff0802087c112841300b202e434c879b0e521b5c2df90e1216615140fc82111a1d16fe0a380d505fa0aa40648d0519e607dc886440180b2345c681824b03f246820a7c38b028201fc02c8d0b1a5a33dc12581f900761a2a0a0c147028210046ae840107f6102c27a8d668283050434e8cbd029d0eb605c8c810d2d0df620a8d66829f353c0a0c69d04ae051c1d6837d0d3a05042df883b029e350a2dfc37d0b7e1a740a3825705fa0b1c17c8141013e17c431f85fb09ba120c658869f050223ac104886e86fb35240a0869d04ae463c032809f00fe016431f85d51a3a02e434b87ad0e6a346c3968cd71a9a022c6a341418d3a050441d8d3b02821a740a3825705fa0b1c15483ad1076463c03f805907163284106837d0d0210442df825101721a643cd87290d5a326c36d4cd7863634a236dc379001e0c6c09b8cb28b7f1a7441d85be8d031a04693437d8716027c03f80590be217ec26e86db0906094405c86990f361ca487c863f06f932860a0869d107610546a185fb02821a740a3825705fa0b1c2f8841509060eb48c7809f00fe016431f86db194202e4658820b09ce30e2658c4e71741328620981410d3a051c12b82fd058e0eb402c86990f361ab46508cb301fa32be238813499431a643cd87290d2e1eb439a838b02821a740a3825705fa0b1c17c80c30192019404f807f00b20c6c1088379076a151423883cb07a2417c63e828101591b6e2818cda828335242ea869d013e01fc0a38059071632840c88bb70e5a32bc2088d4d06361b6c39b879b0e520502650c69d231e175468e809f00fe016405c8ca10d2e1eb439a8d530e5a10446a6831b0db532861c585d50d3a027c03f814700b202e434c879b0e521cb46508141828234e2650c4dd0be218fc2fd8483195e11c41becc390b720df20a0c25700ca0b048b681f1005a15140a0846506f92ede0c98d528df31a643cd87290422353234ec1470d3a2edc20085d50df20832200c3fb07fe13d42004c998afe346264ac60718a52ede5db869d04b2051c6504c93828e096417c830919c12ede34e814704b20be41848bb7031633825dbc5d50d3a083412c814705f20c245db8d08992333642818d12976f051c34e825905fa0aa417c830900fe0164129854b176e07dc67a4bb7a1ea02e234ecd4f176e342c34e814709ea027c03f8415082235243968d4d0a960c6c10886db190b1c9c640c7ad0e692ede1ff84030baa35821e2c08b07891a7634e8d48880310046af47bd8506035a36dcd29076a346c1e886fb19151a761c583ff00fe01646a98d0b0326175439682d90a9602e434c879b0e52139c1be400780b2001a04fd1a3013d19e605c90f7026918b61258d0c83cb051c02c863f04ce0be417e85cf05fe0aa42a28d2f1a1a07e40f2454981721a5434c87ab0f361a0c394800780da001c1bc43ad8286062c8978ce304270b1c17e41518c7e052604583c8813f052404f814f828e13d20a4c09f0c96193420a85db028e0354658809f082a192c32685db028e03540a48d4f05f20c246a04149813e1054325864d0bb6027c20886790292353441d8d3c8293053c33c809f082a1cb40a4825107160fec06a80cf09ba01fc02c863f063615fc5c28151176a15242b88575176207b45db86090362426c10987bd0dca1efc3cd879d0e5218b4246837882a318fc1c5856b1709053e33c809f082203540a3814b02a2053c6a682fd05f20aa416382ff19ce45e4659414f87f601fc04f84150e5a05241288059029e02e434c879b0e520e2c18d83ac8cf3027c0a4841101aa051c33c869d1a9a0be41848d3c8d3b027c20a85f10bf2158c39680d5028e18fc2bf8bb50a96324233cc09f082a1cb40a4825108220fec06a807f028e01640a780b90d321e6c39486d7193206dc2a5821103ce32546a64149813e1054325864d0292176a32cc24d04a634120a4c149231e196468d4149813e1054396841107f60354064807f028e01642fc85f10ac61b6c6498c8502921bec68182530d3a453c33c41498292062c6404c858c9e193404683d107ea3212649c63f1a42353410f828105f1321631f8b930b722e4236dc09f07f6035403f8147029e052c64986db02921bec68d82f9061234620a4c09f082a1cb420883fb190e05246424c93813e1054396841107f63484687814984a6052236dc03706360f4404b86930f361ca436d466b8c7e100c3358d60991b18fc3354c838f82196a36dc05907160eb664d83788293022403f8059017218fc12a86fb043e088c11281b10292356c34b87ad0cda1a543d5868f00fe016467c8c8d00760eb20a4c07f00b202e434b87ad0cda1a543d5868f0db600ec6418d0f190a0c6c0a44c8380b2152c0fb8cf08db71a5c3d6866d0d2a1eac347807f00b233ec641831b006e05260a480948d3b152c1088d228cd709948d2409f813e138c6af866b19ae354c64986819ada1b6c128840d00fe01640db869d0a96) (ReplayFast.packedGroup 6 0x51c13182fd058e0aa417c82ff231e022c105815b02be16f40a6816101ee104c13f82510419082e0a3809f23460ee4099c1e50116051c31f83b30416057c01783c901aa0fec20982790265082e0f283b3013e01c402c85f90be232fc6668cc503f2092c335820d0ac610342a5827310a245220f2d1a3013e07940a3826305fa0b1c15d82f9231e192c24083130b7e021c0a3815f01ee056c0b0809f05fa0aa417c82ff00e226cc13f820b040a0a0449845bf813e051c17c807113660df466182490416081466285bf0d3e0a0442f45bf99a232ec20a850319a5120604f81e5028e098c17e82bb05f2192c24083130b7b021c0a3815f01ee00b40ad8161013e098c17e82c705520be417f918f00ca01640a6827f01860fec04090cf01721a1c6524481813e07940a383b984c60bf415d8071198d079604f85fd0be207941dc90b70d5e10068c0913306120b321dcc0e300e232ea0f2c09f028e17f42f8863f03ca091c17c82fd05fe0aa41dc8087216e056c0af82cd02c200b407b83090446100413f43b9813e051c12382f900e232fc12591531989079604f81470c7e0ee4043815f005a442c240809f00e226cc0f285bd0419079624083fb0772021c0a3815f01ee056c0b0809f216e0ecc31f82670b9e0be417e82ff055209fc0f284050d6e32ca240c3b9013e04cc12f84810102020c690448180e226cc1d9809f077204cc12f82670cb2083402c80b90d2a1eac34185bf0afe12046874133810e051c0af80f7005a056c0b090b7013e016431f82f905fa088c17f82a904fe020405c86950d321eac3cd86c70d5a06bc0998ca487730ecc0388cc5199e32fc1dc83fd19a10ee60fc8071199e020c04f814700b202e48a4869906fa330c3cd82670dae44ac17e43b3813e01c40a385fd0be2096417c82fd06124574166409f80e2051c02c863f076633248af8087216e057c357802d005e03dc1dc8d4d07920f1c6a480d507f6104c20883cb013e088c68e8d530102065433980b8877301c48af8cc9010e051c0af80f7004200b41d986af1366020c3408d0b231e346c1dc857f0e5a0994345869d032a354c354c41519191a7602c868701711a2e2028d488d0f016434c879b0d5a33a4099468180e2457c340818d19c51a061d98d2d00e2457c6648087028e057c0828c9f0d5e44b434187ab0d521a54125808301ee016405c813507f6101c23284f91aa519ce02c86950d321eac3cd87410d5a19cc65a8caf1acd19ce1c584208ce3104c646466b80e2051c02c84130d7205440178325205a332c6628ccd197e43b401e838701ca07e403786830f561a5405c83ff19a1068e20481a28423084465c46599a62345c2bf8d368b7f021c0a3815f020a345c64e912d1a050ece03889b3028e016431f85d51992457c396808702be447c01783b3010209442bf8d4d079235241fd84112346353c6a9838b032a42ba1d9c09f04aa346a0a6c64f02990df60388d6a84ff32a48bc8cda842315fc654414d810e056c0af8021020a035c078818682834354341409f80e2051c31f8cc91a36021c887815e80e301c407280e71a66027c03880e3192502de685872d0bf217c431f85631a92152c622409f80e2039c6a740718422050403880b7029a09fc31f83fb016a027c03f8d33191a34440fc83b314f60824559427f84fe34ca05bc141016e44020a7c05903f2053a13fcd2304be09fa05bc14d016e01c40a3826705fa16fc1248659055201fc68882c7191a32d46ae837d01fa064463f4659816e16fc1248147029a18b613382fd05520be417f805918a116fe0a68267016e01c413fc14705fa0aa417c82ff00b218fc691808921fa20e41118d11044a06c40fc824b21b108460a09100829b01c46a740b780e205046994071828201c41fd80b707fe100c6b0866b03ca0ffc6a440718282192c32685db00e2051c0a6826705fa084415d8d3a8423050469782110c5a0792108c14704ce0bf4154807f00b210546868d5f03f2092c0c991490172451468f414d9a9201c60a0864b0c9a176c0a6838b013e18fc2db807104ce173c2b585650ad22fec5ff860918a501c60a68c8d028e01c427a8bb680e30e2c0a0807f00b209fc8d980b90d2a1eac34182111a1607e4038427f842209fc1258d0a84ff053403f80590c7e02e468d86b904c245dc37c4211828234b20a6c1410c9619342ed814d01aa051c20a8211176e084c8784211882610540a6918f01aa0e2c0a0809f028e01642f8863f0bf609fc17c82fd05fe0aa415d82c7090616fc10882490cb230e41058ba084230e2c0a0807f00b202e434c879b0e521ab436d86591a86084482a46599a6a11c465545bf9a4e3484654831b0ce611c4359872f06f109fe2098415028201fc02c827f236602e46a986990f361ca41c580591a9a0c6c273837884ff05348c78d1a829b0504325864d029a176a13cc2d90cb209fa0a6c0d50282051c02c8415029a02cc0c98bb71a2634d417c82fd03f20bfc154814f0ce2349a0a7c0d5019218fc111821f0362089486c414d882a03540a0807f028e01640a782fd055205346898d3503f2092c05c91450b7d05360a0827904060534200cd45049e34120a6c279028e03540a782fd05520be417f84130716050403f805901721a643cd87290dae1004108814d1a1d084603f805901721a643cd87290d2e)) (q (ReplayFast.packedGroup 6 0x18ba319c6070c65110630584408a7b182429e45358c1214d229bc6090a6d1c763d187968e371e8c3be47018f461c0236ec7a30db91c463d187748d331ecc34c470f8f661cf2376c7b30dd91b063d986c08d471e6c35146f38f561bca334c7ab0cd11bee38e871a8df31c7438746f18e3a1bc2362c71d0d891ba63b6876a8dc71db43af46db8eda1d5236bc76d0ea11b4e3b687328d871db436146d18f221e22366c7910efd1b263c8873e8d8f1e4439846b78f221dda33ac7bf0ce91ad63df87828d5f1c443c746ad8e221d1a354c7630f191a963b186d08cdb1eb4336469f8f5a1c8234ec7ad0d9919263dd86488d371ee432446998f62192234bc7af0c911a563db86488d171ed432445ef8f3217ba33ac7930bdd004e33a80128cdb19b400946698cd2004a106c0e300b20832343c059031603940fc803902c60832340c0fd00b64372339c06522d919c626b908c8cd7187c8504659811241c2316c08920e50f0604583c0815f021405740ad810a02b20f5c06503d50f0e04583c2878f022c1e3458f8c7e163a0f7c06503dd07b603281ec83e301940f842238112088a10dc08904350876044821c843f022410f45bf811240e2110c0890441164e31f8592827b018c09e407980c201e2055c085015502a604280a8827f018c09f45918c7e16422c6c63f0b1901d6030807482b3021c0ac415d810e0572039c3a700e5082e044820a83e701940f945bd80e231e22ddc07118ed12060388c74880301c463943d580e231c21e9c07118dd0f260388c6c877301c463343b380e231921bec07118c50c8e0388c60864301c462f42db80e23162163c07118ad09e60388c54849f01c462d42118d9206ba106d18900d5079e03190c0829b14a4019414781ca44b2058c5d30cad027e2da823e80ef16a41204073806a17f42f88073216e1002039c03500e60bd46768073016201dc01a825905fa18fc5b481a11566175404f8c4503ae3244688409f8bf217c42b14077816201dc01a825900e6027a058c03500e6458c2ea8c990419027e17e81a122c6027a039c0b1006a01cc86680f30bfa43fc15140b98e221cea058c14f00e70aa401a825901060c248cd82f9225e031406580bf0342051c039803504b20c2417c80bf019602c4864803504b20c2417c80bf21720a1a058c2a9029a00d412c830905f2068405f919b225e02c4041807118c631dc6328407049e06dc1438225041e02e4371414d828e00d412c830905f2068405f80cb018a466c8978083029a01ce37d88390416089400d807300e2316c62f84f318c2315407e804102ca037404a81550d1e06263d586b4829b00d412c830905f202fc0a682870196432485c414d80e209e20a3c03504b20c2417c81a101a602fc8cd912f016209a4041863f194e328c6528c4f0b7632dc0c48407050e08940a38ca9029a093c5ee820f17560b9c37286e905b60c043cd87630e2a1b5c39c87b303ce0eec3ca861706420c8c2f74147806a466c12c830905f206846518189189e3294134864f0df6060c63e8165028e286c5058a3105ce0f541e99046829b020c31f8ca90422093c2e78cb50a8a03ac86181e6828f193c32683f4806b00d40388c6b058e0534030864f00e644e405f8146858f04148b2902c84f331942ea857f18f109ce017836a841718fc8ac414f80e231a20a6c04d010e193c8b34147830e056a058c05b00ba329a01accc91a9a00d48c78d1b028e1cb42bf8ce300e231ac03280b10299051e6718d4f191a10542818d5281731eb434b80b5017100d601a8cc8816f022481d4035816e35348808035028d026e13085ce806b10546968ce301d2062c685824b00ba01c4635806100fe18fc6a7814f0d2a1eac34784f501a202fc2e782730416322c01a816507a2026c89f80890c9a18fc122821e84e7012c105c56b00e9079634d80b882bf012c0309138829f0ff405c80ed01d633720a6cd4f1a9a193c326863f19160fd40c183d102ca28da05bc07118d602dc044863f04aa088c0798023003601ca099d0ef013102de68d85d51ad617c403885f90c7e158c6358d4d1a163524396806101e6152c2bf8133016d051e8d88d5282672ed40a58a530da601ca07bc07118d502d60388c5f01d631ca058c04b2271027e2598d4280e3051c04f813300e2098c17c82fd05fe0aa416380b1016a44bc07b8411029902d6058827300e102c604f8071028e098c17e82bb214e027c038814704c60bf4163918f026643cc354837c80e3027c0a3863f03ca022c038815f005e0f2406a841105f20bf417f82a901ed01c60f2808b076604cc05880b3013e01c40a3863f197e331405a8cc304be0be417e822305fe0aa4018814f079102d61d98071198a32fc0fc8ccd026602d405880b3013e0164105820d2252444c33b838b19a1082e09980b10166027c0a3862c83cb027c0a3863f03ca021c0af802d2216079485b809f041609e4106427f8f161a9213cc13300e226cc8a7857f22a1082e04f814704ce0be417e82ff055231ec07bc087028e057c07b815b02c242dc099820b22f20654675420b994a063c65b41e5876604cc05880b3013e01c40a380590c7e32fc66281f903ca022441c825f0446089417c82fd0362438a0f2c071026602c4059809f028e0df43168cc2826707948d18133041609ce33891008417027c0f291a30266) (ReplayFast.packedGroup 6 0xebc0478091031a03f40e990d09abf31b46ae808906160c2432b85ab0d863d5c443c1c90fb11b0e063802903d6221c41786c30d69357669c820918ad34e63338caa98db357c1048c6d1aba34e2636c085010e0c2c32b85ad0b4616ac465883110a631b44774d5f810a02240438e171dba08b477483091dd5357604280870456089c70c4d5b9c7208a47b04d5984121d7a6a7c5150a6d351617e83108d6b022435a8d4502ca05ac7404d458d6a02140448e0102c638a269dc085011238dc0b28f089a5b031c062808b05fa00d2636c0930392384a361c0bb0e6616b408a808b01121b0c18485ab0b4623244738d4511dd1b0e2d685a3010a021c36182091062214c4658c57012634e470a81f71add1b0e14582e905ba1c3436185ab105e239c1748089010e131c0a581751a7634e262bcd2d10611fde06380c9018a007c0438c6d18ae1fda636c2e9010a021c2d084cb1a9e135c3fd8c6d02fd35563458d538f4218ca636c11518d9353e26585a105d202140438185022a049c63687fa98cb31943454c6d8c0e124c34d868b0dae31b2697c08b0112166c2cf8d2e9a9b0ec425a4d49884e110a6a3c027002e04aa6a2c20907623ed26a1c515041235061d885849a7708b47744d39810a02240438e131dba08a476f4cc19b1e07dc77145558aaa18123afc089010e0b8c660875e9a6f16bc12046b5810a02240438e171daa05b473c45838a32166c10486b50b0534d61598d230c5d34ce891865c9a630ba46814d2f91961dfc4644d2d829623aa689c085010e34466888d129a5718546954d119a223a140b58e2c9a27344c76b4d2b8566407c691c67f0f51222e04580890b36167c691888a9a53138c25b4d238efe221a68fc49311ad347633e84429a37187c31e4d19804e031409e4c7598ea1a2a651cca30881345e3038c609a2739ec0b68e1c9a23058c0b28e029a1f05ac71a4d0d84ba06ec0f64d0b80a602b2549caa715320ce45494d058b3616e434c87c119e9340e2cd82090d2e1c1c16e4d018c9633fe0e081c30c093216810848d09be1d643b3850a8777101418d837f190a0eea67ec05d036619a267dc4090636152c1bf4cf98a02141c6fb41cb83ee06cc0e54cf78332056267ac6170cb933ce7ef83911fd1087612a821d0b461632678d0350c5d33be176830299db018c23d4ceb885e421a29dc5150a752ede303863105da45a215acbb706f10abe15785e705690ed625983b482a7064407e815284b309641434ce98b4e163a673c26303d53396087902c99c719b4342467980b619e2670c52519bb18943024cdb8a8616c42d980ae99b309240da8227041d335e318902b0cbd334e26c80a7030d3346814865a9997075c7c64cc994120bbc5ba4cc78a2614da662c425090e110a65dc425197532f628586e90f8d32ee2439141088632e63a687c2996f199432b4cb585020c4a659c35108c532c62f88656995f0b9c1704cab8b46195a1b6c5af0cad0d8e1b1801d06d932a63318656994f014c1f4832506c93296300854299471b5c34d4ca189c6327e260850a993b1e7c8b04c9b8e961dcc29a85e9088132662d586569927189c24142cb8c4e0b2a648c42f08bd323634a86d10b09322e217845c99031e7c3194c7f86b6150a63ec51d0b1931e6361869a8973138c25c4c5b98b61da263bc4270eb631d63a6844298e7097c17c4c718f3e407a637c6670cad31b63d084430bca407a635c12508c131a6290851f006505ce26681728d6b1ad434b47bd84f61ef2633d175060531963d0863098c7049c1524c61a2d2407a0b9c07f00fa0bbc0d5817298bf460c3ad8c5b8f42407a172c28b05c9316604184090de5315e26c907501ae3156042818298a3014c05547278d221c9a0a0c37b02820162627c5230b1930e601e838706f62ede0a0806c976b39c42a58e689743012c0554197832e042c0ac4b698b6a0fda588c10f02b1294e079804f209126ce070804307b602620a6c52b0299214626b86568f7f0c2c32b47bb817e0bca3dcc29505411ede333830e8f6b00dc1c883db00da1ece8c380968f6302b426c85ad0f591ebe0cf813c8f5b176432b47ab8b4e164a3d1d08306011dfe2d1877e8f37005c825479989aa195a3cbc5af04851e0e0d087828f2b04ac08382a08f27148c2c94791893210bc382478f862e0de23c6c5c901ad1e2e39c83688f13133c324478384ce413a3bfc51d0b251df617b81188eef168c2c94775874242423b6c4d508b91dae31d82d6802704d482e80128ec7030405f82f88ebf1c1c34b475580620d9a3a8c135233a05523a3c22501591d0615491348e7f169c32b41b7836e1bd612486f5041d1cf682c853a8e77192437d83028e730ca419386048d0301ac58886808e6b099c17d4733809a412a398c69b0dd21422337c1930cdd04ce03e81328e530174678472584a6453233bc05f0ced1c860c690e68d4303ec35046d9831a418a279c18d0db101be03884f280b30164037406b80b201aa036c05900d914e630485388a77182429d415380fe054a0efc05d03bd026603e8098841f0204107415580fe05521bdc05f06f5025603e8094876f020c1db437980be0de21bfc05f06fd078602e81e0826f016c09b413580b604d21dac0830769025e03e8096888b182c22244498c161122223c60b088d110e30584428777020c1dd462f8c0e)))) (q (q (q (ReplayFast.packedGroup 6 0x21d640387ef06ee1ff2437c1f903ee3d7a435c1f90fad21962d9885f994a0a8242bc06500c60a54166485380c2374c0fb8f6a87470e8c03c40078d121cac1c580068e53092c39446778cee0782427c191210921362ff8603038920a60d9825303c1012e02588288e6f013c85d47238e461cda109c2630425212606180c10b9d210e1f4883f864a0f02417d09f03d504de0c880fd026d0cb619686048ea3064407e81630ea120a607780748dd7083c37586af0b891d76368875c904b1e7c3b98534904310bc40cc6270c09204e2ce8812902f013484848158a2a14d2409c3390a691ffe19d8c9a8ff7132465d47df8caa060c0c0805101591f6e34a86c907c51e4e31384788ebf194c32883bd07e91b1614c812105490d6626084e3096909062da80a704810d261a48359006509ce00c82728d87167c17681c904da08da2bec053015d0eae04580890f250dae2dc8550861b1b14048c07b0122217c43d80c7005207ac421830d03ae226c2b288970392031c06282fd1ecd0c3642f808501123e0c720822b1e9d0246048830d1a5a01ec3ef828b06d60eac4768877010a021c361857d10691b0e4668085010e024c0a58e1a875713541d5881311ed0eae47684c110ee166c10484d511da0ba404280870ebe052c1d5883486d7024418688d906d6132443b87df018e031404580850112021c2d683f509b223b441a814b0fb623dc3bf88f105fa215c0e486c31ead1cc6264860b10290dae048830d00f61cc42b88857119a236443b802b002e23c41b5833d03923da2398c8cd11b200ac00b882f117d0c3603d86650ffe213c39886b50056005c68d883f06ca0c34174886b10ca2064434430d80f619943ff884f061a1cc435a802b002e346c41f8365090a34b44108817103221a469787fb118d205e43288b3102e1fee21387fa904321ac45688d31182205c20d84c10a121d9c69f8698903f072429e47ff909a1ffa40bc59520861c123fdc4c90c160214043869b0dae05fc08a84428e630c34426807b0cca1cc4335884910511cc6186884d0cca01ec429881710520ba468d884f090a2094264860b102e1fec398881f011602140158017083620842b785ad06d20fca429c0c7018a009c00b812b05fa344a424c0c9018a021c46f84f110910c36426807b061a1994013801710a604ac15348538cd61ffa186c30d10a6135c25f856910dd21c62cc8d4290df21c4271886f11a623a4174860b1a0921c627188ea861b214c32a807b0cca031c062808b011216442ea830c90a71994696865700f6031c06285d7061b0bf4186484f893a346a41fc4d9107d2136232807b0192031c06284f105fa139c7ec484982963bda41fc08b010a20fc1ce83f0907f022c042802b002e15bc1b483f09063180c151482f86ca206620d83371fb908ce3098232902b0a2c69848138b4e31ba3edc28b05d2166c6ac45ef8bde1dee36b844081231f6c04888130ef51fee04580890ff5204e35a87d48ff7166c2cf88310efe20ba3bdc7df0ef61fec26484c111a51fee3fd849305d2181c04580850c621e7c34c85950b4234bc401c4d907e91dee3ef88250992124c14582e90c0e022c0448d3110621dfc417859f18c91c162d08d2e81231f7c03d87db0ef6181c26682e90122167c32486f905160b7c0a588028123185426682e90c0e022c0428089010e204c34c879f203e121424b848d102a02443bf88d5116a238421788e70e0a052c46480931c35205614584cd1a6102462428161010a021c68f88e3117610bc62b87050122386a409c08b010a02242ca85a10b3634bc409877f11ae13541ad83f690270324062808711ce13d40a584e31ded1dee26687db05d2181c03d808b0112124c3bd87df0c2a407c3cf879d0d3240a42ca859b0b3e23bc2c887f78b6e19723bdc493099a05843bd82e90c0e1fdc4458d548fef031c01481eb011602243bf82e90c0e021c318879f0d32166c2b288f518ae075c772477b899a124c17486070ef61a643cf8631107d1dee04580890efe166c429407b80f61dea3e6c6490df2440a3cdc08b011216742cc88710efe21d23bdc6c50fb51bc604280890b66090a362c08501120a0469b407b80f61f9a35ac085010e15f626b83ab824e0612119c48918c1024604988ca80f70b5440980850112021c3fb807b075608cc04888150d6a351c26a884d1092052c0498e1681230244063802903d602ec00b80891e9a1b147aa81f90afa36a2362c08906123d5a048c0c7005207ac04486c5012236d40fd8f8106123e12048c08903ee02441848dc48d8b02ec3cd457d8ae201d2119c3ab00f60b5440987f7018e00a40f580bb002e022404386c50466213c417857d2096239c0a58cc0846708cc3ec457d8112021c69d8edc8467167c044808b0caa164432982e9010e072476e8f591eba315c2be85370ef61bc411982690bb51b1616a8813075f181c2db8c52875701ec32a82d510261fdc045808904120eac18483af0baa1642361ce1d04563b821d7c4bf05d2181c4188c571a2604546a384d51196168404986490d8a05d21d5c07b0ca6031c0628d44812307dc0fa8dc2811f08ac1138e5280f7346416a88130fee34b46af8c6d1a723574063802903d6022c042807b0112199c32b85ad0b56315c36188871eaa34ec7ac8e371e9a3c2475b824b10321f3440a88210756) (ReplayFast.packedGroup 6 0xb1c1068889081612cc18f806500c622a473b8e8f032a0dd470383eb07d20fb475287ad1d26020c02b8d5886eb01841638381079600dc06d83751d26175c46787bf00ca3a3c06680bd00ae0a1c2ea82251d56094c09948cf88a641421bac0db006e0194747805703f20dd474648a980c235f244cc88900c20e2c10685031ae9222610688891d42140c743488980c20f4c259831f0702009400a84570c6e0d92439c8731152226447988891183082481248af8cfa18ca425c0630bfe17cc241472189c6200231bd0a90c721c82259c31f00c212cc22b8d771d2e0e2c74c44b3870212cc18f8061029e23a432b8637095512ce030814f07020c7c3298453109612cc6688e96909701840a784530ca633446bb44b380c2053c32a8381004a005418f845306ca194c47783e5041a1374031838b1d8e3f9c77a847109660a8446d872b8c0617dc24144698c26407a233c67d08810c7e18f820d09ba33b4395846719f2357c1c08063115e0e4c1ca90031d9a116423488ce88cf1374676838100c2212c457838d0712119c1c288cf08b2379a425c4dd19da01940318d3f07163eac76884711efa07dc425431f841a34bc18f8d3f19f2137423388c0863f137467680631aba0c7c6af83951d9a3f1c2348d429abf40342818f429abb1374676806500c60e341c58fab1da23f2c3e8c40b00ae065423887d11ab303940fc824b0de619e4341800300d5350e0fc884a9a630aac33d472b8e5634c475183951d4134c61c6838b1d511cae030872b1af534be2ec8d2f1a6134fe0308da30a0637d267cc4dd00c2367467c8dee98af315c7bc4d3ba13a4582668c025002a33421bac24b036608b4099809906ea1a4c8a181e08e5307d43944d3780c234bc1dc4d318bae195a390c4571a621c82656ccad076534c622b88e89a5f033c0328061004a0544696c07307a9347e2618d489a333cac1c58f2699f73cec1c58f3c99a30da41b285b10e4123660fb8f6c90eb407c668879c863f01947d488d91f4d0ab62b288748557152c129911d22320dfc007831f063a44d415682ab203e19d43ce472b9afe0e246be40098e56446482e911d001204d2475c4f508f5231e28a85970a6d2156319880e8a8f17fc2f9847e841b08342a3472180420054821812a8a9b18cc1cd86d30f4d151e0308c53117637da080c5d70f5903fe125805723261ca4336854d0a8e03fc08086750f3a407c407420d98a60e040a080650e4208348548855118e0e1c62b8fa2918f033c06584f5201d21566298855070e3de242ac721041a0e040a090a918a63dd2106cc53118e0e3442a86330f4e1ea437486fb0a1a142432384cd00ca23ac10648d38a2614d2106c0e300ca018c7688fab1efa063401d81b300d6083434182ff21ae0c040328fab00c63b4412584f303c20aa44694855918e0e34629814100ca2154475cf7d03ee3eaa463c14111d6314c80647358c46231a390cc531d42314c1c68e8d00ca3a3c0318e77028207dc39a8e930f9e215431985d50f4e3aac374840d04a61c84286473580ca3a3c0fb803b00c639dc0a0873505fe215431987a70dd21434284818d099a083239ac0651d1e092c07281b303ee018c73b80cb1d1213cc68a82a90d063a6c86b873503c2152c7554cc189ee3f8265dc465094131b66368ed902d638ba636c16d02c6387a632c60f0cb5315e0fb87d698a722cc1ca8141101e30e684e863291d7125c40748b39166018445d8df091cf16d405383f89167107c20c8389071622cc2e983810282033c065806500c6018402b802509ea37ec6e08d8b1bfe094c2a588e71b2201fc0c881e30e5e1abc2e28579029237cc67d84650951239e01080cb205922ce1c1838b019e032c03088b309ea37aa365c4d70d9522ce1c088b311d6239a477c0cb0042410c0ac48eb828212aa473c38911cd22ce1c488eb1166239a475c0cf0196018427a85ba91670e042b68c389137226c6b8816b1b19226e0b681631add15b601280150b5a15041b34141916615b431d8141070223ac24d889b0ad221d244dc63b00c2053c31b8dd311de226c61cc4530cad23ae1c08061004a00544758c391ba523ae1c08061004a00541c5838311d637420a0c5750fdd004600880050281207e2cf881e98730e2c1c8856f06d23f6a44dc41b113523d647a838b07223a7a47ac0611af60e0c6bc48f189824492477c38b07223f6a475c56f06d123a601280150a820da245fc38b1fc915b645d88e311d222fc032856d1f5923a645f88b311cf22ec0308dfb07164042465c425088122fe45f88cb11660e54471856d8ada1fba471c62105a6215a465c8b300c2141c45d8da4917f22cc47188bf0aea232a471c0650a0e3c62470c3171871237e7a881fb1f112366032806107120e546dd48af890e124445748d783ea23560fb8dcc91a7032c806854b1ff61cd480c48b3917622ca465c8cb0fde231c24887f891971fbc464c48b0ff9231e031842f08fd22fe06780cb0c3e13da459c8b3202e018c45f8ed290f71a7c1a0456d8ada1f5c43d87dc917f22fc235900e917f018c45988be9183018c45fc47b0ff922ee06780cb09e922d62d283c2916722cc24288b509361fe430b84c90a121d94814865e916b032c06784f70c763faa459c569100d22b66688764913716b43fa4897a116222e18088878df61f2243dc1d7100d)) (q (ReplayFast.packedGroup 6 0x564055889a816704742544045858e121404b8331008a18ec407854d058e025c31d80b10166063407c8381007212a425584650876046e09a86ab05ee046a059c381004a0054233850d058e025c31d8045066212140598375073502ce1638453016202cc11d450d8aca0da2233c2c7012e18ec0228331090a08ec0588381101e201c308901f0f4a1e9c36386e9073600e413f43e78986109c220427f890a03e4255850d0876143c35287ce823b211c0a040458896011207fc1b30e51011611d838b07020b1c05880f9012e01841f383211ae218ec08c81010956365c21d811d07d2367c041831b1b2608ec1c5806100ca365407682c7012e18ec62e83ff090a02c402281b303ea03fc0ca88b2823b01840328d95017a009400a8367015a02ac297822502c2364c02281b303ea0734367827f02390f9e11d82c7012e119c1f3845307160e040308025002a0c842b683670a821a222b6c08d070215b41fa43e7858e02c411d809708ce114c1c080f9022a033c012815107ce0384046807d07fe0e2c1c0806500c6018401086570c7212a42328d95030e04046cb824b0cce1dac1548627052a44d4167819119ee3632344c08d00c204046c982451b2e08b420d886687cf033c012801507ce22d41b34467870241421b7c68f063633f2155d0990c6505ae0c680e90cf102ce1c08387071600e407c806500ae33ec78a816b1c6601f406d8f0d036602cc68a836f19c505ae78680651e2a00e4038805703ee06cc0b583ed07d21eb47a28f1f01060c6c6718146816706cc0fb807d01b6345434190e921ae33f409a8371016607820ecc23b07160b1c05880f907020764229811905561f3c36c814119750aae012801506ca0f2c071803900ca1aac82e86910d120c7c0358e4503ee38ea0ecc4bf04760e2c1c382c7090a025c05883810196008431d81d909b213540ac84a11e0211943a881631066208c319842708cd0766163809704760e1c1c5863b00ca3e8c0c680e3097e02c401c80f90702033c02b80250556135c1e084a1200e1194041840506361b6433c86ab0d6619b439781d906fd0aae163809704760e1c1c5863b1aae01947d1818d01c6121405880bd00ae00540558e6500fa05b441986330f4e1ba4284840b08e235641558fc30baa402a3bec4390c091a9e0b681631c490b1e272823b058e0e2c1c680cf01961ff423884f1202d1a96266877d0d550b1e16388c909cb033c065806311d50b1e0308da3089637d204bc09700c237542258d98812f025c03487d682d702f4012801506ce02b4272852f044a1a9c35281cc8233009400a83eb11b5025e11d838b00ca025c7ca8d151ed9025e34287b110d602c411d838b00c63b1c07c838105ee1a4401c80cb004a008400a809706ca139421d8e5b02320b1c0b088ce812f032c01083cb07d2396c04b816102d6233e0ac8ef490d702c411d838b00c63b1c07c80651f2a1a0c01c8fe701060c6c67e8f6c908f11c43fe47cf832a11c409a47b184760e1c1c58fdc89cb02f4012801501560d940b088f4889b08b404a423b889a02c403284e51e4e3c4c3e78f1d10d608ec78581f7108e106c7a0423b8f6208ec03083d30f5a0fac46747b180c20f4c05e80150f6202a2435c0391c5e036c43588e90d26025411280cd017a0a1c1848f3091d338bc06d80651e2644ec68a8f0a919f3cec1c88f4090d7032c010816102b231b23e7c44d09ca01944358f1289cb233c474844d01620e04032806308963e9c7668fc701f2051c0fc824b0d0643a436c848b201a1f3c27248f588760462474c44b11d211340588fe311ea0c247fa48f5822a23d41c080cd017a0a1c2d7806107a618ec3d684d7095523d603083d30702033405e8025002a40342eb8393050e1eb48018cd311e7135c1b248e9919e1f4a272c18d01f2038c01c80570d061a1487486f305ee1b6408c8465087613940a084a0919f02c4065802102c2058c46781591e09233e0108161019602c4226839102b2233a46dc45306c9233e0b1816101c601841e980bd00ca018c02b801518da3b9c7578eff015606341f583e907da3c0c3d6808307fa3bc40a3824b217922a68c381468c6f07dc7b1444d80c236746f6844b8a06314a18fc16d01ba025a163c03f02d60462156c5ff08c1083626f880081630b1c15680610162374c6e883831ba902c615682c7041a018445480b10a0637b2058c2ad058e112c18f863b070218dc10684dd00c612a4255844d090617c431180b11152140c03280611b7a37e42a588068163033c06685cf0b4602c2454c0611133366c6d083831b39222603180611b0a0e0c6c3444b80c223d46be406f89ba033c065806300c2009401085fb0be20b6c0a8902d090611c403788da858f0194163844b07223e9c2258391058e315a31bc455095512ce116809888970b1c156820d2006140c67d43758d8e203c3d28632858f0e2c1c382ad041a018c16387fd08e23b2a163c20d08ca0e2c1c3840b055a0c7c242806500c63f747658d571f4618ec0ca8f3d00ae038c3e58d31101d0ab61c08025002a0b1c1b3888906ea0e041564375841a1374031831f0702009400a82c706ca112c24185f708ae0a92163c4b3063e083426e838100c60b1c22b863b094e0dd42fd85f109050dd61c084b3063e18dc163c8991112083403182c708e239da163c89900c2) (ReplayFast.packedGroup 6 0x26826c9c1230549364619b841b092242041f3475b8eb61d341f34d8f84da225a641c6991905198634c87c10cc135c62648d709b1b109c1d88491066e106c22083df0d921d3a6c5c41b20dd2c366c585a10b322c326c5cc0d0b362be26c4c427206135c626584c1180d337628d8cdc9a5335c42cc859b15f91ec62138d28814b13642d880a50f61361e45784449b0b09b41804bf5892e2eea0ecc11503b11ace4c884911355128625086b3186522a61c58a968fdf00e43f747418e8222a45fa4833899220ca6c0c4c1185d2fd6613848b17e935fe254845a930f123424b89869afb030c27844ff89fe3ff42838f3889ff140427f8f349af73cdc7fd85031ffd2cee80f86150c262cea5d0c3c51742120a6bcc35b064a0f0a6bbd05b018a13d26bacd750b32166c5824d75964a16846114d719632168460c488b911619726b6c4e7091a08ea6b5c143097535a619283c6949713342608a4a97f3138c5fc4d67898213345264d63883614226b0c4c109962f226afc4c113a935762cd8b149ab7130450d4d5788b60cc46784d43a06a407a69fc05506cd34de3038d549a63188c3024d2f899a132c51c4d1581d203fa282cd150a0a13ec389c7130605345631888230f3a13f48474d0f8996133451947878f0e1c6c2a84cfd84da411a67cc4c1160d1ed62d787b499ef41b43194cf18b2e33c440a4cf38b3e1a623bdc77b0ef1328e2ce833d1945338e248833b0881335e388871699ab0cf464d4cd1839240da667c5130c2240da36dc1ab060d11ce37486db0dae186421284e708e5328e3058ca282ef02340bb4ccd8c2218ba664c5b70bb50cb6195832c95ff165c57f4c1f8a3216e42c04b03983e167c2ce8b02983f2c7c2d08c1e95ff166c2cc8afe998b150c2b8836490ff00e443f4cc3899213342658a2c997f290c2698c0e997706ac39d4cb584d208fa64ec5990b2e308263ed0350c6531de64d8c8098d7104c2ed4c618b3a011262ecffb1fee0e0c7f94c5ba0b214da62bc61909da4492629c497131530c60d58910984b316c2854bf989ce30d25f8c4d506ba31aa45ec039117922e601c88b885c741f41714ba181a604f2347c6130d1d28c6016802f044603540a448e781a2034c4734a1986a6196247ad18d203d23be30d865c91d7178c80f48e988260984473c22311bf00c40a448db8bfe17cc23c48cf8662111a464c1ab02ed22d62488c77113522ce0fa85508267038409948ab89c6139c61248a9891a125c5f8489b884e0d62423c42706b2183c4234473888211cc1c18508911341343024875886e1812359cbf518621acc613486b886e04e4649486789c634ea42accf31bad1d963ab8764908f41ec317483389261122011c023019a088a38ec4e70a151c2e385828b0e3920960d5882398ce18c23e7c35f0a851ed614081de8f630d7c1fc479b8d3232723b5c03911551d1e0dd825d04451d062488493090e2fe2379c491090e261a367c48d13411ace2dc90128d4f440c352d17b0cb91a3e2468c608d13186c66b400781ce001a047c08f1ab509de076827682e30bac0b844b3808212ca0e5c03b039512e626084b8857303843da41bd837a0ae233bc19b028d196626c88e68a93199c65a453b8b2e14ea109c19d042513e62648cc480e301c482b419180fe020c6678ccd0102330c8c78cbf0d7233542fc85f10a9101be0ae802f0c7e056c0698149033200d2012c0230c7e03341118021019640b4876806300c20b6c12780fd07a60094067814907aa101469b806506fa092c03785bb09f211940c8803521d61d0417e46398b4a31f231bc19b039904062ab81008b7f16843cd456d84ba16fa2a6c54b002115262a585631011150624c845a846b1bb411a450d8392167c663446784ae07c2000c5490002002c15a42b9857207ba226c603059900460088676889710540d084f487db332417382eb14310e8e26184d1099e28c21cdc6a71a1e3b6a1bac9a3098e241a1b7c33d06762a4218fc0ef17410b1e0708403026505c6263817084ff149c019423b8c1e21d20efc6670bb5073e0dd8658839b0444816416d91be07e431b4147882213d2085c10b218d04762d38529077e163208cc5af050d04062f985f90bfe427c12b81ec81f706cc0ef81cf0d3a1b52058c0f30745025e2ce8534808b184428988250c5d00e6031823b008a00e404b838d07163b4204bc06300c236241c48d868073018c0308045047600e46c0838b00c63ad201cc06300c2011416d823b016201940b68039071604741e58119012e3af47078101063e22a475f409780c6018416d86550ca623bc1e5806500c6025c75e8e0f1d620f9403e831f01f63b3c1b78eb8823304741c081470232025a0a3c0e30716018c03082db019e032c0328057012e3af41f683e90f5a3b3c75f8083080a092c0a386830de6063c27a8ed2823b0e04071838b0072018c03082db017a01940128015012e3af41b2836708a614bc0808eb91d7e07dc0d98d150d0a1a4434e811d039a1d1c70741d989b2061a0b6c061008a018c2258d86823b05b422640b3852a0a9204bc06311120e1c1c58eca808b0b1c04b823b023a0e2c022863b016200e42428115070202cc2558855085e1e9c23086e903b209fa17bc4d508c1047602282c7012e08ec05883810166414408a80cb017a01840108015085e118426b84d50fa6))) (q (q (ReplayFast.packedGroup 6 0x34c74bc15100693a4e19583c095ef364457b4dc785da36126c3c86f152d12c638486b109620b7a6bdcb190b722c5a6bcc2670b9d35862cd8c1e848f121423d87408023091c00880850b56150c30084458a42364c2224d198b562fd628e854297cb0b9c18144f3855212ac2794be385ce440a40cc295103113ce7cf8fc11bc23cdc2798ec88b07147c01883bf1b561eaa27fcd191b311116152811f0fde00ca123c0110b56147c2a141c59686124c5a540118aca004207dc6250536181205ec5a1046d0046008822500a6012c2d580bd01e21764056828707d2095c6969042817b004411280fb00a602141ad80bc81f7004465382470efe03ec0e28bd516fa2f8c5f2860b09920ba42dc8582838b2684653877f0a7e014c198804b010a45843cf874b1cee12ac3f78115023e35e424082d7053e111401981c50586427c2118d8712e91116303822506620d3439c862717ea358422282e9161a355207dc247002203ec3598011048e03ec45e853f00a6021473b84ab023e35e416b829f09fe012c2408739057e3a3207dc2ed194e1dfc30380fb1c6a166c3cd84fb1a7503ee29f80530096021473b84ab0fde045408f8d7909020b5c14f80fb09ff00cc0e282bb1d1903ee8b0879f0e960cc41a687391a76189c6b880fa848f329c29f8011044a014c2d58dab00620a5c1b282a509b242a41238639106e087c06880d509ea13fc6bd4dab8b560884569863890df371c6d5886f1e9d2e0624b8b809d1b3f047b882271f7135e67df8f6f044e3eca07dc44911550046025801100a603ec07880ad07d20a1c12b8d2d0b56176482148758c4e21d2569c5930b96086a340c11f006503ee0088053010a03ec65383e9017b342c05e8326839f1e7c3d287090d8e32bc5668ad915a6407456740fb81f614fc0088053010a218c1938681069a073c71288f3852e0a6401941cf90c6014c025808505520a543dc8e7709563a1408f81790066071416082bb039d1a0668580c1017e0be434088f2864f0d3c19348f385ae12ac7428fd68d03342c06080bf05f200d402582a90f7239dc0bc812721523a1473c82c5039d0a6e14d8d78848f174c4218656839f3dc47fd8de11f823bec76480ed007607ec34041c1992a299a07dc8f30a7e004402985ab043e03040568c7f043e097c12382210382073c025852f05420a9485482d705523a147b88f9f1bc23f040fa803b01f523ce29f80110b5618fc31c85930ba6172c82188f29d0b38dc3594e7b89c62c6a479c21b0062014c4794dc79d0a371a6bcc29d0065356613281ec9087428c01a47938926261236bc05d1ab1004602980851086004465383251af2033c193c127081100461938011024e135c2d58e8d0f59026e265809a864f210c2d58011069e08fc0298085024e008c204409b8836143a008c84300a6029c04d804b0b560d940188e7b002209ec2ec81ed1a5a195a008c053014e0d94018823f1a1a088c06880d5048e12ac02980a706ca0c9c833833100961e4c3a084f7002235c473b81151156112436b87a722c23a3e27184e718751e4e25584f50f2604f423d4e8d806a46040c04e8985ce197c8bd82e088131b1415282970065004680d8f7f1f9a40548088fad1bf6405c204854b03ea03940084d8d8b323632421c053014e026c2d5851d0c72163c6538325042e210c362905a9d0b07ec0fa8db69d030b9c4114e53824e0a9a04dc5ab1d02026c72948f391e6195a04dc5ab04c2026c11180d3082600c4639803506ca174c4284e818ade16a431f85d30baa195c1228e7b82fa39de15382a5052a0b5a5ebc0a7100511165eb844497eb39dc2248b748d4b0b9c35282e0934326845e1849117a926862498bf48de71bcc4d04dc79f0e21bc6e3400180be000273cc05506ca0a5439c4b95973e2eb45ca8d91170d39de5bb84c516e539c638087c2820f041c084860496d313645b44e69a05a05fa733cdd7078139961458e5b83ae41a2729c5d5047d3916086847e98af131462b4e3b92ea12244bb4e398c1e1824678843f0f3538de49c8495126938d64d48495131d38ce49d848f1269371619d8dc49c5f109c2618d948f5f11fc3d784789c5b145440948638072218a2c2c2030b0900461c580108b0b0e9c2c247bb81821eea2c0c5150b01353e3078d4e97af109c2128bd69c53399c7bb4d959b2a1a5a712c2d705413866443865c9c2b0cec40f4e138672207a6d4c4d708b91d763ae9032935f12344d749a589262692347c6070d1d02e605c83b6974336a45d04e0f8cce41dc1894e078c46181413fc52504fd0fbe2d6835107dd380e30a8cd09c030d2c2304dff8bda12da6a7c5970392353a668c5150b2e334263ecc7d0a6d37e62648aa49aa745046a987c29b1f0bb46c74df78b2e353a62fc48d18bd322e24c8c8a9be7138c4de4d1d9a3a18ca6a7d01f206a353a3bcc2d705451b4e36987789be3126c6454cbd997a197a6f5c33d1b89375e26c8dd0915b22b42854cf9899233e26e9c4e309ce26b26e8c5ad1951371682c8814985313242608c288aa3075c2a84dc3824e061a278c41109e136263ad8d8896072bfc5814dc195ce07245444db5822a121422149a19342261262fc61318bd233e2618427054a150c08a88ce865f10d41974da988220f126d2c4350c09367e1d3833107dd365e16990969b2b1d5c25b49a18916) (ReplayFast.packedGroup 6 0xbe2008c5ab002204140528565048609146868283004609ec1af80750b56091426c8d290796090c1128445100600b46c685d90baa034c1fd8411208640b463985bb06460b6488b82790802093c0c980410265008e00885ab014a091412186f104f604ec69484f300460d84193413b8022029413d85ab048a041426b85d50a7e08b42228639027639da316c4cb0d1d179e848814e8b073e340fb8dce89e709ec2d582430112091429f85d9045a45bc32b44a18a4208b213dc5ab048609142a1827b0a42147411144738c4e3692222c243048a09ec11143f58eb6226a10cc1870306047c10c40a587ea029435980a515ee041400889a122c21e7c384844522c21e7c38485ab0a3a2e0464a85b70306163c0a18d54888b060c0a18e851c6a2e041048cae8873172c12d85da82af0ee40ab8278814b02941facaf7024e00440c342c5869e10c4230422b8b42166c5c942298b8e163a0ecc5e70cbd02962b28af7002216ac0ec83f9014908660438032814b029410c822a83b30864052810500220cc40ec8229069a2bdc08280110b560fd40a480d5048e12ac10f8226845710e45ca42298022041457b80a504320cc40ec90670a7e08b411082290956089a114c8390589076656e8b0f15d62c94591860b09920b9c30b85b90cba1f043a58699089207646ba4219814a22f42d5851d0aca150c57b810500222514115858304520d7c2d5863f0cae04141d3808b11e612ac28e85ab0bb2174c2c782a51a1a045440b844508e612845548a9704322ad2250c26d11aa3e2a239cdb31eca3d4c7bd8f7d03f222a2222cbd5178608645ef422b84560d941928d02845734a402a8d93054e0a5482882f5045510e626484cb181d08b62d58ca6845316ac1fa4219899222d209dc5ab0a86015411440a5814a2bdc00885ab07ea159409d87ad020a004410c8297052a088417a88b1011f023c7d78e49045a3d5a10cc5ab020a159457b80a502761eb40088d9309560a94150881705ae32b410c85430a3e11140438182843304541988e790c4e18cc3cf874b1ae222c4277844911562b92052c219074e0414319879f0f0a1c242b2813b0b5610e4300829705320a542a180a5039e22e44318d6110e510e610c813b15ee00442d582a5023e0fe4192814901a60b168168182843304ec2d58e948277159409d41cf8116128209dc1050c661e7c3a58af70b5618fc32b851d0f5a00442e9858f0c72022468681cf0ebe0fe4052811d06621dac47984ab054a0a8408f881700660b5c10c813b0cee060a09dc6330f3e1d2c3b5851d0b1e022431f813b0872181415f82c509e504ee23d813b01ea035a0e7c51d0b562bdc31f86570ba6163c31c81050c661eb400882030b56150c1148331003601546c9862d054e061430185f7028619dc8288479039e08ae7b88fc1045a39820e7c7a7039e11ca114c5ab1d223312113c2271f6239541158f64844f08a4113822d1c9d08a671e82291eb535561018cae95cb3dfc73a822d1f9922c6319879d205234ec2718b171af633d2239cae315be2b944588472995b0ee401a8cad064522c62648ae28a1f1324287476b8ed600e41f388b08f5b2bdc08280110b56355412c82471b1a00d43d642878176031c1434d8d8b56176432b8151078a0d341fc425584aa087a123c0d5048d096e12a825b0b1d355657b8d298c7e16ac3d64d2584aa086a640c04f21212bde26b80110aca36ac26c84d7097e2e5464a8d3b09c62bda626c2d71fad312614c8e689073034486547638e823f5a222c5ab088a331212cc76304b1091e0618286820b004412386670b56135c08241579072055c11483b2986732b41dc4b95938e26f44d589911b1a267a57bc9bb0b7226e2398c5ab0a3a17542c742478cce00442d58247020b195c2fc8543004a060c0c380871d3204148328055006a12861928032848f136425f85ab002209d42b286671b562e5442f82a10f720a9c18783130662180c2fb811504fa175417e81a1033a120c1238c3315ee1284398860b189930ce3198c810f3a1d2c81484491156426a5cac5ab04ea36ac16884ab0b56136425f82750aca2e543598e850c0e458471a879f0b361a641748b8189262e025cacd2915ee355441b8731189a138c3058d25172a08246194731975a3124617873116d5355633383111ee2398413e822b043e3ee2694c6070cf634ec2718d291af635541748bab0b722ea274ac3c70a3e3a4619285429b5713642d5851d1a06150c1929067198a0f040918daa9a07340c31c4dab81a639a2681c5ab0a3a2b4c653c01b0062331213ac28104890046008866704ea16ac26b812722e2195a343c49312c509d60088e9b0b56159400882ff009613640be817b054a0a9c30185f70c020a5c14c8295037a150c2558ca71b56089414087af0e8213bc3438ea71d46101413a46879ba61a1a13ace911d163a547538ead00ba092c0c780e9010609d2343cfcd1bf63c1c7a486871f5931366ba8af709c62e5417491250bce185c6818c4c9b5716ac6d58d0b0b2603c442481de9d3f199c140823f062239ee12f822295ef2c1458d8b0f1cf62bda74dc5ab0cce012c32b85f9029e0c8c2a18ca7006a0c241dc8e9b0302465c74f4cad8c7e20dc6564e9f8be217ec854848108fe1d0274dcca7006a18fc8628e9920ce029c1108cac9d3300c4016902d218a)) (q (ReplayFast.packedGroup 6 0x37be6f7900c86d714641b546ef85e2024c26986ef046d3c36291852704453c2e2d08e749e1315c40084f07810244da698c51b1a613c1623f81030f5d3c0e16987b89e030d9c31a87389dff0b5415085f70c793bee2fd844f0cad2fd62d2860317ea11441524ef7a1060ac277ac28b0d613a8638d85508fef14442f187f70b1d37fe69b863318721ea427e8ea09b8b12342344d63a0ee2efa67bc4cb1ac52b76333878c80070ffc001455b8b2e371220cc497083213a467b42658ab60992501d09b0f821c243ac8dff05bd278e50189e305ce2782501c2ed05d2280a549c2f105d62b721b7c36f15262a72778c01b005a04aa549ca9306de0cdc54a4eeb80aa1e2a1b7c36f15253226205847106fd0ed620383b48f0332243c085509db3198c3354c7998d23b5a0b8c2eb18f205c2055c0510155329632a8ed9194a0a92456c4e311593ba62d0859d16291d9660d85a1163512d6285876509690986018821b0442098408e47df8b5e1f7a773c2eb1a2d3b8e26a8dd0995716742cb8c188f1b18fc65545cb8b961e321aec33d012d0bde1ae82f69dc30bbc1738a0a944f13445134c378926269a367c4e7186d121e36789ab090e26d2278c19b09e11b3e24986ce9dbf264c249899e983f35642c74787983e14643c34def9d5e0e446f74d558b4618e46aa858c9dbb0cc46a14edb885e354a76cc34f06c211642044ed78b66150a769c5b716453b46104828b05d20b726bfc4d71afd3b3e2b380109d9b0bb44014ecb82520a92743c4cd1d0d36062648d809c5f182c7174bd78b6a2f5a164c6010be60b22764c3e91ad13ae60748eb89d7f194c0c340598716016275ed09f03d93ae6126911c8eeb013c3ba455f8b520912052c55f01493ade1c1911a9d6b00241bc478f87061e3a758ccff044504fe0cf813e80b3039c02c46eb84a21baa0a4c41102911566076825303f20e2c20645558ab215523efc5ad0fbd3abe7578de907164022757c383070e37d2359c6b30f27125c3c94ead920e124c4894eab8a26154a635cc6b12890b2e14d82ca9d53158c2bb4d03879a340a007c6790012003c1bc415b8336056a753c91b035623e2502c2ef05ce2812361c16f0d853a962ce8aec997332e41f34e1781e601e244fc4d109a6302a416c42f1a610e6e2128489088508662d88ea482cb18c483c9024810f082404580850112021c0498e4d1c2e0ec40a5889e80570e6c0b2401f803e02140158017005212fc2668219098220b2752c4d506b60afa751c3550a811e5e04280890f2d3a8637d8be49d37021404480769d2f16d48214d8d818e031417c4c6d98da36323bbc08b01121dda659c49f19653a462d78ca8855b13541ad82ad09653a2e2cc84d30d31350e6a1866e9d0f13245214e85898213345054d5b899a356a73fc41307811dfe044808b0efd39f62d983610a8539e612180f10155386670c8be49ceb0bc426686989cd30cf433747818cfe1e0238fd0d50e3d001e07380069cc318542b04e558c4a0b3a727c5a90a46163a2a8c61d0aa132d617390250602080c65a409d813a0912722ce450f5d0cae0e488c682930cac0a44c9b993631c26d8cdb1071a3de23aac01b0ea938f613182bb105d38263398e05852e0a826a9c4d506b6116a116c22d0065348e30a8c891a464582644c1d711511c8e326823f19590ede6a981fb19110d0e2718c6486330c641db8723068536ae74b83250069369602a845a9b270a2c16e4d4d88523532114c5230451313e26b84608a8310bc2a0454d8b8e313a206c40d0a9936366c68e0482cb382473f81651d15363674381651cf9354e01d8d529af703f40aa4d6199fe086a6aac32906cd322664482709aa707ec035440580de093a1bdc31b080a0dea01bc03700d934a6049894483d700640f5425d810201fc70b41eb805e0d9a0ddc1bb04ba07aa68ec40f08061422591c5a51645099613281f0993f137c64f467d8cfa11a2681c3fd084133ce2468d52998b10942448d1c994f0bbc1814c858c0617dc23e4c6b892624e21fcc4d507f1172663585c90b191f1636687c498ff16dc3da4c67886e11fa62ac2d1212d308e1758698981f0b443dc4bbf8cce0c425cac54f08f112de83e84b690eb122443a86329727312c2ce8c2296d303b4210483d8112021411e883c964b101418d83788387087c10d81c30b192c8e28e858e961f23547f64af7910e2f92575c4cb0d3110ae07c842b08e92b961d3858c955316241e148e98296460a0d7c0e3035e44f403648d589ce1ff245ec70905b922e682c8096916b13242498c24859b019403186010be60b32458c49d19d922a614582b090eb1e7c3a588ca90e713046424277849a09da114c5a30451218e0538b688b03165c2c043ef89aa0fba427c4c906e920562da87ce8db31624474466f8b2e2052259c5b118fd037e06f84b287e7062c42743f180fe19ba004c05b00110ad61f9865507e1001e1c8803d00d90016035800503c1000e003838b20ba1b6400780030569200e3048cf28f5b182434c476b8286049c0c0475f898a1a2a3adc05520ce04aa347c04d00e90d9602a83648ac3319c31744f38356133428543f789c6422a193c58f0ada158a16cc08718a90afe042808b07ed0a0e09c847e84f704e4166422d853621d209dc2bf0c0904ce5df85b91781041624b87f2814b158430240238342) (ReplayFast.packedGroup 6 0x18b200ac80f000237143cf874b091a119400484bf00c21fe425287e91195000640780010e42033c06587fd09ea33b4242841c80030004012806500c60b4422682cd103208343fe400985f6033400a806500c6018440387350a8220c442b8485101e1f2c40287dd0ffa1f4c44084cd001206940d480571d76360c7628ec71d86075c1ff88e080af019402b88531f21015e3ee87fd025e045c3cf88810c0e1f2c06780cb08e211bc8378cc107fe0194030805701ce36dc0eb81d51d6d039e18b83ff00ae00f400388e10d06144c334828d0d610026032806300c23cac7928d991e4e3c3c7598c25007a039c1ff83170262002239ac0cd05f600541988351073a20143fa859d0e69201e60780008e6b203c06780cb008a201c39a84f70ffa1234587485780c20e92235c46b0549212e0938c630c06313a422c12718c6180c22e48279efe37ec0fb8fac819b0004012866718de175c00082d1000203340658d4485f7000401286671931045e440901e802b00542528015022e018440787d30ff21ff417d87e986620e92010c1f51b95005608b8021002a22ec09582a500c61caa20ec6890fb9060620e90d0822f1fa40b08117090a06023fdc5ad18dd139614581d50561060640787f90fba18c43cf874b030204545018800830318c43cf87590302050c0ee8800822f139400082ff11aa203c3fc81170ff91fa60008c5505a2215c08a86270ffa1fec3fc47e38c222aa23e8c60f09a62aa23b4c12b05491b5e1c38f408cfb10942f740018fde15d40008065101e0b5c8b0879d2052426c26e820d0ffa189c425902f1002325c403420d901e45843ce9029041a426a270c3ff06f111ae3018460801f049c007444385ce1e6a205c0a70b6a0912182c59d0ed10bee244867d09a2388201cc59d0a2622e2000c0010ff21fbc01c849909c900e600087f90072203c3f487fd1b8a1e7c18287090fba0bec26b81270302050c5f187e285f700e440787fd1b8a1e9c374848d0c261fa43e981ab05f613ca000c039101e0004182c06300ca0b342268025103233cc3fe42fb9e4e018c75984710fd201940318061104e3acc7938f0f1b320bbc3e888f48003000423584930fd2019403180610f961f747598f271e1e366430a8631116a1ea420581950df61b5c182400188d6124c3f481ad034e1f74318879f0f3a1d2c81486fd00021f8c17384e1187100063ee84c90fde0e0406680cb00c2110c2f682fb211623bc27490691b9e094c0008fd288d710ec01c80cd0196119425282fb08d520c60938831189d11ae0318fd31d8211ac7eb403991c60334065857505f621fc2b4803900ca22dc665884490ff15d443f4f3b822a347a75ac4c71845388624488ca9bcf07ec6df48818c2618544404a2f899a345a4f9c2e905d627ca12fc25f1bcd118e55c82f113e90e662898398801f135c231400b801e002c75a447380fa020c710422d88e608b20b8c2eb02e108ce5168a39145e0e8c119473b85de1cea1ccc6b70d8e1b3429c839903ee154a79bc3eb18a131b61bb8c6c997f16a429582170b1d2aa6303916a8827104c55449b38f1e1c9c4d9440d81b610323dbccbf09a2133c51c429b85e22b4209dc29b027506760ce87b710713cd6862817e9def0204124911c9c97261c4c84e2f810201f4725441183361044816802f02a12c165828c210b422c82582c59f0b3a2c12409c5131025354e6a985ff09651cbe271872e992f185c64b47a39dee0c0a0bac08d02e9065e10182e082bb1e8c732411182ba065c088848298eb1c243ac82df0bda40c20b8c427029638bc63a850102e13cc6482859d1219338e59f859d166d280e2498d1e8ea716743a948af915e338a411c4e318711d462718a0289c30a2c31888231a561e7c3d480f90e121bec812910306020204124875109c205aa0ecc7610dc61be43e381d89e27021411e4eff860645d48b04eaf8272044a25bc4b72205280e0a584c714053a4e749847e8597031c14d862721b60b2a65dc4cd197507660ec85f49d3f06ac6534e3983562f92700c1ab1c3137be78986329bdb162c30242b7856e0bd26f3c5f70bfa180c758410f821e05726a6c4d520fd33562ce8cd486d7185c1b54ce38992338a5b4c4c51a99100e2018b688b93168c2e4478f87fe1e3a6c8c4d51c01055e856815699671354659403781b600da13ac5af04e915362d1854c84bb01f412e4c898b2e38e25fbc5af1d3d08ce30582328bdf182c2f74ad38b462b4a3d8c5af08891cbe2648d908beb0b9c16f44398b4610e20eec4c30f6101ae2738bf6801311c402e80091912075c0ee90e480131cbc004868d03aa01aa1f4c053064a0fa41b3444d8bea113264dcc9b1d5e0e341c483851bcd326e64d8def07260e3c6f64defa0060e546f24c9b9bde4012618c6651dfd23ae13181f0910f30c44bf476989960cf42498c9a8ea7181c3458d170e22178c40946d3892e33dc3b387690ee61e8447588128d471b4c80e44758b5e2142234c701056110ae2738886873741ac234421189ae150208bc4250c26124c264901f116a1e7c3ce87a70e961d4c374839b119611d42158509008e063408b80eb0d460842443c1ab110d3c7e2f582b09b2b131c0a58d9499ab133c66a479b8c0e1e6a78ec5130aa13c6631d85489e2b1824289859d20b2204a789d17517c9221e8458887194d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1e2188d9084171934122820b04851e0630e87808e4316e43c344b5898212d22c2c4c111590ede07283b682a3054473345178de21c82067c0cf0b0a218a199c3330a2e14d2486c90d035625ea638c0550f290a6e63882eb053531c650482e913d127c64f882f105d22842634c2eb13bd27c656d82eb13e1319617682e712612b8e6328ae305d22dd2632c2ed05ce2b42615cc2b05de0b9c47f48bd917a240262fcb2705d627da615c90105d62572612c2ed05de23ea16fc603053e0b7a60fc33b0672264a4bbc623085e12643d743658c0a1ce422883648ceb123c4bb443d8c0e1454678843d0ce9303635a8b8190962e0463144af898e2aa216fcd9105ed0b76303901f0f3e1c2435882df05ba12bc1048ac485ef0a5c40382f709bd2ff62608b98947728ec4e682f114a90506198814093db27b450682f115ad27b617482eb13d9287650e8a0d05de2de250ec2e705d6287251fc4d7147d2fee266890c97e713242658a9894830d5442548f5885213b46ca4177a03e23d43cf82690d8205dc1224233874608cc2698a0f898e301a479c4c513a9227e507889f11e522e645c8a41099e28da45cc4d109a63032119c647074622e41194bed93ae134c54e4bbd85d61d7256cc4991921238647082ed05ce2b6251aca3516b12c3e3088b0e8d9f138c3674a3f824e322a507c89f147d27be50789ef05d62b62507c2f105d2283a5adc49316b51da6017801d0ed12a8626b8aa0970f049c41882a317030d5c1a384de9543188c24c842f1e0a322a0d0caa1129106760ce830f0342120a2f7c33d0bdd10d601784350f5d2db63018e448c5b0a84153812309bd015e02b82a485fb030405f80c305fa18b25b0cb6105da0b9c55c4b61964e0ba455d4b47929e134447e45058c8e1412564c4cb099a2742512ca2515c52a864bf89331da2257254fca9f158e165c5644a9f8b36167c5b64a2596ea3b445e9422d852e08b2511ca2509a2288a4edcaa109a6276a4ecc9d909a62a7a587c6130c2a2d8257ac361069e00ca576cb0f15da166457a4b0f8b3616845f64af38b6a1e62577c34f052e201a575c4d3098e2d42171c28b05c528ee17582e9139128d62618b66827f040c09f42579a1a095a083c1070255289e1cd845a944b2a6426989d29447133c4e849b18a3e26c212bc1ed04ae08fa50acc010b362bca502cd0d183d01ce0398d3c8507189c14149e38c4e10bc45a49b18a42201a479c4cf146923c626084c91855238e26484cb1815238657482e916f5235624689b091971674575485793c6215c45ec2eb05e22b2a45dc42f0905070e0e185909173131451d48b7817e35f245ac6050c9e1172458c8ab18c9220600d82a510ff01443d84871891e248a403c129100d215e17789e290a73a2c3af8a3a908b369422e480f8c1e1304271906e8ddf16843774807824200ca402c26d22f9200626584c918110c9e0d583268ffb28542698bb88ff3138c57747f585da1e6a3f7c2eb07ee138c0a58c750f811d464c8816782ce257c3a8898882cf059c481475185d61d423f4c1dd1942058c68f47cb85e2200a3b5c4d50f19039e21380e68d1318fc1b643f183563bfa0e2c59d0f35059e0b381c507e2135c2428ceb130d0fc63b583f10d1218cc3ce902907ee1e7c33384d70f1a183c3038bfd0a2a3bd421184d7024e3b7423043f187e21dae5a38b290c661e74814879f168a1f2c1a182490b6e1ed455e41c58d661dac0e246898c661e7481486888ed718cc3ce902907ee2622344c3f717f50fc6319879d20520fdc5c1424985d2200a0e2c1c51872138c5a241679296059c4af897107e20922035c4e300d50fc624284d719d6392a124c28b09ae18c43cf87090ed617d20b3c94b02ce1a241f881610d660922344c2e707e3268434484e31779092614586310d1219ec6f78d2b0f3e1ea420787090df6364c2fa917d04920fc20b3c1671872138c5c14183814e13640c147cd89c623c21f8c0e907e11d760a584c70f991cd639a845c828313640a0412f825e289426884c717e50b8e10482e28977052c214875c85c70ec4214814b05c612ea3eec4cd15511f5e25f878c864f123419347d38296317a3aec75d10e11f2e2608b448f7b10bc3404783899a132c511420d940a08345b8477b89ae211239ac1270e691de62ff85628e6b180c3bc422d9de20a92000c001045904ee000813a859700041654721800231e213fc00104fd1a060008e068cd30004652462d8002358a2e5c0010b9503ee00080fa8a63000463441cf8002073a26fc00111e510260008408889b0004707434980020d2220ec0010f7910360008782879f000483b40d78002035a019c00100650e6e000902686830cf44c1432789be0e6a17dc8bd0f3d0b361748d16841b0b9c1758a1483ab167c75241a98b6a32da0d2c4cf067a0c142f185e50ef6025a0c2ccd518e1059e5c08b86829b0e9c2a64141814e218c0c283a71ad504c62918326825f130c5134117a12a36d46cb40e79dea14c41f340cf8b6a029c12140cd8c2a2aa2065c57d1a310196302806380020532030c33d1775015e00081230d010006000814109ba1fbc45888d4804b36e42a58de4802b094c2064009862e0d02000c7d70fde002425f8001101e12343098dc50f3e1e9c3ac86e9002a135426b87f50fa6200426f8c5f2042327c8378167079e) (ReplayFast.packedGroup 6 0x1bdc89d9143000909de6fa8dcd04ee37f203dc2d100f513b661f84ed1885083e22b834b041d24ee24589b492230b4403d84089203205c15348c7902e3204460c2a50c06117a45fc0d5226121961c88f248ab718242ad4853917e3faa405c8650fa331c41534797867a111a372c4cb0982305a21ec647087a283c51644c58dca134c26289ea8dcb279c2638afc8c6318c426984c5141518c65c684c7140d107620e8bc9098e285a2c0c9d50986274a2b3c7730f0a19bc6cf858081f7338413f80fa8a6b2bac4fc84c513f912ce2598c5e866b2cb459880e31655039e3a580e683030cd40c044478ee61d2c29a85e9088d154624481848283347c1f38115028112be04480850485123e28a89f519e111ae2cd8d36887f16e42a8443d8b32214a030c33900c1107626984c5143502763cb841d013a035a119c64304650cbe3008299052e150c1a6835f00650bde2cc8ace858b0b14235836108110b760258a530489083e0d282a2826b0cc442540cd819a25640668135041e124c4d4420f819a04d4242862b041e25fc48886150c5e1ea437d8887194d033609a80cd05ba0cbc4aa894f092a0bda197c0cd026a0b744a78949065e23f41778c88865f033409a82dd129e252430785150b2e33c43178c8906620cf43cf82ed129a1e14067892e85bb03344a48135090a0b741978edb129a166421e88fd05de1f42197c2dd019a04d44a8848f05ef15c44a542dd819a252409a848512aa0bdc47e82ef0c1e165c55484c712a506862cb879a819b0cbc16e8615026a0684317879f0f3a1ea438490290df6033421f88c11b8e246221fce3711de16e42b38940819b04d416e81a10c2a18bc3cf8773095e18c4176859b019a10fc261866f136d18c649f8c65191112be16e832f03421854317879f0e1224e4460896283430b748b0879f0e120682197c2dd0c2a04d42428607065e18c42578c250c5e1e7c3d0880b1db622f437280cc917b166c2cc893690171854317879f0f42309424286070e6a166c0668d530dc91cd6246893a895f18c416e86151266240445e859b095e25e2372c6e51d161b9e26389968dcb242c3af89048c6304d421ec48505ef18ac10742dd8c560b7417b82d708790bde17b82dd026a18ac75689a50b2e139417784cd01991396249897485ef18ac19786f105ee0d3c1b084df1c490cbe16e8615026a12142728631085e0cbc37282ef0dce03342cb8c528dcf12fc6ab8bfa8dcb125c481432f8c2a1e4419786e50f220cbc48284cb118d18c64d785970c621b9617787dc8c63123448444e5920225ec2668597118d0fce16b886487530d5417b432f8b2e18c216ec62b026a1214107848718f23892107c4d7024e1cd209ac2dd12b20b7430a901f0f521bec4bf892b026a371c4a1413585ba25fc4958615203e1e7c3848135122225b45f1814b137504d6112880b0c2a407c3d486fb0f3a1bf43cf87590e1205844b682e705162f8c454816509ca0acc18083f303a6080c10780fd04d209bc37286e704823c1c87d86bb133a04d40aa83a920410b76303832f1292245c319879f146a24bc176859b1a9e34dc4aa82dd11fa2d1c745821912990b761978917129228d431582d705b928d619789490c560b5c51a88fd05de2ae421e8954957323f42cb8c9e946b0cbc31582d7146a3c244aa4a358c661e7c3c287730b2e145433783311ca6033c4a78cd512990b7631582dd1e122a7a16ec62b1e12394c16e82ed1a9e28d469b42dd958e14545b08ab9054234dc144860f05b9286650c8010945f146c41649c98bee21fe2558b6c8f2b012c40b8186865f28bc3ca862b05ae0cbc43f843d13922bbc25581ab1e592bbe30a901f0f3e181c1778e8b0f521bec5778d85043224da577c615203e1ea437d8ea7194d272643f8a2f0c560b5c197843d0c2a407c3d486fb1392371c47d49c98c2a407c3d486fb1d4e33bc4e44a2f8c560b5c197887f087a28ba1b5c1d706d528be30a8901117a24cc2cd8a2e887b1bc473b886505422bbc21e4a25869e137a43fc32f0c5600443cac571065d18c62cc8998887b39dc116887f0f290cbe197843d12f6185480f87a90df6243450e8302887b0cbc21e86310c2a407c3cf870918e918c6197843d0c621854315901f0f521bec3cf874b0e1216bc73b8cb5022a2e6c68f8ba68c6318ac16b8e52887b25ec197c597087a0cbc51286151bee215c0668e850c621ea437d879d0dfa185474088a9060207d47534ae383922b3a512c32f0b2e16bc21e86310f3e1ea438486fb196a3a14463cc2b019910f619785970c2a356c6158aa8865f18ac30a88c71c4a0cbc6a186310f3e0a2473b811505ae0cc4418874b0f3a165c512843d1a3e2edc06682e715a928962cb8ae30a0a0332197c62b0c2a389414c86010bee180c16b8d43066220c4318879f0f0a2e1c3cb862d05ea3f5c2528ba1065d231e30a862b05ae407c652879f0ee61c243a58e77022a231c7298a251a3e3702652c62b05ae185472985150b2e407c3cf87730f0a19bc19880cf12e60c144ba4c9f899a34da63cc5f716d931d649f88c112d12e1e2cb85151a8627d619880ce89670bbc17389f4855b166c73a421989660864156451784562b6a156c9b105590bde36285171dae180476541a58c060bda0b3c62b02cd038e24981a48007038c00148ad8d6a2e1a239c07f08e5)) (q (ReplayFast.packedGroup 6 0x1416a85d50aee035c311830b05a20a7c080845d1a9a12ac22945479ff60e447f941018ce604044168ef088bb001416a85d718de1754184857701ae0b4422e845506c60da43a8445d8c46114e3bc86231e090ede8558482870f30045a48c051a462e121b4c369145a0e1c1c88ff486d33fc46ed838b1fdd0d2e0eb890e82370ec439040f981f2046a16fca59039720a42d08a90836318fc291882c82af38dc24a879b05d2258a054c2d502ad001600280a9043208b433385b105aa0864255807b05a2035c07a8543069a0d7c26f80330bb60a94081847b08960c4207ac5ff0c0217cc78282a481530b4406b80a9054a17dc16a800500f60b7c43f40a98cce03d402a80a9025600bc1b440a9800a03d402a80a881eb0b5407a84ab02af0b4450740f5800a04a4054c311232e0c4426a82d11a9a1e340379191064642941dc8157117e064405490eb2296027c5fb82670896173c0dd86b9036216ec2a2837d07aa101c394400585aa001403d81cb09560b1433380f4858b19a416240f58696001416a81cb09560b44152829701ea114c2fe86570c0217dc42a434b85aa072c2558005054a180c230865506220a6486385f701ae176c22588ba8397035c16882d5000a0a9414c81cb0d66330c5df85f70bfa180c8638e3d190a07e426e892d122e247c48e86151b15072e06b8005054a0a64301845d0ca60c442fb8603218e11fa002c667000902be24b892c800b0b44188855d05aa001425581290d8a035c2178311053e01ec0e540058622465c16a82d101ae0bfc1a586b3045a1d6c07a81f9000a01440578225076e0dbc2a38ed6876f37a47d28fc51eee092c1db400585aa1acc3ad919701ae0bfc00285470afb16ac2a1400583f215dc1b785451bd23e947e28e2900090d2e18882d10696157685280aa869704a436280d7085e0c4414f807b05aa072e0ab8681038315dc64c84590395035e0e080d7102e424403c804b003203cc75f8f3506210a8e3bd836284cb37347e5838b1f91070606b81c10952128c16a8e52841f049c35a834b1222083a0e0c1c101ae0a8c132451989ae13641b142a38cce0b5431e856f0be217dc6eb82a304ef049c1b1426581ae09943bd80d700220704333874106c6120483f42658382035c26b84d900220d8a0e0c1c101ae099416a88310945099606b884b094d070606b8c0f1862004450740d781ae146416a81c10952231a0f0c9f11bee27b20e0c51905aa0b440e081e10aca285a0f0c51905aa0b443a841cb95de2a5a0e0c51905aa1f4428c82d509522bac333851905a2035c2408d4d03960704140827518a2429418841cb8cce353400d80310eaa244422c8c9883832bac06b86c50a3201ec57a80d70a3201ec55c866709023534575857d0d8a0b5417f85770a8a07043c6884518de117401985d70ba20a7c39c87690aba07e44bf81b303c21b548a1869d0dee09dc0e58221044d070628c82d50aee035c33384811a9a2bac2be82d10caa116415285f70c0209944848221038104c62e3813084cb19cc13281de8383158c2db85d503f2089c0e04aef8b5614842a14aeb8a320b542548c9a952f16ac2a186010a3e28d2414ca9114b22a5c4e784d305e21e6a0f0c82903c2092c7e74ab98c0610c451ac807054928b66ee83831bbd1466480851892770e541c58e6a9213171c2b148d783760994591487597ea337233ec67d1b6d21562e88ea88a33035c15082a70bfa146422c8c6f0cce175c1894519981e0a8428c8c310c02180c06b845b0caa150c3a887d110a9146606b82a7054217f42548455196e175c28c47d18fa2392a438c87112591f464c3893a81af035c142c66700f2303c06080bf050a351206bc22d181e199c06b80f510ea0b54253874111ae07e448485b70fa1242606b890911af035c116887505aa0a042ea8d2511ad21d633385a30a920c4c15085d51a4a21d2484c5a303bd235e1148b230aed21d6300858e8fa33254496467d9f220e2c7ca46658b1e164404580628a330b54332831281af035c0258275045a240440b807905aa0a9405f8285094e1d045888221146903d63398ce70621035e3e882d5094e1d04240822d181e199c06b8565193207bc25f80f50c52146448e81f98cfa235c6d981f91ec919f67c58de71ea5146611681ef0902326c4bf8769066214fc08382a50512235c4968929124624844958b0f0a3219f2083c055020d03d63e882d5094e1d04240866701ae326425f8c0f045a15940f7830901ea0cc450b897f0ed237840fb892d124621d449047699b663df41c58f7a81eb129c51640d78fa20b542538741090201ec60786670aee1d44484831115720d8c3b485ad0cae077c1f585cd01ea035a55cc2d5094e326a484c7d105aa129c3a08481050a175c3df84bf15720cc479b8769054a043c0158913120e21d44844769853e01543b4836895731f4416a84a7181e283a51ac02b044e23ea42fc05506d11f46607866706260a843e885d70baa38242fb860110be128c6188ea8945b326c50b446b92b6256447e846b125d035e2db826701ae06640158c951225285e48e898d1322257c691894a88d70bc42354a0f99361d42432c8651e5527d64fa8dbd071236ea4fac38d072a3e9a4bfcdbf1f520e2c7d54951961e345a4a0c2eb11e909c6017801d0255039677382f112610016072824b04e2) (ReplayFast.packedGroup 6 0x78658185d703c2183c166820f0e9909563c6844f00cb18fc0324171854a0454314825509f21efc27782f5019a35d47478d5102e109560948e250a6200141aa8d190a861934328860504c60e6c4268255106e0c4227cc63f09f11f8e3f18d3689f3169428e84f8844f295c2cd8a8c810b02140fc8226907b02143d84227844e20f242ac8bd1255175e5648d0f0bae20d60e484c48fc71f8c61b42ab855625c2083c51d020e3462043c5a900c6022422e401f803e34dc04340a5814a35621d8c9bd0762267a418cc551ced1e863d0892c905f05b46dd81f51b9120b61778cba90532c741748bae904b124c490409d8b5e0272405c50d18d50b363d0901f0f3e1d6448c82cd14ca296c53083b110150b3639f82cc860b29a453e86150609202e52f902114c10c1653c830514ed1ae635c8d368fab32745c946b98d722aa23e9c615051634d2231c46305d231a23e8c1d717511f3e17382ef1399040608082f105d62b3a3bec1c906e9083e10781c90ef90ab652a8a7f055a27323dfc57100091eae16b880a8ee338140f746f791a61bdc3b847638406059201cc33d007112362468964864f2c3c50e87ab064e1efc1458b790ec63982193cbfb064e2cfa3dfca1d0f7e12345d18d2318791efe80f879d0dfa0ac40eb8be1104a293a193c9ff16ce0c9c5af47ab955e275c53e87d3155516063bf83611a310b8e2cf85a1182507864a2858105c607240f046cb8d961cd64d781c90e691e8624689228efb345c072c0e511f51d364f68d0f1a6d098e23381f104c60c4239fc4c109962a6a382cafd030a2c1a2c0c2c51a1e1cfa268c581098e134455242e3858a0b8c53346f78dfa3992171cab513ba131c55a8ab713ba2ab45388a8105c62a8a36acb0d0b42166c1f38c188bdf17bc4e146cb960626bc66788d483c32c0c2eb830f16062c3c0f089508baf34bc2eb8d0e8d371b144bb468b84e23bc4365417182e21bdc36a8b7c82e33a1c34581710d351b567438705144113e636a854282e31d34371877d02e2290c27c8a4482e31e840b884f918751e8661388e9185d1df65cf84f917491dee2d886010f9e137a39ec6090e791d8e5bc81ab14191cfe6108c4b176629445b78c4316420b8c61f44618bfe14a41b38460810f23dc41a88a110ee233404388ec8e53344c3ea45ef92b625bc145895b133e27144da89ab0c3a144c21285ee8e43085c22e470597be05c45ea46f785de0b9c509443d853e0d9202cc6071a2e407c45c83a30f3e1e8421e403b80760162372c34f100d1b5e7a38f431e2e3c842ac8da28dab1ce43be46cb8a5a22222e5c5cb0b1d1526090812900661ce42a445e38bc60dd235cc6110c2a2d6a350c93d1a3e24e2274c4cd11f508ee68e84e904751a762ce86488d03338c6c98b790b3a2dca339c59d0b3e24da334cee91829194e2ce859f15c118f65e1873b14550e4644c8cfb07221b5a1fcc5ad06a20fe2306c2e70d32192438a86f91969175e66786e48ba3133c65145cf88ae16aa1e7c3cf122516fe79f8f470722368a054c0a91ae51576035855c868326141a0898a8b5709c442f455d9d3a3ce477e86a11bc515260948a2686c30d845124547894e1d8a235cdd308d512ee62e84bb1fe20e247f744bb870a0e3c7fa430993020b9c4b742618a52098418444698c36197423487c288a7114c2ce859f15f107560ea8be90b422bc2235cde31ff20e2c7fe445d9cf208fa229cb090b42302221fc7050b7e21a21f2c59f0b3a279c5678abf0fde2bf21e7c1ab13010ede31f873e870f151c6f0430b89be098418543758c12316a1b4c8651b310c4e2d18ad30b190c3e4e38913136a26f44b789c3133e12ec4a2430b8c020c2426f40018eee0002184c3bf0f550a165d882e9163d07062fe819d902e0a92002c2850009035e11e82450b523ac2002cc0f000a15240e08091000a035c15086030bee199c0ce88bf061d0b7e2fe82a0858b27cc5498a1284cf29446218bb3177a2dba107c1e11a2d06761408667033a0f3a0e0c667000a0c4a054c93b1ce501ee0c5818d049e42dc16d4005815201ec00282d501ae070425581270bf6313c5f8820e838342243598480815301ec16880d70bf618fc2f881c1006a0c242f8864d0bf6077c133844b076d01ee002807b09b21fea03dc00500f60b54008407b800a02a428c8363024e01ec168866706da061c17e8d0a8153001405482d501ae12ac07ac42f0d950016002830901ee03d210ec7af005e2e520e0cba1005e0f1a0abc49506ea055a08dc4570eb502f61788093017904065198a3713ce28e470189f881eb01ec16a82d101ae040407a82a5058a272207ac101000a0c2c03d82d505a2035c08a829f038208b408d85b10f7e12ac35982810baa114c07a833107ca041c10e85910c1a213c23582df122626f43f7896e85bf181c80f879f0e9611244d48907055a24e208dc0050612035c16a807b0616040414f81c108ba12143ad8d1905a204542b282810bae32642a184bf0a220da416f8aed0aba0e1c21f8c0316962ffc30e81d7023510fe307901f0f3e1e943a586cd0b5610fc5a18d49168916ae4f78d368abb0b7c5a08b7f17de348c5f5445d8202035c16a807b000a0c2c14f81c10eb60b44229c5d701ea150a0e0ca2f0381040600282d505a2035c2bb862304fa175408082a50c06180441785628203))) (q (q (ReplayFast.packedGroup 6 0x7c0268c0f094e098440b8c9b0c1e215c097879b142a032c2cd85b9159a2b7c70089e481972e145148e39178101660268c0f003e215c0548d190c5618cc3cf874b0c1e01640728aed161a0cdc41881151a3e2bf42cd8c18815302a40268c0f003e18ac065835f04c204ac08484ab0505032e31580ca81cb1b5458683e715fa166458c40a9809a303c42b80a90c560cc400f84a70e82098408a8ef1044218cc3ce90290f3e1d2c277884f0f36112445588b11e923ef42bd888681971d6c73b40a9803e1e4c3158c810152007c0268c0f1cee169428e863f020e3bc43138a0504c6129c0fc40a98ae2007c0268c0f0152346442b80cb1c6a38dc2cd84d10f35032e00f804d181e02a468c88570c661e7c06584d11a6d032e6078607044e3a9c6f782ac8153007c0268c0f01521e4c26888570c1e345c19886430c661e7c3a588570c0e24841f38ab31562341453040a98662032c1af804d181e215c30785a50a3a007c84887930152134468b40a98c8618fc607862b0c661e7c3a580a91032108c22089208153129c48e89150ed208bc11882650152096c8c540cb8196007e2b8804d052a039415281290242346410c8c0f0c5615f4298843f10ae041400f40e5809a0d546408219181e0a5431580e50c4a146c08d82950c7e21d208dcd69023608aa072c25922c21ea437d804d181e215c10c80e504e61e6a072c25903960134607821901ca45843d486fb0532201445e894284b345843ce90290396013460788570432096442a879a84b327644ed85b919e9072e1aa804d0c7e0a5428e8821181e215c10c91610f521bec0e582671c6609643cd8631100a19d43fe42598b4225cc136917d04b1099e8b087a90df6215c1338d3704e709cc20e4267a2c21ea437d862b06aa320414c826722fa325413485b71646343425481f8853325cc2d0893284cf24c412cc5a112c1072e026863f052a14744108355043218ac12c8e3310e2072a12cc63f009a0a541aa851d043209841b284571902303c12c85d30bb21ee47538f4705863d0c78b8da31e4215647a54261809a303c3158e7684b332542db86390b4a176c123883e84570d9473b411b806a0964656404d8f7e18ac0268015019a34641a983310a3a215c10c91610f3e1e743d487090e9640a437d811b045609841338495166a2ca44028abc84cf45843d486fb04c21e7c3a583e7167a2b144028b2e84c32ce45608805165908ae315804d002a086442b80cd0a3a3464198835322c21e7c384874b0f3a40a408d82610ef616c41158267092a32542db8ce90406364c4678b8284cf215c066851d045645843d486fb0f3e1d2c38483e7192a16dc67482031b262b546e38b76845745843d486fb0f3e1c240668c950b6e33a41018d9316ea3614568411b8c1e033432e85b719d2080c1158d9305c2046c4e5422b94f229d453d849507cd046e0a58a6e809b1dfc04880cc802b013400a811a83a316742cf8abe82e316742cf8a5a823705c4307822b000a45843ce86fd03a6099c23182990236325414586231a761f4c15885b709ba04b40e8877909050a668b0879f0ee60a6414d893105e2207c19e8a06853345843cf8773000a1a6c4f7850d1261099e0e991610f3e1c24307820f155218c429a860f155212fc8b0879f0e121dcc8818d931a4634ec256820307461314668881f0662150444f82291859083e581859d0b3e2b3c55f8d931a46080c1148b0083a7183c4f68d0f15522c0c10781d3158e16845a9422b947604c40028643097e288c5f6854106621a6c02289d882e305c411582671a1d09ce6e384c484cf0bd416b88351ecd08ae11588570f3508ae42b867322c21ea437d80cd041e08ac0e9d1610f3a1bf43cf8709192a34ec207860f0af2348c1458d930562080c0e982290dd6168460e422b99c6371c563420f971e168456b41719592215c098c60f22c22aa43cf82331006167452d411b88c6348c4f740158f7e0052072c51704560bda00ac015019a032e64a85b71a3212840b84015819a235c68c80cb05ea16041aa82d7054a320408d8c951cae3f5c6e78f8d02623f4c1c68014809b01340728b05058a083c4b742639a4a1cc2026c04d0f7e0bd416b85710a8d0136026860106c215f2119ca630b422a72098c5831ecd04066918abe81cb03940f0813081cb040430782630466191c4f68a3b13de333c39a81c901c908ce307823284c70f944d783e517f230e2098c0cd10ae0404307804d0bee168c098832707ca08ce2eb8aa8820301343df8299052e0bd406682d71a3216041a48546809b01341318101054a389400287bf04e6199c119856b0f6e0e9424285ee82033894002856b020108ce8b2873322b603046a2410184c6013415281091c4a1efc08a82330c1e0404314860f0c7e181428882670f360a6c23189ed147627bc0228ccf1a460cf4571426788a618bc662879f05c61dcc589835d15f5098e362804c820318bc3cf8b0315520a6c4f68a3b0f2e0402107cd2f041e29445268a451472182462b420f841e18241318b6511ea2daa131c75d1379083e1338b6f188613b42ef814b096d01360268e2503c315ac0024171964618e410d80d5107d013631482a502e2078426d820f094a121c095804d090234e4345420f83c20bd42528487189907860b882a50c5204a4712866704aa07843d086cb061d) (ReplayFast.packedGroup 6 0x1e9c2cf87090dd204ec6c98aca82c714bc315857681cf183c31787a90df61e7c3b9859f01ce14348bf81ab1401039e07389ca8277277c55e8abb158a125c27184f2809b04c402640e7899a1e6a026c0e722c21e74814879f0e121824297800502c601340e18c230f96165c54f83f7163101368b087a50d9a1e7c304804d055a27c4231836b0275058e07391610f3a40a43cf87090c1e058c0e1824913d60fdc4ef41c3949613a476881d082c728444f08cd1139901368b0879f0e12183c02684c710061e6c2cb8ada809b2b545d58cd10099039e00280e722c21e7481487a50d9a15ac0e187b50b6e058c175834303962cba0b1c34302c627f20e1c0e7008e18fc2d386670f3200142b5864522c21e74814879f0eb21d2c31581c305e2077c11d8601054a31ac08a86a08477055c213829a83bf458402380e70c7e169c33387990c8a00142b581c305e224f20e1c79d20521e7c3ac877304760d0c2db81df04fa094c1ac83a70385094e2f484270a6e27a40e489d2847727ac4ea850d1491055e1a1815706b1074626681d0846713346af41d1898227f2073c63f22c21e7c02387fb097e200c3cd813101cd072e53d8f1d1751058e5248f1d13a9039e8b0879f0e961d643d386e9008e18fc3fd84d502ee24e48b087a70dd21e7c3ac874b0c1e182449e84931406077465080e702c627820bbc9df15822b142498a0303ba058c6504175a2c21e7c3848c951b2616dc1018ce882d328041fb8a48827715ac4f74047827600040238998827705a409d8047000216644e0413b827605a602380011a1e00540008047143a1e6a09dc5a10c5604ec0238015000205a449f8e77022a190c322916112d21e7c3d486c10df60c044db8269029605d42af416980023cc209dc0150002011c4bd40cb81961112023c047002a30aa043c6130aa1011e02382330f361b9c48240478466165c4ce864302d218fc2ca804702760a5411980150c1e45843d486fb03963b2c36282a5010e04544108973035638e42468176808f330c3cd81690276330c1198015008d072e0e58652808f45843d486fb0c1e165414a804712e6072c1528115035605da0e5c59f1c722b3a0b4c233120904ee00a8c2b046608ec09d8505129904ee11d823302d245843cd879f0f521c2437d813b22c21ea437d879f0e12165400081cb196a258209dc59513f20744595830104d208fc101813b16a108ee00a841d002a08cc59b8169019a00048b0879b0f3e194c3848b730d02325469182030b6e393c5e54233899607120b8c203204505a6119817114d6185400a8a850c5e1ea437d879f0e1227443cd8ca702d2440c53b4171846629ac30a8015150a18bc000859502e21ea437d879f0e1232d453b4233838a134c47941db83b61bd2118c4970ea508be60f8340845704542234227852a31e2107c2e71bfd083624988ae83a7138c57e416d99920d0a00ac01502630ebc3da41018bc62aa2048c59d1026024200acc0f00290246265849719ee106c19c8e2d09c6139c1ef83bb072d011e3158ede802b00142b580470c5600140488b810029011e3078047104a00040808bf322c21e7c0988249060904c652d818514b904060008bf30262298c1748304808f45843cf8773000218ac02389a5101630da023d1610f3e011c080877302da2c2c5ce88e3049105b62868ac11a462b42080d1610f3e33543b9810111c62c041248b90820314340808ace808f0004400804708a62c2435c82e91735011e00088010c1e45843cf874b008e1ae40e981151a3e20a40b682e9174d074e00088010c1e011c35c91610f4a1b3415288290c020a5c0b682e916620dac1428313074e211c5d3416d958e348c56b4047a2c21e9c374879f0e9600141c0800115fe05b43348d1f008e190c11d880f108e0f6418c41cb8c8a083c0e9417182e208ca0b6d01f0f3e1d2c22983e70cd2167c38241578b6e2b92065c051019504ee0a58cae825f05b44178dae824b135c092818682370ee419183d506420df4200808300f60ff468a4109932612244ca410781e60912054cfd31faa0e2c6e7405984a60b1a000c62b1e1218ac0008295003e1bc43008ed706c215c400287aa8003007c15287bf0c5602a410c857100022204066812b0212016400f82a50002220405482190f7e03340958103045a16cc2b282570ae2205c31581071dae17cc16784ab1cf6027c1348c9b041a0aaa083d1610f3e1d2c08480cd022a18ac19890a9109e0a0c22488ab1871000605485710432007c15287bf022a15942d9862b0c7e147468c8815066242a4712822d0f26205c12b80010c66213c277879f0e96112445581059efe3eb47a48dfb03ee3a9a054c01f054a1efc2b285b30de202a444080cd08ba343408380311de21484577857108a2205c6b4811b130e189c4108d010209046e15082a5102e115c2288459090204ec1b685d90ba640040fc8ea70dad041e06587b08153007c1528d190ae202a43ad41059086039669685da8197117405580c1044502a668c80550b661bc410c87210dc9016624282830e8101365378ab314c23b4453d401f803e18ac784401f8aca15c40268c0f10ae007c0548d1900b238d471b859b0f36055c09740598c5602a42be851f0be617fc68c801f009a016406584ab050609840958051172a0ad2065c6330f521bec31580a91a32)) (q (ReplayFast.packedGroup 6 0x33e2038c4c917f901be42784bf1d223c0c17a80f70aea057a02cc63f013e1d1c14d806f032217f42fc85f10bf60f2c2d9822504ee0d4c1a682dd080a0c8c1be805d0142091413c8d2d00821b6403884010b7a064c02c40a18c7e1d1c1be805d01120f2c76480a1047200d41ea840107720ff4076824b199216f420683d30b760c6c1da81930759027e2fc88150c7e0a6c2d982250486336c04f8ec914a600d469683b307aa0c8c05a807b042617540da81a30e5a0b6c2bf825100b63c1a03dc07b06410a6e2b78a188533239c8164283943209f62b9800484f732e41fb42778a861934302425592de38644c041138bfe1804089422d845a09546d083891b4509561c5838d1e8d08b67a08d9d072a3d0a104c00505e907de30d82b11ce2422a0eacaf722810676169801682e31da46d88395071236ba0abd06108f504ae1768cfc82530054066410f8b9a158a064cc4716d6075c55a409d8bd605c43fb40858c1216843b986ed0d32207c1ee823680d70b9c34a402b85ea00d2014c945041225ba013c79f0f3a1d648148156802f001416b8569000a005c2fe819d05ea03da00bc00505ae18ec0158005004e1ad406280c7002e424401481ef0192022404e82870de60212013c02b018a001406382f30e52001416b863b000a0b5c2b7800505ae00ac00b9091004e043c3f94027818a031c1798027002e04ac394402b8056001416b806b102e320413b406b800a01ac27782f508d5043e14f812919363b8c780402b84fa00ac00282d71bae0d8c0af806b0c76326a015c06b000a00ac03c8c81017e030417982d70c7612ea015c1d500d6001416b827d09461bcc002822d054a07bc0fb8dd1021e326c1f5802b04f625fc1a588fc83ef128c379836305ea0e1a0eac00505ae18ec035827d0b56041640b8c9a80d700140ea8105054a0bd40de823d123a13bc03581f6847b16bc142410584aa001416b866303aa0db440b810502fa1bcc25184ef00d608f4413891c820b095411681ef102e001416b863b0de613bc035810483ef3dcc6f181f71f41095600282d70cc607541b684d704aa320422c82f50505095600282d704aa09de31d88c084ab075400282d70cc60db426b8af30b5e04a422e8efb053e1b1431a825519fe032a0eac27d000a0b5c0ea82771bae18ec151427784ee075400282f519020a0e152810f09de157213bc1d504fa001416b82831bae09da141c1d5053e09f400282d70b9e16ac22c8ee30eaa18d42a441d5800a0b5c31d81d51096057c49a891d0de60a0c0dd846711d63a32141c00503f220e412384f700d6209a0eac00505ae24d413e81d50de613bc0358f491efe3a9c0e4890c83ab001477181d50f0601ac1418a95139e2a0c75386090e7508f60dd84670479057e40b815f00f20a9405f8c48852f0cb41e0428582be041c03c4283926a252c6c7897084fb00142b782d684f72474491892918da23e2139c8531bb1099e13686ee8477189c11d4125853a0492132c6171979098e619832284c32a3c17789dc84b7182446541d989c6039c0a581d884b319645eb8331074e0fd212bc4c11bf1094e48f833d124108ee14e827a83bf0cb41e340398c12133c01c41dd86721a8c40941d18eda0d9c22f41cb884a17420e1ccff08b906de26389248277132409d41a58b46172a039c34500e505de38f8008824b10dc75740a3814604920bacd8d0aae0b220b1c33b06722f12091c0891e25022e0268123002a03343158bd7077e022c0b141698bb23a5a091c0150c56013406684d905ae0b64091416385ae18b2091ce25054e048c185413b89822f3a039c5a709b20afc43183bf0c590056002804d181a04ec0268015090a199c002862b09b216b41db87fb208a32c42438c95043a16dc01a85db0ad623ac8b18072827700140268c0d0c56013400a800509b21fec18682fd0bfa0f2c1c082a50e66120420084a5073a0f4c23283c9062e0ffc2709119016a1d14210411d8b3e1df2073c14b03b90136023804d019a169c29780e702760eac2e385230a9a08a408e8cbf074e080c2b58167009a011c8b0879f02c6191432384970ffe0fb40d28a3482c745843ce90290f3e1c240b18169204a05da0b4c49707e2208c4fe4163a2c21e74814879f0eb20134066804702c605d41fb8b7682c72cf44fb8b27029612e209dc1630c1e18bc3ce9029009a04ec25983f71dc1058e307862f0f521bec3ce86fd20521e7c384804d01ce089409d816306020c0c30780cd0af206dc1f88168836f03a40db817787e20fdc50541638c1e18bc3d486fb0f3a40a40b181691c722cca0b1c62f0f3a40a41f88c9713f904ee026894902762dec50f87ef17b504ee0268c971512348c5bb40e7827615ac02688570c1e18bc3d486fb0f3a1bf4814879f0e120134066857902c6039c84583010606072c074817709c62c5a0bbc177036f40944548e65036d05de64b8ad481cf04ec0b1860f0c5e1e9c374879f0eb21d2c02380e702ee277c56283ef0f2206ac1d388731585058e307862f0f3e01346ad8803126504ee02680cd02c608a410181c3184a013406685230a8a01340668579008e45843cf879d0f4e1ea481486e90df604ec1808175211623bc1268303081e063c2e280e90d5e072c42d885d03c5072e766826d046504ee0e888030275070e0268857009a356c8b0879b0f3e) (ReplayFast.packedGroup 6 0x24942cb87cd0c2e039a057c0af01cf15a449440af8326249c48f807302ed021e0578569010e248447c892d22c21e7c3ac891901ce2492057c08709a201cc0c98927125202bc496861122c21e6c3ce85950b3e40a448a817d0cce0a040b6892482fb01cc48d8ea70ac102be2ba80051236021c49088f9123207644924087810e24740be80050c5645843d386e9015e06220bec92d02fa021c002891d11f23b642b4892312523a9c26684e7091609920bec087033a0b4c0c08569125624a448b861d0326249c2cb80730c1216e41198d32810f021c2ba892c810f021c11980730326249c315804d05a245843cd87a70b3a1ba448f879112461e84753871c810f15d44968193124e1ee4026407382fa01cc4908c0d11f20bac48c40738876191c3228193124e065c496860f00e6247c1298087030a248c24291610f3e111c08a8227054901ce039891505d22462039c197125a064c493808b22c21e7c3c2860f02fa19143ec891905ce0bac48d88f905a2123c31680731255065e2ba817d800a05f20c9c56f032602bc2b8891c832724b431987a70dd215c4008800503133a9c65089248303198c0c0876b123d06062b789270c1215a44948575123a3b642ce88130e2206043af892483030b540bec91b05ce24620bbcf150aea24720b8c5b1065d00f630d803c80870e0c021416f8eee06920b4c19919c9054e20b8180823734b408d414987420b720a1c51d08c104460ad8110828315bc4c5413f8b2e123a02cc64b00b104ee2cc8d408267371c17682350e2904be4c581c9126900263cf826d0012200a08ec6c50f5d03c61ce884b01e2127c08e8133128a167c0974133823a127c0788913093226d427384850752270c2ce8597133e271c26a83ef15ba0e9c4de8981085206ac25a411d81e2127c4898499136a04cc1d489c30c1204744de413381e2127c6b38913093226d42738619128a0bc42b889c30c124492097c571138504764a0896e81e70b5c45640f1890a18cc24c80ef104626b2077c79d20524502076c56f1e1103ae2dc836b0f8a23ba06fc0051ced036e1d889c6804307e4097817113ea0e341c4802081b3166c3cd40c58c2e222a061c61704a902de4cf8d29122502d612385c8815b0d6c1a88576810b06b428780ed060d01c6213814080df1dc4003406d8aea0012029c513023900f6176826d111500262cf879f0f4a1ea43b986ed010a1b7c37d881f046e08048bf803d02de0022028c0c50336044c019403b882a35e201bc589016d001e00382a6801300dc06d87b2800f3e5400380ad1f2d001e7ca803b01b201c4787806f1f1e01b400380091c81001e003868d0d5a03ac1c080531f2100260048d4704e2014426f82a080df01c47c78f0f001200ec6848161057239040bc817d0a063e6403780c3094901c61ce806d801200ec0368f8f016a1a3c6db84a308ca01c47ca40c38fbe32a205acf9700121acc05a86631a3502d67cb80090de501b605a800900da1bcc7cb40b58012128c036c06d016a36dc7ca806d1e1e01bc2818f988013002403640ad8a0e3c3a021c78f00860f6c0bb40099f2a10ec01d84571f1e030c05683cb001203663998db68013036400440c39f2a037c1e580c281bf3e5422b8f8f01b210ec01d868f1b6e002601e80070d0a1a7c0048f9081b30e0c7c840c388ae3e3c01d80c2815b02b422b8f8f1f2a00ec24c899501870f6c7208127015502b622b8f8f1f2a10ec23280ad07023e4418b80d901be36dc01e80c3000d037e01d873281b3115c7c78f91070200ec1eb83db079a0f64720805101563c3c0b081791dca03648258db681b3062c2328d07007a001c0d786830312140c7cc813f1d7611bc0a98d7b05ce40fa056cf9108ae3e3c22a8f95070602b2061c87b0d0902b601d8d09130612a41ed8e4100a23a4405640b5873e205a038c0070d0643543c78f9080df01c47c8406d80da3e5a01dcf951e1e00ec2838f9680db3c3c2838f94807704ec01d8e4100da02d47c78f9507b603cc7c380df01863e6c20187430d2201ba061c44b1f1902d639b806d9f2204ec7878db71f2a01c445b405387fe0f6c210403b9f223e5407780f100763e5409d8f9100da3e3c1ff80df01b21a0c34686ad08420f2c029407188ca11dc0018eba80a7435437080531e1e03c47c380ef01be036406180bf01760e740388f9b089a02d47c983e9000215bc6c340b5849a435402f83a706f631646aa8545034e04ca038c0df018601c47c988b708ca2c92036c0ef1b6e3e4406f80d9007a01b4341868d22761ab47ca90d50f1e119478780f11f0e0ffc02f80df01b234246818f9309e23b9403f818b1d723bdc7c68f9b016a3e0a09dcf951f32140c787403b9b6e21bc01d8f4e81bf0e047ca867d1f220e0c6408f8e816b162412f81490aaa2122038c32508260f0c7c1857919b23d3a037c0df1e9d007e00f806f027602d412b85690ade01c44788c29100a335c28640b584ae36048b087a90df6007c09d806f100a01c200fc06f044a12fc60780b50286360400a801f1851050e16a82df196d02d62d68d7080df01bc607806f109e35c467c8283016a360400a8c28816b33e46b8806f109e12fc0d480a7050242b2037cd7100de360467c884f0c8e04ec04f8070814305a4205409fa2c21e7c3d487090df6060c18082690286065c120406f80de)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4424c8245063e0e92024c0310b5214ac10b80a480770e2c0574023807628fc01d8049181e12643c8829500a210bc03a845b108a0d1c3dc80231042016405685271079008e313864d019611746b48215006a008c15e848280b301443c88059052a189c21788210b5e049203ac03b00921e440288627085e19543278106809312643c88059052a0144313842f1916022456c89e31b521954327835702b612bc3de812480770a5415285af052a3b2c14a803b1042012425780591e06201c293857680930a5401d882100b23c0c2928576807701ec03a813900a20aa4232832307920b6c024805b007600c418a8445220e0644127813701fa1aac33681b3036a0df48c783b28077053c325842f02fa06142a78035057600ec07241858c4e22ea0bec14f0c4e120c2fc86270a9e00d415d844b0ac504e6313842f08ae11fa056c42f02fa03ea03dc4af00b23c0c14a80510c4e10bc09c807b08ae015403a81850e7203ec0568366830b06141928b94820f041c0654185829e431c01a407b90960a547658139095e016478182950c4e01d400287b90aee0b0413f87bd06420df41918ea703ea158c2ea83b880b30a54152829500b220842d984af136101662fc864f1cfa3a8c2f385650c9e3a8c2fc8e7d052a01442328059006a0aec15e82a921220f5415282db06fa34b404190650772093c03d90eb049603f489a914b07f635e202cc0590b66014474a41258a5a041e00d81c2814b163c73f859280eb012c083807481130d1c56c40658b7e0e540a140518b5218fc313842f052a3b2c40c81b10a5614a40448c5500ca061409c812500a219dc05282cf18f631cc2c840a58c7e34340528590811318fc21788190a5214ac2d484af100d0196435842f052a3b2c2d4862700ca022474d85d50cc906166bb806483032a3c0d589dc82b704e421b817d024a189c0ad848282fb04e43138c67073a00bc0be812110bd05f600c9091086e04e414e802f0c4e05f4165823b029e34c475e417d8272189c63382d3215105de0dd8467047d043621787af08fe043421b802f0032324445a853f03a105b646c8dd4828716fc6d083931e79050616985750936005a09ac8fb035624ca097c775102e3242089c6630223136434440b98c3e0a7c39c8eeb1dc634fa058c2ed0b3e1bb436187ac80e301c42b4800880e300244b580b1022623fc03880b9025e25a205cc0b90c2e259c3048111090a00242718585190606ac2cf895d1e3224c2089c96b0226258405885ad0012198c30b84d912ce138c32d87c1025e25a42b3878d12d904be2b78008816302c405cc4c112cd02c608980b10ede1bec3b38773001225ac2db85b912da15bc4b4863f022625842d686630bb609a4039850d12623a5c3da88ff00e21b6c4ae40b1826a00242ba80af02221214284850b083e25ac00485b70cc625842d680730b72176c08880b10c7604d42b789690aea02bc2e185c1090a1f943f089670172258c76c84ef04e502e630b833b07ce0fd46c4874f03160e640f183710171044e4b58009025e02bc2b7896903ba259408880090936258c24e80af0e5e259a088c009022623fc088895d185606ac3319095128e04d43894113801201b409a8113126201cc004895d1b1e424c4a3413589c6259a089c11309b2135c4b0896712c61cbc057812f8aea0022089c0090aea00243ca8e91015e0024240814f092206743388962822301b400440cf843a00aa038c06d185500264b7800919e62592004c00912d200044b7400992de033c088808b052a318c08880cf001224c44b1896f22c21e7c3ac874b12ce130c34380708013258c4b78111011601cc8b0879f0e961dcc0e48e150012257462a89670d0e3cea088c0cf00e625bc8b0879f0ee6258408981111262384c40f80af067a28fc4b1411392de45843cf87730c1e25b47348cf1026a258a088c961019e25bc8b0879d20521e7c3f385a90222251c00a82d705ea23bc3168e530b6e14a44b1858d067a0c947e841118c7e258414a80e712c6049c26b8ecb147e050c41040e78b3a133c19e822b0549033e4b7804d019e303c61540cf91fe25bc8b087a70dd21e7c3ac874b019e258c34387e912cd033e4b7804d11fe183c0678aa9098e259a067c42f0c4e0a543f3859712da18fc765882100ca048409c8111022502be0678991015e00044c540cf828202be06780e7132205b405782e712bd02be28980e71322198c057898f0c7e05dc1b684bf025e0dd42ce89831bae3b8c4818985131207644af4177825e039c4c88663015e263c49a856905da167c4c685130fae0dd2097c0e71322198c17f852f0c1202bc4c785a30c7e01cc097836d1e0608f425f894b0ad2257c17a898d05ce18340ae859d0a6609a40fd89830abe0fac6ed40e78a5e45843ce87a920521bec039862b015e1fc43f6895f05ce3bfc8be909b192a09ac137840f031e078c35785c50a8a15da004c2ed001102be05780e70b7205b62b4898c81cf039c002897112be0b9c4c585970c12262426084e30cc1039e2b780ae819f00144b840af815e264403991610f3e00443b98785131619bc19585970a2a0cc449a80cf109608ba057c9031322183c002897105de00044c585970fb9021e69d84e3179d01ce492807310ce24b2039c073123e132c05740738cc6021c0398193124e182426c878d1256) (ReplayFast.packedGroup 6 0x2fc069819b033e11cc0c1817f1c22382c70f84ef08ca3a4c24e868f1ade000c71140638092051c829808300fa323c239902d19ca18dc016860509ea01f404180811c9a035420a8f0d00c62022032c07d01023922031cbb503da390a024c0490322198c23a801f014e01843a48063118a229c44988d105ce182c34b859d0ade2392031c66300fe020c25c84e30dc61f1c03188a32116109c08b887c80c701fc04184b90ec21be40408caf0fc90126331804880c301fc040870700c2229c657889280c31d5c03f80830971014685b861f0e56120c14b80d3039901260bd86891d22020c03e8081032201246438041191d01260c88e99014e012473d8223006a03541e240498322020c0408d21236a1044693404590b2186c7444043911a21e46c78840808328c414c403380da2042005c52f0c56005402681290116002c02084d700861674024803f0d6a00cc6bf83310ea2132c24b841b008a18ca024c043004e01040058051157a1b4c307804880a3185469d8049809a1fe4265859d09ae0ce420d862f008b1e7c38783e3011a370a021c0270116010c0e980270116010c55f86150c5e423c3ce4043801614bc3158751009a04a40458041002a1ad401984d70a5e18ac01f800b008612a44224043809a18ac0058041002a022c297803f02521ad40198d7f092e1d540f585a9039e018c2c685930b6e080c6b68bc7171605945a74033886610c402480a30065010602080e3001614bc0b38041067608342f484930c661e7c3b98539008a1ea437d87a70dd2007c63b8645010a1e7437e84270bda022c0138b510086022c20c8d3b09d60c0483488c501fd010e10684930c661e7c3d486fb0f4e1ba43ce86fd0bda179409485790116010c72d8a7680830114005808b00822f9c5a680511712348c54c4051892e022c5a68129181608a43b18b8880830104005852f02cd01062ce8045003e01340b08027092e1b4c19c841b046218cc63080650f3e1e943d384650ee61c3c36386e9066614f41ef83e3072e026c20380dd00820254393837e808b007c005808b0252005431589a100a22f1459c8bbb0b3a018430a841b008a407c5e8879f0e1e05341ef4051811600540718bb9041a109c5e4400b802a002c028807b1c76021c0778b3a810f00540058051011601343158bc701e6038c5e6407b80f60132028c04d00a201ee00a862b01e50146005860f0c5e1e7c00f80650f3a40a401381c5011604a402881090f521bec3d386e90dfa15e461c88ab0ad61b3c8a08043169d0146045805080cb022c173860f0c5e1e74814806501c645045cb406585ce01468a08b8a8017002c0288065010e15ac03d40878b3a318419e862b002a33343ce86fd003e022c297879b05ce0cd41738e250512396c53c407b80ca0144005801f0b3a038c2218b9c80cb28fc02640518016167400a804d004e014400e821115420cc40228ae880a3005404380e300170054045802700162b8459b8051178a124c319879d20520fdc5e4400b809a28fc1c08027003e15ac00540438e120b9c4548e65204a02140ed83008017022c0058d3b09c6301a005c08b092618cc3ce902900162d5464b8b508017124c319879d2052183c232808b07ee002c1738b8c8017124c33d86330f3a40a484584eb0f4e1ba468e83f70f521bec37e87a50d9a022c0428301049a305c46288c32162075c755800b055d009e0278027008618ac0938e768087167c307822510ae2aa46ad91610f3a40a4021859f00ca273410784fb213501968b087a90df620147424027804e013e6078014804f013c17684e5009e0ba41768a73004e013c319879f0ee60894286856b11c1009e00f859f0c56009c3fa89a0804f007c2cf86330f3e1dcc124804f05da01940e48d4f103e31f428885e916e21e7c00f859f0ffe058c5e98bcf0b4e009a032c91d0ffe2a1a027c60f003e167c55440438b3e010c0e482f1036e1e6a021c161009a0bc42cf8101181e45843cf87a90df608cc6ad80b122fd00fe01182d7007e00740118064807f00fc03d801d00a2008c66f804f13161e0c021804d0b3a18f2027c0511c56007411284651e563c9c1c489b31e5a173c7924043931601345f7403f88ca008c028801d05ae0194741807b1c563c9c0218f29063600fc1128f2b01c20f4404c86932232138448084fe8087008c00e806505ae01ec7938e2b00a2119421d804f03d6010a027c02300a2007403282d700f63c9c71584650876013c021cf2500863caa027c755039e013c27f875080f7008c16b801d00a2008c18f807b00ca0da43a8407b863e31443dd80a9015d01d60288004803b049c02880050046014400e807b0112334c03a408989ae37c4028801080f7135c6f880cd085e313c1988787069e1f540c3808d015e267c4e184cb0c12106c18487da803b135c6f8842f189e01443448f0919a601d400e83250ba6355203ac42f189e0144051836680cb0f3c026890c80b301642df838f028501660328d9a80a301441ab8347004601d4204802300ea28fc0288357068e1e4440380590b521c8203ac0bb018e048c257830d0231016651f84990f22008c217805900ea02ac05f81e700f60b5c30f847e80f7008c34d88490f6901d602c80230d8a126421787af0c3e09d416b40518aea008c02882d700b3126411382a080a30a042a086550422)) (q (ReplayFast.packedGroup 6 0x425c02a81031dd61144302817501f50086019803505a60a5431282bd0582010439c803f0042010a01fc0050b5a34fc73b4021852a00cc01a8c630c4a0af4160804105a6011464080050bb239dc854803f00423a9a022c2a508b2195a021c85f054901062fc810f1b5500d600280b3006a15bc0088001079e00fa01acf030aed00ce3dc82d3006a00ca01fcc81215208b201ac7b905a60a540028625007e39dc0218e5503d215942d784af0082082c1f4803480831ce4020404385a6001473b862519020a5415d80051b1a15142b285af0086158c2e985d5048a0fa408d8eeb15e610f2021c5f90a4e0ca4020c8071dd500fe31287b9052a00140598055007e318c08f8041048e0a1c13f85650baa1e2c2b182bb1b55010605987b9007e047c14a8c6300aa189464080410aca3baa020c2950bf6098c0208e54807f3204002803f008615942d5404380aa189414a812108a201041678d8d04c603ea020c625052a07a42b68557039e1c8c302403f80aa189414a8005048e0a1c2b285d50b560484228827f01f6158c41d8daa806f0f3c09a8027121900ce2bb80318002003a017c1ab12f100ae6558cc700560ce460b402b8a76331c622402985aa15a403740158c361a9a007c015006e01044da800f005600a2007c071006e26044d5803f0c1600cc00a800f0b5201c401b8981061200bc076899f138600c42ce825b0df201ac3e0809d0d6e0d72020c015006e2604184807108ca07541e7802b005e03b44d58487133e072c4e1400f802a01c401b8981001e26ac0158029136a0f3c0ea402980460bd416b83cf1e45003e4e3860b002a00dc4c083090052270c0078597005e20b44894029806e03b42b283cf138a16e406140158052270c00a89ab006e26040388f09007f244c0ec89bc805300544d58037130201cc0388945100a1c5476684c31379005601b898100e601c44a288050e2a00ac4898015138618242cf8eb51379005610c8037130201cc0388945100a1bec38a826d0612267c2d08015138600e44d5802b122602dc2698c2302661774101802911163b4c4e340398c161e2200ac99f006e26040398071128a201438a852f1d9a005426789aa806f00dc0f089c4806f1efc4e1807100e6144c607895b006e31fc3c040378f7e270c0388037133e251400a82e9007226aa01bc00500e226f42b889c30c1200dc01584d9005e26ac56e8945084e271c60782e90a2a00a44ad861b0e16364a01bc9bd122600dc3f78070806f303c4ad4015938600ac4898015128900ce6b3802b003d00be015802f17ae0e9c4d589bd11361b8c2b587c7192e2712017c02b13561acc12c89bc8057049c60680de802b01cc0e4899f0c12134c1788267130200142b580531389003e0018073133e132c4e189c70a2a165c304880d0d2a1a5c35b86c90da21d5c00a89ab005625140e48e130e7a2644198833f01e2003c4de80db1be6244c05b9041027612e41f0842d040a081c0a281528057270c4e3899f002a26ac2cb860909961a5c3ab802b136a139c5b489bc805701d401f40158996165c3048dea8007000c3cf802e8007000c31580090e1200ac00a802fa2c2000a00ac7eb0f7e1e7c3848003181e0054442889500fe02041724003800601fc0418033105612e43b086f9005d00ce01987eb006605cc03086be8063182434e402f800600cc03f8081103632bc40e402b80fe02046574003902200cc00182d3000600bc03f808300fa39640288ef2800700bc001807f010601f401582f5006200dc42e82ed1df2397c6a5817b010602043318c991bae1e3444a8b03111e227428a84cb191900de001802f00620bd4015807f010601f40408caf0df23be472f8d4b0f9205ec79980370092197a01bc07f010232bc37c82e709fa19242ca8ca8806301fc0418861111a21f417491030e1a1b8c25c88a6805f000c03f802f09ba3c0c0188861111a21f4174910322f6422a018cf03005e1374001807f010602040188043195e3a2438685e50c361b8c25e8882806301fc040804510b900be040802f006200dc03e8e5102f2365c17a8fba805f0104017405182f2365a020c037008205e40188d9705ea0142020c0370062010403e80811c920bd40cc81cd1c8e042c6494041808201fc04084e70c2e224435288a4808300c4020805181023c6c2818fb6808300c401b804102f2365c17a404180fa0204717854b1c7e45cc7244031806e01042c580030cc610e410d8031016a054201bc00300a200dc001805100c6087c11080d511bd018e028800300fe01f42c3858b00c60194713406380a2162c2c3800300fe01f40318e2300cb198c2ed84392315018e028858b0b0e000c331807f00fa140c2ed843923163842028c07f01023bbc03f80811daa140c77640498c2e00be2b48808800701240178003010601f47378e310a0639b2017c003009200bc06a80d305f2019403190b7008218fc1de8050805f00bc032c04904ba01f40408c8700ca460417a8169048201dc31081de80cb0124032402f80060124017861f0c420bd403190b700f500be0178c7300c633940e680410c7e37b2031c04900fe01f470e402f91ce18fc017863f1bad00be001804907820a5c0178063216e4314028c05100f701f47318e5d1c1a11c427188dc80c7012403f807d1c3a0adc70d4003809201fc03e905300c6) (ReplayFast.packedGroup 6 0xb400b813d02ad009e01f82091fe200fc0368ffb004e377a01cc039096501e601c8c2a80ef00e4753400b8c6a002a03ac03912e901b601c82f480d700e44bd4069807225f2032c0391291015600580450cc615bc5ac859f0b2e1674560805516b9018e0048a3c80b300244e9405582222d32022c00913f500ce005863b004500ae6ef8ffb00563fd2001c0450066000a00bc0170045014e011804f002d012e005856f154d00260058f03129e00e44ba81ab05de0024389402380163c0c005857504123f4c10480051b9e00ec7ea40198ad2002a002c9010016012c011800505ea005c0af8817212201e40e08e170c3e006406080bf02b20a9430180d71ac2344404788fa80a315bc005404f8aea002a026c27b0001012614586410c8a075c73281f70dfe12c400040418016126c30f803f085e047201fcf03001500f6331800a807301b4005403787020de201ac371015d00ce1b980ae80630e24057402b871a02ba014c069015d009e1c980ae80430e14057401f872a02ba00ec377015d004624880ae801f0b9c0ae400380b6000a006c339015d002e0078867000100262718000800f03a40194001800e00044bc400780120012000c0010ade001c4db40098aea0002003c001003a001c1c0802112a5001e039800b01d626ec00485af0552001c005854502ee075c00082ff05ea198c31f8e970b5e2144344852f0aea14641178f9c801726e42b48000801300043318009097e00343c68a6100162c62006c00905520bfc0068dc703921c543b984bf0002198c3c6856900220004015801d8aea02ba008cdd105ea15d4024400d80120004003801f024e394c338873f19660672004c609001224f40958072801715a40758b1680130004003859f0b2e167449e89bb0226265a000c031001e002c007860f001a00040048cd100e500260068001001e001c0048065003a0044520801e803b0004112800f00724582004c0071e122e9a000c009001a003c8b0879f0f0a1dcc30780070002008c4db813f181a265c73489a280132b540148ae7001a003c8b0879d2052001c1738eff192a426c2dc8b170a02083c7678008801b003c8b087a90df61e7481487a50d9a1e7c38482a90c1e00a40038161003a009c573886d15aa0b9c77f917d192a426c0c7824d01d2103c01a80371e0e359400681b902aa17d2013c00f22c200740038f09004e00e63d486fb005201aa018c0071e1226da00ec00f22c21e748148007006200e400e803d228230d201ec007007200f405383f9004500f60038039003a003c8b0879d205200f48a08c10807b001c8b087a70dd21e94363879f0e1e1dcc0488c0d015d00e601c803d000e003c8b0879f0e9600a45cc8659066220cc08a8e76807b00e40188ba7001e00e414a91610f3e2e340738b98807300c4007800700720b9c04f80230ad60b9c007801f0fc6265c2ce89b68073001c007802917b22f744ba863f01c602845e4403585ce408c17085eb05260a440aa86bd0d761aa401a803f0b8a00be02f85528053003c02789b701da001a00bc023002d004e19d80ae8013190c0d08d5c800f00242ba80068013002400740078012003c00389b70052004c4d18073109e02bc00289790ab626ec011895300a224f42d4890b0ad20bd40bb89b9005e075c7884013800a008c05780070026050400b863500a604bc485802f00b218d401180170282015408640138cc619ac00284ef121600bc6e98f2e800f001c00480290ade2c6c5268ab51ace15c40578023000a2dac5ef861b007a363c6e3842b0356103c27587150e2e1c6437d87010dd200e410c8c2f0026143c20f8565138a032472d85c3055e0a3c02040398dda1b0458d826d18361d940498f0b007202f446485e1038e03e41594009809a008c2b891610f521bec004806300d6009c49e406b955e2e9c58a880517b1018e607804d809a01d40008b67174e018c691806a80eb01340008aae801301d417f91610f521bec315890b005e2f940044075826225e2037cf1f0aa501ae0f08c4080533b8403782eb14f62ddc0358bad1e0600a42b487d1165d01ae03782eb00d62e9c770807516ed01be770806b1436291c0378a4d00eb303c026406f93aa3c0c014856913fa075c524406b9dc2000403582eb143609f4526406b96ee09f45d6406585d20362031c2a9009a018c50e8b7905160aa406686151516348c5f0822904060bec31740638552013430a862f1a761ea437d8e9f09c6291a030c0e9031e00ca02ac0b90339014e2fd863f019d0146304859f025501260e080f68083065402040078ae215bc3df85b3000e12bc0b880231c49001e2b880230ade1efc16b85b30aca05dc02481490ae215bc0088571000215bc2b2800700a2001c4e281d716962d5c20d816c80a300042b785650f7e29c4547826103021c4c27180c8809315bc3df83f28027125c2488c2e8007000c009404780063ae2022c00321a1010e001816a8083000c33c403f8006079201bc003232500d600187248067000c8584023815e008601180210066057c64d40338f720b4c01a86b3004600840028037079e00cc02385b5050a326a01bc0211e7e3d0c1c18f46806b008c01081051181008e3dc82d300420a5400284a9095603d401182a5102e0e44019c3cf000200da010c0350aca00d43128c8100660a540028021029e))) (q (q (ReplayFast.packedGroup 4 0xc4aa804f0b46001c01f800b0066000c0e4892f0a8a16dc65f81ef002e01041138435095e015c152804510be004c0124007807e000c2dc804f000a002c01980510a8a0c8c6d980071b5e07cc0f781f100460074010801b037e00b40688dad0f1605bc0208b628013002450440079b4e152c6d740038006013c028801700e6010403a861700d601c4289801300921bda001c5c3000e01cc30b8d8f1b8e075c13687170dba1c0438d8e5b055e0a34147805b032a07f40ff806f038e013c01480350005001e00382e700e1001e02885b70b72001c0398071009e005c0eb8033001e0a2c732826903ee1bfc26e87091b26080c0178b1f0b46236c2c7402f807a16bc2ed400780e6001c0eb8037055e014c3048513005e0a3c2e085c308ca04b4019847b09ba1c4c0218896806f19fc3e48c97000100be30b86b10dfe396a003c513001600cc2e085c30c2e108c2f6800703ae396c0fb87a30e061c0426e818f0d9a1c5c755830100be0c74236804708f2446401b8016800f17b430b800705661c0c01d86cd00ba00ba003c04f0846002c019805b025a001c26e847d002d001e3898897031a001a01dc67f0e021f2438b865f060601841804023837a008a005c00b004500c601f8208805700ac01d801f0062377201dcde100763fda016c03f017e) (ReplayFast.packedGroup 3 0x6c01080370ee60034469401f803a01440128031000a01cc01d80131bb600cc7f9801f004d00ee008803f12a9007600e803f0c1601444df89571336001c30d859d099e01c41738d328017002c03140378016015201ac00b008900be005804a805b002c02c402b80160dba014c03d2085009600583628047002c54c402180162d32004c00b0011007600589a68037002c5ac4017801629b2008c00303ae23bc23487c30bd63a82007c5130f01001e0018007003226fc027800b134e0044009804c801701040294007800600644ab4003809e00fc001806700660824015400380e6013c0028051007e000c2dc8959007e)) (q (ReplayFast.packedGroup 2 0xc0a005c051007e00444aa85ad0026144c00880030c2e00c4002803f01ee197401487c10f8600e43b9871b018a22cc29c40098062001401f80f700a216b40148035001600b4004800f8006003a006c03f003a007c028800d005e005c01580230a261874001809722421972006c03f0c2e000c32e80110f82) (q (ReplayFast.packedGroup 1 0x14006800301ee16b40148051007e001c01f895700e2243c03c801502960002001c009006200142d6800b0c2e000c07b865d00521f243e786fb00ee) (ReplayFast.packedGroup 0 0x4f000200fc028801900e601ac0348071001e0192000c0190062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28305 : (runProg 6 (evenMask 217) (s28305,get4 s28305 0) p28305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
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
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h31 h48 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28305 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7793 u31 31),(R u1 Z4 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z4961,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z5698,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4334,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1223 120),(R (R Z5113 u84 84) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2240 u99 99),(R Z6044 u80 80),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3341,(R Z7070 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4738 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5263,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u48 Z2461 48),(R Z6400 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3575,(R Z7372 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4836 u12 12) u76 76),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1818,(R Z5522 u93 93),Z1818,Z1818⟩,⟨(R Z2740 u61 61),(R Z6749 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3792,Z7567,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u93 93),Z4989,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2053 u56 56),Z5741,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3048 121),Z6926,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z289,(R Z4416 u93 93),Z289,Z289⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5144 u84 84),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2289 u112 112),Z6160,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3413,(R (R Z7153 u99 99) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1677 1),Z5301,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2542 121),Z6472,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7440 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4859 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1860 116),(R (R Z5551 u93 93) u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2792 62),(R (R Z6788 u80 80) u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3860,(R Z7602 u31 31),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4135 u84 84) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),Z5017,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2157,(R Z5823 u109 109),Z2157,Z2157⟩,⟨(R u62 Z3188 62),(R Z6961 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4516,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,Z5212,Z1375,Z1375⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6245,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3452,(R (R Z7248 u28 28) u31 31),Z3452,Z3452⟩⟩,⟨⟨Z545,(R (R Z4779 u12 12) u76 76),Z545,Z545⟩,⟨Z1734,Z5443,Z1734,Z1734⟩,⟨(R u116 Z2598 116),(R (R Z6552 u28 28) u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3689,(R (R (R Z7469 u80 80) u99 99) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4890 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),Z5594,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 Z2842 63),Z6815,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3882,(R Z7701 u31 31),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4203,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5065 u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u122 122),(R Z5976 u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7005 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4600,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5236,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u48 Z2403 48),(R (R Z6312 u28 28) u80 80),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3517,(R (R Z7311 u31 31) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z652,(R (R (R Z4815 u12 12) u76 76) u93 93),Z652,Z652⟩,⟨Z1758,Z5476,Z1758,Z1758⟩,⟨Z2657,(R Z6652 u99 99),Z2657,Z2657⟩,⟨Z3741,(R (R Z7513 u31 31) u82 82),Z3741,Z3741⟩⟩,⟨⟨Z940,(R Z4923 u93 93),Z940,Z940⟩,⟨Z1948,Z5638,Z1948,Z1948⟩,⟨(R u57 Z2937 57),(R Z6852 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R (R (R Z3993 u12 12) u76 76) u93 93),(R Z7745 u28 28),(R (R (R Z3993 u12 12) u76 76) u93 93),(R (R (R Z3993 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4031 u12 12) u76 76),(R Z7808 u104 104),(R u1 Z12 1)⟩,⟨Z1032,(R Z4969 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5711,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6897,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4350,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R (R Z5119 u84 84) u109 109),Z1235,Z1235⟩,⟨Z2245,Z6060,Z2245,Z2245⟩,⟨Z3355,(R (R Z7077 u80 80) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4742 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,Z5271,Z1637,Z1637⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6412 u28 28),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3591,(R (R Z7399 u80 80) u82 82),Z3591,Z3591⟩⟩,⟨⟨Z705,(R (R (R Z4841 u12 12) u76 76) u109 109),Z705,Z705⟩,⟨Z1823,(R Z5532 u93 93),Z1823,Z1823⟩,⟨Z2761,Z6760,Z2761,Z2761⟩,⟨Z3806,(R Z7581 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4088,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,Z4998,Z1079,Z1079⟩,⟨(R u57 Z2095 57),(R Z5762 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u127 127),(R Z6934 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z294,Z4450,Z294,Z294⟩,⟨Z1341,(R Z5155 u84 84),Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u112 112),Z6188,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3422,(R Z7163 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1695 65),(R Z5419 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6492,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,(R (R Z7447 u28 28) u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u48 Z773 48),(R (R Z4864 u12 12) u76 76),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1873,(R (R Z5561 u93 93) u109 109),Z1873,Z1873⟩,⟨(R u126 Z2807 126),(R Z6794 u82 82),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3864,(R Z7614 u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4148 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),(R Z5031 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2162,(R Z5833 u109 109),Z2162,Z2162⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6973 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4532,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1389,Z5218,Z1389,Z1389⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6260 u31 31),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3471,(R Z7261 u31 31),Z3471,Z3471⟩⟩,⟨⟨Z606,(R (R Z4800 u12 12) u76 76),Z606,Z606⟩,⟨Z1741,Z5450,Z1741,Z1741⟩,⟨Z2630,(R (R Z6576 u31 31) u99 99),Z2630,Z2630⟩,⟨Z3707,(R Z7483 u80 80),Z3707,Z3707⟩⟩,⟨⟨Z877,(R Z4904 u84 84),Z877,Z877⟩,⟨(R Z1923 u109 109),(R Z5600 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u120 Z2854 120),(R Z6832 u99 99),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3886,(R Z7714 u99 99),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z160,Z4212,Z160,Z160⟩,⟨Z1182,(R (R Z5088 u84 84) u93 93),Z1182,Z1182⟩,⟨Z2196,(R Z5992 u28 28),Z2196,Z2196⟩,⟨Z3317,(R Z7016 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z342 7),(R Z4632 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1509 62),Z5242,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R (R Z6332 u80 80) u104 104),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3524,Z7332,Z3524,Z3524⟩⟩,⟨⟨Z656,(R (R (R Z4820 u12 12) u76 76) u93 93),Z656,Z656⟩,⟨Z1762,(R Z5484 u109 109),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6688 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3760,(R (R Z7523 u28 28) u82 82),Z3760,Z3760⟩⟩,⟨⟨Z958,Z4927,Z958,Z958⟩,⟨Z1957,Z5657,Z1957,Z1957⟩,⟨(R u57 Z2945 57),Z6859,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z3998 u12 12) u76 76),(R (R Z7759 u28 28) u104 104),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4043 u12 12) u76 76),(R Z7827 u99 99),(R u1 Z17 1)⟩,⟨Z1047,(R Z4975 u93 93),Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R Z5717 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z6917 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z266,(R Z4387 u93 93),Z266,Z266⟩,⟨(R u57 Z1253 57),(R Z5127 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2253 48),(R Z6084 u104 104),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3373,Z7103,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4747 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5277 u109 109),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2507,(R Z6432 u104 104),Z2507,Z2507⟩,⟨Z3613,(R (R Z7414 u31 31) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4847 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R Z5537 u93 93),Z1831,Z1831⟩,⟨Z2769,Z6776,Z2769,Z2769⟩,⟨Z3830,(R (R Z7590 u28 28) u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4108,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1095,(R Z5004 u109 109),Z1095,Z1095⟩,⟨(R u121 Z2117 121),Z5781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6940 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4482 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5167 u84 84) u109 109),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2308,Z6204,Z2308,Z2308⟩,⟨Z3428,(R Z7183 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z512,(R (R (R Z4770 u12 12) u76 76) u93 93),Z512,Z512⟩,⟨Z1712,(R Z5425 u93 93),Z1712,Z1712⟩,⟨Z2566,Z6512,Z2566,Z2566⟩,⟨Z3656,(R (R (R Z7454 u31 31) u80 80) u99 99),Z3656,Z3656⟩⟩,⟨⟨Z811,(R (R Z4871 u12 12) u76 76),Z811,Z811⟩,⟨Z1879,(R Z5573 u93 93),Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R (R Z6801 u82 82) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3874,Z7639,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4171 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),Z5045,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z5918 u31 31),Z2171,Z2171⟩,⟨(R u126 Z3201 126),Z6979,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4559 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1421 90),(R Z5225 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2367 62),(R Z6276 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3495,(R Z7283 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z618,(R (R Z4804 u12 12) u76 76),Z618,Z618⟩,⟨Z1749,(R Z5456 u109 109),Z1749,Z1749⟩,⟨(R Z2635 u52 52),(R Z6589 u31 31),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3713,(R (R Z7494 u82 82) u99 99),Z3713,Z3713⟩⟩,⟨⟨Z917,(R Z4910 u84 84),Z917,Z917⟩,⟨Z1928,Z5612,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3939,(R (R Z7733 u28 28) u31 31),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4232,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1203,(R Z5100 u84 84),Z1203,Z1203⟩,⟨Z2207,Z6008,Z2207,Z2207⟩,⟨Z3321,Z7026,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z363 71),Z4688,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1520 62),Z5252,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6356 u82 82),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3534,(R Z7346 u99 99),Z3534,Z3534⟩⟩,⟨⟨Z675,(R (R Z4826 u12 12) u76 76),Z675,Z675⟩,⟨Z1768,(R Z5509 u93 93),Z1768,Z1768⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6716 u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3775,(R (R Z7535 u31 31) u82 82),Z3775,Z3775⟩⟩,⟨⟨(R Z968 u84 84),Z4933,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1972 u104 104),Z5663,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6866 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4003 u12 12) u76 76),(R (R Z7771 u31 31) u104 104),(R (R Z4003 u12 12) u76 76),(R (R Z4003 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R Z7845 u104 104),(R u65 Z21 65)⟩,⟨Z1062,Z4981,Z1062,Z1062⟩,⟨(R u48 Z2035 48),(R Z5728 u109 109),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6921,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z270,(R Z4402 u93 93),Z270,Z270⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5138 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2270,(R Z6112 u80 80),Z2270,Z2270⟩,⟨Z3385,(R (R Z7132 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5288 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z6456 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,(R Z7420 u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4853 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1842 u52 52),(R (R Z5543 u93 93) u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 Z2780 62),(R (R Z6783 u28 28) u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3840,(R Z7594 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4122 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5010,Z1105,Z1105⟩,⟨(R Z2131 u109 109),(R Z5792 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3116,(R (R Z6950 u31 31) u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z317 7),Z4498,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,(R Z5208 u93 93),Z1369,Z1369⟩,⟨(R Z2319 u61 61),Z6232,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3445,(R (R Z7210 u82 82) u104 104),Z3445,Z3445⟩⟩,⟨⟨Z535,(R (R Z4774 u12 12) u76 76),Z535,Z535⟩,⟨Z1724,Z5433,Z1724,Z1724⟩,⟨(R Z2584 u52 52),(R (R Z6536 u28 28) u31 31),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3668,(R (R Z7458 u31 31) u80 80),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1895,Z5587,Z1895,Z1895⟩,⟨(R u63 Z2836 63),Z6810,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3878,(R Z7656 u31 31),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4195,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5061 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,Z5964,Z2180,Z2180⟩,⟨(R u63 Z3228 63),(R Z6995 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z334,Z4584,Z334,Z334⟩,⟨Z1455,(R Z5230 u93 93),Z1455,Z1455⟩,⟨(R u126 Z2394 126),(R Z6300 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,(R (R Z7300 u80 80) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4809 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1754,Z5467,Z1754,Z1754⟩,⟨(R u116 Z2644 116),Z6620,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3735,(R Z7506 u82 82),Z3735,Z3735⟩⟩,⟨⟨Z930,(R Z4916 u84 84),Z930,Z930⟩,⟨Z1936,(R Z5626 u109 109),Z1936,Z1936⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6845 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R Z7738 u28 28) u31 31),(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4315 u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1208 u56 56),(R (R Z5105 u84 84) u93 93),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2236 u99 99),Z6028,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3328,Z7056,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5258,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z6376 u82 82) u99 99),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3548,(R Z7364 u31 31),Z3548,Z3548⟩⟩,⟨⟨Z683,(R (R (R Z4830 u12 12) u76 76) u109 109),Z683,Z683⟩,⟨Z1787,(R Z5515 u93 93),Z1787,Z1787⟩,⟨Z2719,Z6740,Z2719,Z2719⟩,⟨Z3782,(R (R (R Z7547 u82 82) u99 99) u104 104),Z3782,Z3782⟩⟩,⟨⟨Z976,Z4955,Z976,Z976⟩,⟨(R Z1976 u104 104),Z5678,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2958 121),(R Z6877 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4010 u12 12) u76 76),(R (R Z7779 u31 31) u99 99),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4020 u12 12) u76 76) u109 109),(R (R Z7798 u99 99) u104 104),(R u1 Z5 1)⟩,⟨Z1023,(R Z4966 u93 93),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5700,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R Z6892 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4339 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1224 120),(R Z5115 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2241 u99 99),(R Z6048 u82 82),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3351,(R (R Z7072 u28 28) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4739 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5264,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u48 Z2463 48),Z6404,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3577,(R Z7377 u99 99),Z3577,Z3577⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4838 u12 12) u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1819,(R (R Z5524 u93 93) u109 109),Z1819,Z1819⟩,⟨(R Z2741 u61 61),(R Z6754 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3801,(R Z7568 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1075 u93 93),Z4991,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2083,Z5748,Z2083,Z2083⟩,⟨(R u121 Z3058 121),(R Z6927 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z290,Z4431,Z290,Z290⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5146 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6172,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3415,(R Z7154 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1678 1),Z5305,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2544 121),(R Z6476 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3635,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3635,Z3635⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4860 u12 12) u76 76) u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u116 Z1864 116),(R Z5553 u93 93),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6789 u80 80),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3861,(R Z7607 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4136 u84 84) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5019,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2159,(R Z5826 u109 109),Z2159,Z2159⟩,⟨(R u62 Z3191 62),Z6965,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4521 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,Z5213,Z1376,Z1376⟩,⟨(R u62 Z2354 62),Z6248,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,(R Z7249 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z599,(R (R Z4780 u12 12) u76 76),Z599,Z599⟩,⟨Z1735,Z5444,Z1735,Z1735⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6560 u28 28),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3690,(R (R Z7470 u80 80) u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4892 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,Z5596,Z1920,Z1920⟩,⟨(R u63 Z2843 63),Z6818,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3883,(R Z7707 u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4206,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5067 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u122 122),Z5980,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7006 u31 31),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4608,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1472 u61 61),Z5237,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R (R Z6316 u31 31) u80 80),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3519,Z7320,Z3519,Z3519⟩⟩,⟨⟨Z653,(R (R (R Z4816 u12 12) u76 76) u93 93),Z653,Z653⟩,⟨Z1759,Z5477,Z1759,Z1759⟩,⟨(R Z2665 u99 99),Z6664,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3756,(R (R Z7515 u82 82) u99 99),Z3756,Z3756⟩⟩,⟨⟨Z941,Z4924,Z941,Z941⟩,⟨Z1950,Z5645,Z1950,Z1950⟩,⟨(R u57 Z2939 57),(R Z6853 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R (R Z7749 u28 28) u99 99) u104 104),(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4033 u12 12) u76 76),(R Z7811 u104 104),(R u1 Z14 1)⟩,⟨Z1038,(R (R Z4971 u93 93) u109 109),Z1038,Z1038⟩,⟨(R u7 Z1995 7),Z5712,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6901,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4356,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5121 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2247 48),(R Z6068 u31 31),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3357,(R Z7078 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1650,Z5272,Z1650,Z1650⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6416 u31 31),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3593,(R (R (R Z7404 u80 80) u82 82) u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4843 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,(R Z5533 u93 93),Z1825,Z1825⟩,⟨Z2764,Z6761,Z2764,Z2764⟩,⟨Z3823,Z7584,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4091 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5000,Z1082,Z1082⟩,⟨(R u57 Z2099 57),(R Z5763 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,(R (R Z6936 u28 28) u80 80),Z3071,Z3071⟩⟩,⟨⟨Z295,Z4474,Z295,Z295⟩,⟨Z1355,(R Z5159 u84 84),Z1355,Z1355⟩,⟨(R (R Z2294 u76 76) u112 112),Z6192,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3424,(R Z7166 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4764 u12 12) u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5420 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),(R Z6496 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u48 Z774 48),(R (R Z4866 u12 12) u76 76),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1874,(R (R Z5562 u93 93) u109 109),Z1874,Z1874⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6796 u28 28) u82 82),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3866,(R Z7623 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4154 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R Z5032 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,Z5858,Z2164,Z2164⟩,⟨(R u126 Z3195 126),(R Z6975 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4540,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1390,(R Z5222 u93 93),Z1390,Z1390⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6264,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3472,(R Z7267 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z609,(R (R Z4801 u12 12) u76 76),Z609,Z609⟩,⟨Z1743,Z5452,Z1743,Z1743⟩,⟨Z2632,(R Z6577 u31 31),Z2632,Z2632⟩,⟨Z3708,(R Z7485 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R Z885 u26 26),(R Z4906 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1924,Z5603,Z1924,Z1924⟩,⟨(R u120 Z2855 120),(R Z6834 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7723 u104 104),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4216,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1187,(R Z5091 u84 84),Z1187,Z1187⟩,⟨Z2198,(R Z5996 u31 31),Z2198,Z2198⟩,⟨Z3318,(R Z7018 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z343 7),(R Z4636 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1510 62),Z5245,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6340 u80 80),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3525,(R Z7334 u31 31),Z3525,Z3525⟩⟩,⟨⟨Z657,(R (R (R Z4821 u12 12) u76 76) u93 93),Z657,Z657⟩,⟨Z1763,(R Z5486 u109 109),Z1763,Z1763⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6700,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3762,(R (R (R Z7524 u28 28) u82 82) u99 99),Z3762,Z3762⟩⟩,⟨⟨(R Z964 u84 84),(R Z4929 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,Z5658,Z1968,Z1968⟩,⟨(R u57 Z2946 57),Z6860,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3999 u12 12) u76 76),(R (R Z7760 u28 28) u104 104),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4044 u12 12) u76 76),(R Z7829 u99 99),(R u1 Z18 1)⟩,⟨Z1049,(R Z4977 u93 93),Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z5719,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z6918 u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z267,(R (R Z4391 u93 93) u109 109),Z267,Z267⟩,⟨(R u57 Z1254 57),(R Z5128 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2254 48),Z6092,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R Z7123 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z436,(R (R Z4749 u12 12) u76 76),Z436,Z436⟩,⟨(R (R Z1658 u80 80) u94 94),Z5279,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u57 Z2509 57),Z6440,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R (R Z7416 u80 80) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4849 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,(R Z5538 u93 93),Z1833,Z1833⟩,⟨Z2770,(R (R Z6779 u80 80) u82 82),Z2770,Z2770⟩,⟨Z3833,(R Z7591 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4114,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,Z5006,Z1098,Z1098⟩,⟨(R u121 Z2119 121),Z5784,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6941 u80 80) u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4484 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5168 u84 84) u109 109),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2310,Z6212,Z2310,Z2310⟩,⟨Z3430,(R (R Z7192 u28 28) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4771 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1715,(R Z5426 u93 93),Z1715,Z1715⟩,⟨Z2579,(R Z6516 u104 104),Z2579,Z2579⟩,⟨Z3658,(R (R Z7455 u31 31) u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4872 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,(R Z5575 u93 93),Z1885,Z1885⟩,⟨(R u126 Z2816 126),(R Z6802 u82 82),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,(R Z7648 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4176 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),Z5047,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z5950,Z2173,Z2173⟩,⟨(R u126 Z3202 126),(R Z6983 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4560 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1424 90),(R Z5226 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2368 62),Z6284,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3498,(R Z7284 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z620,(R (R (R Z4805 u12 12) u76 76) u109 109),Z620,Z620⟩,⟨Z1750,Z5458,Z1750,Z1750⟩,⟨(R Z2637 u52 52),(R Z6592 u31 31),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3716,(R Z7497 u82 82),Z3716,Z3716⟩⟩,⟨⟨Z919,(R Z4911 u84 84),Z919,Z919⟩,⟨Z1933,Z5613,Z1933,Z1933⟩,⟨(R u120 (R u116 Z2909 116) 120),(R (R Z6841 u28 28) u99 99),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨(R (R Z3974 u12 12) u76 76),(R (R (R Z7734 u28 28) u31 31) u99 99),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4234,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1205 u56 56),(R (R Z5102 u84 84) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2210,(R Z6012 u104 104),Z2210,Z2210⟩,⟨Z3322,(R Z7027 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),Z4694,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1600 u93 93),Z5253,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R Z6360 u82 82),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3545,(R Z7356 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z676,(R (R Z4827 u12 12) u76 76),Z676,Z676⟩,⟨Z1770,(R Z5510 u93 93),Z1770,Z1770⟩,⟨(R u116 Z2706 116),Z6727,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3776,(R (R Z7536 u31 31) u82 82),Z3776,Z3776⟩⟩,⟨⟨Z969,Z4935,Z969,Z969⟩,⟨(R Z1973 u104 104),(R Z5664 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2955 121),Z6871,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4004 u12 12) u76 76),(R Z7772 u31 31),(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4067 u93 93),Z7850,(R u65 Z22 65)⟩,⟨(R Z1070 u93 93),(R Z4983 u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u48 Z2041 48),(R Z5730 u109 109),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6922 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z273,(R Z4404 u93 93),Z273,Z273⟩,⟨(R u121 Z1276 121),(R (R Z5140 u84 84) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,Z6120,Z2271,Z2271⟩,⟨Z3386,(R (R Z7140 u31 31) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u1 Z1672 1),(R Z5290 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6460 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R (R Z7425 u31 31) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4854 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1844 u52 52),(R Z5545 u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 Z2781 62),(R Z6785 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,(R Z7596 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4123 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,(R Z5013 u109 109),Z1118,Z1118⟩,⟨Z2136,(R Z5794 u109 109),Z2136,Z2136⟩,⟨(R u116 Z3117 116),(R (R Z6954 u82 82) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4500,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,Z5209,Z1372,Z1372⟩,⟨(R Z2320 u61 61),(R Z6236 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3446,(R Z7217 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z538,(R (R Z4775 u12 12) u76 76),Z538,Z538⟩,⟨Z1726,Z5434,Z1726,Z1726⟩,⟨Z2585,(R (R Z6544 u28 28) u99 99),Z2585,Z2585⟩,⟨Z3670,(R (R Z7461 u80 80) u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4879 u12 12) u76 76) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z5588,Z1897,Z1897⟩,⟨Z2837,(R Z6811 u99 99),Z2837,Z2837⟩,⟨Z3879,(R Z7657 u31 31),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4197 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5062 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2183 u122 122),Z5968,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6996 u28 28) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4590 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1464,(R Z5231 u93 93),Z1464,Z1464⟩,⟨(R (R Z2396 u109 109) u112 112),(R Z6304 u80 80),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3505,(R Z7303 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4811 u12 12) u76 76),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1755,Z5468,Z1755,Z1755⟩,⟨(R u116 Z2646 116),(R Z6632 u99 99),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3737,(R Z7508 u82 82),Z3737,Z3737⟩⟩,⟨⟨Z932,(R Z4917 u84 84),Z932,Z932⟩,⟨Z1937,(R Z5627 u109 109),Z1937,Z1937⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6848 u31 31),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,⟨(R (R Z3984 u12 12) u76 76),(R (R Z7741 u28 28) u99 99),(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R Z4316 u93 93),Z194,Z194⟩,⟨(R u120 Z1212 120),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2237 u99 99),Z6032,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3333,(R Z7059 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4734 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1604 u127 127),Z5259,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u48 Z2455 48),(R Z6380 u82 82),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3550,(R Z7366 u31 31),Z3550,Z3550⟩⟩,⟨⟨Z687,(R (R Z4832 u12 12) u76 76),Z687,Z687⟩,⟨Z1788,(R Z5516 u93 93),Z1788,Z1788⟩,⟨Z2723,(R Z6741 u99 99),Z2723,Z2723⟩,⟨Z3783,(R (R Z7548 u82 82) u99 99),Z3783,Z3783⟩⟩,⟨⟨Z982,Z4956,Z982,Z982⟩,⟨Z1977,(R Z5681 u109 109),Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z6878,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4012 u12 12) u76 76),(R (R Z7787 u31 31) u104 104),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4026 u12 12) u76 76),(R Z7799 u99 99),(R u1 Z6 1)⟩,⟨Z1027,(R Z4967 u93 93),Z1027,Z1027⟩,⟨(R u7 Z1990 7),Z5703,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6894 u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4347,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1228 120),(R Z5116 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2242,Z6052,Z2242,Z2242⟩,⟨Z3352,(R (R Z7073 u31 31) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4740 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5266,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u48 Z2467 48),Z6408,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3579,(R (R Z7378 u99 99) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4839 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1820,(R Z5528 u93 93),Z1820,Z1820⟩,⟨(R Z2744 u61 61),Z6756,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3803,(R Z7569 u31 31),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,Z4992,Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R Z5753 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z6928,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z291,Z4435,Z291,Z291⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5149 u84 84) u109 109),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6176 u80 80),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3417,(R Z7158 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z484,(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),Z484,Z484⟩,⟨(R u65 Z1692 65),Z5308,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6477,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R (R Z7445 u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u48 Z762 48),(R (R Z4862 u12 12) u76 76),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5557 u93 93),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u126 Z2803 126),(R Z6790 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3862,Z7608,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4142 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5027,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2160,(R Z5828 u109 109),Z2160,Z2160⟩,⟨(R u62 Z3192 62),(R Z6966 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4523 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1377,(R Z5214 u109 109),Z1377,Z1377⟩,⟨(R u62 Z2356 62),Z6252,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,(R (R Z7250 u28 28) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z603,(R (R Z4782 u12 12) u76 76),Z603,Z603⟩,⟨Z1739,(R Z5446 u109 109),Z1739,Z1739⟩,⟨Z2613,(R Z6568 u28 28),Z2613,Z2613⟩,⟨Z3691,(R (R Z7474 u80 80) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4896 u12 12) u76 76),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1921 u109 109),Z5598,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R Z2848 u56 56),(R Z6820 u31 31),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3884,Z7708,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4208,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5069 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z5984,Z2189,Z2189⟩,⟨(R u126 Z3303 126),(R Z7011 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4627 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5238,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u48 Z2406 48),(R (R Z6324 u80 80) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3521,(R Z7322 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z654,(R (R (R Z4817 u12 12) u76 76) u93 93),Z654,Z654⟩,⟨Z1760,Z5479,Z1760,Z1760⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6672,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3758,(R Z7518 u82 82),Z3758,Z3758⟩⟩,⟨⟨Z942,Z4925,Z942,Z942⟩,⟨Z1955,Z5648,Z1955,Z1955⟩,⟨(R u57 Z2940 57),(R Z6856 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R Z7751 u28 28) u99 99),(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4041 u12 12) u76 76),(R (R Z7823 u99 99) u104 104),(R u1 Z15 1)⟩,⟨Z1041,(R Z4973 u93 93),Z1041,Z1041⟩,⟨(R u7 Z1996 7),Z5713,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z6908 u31 31),Z3018,Z3018⟩⟩,⟨⟨Z247,(R Z4371 u93 93),Z247,Z247⟩,⟨(R u57 Z1250 57),(R Z5123 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u48 Z2248 48),(R Z6076 u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3359,(R (R Z7090 u82 82) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4745 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1654 u94 94),Z5273,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6424 u99 99),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3595,(R (R (R Z7406 u80 80) u82 82) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4844 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1827,(R (R Z5534 u93 93) u109 109),Z1827,Z1827⟩,⟨Z2766,(R Z6764 u80 80),Z2766,Z2766⟩,⟨Z3824,(R (R Z7588 u28 28) u31 31),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4092 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z5002,Z1088,Z1088⟩,⟨(R u57 Z2102 57),(R Z5764 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6937 u31 31) u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z296,Z4476,Z296,Z296⟩,⟨Z1361,(R Z5163 u84 84),Z1361,Z1361⟩,⟨Z2299,(R Z6196 u28 28),Z2299,Z2299⟩,⟨Z3425,Z7167,Z3425,Z3425⟩⟩,⟨⟨Z493,(R (R (R Z4766 u12 12) u76 76) u84 84),Z493,Z493⟩,⟨(R u65 Z1704 65),(R Z5421 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,(R Z6500 u31 31),Z2556,Z2556⟩,⟨Z3649,(R (R Z7449 u28 28) u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u48 Z778 48),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1876,(R (R Z5564 u93 93) u109 109),Z1876,Z1876⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6798 u82 82),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3868,Z7627,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4160 u84 84) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),(R Z5034 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,Z5864,Z2166,Z2166⟩,⟨(R u126 Z3197 126),Z6976,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4548,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,(R Z5223 u93 93),Z1391,Z1391⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6268 u99 99),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3489,(R (R Z7273 u99 99) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z612,(R (R Z4802 u12 12) u76 76),Z612,Z612⟩,⟨Z1744,Z5454,Z1744,Z1744⟩,⟨Z2633,(R Z6580 u31 31),Z2633,Z2633⟩,⟨Z3710,(R Z7489 u82 82),Z3710,Z3710⟩⟩,⟨⟨Z887,(R (R Z4907 u84 84) u93 93),Z887,Z887⟩,⟨Z1925,Z5608,Z1925,Z1925⟩,⟨(R u120 Z2857 120),Z6835,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3898,Z7727,Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4221 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1193,(R Z5092 u84 84),Z1193,Z1193⟩,⟨Z2200,Z6000,Z2200,Z2200⟩,⟨Z3319,(R Z7022 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z344 7),(R Z4644 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1515 62),Z5247,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2413 63),(R Z6348 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3528,(R Z7338 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z663,(R (R (R Z4822 u12 12) u76 76) u93 93),Z663,Z663⟩,⟨Z1764,Z5495,Z1764,Z1764⟩,⟨(R u116 Z2700 116),Z6708,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3763,(R (R (R Z7526 u28 28) u82 82) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z966 u84 84),Z4931,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1969,Z5659,Z1969,Z1969⟩,⟨(R u57 Z2947 57),(R (R Z6864 u99 99) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4001 u12 12) u76 76),(R Z7763 u28 28),(R (R Z4001 u12 12) u76 76),(R (R Z4001 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4052 u84 84),Z7837,(R u65 Z19 65)⟩,⟨Z1050,Z4979,Z1050,Z1050⟩,⟨(R u71 Z2023 71),(R Z5726 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z268,(R Z4399 u93 93),Z268,Z268⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5132 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2256,Z6100,Z2256,Z2256⟩,⟨Z3382,Z7124,Z3382,Z3382⟩⟩,⟨⟨Z440,(R (R (R Z4751 u12 12) u76 76) u84 84),Z440,Z440⟩,⟨Z1659,(R Z5286 u109 109),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6448,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R (R Z7418 u80 80) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4850 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1836,(R Z5540 u93 93),Z1836,Z1836⟩,⟨Z2772,(R Z6780 u80 80),Z2772,Z2772⟩,⟨Z3835,(R (R Z7592 u28 28) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z35,Z4116,Z35,Z35⟩,⟨Z1100,Z5007,Z1100,Z1100⟩,⟨(R u121 Z2123 121),(R Z5790 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z3106 116),(R Z6942 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4492,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5170 u84 84) u109 109),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2316 u61 61),(R Z6216 u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3441,(R (R Z7197 u80 80) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4772 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1718,Z5431,Z1718,Z1718⟩,⟨(R Z2581 u52 52),Z6524,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3663,(R (R (R Z7456 u31 31) u80 80) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4874 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5577 u93 93),Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z6806,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3876,(R Z7654 u31 31),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R (R Z5059 u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2175,Z5956,Z2175,Z2175⟩,⟨(R u126 Z3207 126),Z6988,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4568,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1433 90),(R (R Z5227 u93 93) u109 109),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2391 126),Z6292,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,(R Z7295 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z621,(R (R Z4807 u12 12) u76 76),Z621,Z621⟩,⟨Z1752,Z5459,Z1752,Z1752⟩,⟨(R u116 Z2640 116),(R Z6600 u31 31),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3722,(R Z7501 u82 82),Z3722,Z3722⟩⟩,⟨⟨Z922,(R (R Z4913 u84 84) u109 109),Z922,Z922⟩,⟨Z1934,Z5615,Z1934,Z1934⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6843 u28 28) u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R (R Z3976 u12 12) u76 76),(R (R (R Z7736 u28 28) u31 31) u104 104),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4240,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1206 u56 56),(R (R Z5103 u84 84) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2212,Z6016,Z2212,Z2212⟩,⟨Z3323,Z7031,Z3323,Z3323⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4696,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5254,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R Z6364 u28 28) u82 82),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3546,(R (R Z7357 u28 28) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z677,(R (R Z4828 u12 12) u76 76),Z677,Z677⟩,⟨Z1771,(R Z5511 u93 93),Z1771,Z1771⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6733 u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3778,(R (R Z7541 u82 82) u104 104),Z3778,Z3778⟩⟩,⟨⟨Z971,(R Z4952 u93 93),Z971,Z971⟩,⟨(R Z1974 u104 104),Z5670,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2956 121),(R Z6874 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4006 u12 12) u76 76),(R (R (R Z7777 u31 31) u99 99) u104 104),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,Z4985,Z1072,Z1072⟩,⟨(R u48 Z2045 48),Z5738,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z3033 57),(R Z6923 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z287,(R Z4407 u93 93),Z287,Z287⟩,⟨(R u121 Z1277 121),(R Z5142 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2276,Z6124,Z2276,Z2276⟩,⟨Z3388,(R Z7142 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R Z465 u26 26),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u1 Z1674 1),Z5298,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2538 121),Z6464,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3620,(R (R Z7437 u80 80) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4855 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1858 116),(R Z5546 u93 93),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u62 Z2789 62),(R (R Z6786 u80 80) u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3858,(R Z7597 u31 31),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5015,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2141,Z5802,Z2141,Z2141⟩,⟨(R Z3120 u122 122),(R Z6955 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z4506,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,Z5210,Z1373,Z1373⟩,⟨(R Z2321 u61 61),(R Z6240 u82 82),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3447,(R Z7222 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4776 u12 12) u76 76) u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1729,(R Z5435 u109 109),Z1729,Z1729⟩,⟨(R Z2586 u52 52),(R Z6548 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3672,(R (R Z7463 u80 80) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,(R Z5590 u109 109),Z1900,Z1900⟩,⟨(R u63 Z2839 63),(R Z6813 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3880,Z7682,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4199 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5063 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u122 122),(R Z5969 u80 80),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7002 u31 31) u99 99),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4591 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5233 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2401,(R Z6308 u80 80),Z2401,Z2401⟩,⟨Z3510,(R Z7308 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4813 u12 12) u76 76) u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1756,Z5469,Z1756,Z1756⟩,⟨(R u116 Z2648 116),(R (R Z6636 u99 99) u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3738,(R Z7511 u82 82),Z3738,Z3738⟩⟩,⟨⟨Z935,(R Z4919 u84 84),Z935,Z935⟩,⟨Z1942,(R Z5628 u109 109),Z1942,Z1942⟩,⟨(R u57 Z2933 57),(R (R Z6849 u31 31) u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z3990 u12 12) u76 76),(R (R Z7743 u28 28) u104 104),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4319,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1217 120),(R (R Z5109 u84 84) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2238,Z6036,Z2238,Z2238⟩,⟨Z3337,(R Z7061 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4736 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5260 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u48 Z2458 48),(R (R Z6384 u82 82) u104 104),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3572,(R Z7367 u31 31),Z3572,Z3572⟩⟩,⟨⟨Z696,(R (R Z4833 u12 12) u76 76),Z696,Z696⟩,⟨Z1790,(R Z5519 u93 93),Z1790,Z1790⟩,⟨Z2731,(R Z6743 u104 104),Z2731,Z2731⟩,⟨Z3787,(R (R Z7557 u82 82) u104 104),Z3787,Z3787⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z4958 u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z5683 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z6880,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4014 u12 12) u76 76),(R (R Z7788 u31 31) u104 104),(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4030 u12 12) u76 76),(R Z7803 u104 104),(R u1 Z7 1)⟩,⟨Z1030,(R Z4968 u93 93),Z1030,Z1030⟩,⟨(R u7 Z1992 7),(R Z5709 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6896 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4348,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5117 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u48 Z2243 48),Z6056,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3353,(R (R Z7075 u80 80) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4741 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5269 u109 109),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u48 Z2472 48),(R Z6409 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3589,Z7392,Z3589,Z3589⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4840 u12 12) u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1822,(R Z5530 u93 93),Z1822,Z1822⟩,⟨Z2755,(R Z6759 u104 104),Z2755,Z2755⟩,⟨Z3805,(R Z7578 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4086,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R Z4994 u109 109),Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z5759,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z6929,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z293,(R Z4439 u109 109),Z293,Z293⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5151 u84 84),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2292 u76 76),Z6184,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3418,Z7159,Z3418,Z3418⟩⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1694 65),(R Z5418 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6484,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u48 Z768 48),(R (R Z4863 u12 12) u76 76),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1871,(R (R Z5560 u93 93) u109 109),Z1871,Z1871⟩,⟨(R u126 Z2806 126),(R Z6793 u82 82),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3863,(R (R Z7613 u99 99) u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4146 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,(R Z5030 u109 109),Z1129,Z1129⟩,⟨Z2161,(R Z5830 u109 109),Z2161,Z2161⟩,⟨(R u62 Z3193 62),(R Z6972 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4524 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1384,Z5216,Z1384,Z1384⟩,⟨(R u62 Z2358 62),(R Z6256 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3469,(R (R Z7252 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z605,(R (R (R Z4799 u12 12) u76 76) u93 93),Z605,Z605⟩,⟨Z1740,Z5448,Z1740,Z1740⟩,⟨Z2629,(R Z6572 u31 31),Z2629,Z2629⟩,⟨Z3696,(R (R Z7479 u80 80) u104 104),Z3696,Z3696⟩⟩,⟨⟨Z876,(R (R Z4899 u12 12) u76 76),Z876,Z876⟩,⟨(R Z1922 u109 109),Z5599,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u120 Z2852 120),(R Z6829 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3885,(R (R Z7713 u99 99) u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,Z4210,Z141,Z141⟩,⟨(R u71 Z1175 71),(R Z5071 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z5988,Z2194,Z2194⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7012,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4628 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1504 62),(R Z5239 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6328 u80 80),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3522,(R Z7325 u99 99),Z3522,Z3522⟩⟩,⟨⟨Z655,(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),Z655,Z655⟩,⟨Z1761,(R Z5482 u109 109),Z1761,Z1761⟩,⟨(R u116 Z2695 116),(R Z6680 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3759,(R (R (R Z7522 u28 28) u31 31) u82 82),Z3759,Z3759⟩⟩,⟨⟨Z943,Z4926,Z943,Z943⟩,⟨Z1956,Z5653,Z1956,Z1956⟩,⟨(R u57 Z2941 57),(R Z6858 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R Z7754 u28 28) u104 104),(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4042 u12 12) u76 76),(R (R Z7824 u99 99) u104 104),(R u1 Z16 1)⟩,⟨Z1046,(R Z4974 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6912 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z263,(R Z4379 u93 93),Z263,Z263⟩,⟨(R u57 Z1251 57),(R Z5125 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2250,Z6080,Z2250,Z2250⟩,⟨Z3372,(R Z7102 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4746 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5275,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6428,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3596,(R (R Z7413 u28 28) u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4845 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1829,(R Z5536 u93 93),Z1829,Z1829⟩,⟨Z2767,Z6767,Z2767,Z2767⟩,⟨Z3825,(R Z7589 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1089,Z5003,Z1089,Z1089⟩,⟨(R u121 Z2112 121),(R Z5766 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6939 u80 80) u99 99),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z298,Z4478,Z298,Z298⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5166 u84 84) u109 109),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2302,(R Z6200 u31 31),Z2302,Z2302⟩,⟨Z3427,(R Z7181 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z509,(R (R Z4769 u12 12) u76 76),Z509,Z509⟩,⟨(R Z1706 u99 99),(R (R Z5423 u93 93) u109 109),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2560,(R Z6508 u99 99),Z2560,Z2560⟩,⟨Z3651,(R (R Z7450 u28 28) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4870 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1877,(R Z5572 u93 93),Z1877,Z1877⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6799 u82 82) u99 99),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3873,(R Z7634 u31 31),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4168 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),Z5042,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2169,Z5886,Z2169,Z2169⟩,⟨(R u126 Z3198 126),Z6978,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4554,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1393,(R Z5224 u93 93),Z1393,Z1393⟩,⟨(R u62 Z2365 62),Z6272,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3493,(R Z7278 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z615,(R (R Z4803 u12 12) u76 76),Z615,Z615⟩,⟨Z1746,Z5455,Z1746,Z1746⟩,⟨(R Z2634 u52 52),(R (R Z6584 u31 31) u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3712,(R (R Z7491 u28 28) u82 82),Z3712,Z3712⟩⟩,⟨⟨(R Z888 u26 26),(R Z4909 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1927,(R Z5609 u109 109),Z1927,Z1927⟩,⟨(R Z2877 u127 127),(R (R Z6839 u28 28) u31 31),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z3903 u84 84),Z7729,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨Z164,(R Z4224 u109 109),Z164,Z164⟩,⟨Z1199,(R (R Z5094 u84 84) u109 109),Z1199,Z1199⟩,⟨Z2204,(R Z6004 u99 99),Z2204,Z2204⟩,⟨Z3320,Z7024,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z361 71),Z4680,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1516 62),(R Z5250 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),(R Z6352 u82 82),(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3531,Z7340,Z3531,Z3531⟩⟩,⟨⟨Z667,(R (R (R Z4824 u12 12) u76 76) u93 93),Z667,Z667⟩,⟨Z1767,Z5497,Z1767,Z1767⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6715,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3764,(R (R Z7527 u28 28) u82 82),Z3764,Z3764⟩⟩,⟨⟨(R Z967 u84 84),Z4932,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1971 u104 104),Z5661,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6865 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R (R Z4002 u12 12) u76 76),(R (R Z7769 u31 31) u99 99),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4056,(R Z7843 u104 104),(R u65 Z20 65)⟩,⟨Z1056,Z4980,Z1056,Z1056⟩,⟨(R u48 Z2032 48),(R Z5727 u109 109),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6920,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z269,(R Z4400 u93 93),Z269,Z269⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5136 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u48 Z2259 48),Z6108,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3384,(R (R Z7130 u28 28) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u1 Z1663 1),(R Z5287 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),Z6452,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3616,(R Z7419 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1839 u52 52),(R Z5542 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 Z2777 62),(R Z6782 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3837,(R Z7593 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4121 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,Z5008,Z1102,Z1102⟩,⟨(R u121 Z2125 121),(R Z5791 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z3114 116),(R Z6947 u82 82),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4494,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1368,(R Z5188 u84 84),Z1368,Z1368⟩,⟨(R Z2318 u61 61),Z6224,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3443,(R Z7203 u82 82),Z3443,Z3443⟩⟩,⟨⟨Z519,(R (R Z4773 u12 12) u76 76),Z519,Z519⟩,⟨Z1723,Z5432,Z1723,Z1723⟩,⟨(R Z2582 u52 52),Z6532,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3665,(R (R Z7457 u31 31) u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5582 u93 93),Z1894,Z1894⟩,⟨Z2825,(R Z6808 u28 28),Z2825,Z2825⟩,⟨Z3877,(R (R Z7655 u31 31) u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z88,(R Z4184 u84 84),Z88,Z88⟩,⟨(R u71 Z1161 71),(R Z5060 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z5960,Z2177,Z2177⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6992 u28 28) u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4576,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5229 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2393 126),(R (R Z6296 u80 80) u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,(R (R Z7298 u31 31) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z626,(R (R Z4808 u12 12) u76 76),Z626,Z626⟩,⟨Z1753,Z5462,Z1753,Z1753⟩,⟨(R u116 Z2643 116),(R Z6609 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3733,(R (R Z7503 u31 31) u82 82),Z3733,Z3733⟩⟩,⟨⟨Z926,(R Z4915 u84 84),Z926,Z926⟩,⟨Z1935,(R Z5617 u109 109),Z1935,Z1935⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6844 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R Z7737 u28 28) u31 31),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4248,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1207 u56 56),(R (R Z5104 u84 84) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2222,Z6020,Z2222,Z2222⟩,⟨Z3326,(R Z7048 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z387,Z4716,Z387,Z387⟩,⟨(R (R Z1602 u93 93) u127 127),Z5256,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R Z6368 u31 31) u82 82),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3547,(R Z7359 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z678,(R (R Z4829 u12 12) u76 76),Z678,Z678⟩,⟨Z1773,(R (R Z5513 u93 93) u109 109),Z1773,Z1773⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6738 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3780,(R Z7542 u82 82),Z3780,Z3780⟩⟩,⟨⟨Z973,Z4953,Z973,Z973⟩,⟨Z1975,(R Z5672 u109 109),Z1975,Z1975⟩,⟨(R u121 Z2957 121),(R Z6875 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4008 u12 12) u76 76),(R (R Z7778 u31 31) u99 99),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4076,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1073 u93 93),Z4986,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u48 Z2048 48),Z5739,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z3047 121),(R Z6925 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z288,(R Z4408 u93 93),Z288,Z288⟩,⟨(R u90 Z1317 90),(R Z5143 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2282,(R Z6136 u31 31),Z2282,Z2282⟩,⟨Z3390,(R Z7145 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1675 1),Z5299,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),(R Z6468 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R (R Z7439 u80 80) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4857 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1859,(R Z5549 u93 93),Z1859,Z1859⟩,⟨(R u62 Z2790 62),(R Z6787 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3859,(R Z7601 u31 31),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4132 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5016,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2147,Z5805,Z2147,Z2147⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6959,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4508,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1374,Z5211,Z1374,Z1374⟩,⟨Z2348,Z6244,Z2348,Z2348⟩,⟨Z3451,(R Z7243 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4778 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1731,Z5437,Z1731,Z1731⟩,⟨(R u116 Z2589 116),(R (R Z6549 u28 28) u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3675,(R Z7464 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4889 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z5593,Z1903,Z1903⟩,⟨(R u63 Z2840 63),Z6814,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3881,(R Z7693 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4200 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5064 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2186 u122 122),(R Z5972 u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7003 u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4592 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5235,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u48 Z2402 48),(R (R Z6309 u28 28) u80 80),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3512,(R Z7309 u82 82),Z3512,Z3512⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z4814 u12 12) u76 76) u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1757,Z5475,Z1757,Z1757⟩,⟨Z2652,(R Z6644 u99 99),Z2652,Z2652⟩,⟨Z3739,(R (R Z7512 u28 28) u82 82),Z3739,Z3739⟩⟩,⟨⟨Z938,Z4922,Z938,Z938⟩,⟨Z1945,(R Z5630 u109 109),Z1945,Z1945⟩,⟨(R u57 Z2936 57),(R (R Z6851 u31 31) u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z3992 u12 12) u76 76),(R Z7744 u28 28),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4322,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,(R (R Z5111 u84 84) u93 93),Z1222,Z1222⟩,⟨(R Z2239 u99 99),Z6040,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3339,Z7064,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1606,Z5262,Z1606,Z1606⟩,⟨(R u48 Z2459 48),(R Z6392 u82 82),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3574,(R Z7370 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4834 u12 12) u76 76),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1791,(R Z5521 u93 93),Z1791,Z1791⟩,⟨Z2735,Z6744,Z2735,Z2735⟩,⟨Z3789,(R Z7561 u82 82),Z3789,Z3789⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z4960,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z5685 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z6882,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4016 u12 12) u76 76),(R Z7791 u31 31),(R (R Z4016 u12 12) u76 76),(R (R Z4016 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28305 ok28305)
