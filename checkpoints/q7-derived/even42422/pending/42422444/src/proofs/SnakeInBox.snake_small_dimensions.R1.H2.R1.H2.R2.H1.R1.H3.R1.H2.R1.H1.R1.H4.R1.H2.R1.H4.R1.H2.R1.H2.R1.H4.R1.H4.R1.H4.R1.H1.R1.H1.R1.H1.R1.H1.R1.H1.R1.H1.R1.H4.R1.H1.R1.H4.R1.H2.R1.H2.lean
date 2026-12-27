import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s25251 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139648446742556) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 15033204832) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 104465953177608) (lf 53332287332425) (lf 53332287332425)) (lf 3195139)) (node (node (lf 112711552835717) (lf 1117002666804314164) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953559213) (lf 1130517865075179532) (lf 12953559213) (lf 12953559213)) (node (lf 15772442819) (lf 828752501322055700) (lf 15772442819) (lf 15772442819)) (lf 3408193)) (node (node (lf 5972877321) (lf 1053968763756265530) (lf 5972877321) (lf 5972877321)) (node (lf 927851487757353094) (lf 1103500667102363686) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9224444023324234301610) (lf 7969759141945038684196) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359103)) (node (node (lf 55528894341157) (lf 119860458373196) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 693635708220506120) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 7969930293024530235454) (lf 2023543) (lf 2023543)) (lf 15033491552))) (node (node (node (lf 1597575) (lf 900814489246040108) (lf 1597575) (lf 1597575)) (node (lf 12819226795) (lf 139654620758136) (lf 12819226795) (lf 12819226795)) (node (lf 123159866671304) (lf 1044953867785797640) (lf 123159866671304) (lf 123159866671304)) (lf 3260687)) (node (node (lf 1695879) (lf 704564) (lf 1695879) (lf 1695879)) (node (lf 21475369022) (lf 1130493676490096662) (lf 21475369022) (lf 21475369022)) (node (lf 128108608643271) (lf 7969849205141493235732) (lf 128108608643271) (lf 128108608643271)) (lf 3178833)) (node (node (lf 119857170497674) (lf 9150539929242110165056) (lf 119857170497674) (lf 119857170497674)) (node (lf 12101532535098593321030) (lf 1130507971886301232) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 13503516619794991923246) (lf 8560262117887677497380) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94567060504620)) (node (node (lf 7046750245) (lf 1117009263874195540) (lf 7046750245) (lf 7046750245)) (node (lf 12396576851988690042896) (lf 792716001010696200) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1693419988264583256) (lf 7822194192156302082076))) (node (node (node (lf 11074183301) (lf 8634058105779951190060) (lf 11074183301) (lf 11074183301)) (node (lf 105564995960976) (lf 138000118136840) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241869909) (lf 8781316788803793485836) (lf 6241869909) (lf 6241869909)) (lf 3227943)) (node (node (lf 1204243) (lf 105559827677242) (lf 1204243) (lf 1204243)) (node (lf 5033746499) (lf 1130517866014703642) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 7969741119849947774998) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490145)) (node (node (lf 12953297041) (lf 9150503904843137646664) (lf 12953297041) (lf 12953297041)) (node (lf 99740291179273090748661770) (lf 134704671424600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007735) (lf 1071957877524906022) (lf 1007735) (lf 1007735)) (lf 9060515898)) (node (node (lf 90068884532267569981440010) (lf 126458065109076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586579) (lf 765702099425329160) (lf 6107586579) (lf 6107586579)) (lf 2056427) (lf 918820090991296540))) (node (node (node (lf 221195) (lf 119852807700532) (lf 221195) (lf 221195)) (node (lf 16577405095) (lf 138004279394312) (lf 16577405095) (lf 16577405095)) (node (lf 17047437518) (lf 891813890684928012) (lf 17047437518) (lf 17047437518)) (lf 3375413)) (node (node (lf 3556941829) (lf 14227767354) (lf 3556941829) (lf 3556941829)) (node (lf 14295834757) (lf 1130514568150859812) (lf 14295834757) (lf 14295834757)) (node (lf 16644907238) (lf 828753601236353050) (lf 16644907238) (lf 16644907238)) (lf 3375481)) (node (node (lf 6644129827) (lf 128656283091016) (lf 6644129827) (lf 6644129827)) (node (lf 1679437) (lf 1130534362313244752) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 972878686393663536) (lf 2023651) (lf 2023651)) (lf 1117002667811340360)) (node (node (lf 97318390292621) (lf 1053968763756265558) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564368533) (lf 936839987327189000) (lf 14564368533) (lf 14564368533)) (lf 69826975227967) (lf 8043735265026314502172)))) (node (node (node (node (lf 286731) (lf 1008900880973856812) (lf 286731) (lf 286731)) (node (lf 7449485359) (lf 126458870415456) (lf 7449485359) (lf 7449485359)) (node (lf 5973385289) (lf 118759604551688) (lf 5973385289) (lf 5973385289)) (lf 3449251)) (node (node (lf 7527046280383705464964) (lf 1008918473160097844) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1564735) (lf 1103473178103300116) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 6494001592850987663380) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162439)) (node (node (lf 1269787) (lf 1144042956669141050) (lf 1269787) (lf 1269787)) (node (lf 1035941177349128326) (lf 1103478677137915946) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742821) (lf 7305703376888051138596) (lf 7315742821) (lf 7315742821)) (lf 3506559)) (node (node (lf 11074289796) (lf 1053954470105088076) (lf 11074289796) (lf 11074289796)) (node (lf 14027448519) (lf 792714901499052040) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 8560226107782356140102) (lf 8523800679) (lf 8523800679)) (lf 1138788))) (node (node (node (lf 1335443) (lf 9150485875051465343020) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 138001460928574) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 1140957193) (lf 123152013983796) (lf 1140957193) (lf 1140957193)) (node (lf 106115691389105) (lf 138001058545686) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777063) (lf 7969903248337021779988) (lf 131407277777063) (lf 131407277777063)) (lf 3424597)) (node (node (lf 1279072873654419468) (lf 1116998268757917760) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15638012103) (lf 1130514568956166192) (lf 15638012103) (lf 15638012103)) (node (lf 131407411994831) (lf 828759099599880230) (lf 131407411994831) (lf 131407411994831)) (lf 1144008872681259052)) (node (node (lf 3288637449) (lf 119860995244116) (lf 3288637449) (lf 3288637449)) (node (lf 123709085556937) (lf 909809593067159560) (lf 123709085556937) (lf 123709085556937)) (lf 141303956185273) (lf 85765799706652))) (node (node (node (lf 73735) (lf 11543543852) (lf 73735) (lf 73735)) (node (lf 1466531) (lf 16443179016) (lf 1466531) (lf 1466531)) (node (lf 6510321741) (lf 6493992581253686394892) (lf 6510321741) (lf 6510321741)) (lf 3408169)) (node (node (lf 10403094675) (lf 954875276826345530) (lf 10403094675) (lf 10403094675)) (node (lf 1728707) (lf 1103473179177041956) (lf 1728707) (lf 1728707)) (node (lf 66527500755045) (lf 7969786155846221561878) (lf 66527500755045) (lf 66527500755045)) (lf 3424613)) (node (node (lf 12886179984) (lf 1008916274136924232) (lf 12886179984) (lf 12886179984)) (node (lf 120410416455883) (lf 1130514569895690302) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007715) (lf 7969903258232626429990) (lf 1007715) (lf 1007715)) (lf 1138746)) (node (node (lf 8633859947400709554314) (lf 139652204838996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569923) (lf 891802890870751240) (lf 14698569923) (lf 14698569923)) (lf 893021) (lf 8043645193033766928412))) (node (node (node (lf 1269899) (lf 136347495383092) (lf 1269899) (lf 1269899)) (node (lf 1107989974287270054) (lf 666609718919331852) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1843417) (lf 6051207677487115059220) (lf 1843417) (lf 1843417)) (lf 3506485)) (node (node (lf 117108525670533) (lf 139646433148986) (lf 117108525670533) (lf 117108525670533)) (node (lf 112163609395332) (lf 1103509463061299236) (lf 112163609395332) (lf 112163609395332)) (node (lf 1925227) (lf 936849887898239002) (lf 1925227) (lf 1925227)) (lf 3473785)) (node (node (lf 15235063971) (lf 8043735291414593568844) (lf 15235063971) (lf 15235063971)) (node (lf 14027432139) (lf 666609712007053320) (lf 14027432139) (lf 14027432139)) (node (lf 2056403) (lf 7969903263730184568880) (lf 2056403) (lf 2056403)) (lf 13691347020)) (node (node (lf 103915728511141) (lf 17046683734) (lf 103915728511141) (lf 103915728511141)) (node (lf 103367511405016791359471638) (lf 792726996127137800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 14093884496544902529086) (lf 9371900838335818137628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144008871808237612) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243495) (lf 15435874404) (lf 4228243495) (lf 4228243495)) (node (lf 8120967257) (lf 909835981346619400) (lf 8120967257) (lf 8120967257)) (lf 3195149)) (node (node (lf 81605370723245044590002182) (lf 116554004594740) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11732417495893935505438) (lf 138001058529300) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892455) (lf 6494019607249497178132) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 85231410240267290920763402) (lf 109964048269376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 44535120453641) (lf 1130512369530224682) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 855785095276511268) (lf 7315693613) (lf 7315693613)) (lf 85770967138332)) (node (node (lf 6912532515) (lf 126457528238156) (lf 6912532515) (lf 6912532515)) (node (lf 1695947) (lf 909808493555515400) (lf 1695947) (lf 1695947)) (lf 16712130791) (lf 15435874315))) (node (node (node (lf 872488965) (lf 954857684774584364) (lf 872488965) (lf 872488965)) (node (lf 4362477585) (lf 137998641561608) (lf 4362477585) (lf 4362477585)) (node (lf 12765696388745191374874) (lf 6493920523659648335884) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3408153)) (node (node (lf 5435957257) (lf 139646433263668) (lf 5435957257) (lf 5435957257)) (node (lf 106115557171377) (lf 1130493676758532122) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 8781623037976501747732) (lf 131407143526599) (lf 131407143526599)) (lf 3359063)) (node (node (lf 103914386186389) (lf 123158187999296) (lf 103914386186389) (lf 103914386186389)) (node (lf 15638143177) (lf 972874284790382640) (lf 15638143177) (lf 15638143177)) (node (lf 140203773452495) (lf 7969786164642314584102) (lf 140203773452495) (lf 140203773452495)) (lf 126453166161972)) (node (node (lf 1333122667527847972) (lf 123159530176596) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 941365585509941392) (lf 738675003700232200) (lf 941365585509941392) (lf 941365585509941392)) (lf 9445854497302812229816) (lf 85767678754844))) (node (node (node (lf 1237127) (lf 128654404042796) (lf 1237127) (lf 1237127)) (node (lf 11363716796102272647188) (lf 138001997414408) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241755165) (lf 828753600296828940) (lf 6241755165) (lf 6241755165)) (lf 3195179)) (node (node (lf 12013723795) (lf 1053954470104891450) (lf 12013723795) (lf 12013723795)) (node (lf 15235342531) (lf 1103478676735262756) (lf 15235342531) (lf 15235342531)) (node (lf 8121032807) (lf 7969849206241004863510) (lf 8121032807) (lf 8121032807)) (lf 3441003)) (node (node (lf 15033958544) (lf 9150566955237920948296) (lf 15033958544) (lf 15033958544)) (node (lf 129206509461699) (lf 1130514570432561222) (lf 129206509461699) (lf 129206509461699)) (node (lf 811059) (lf 828759099868315690) (lf 811059) (lf 811059)) (lf 105562445217856)) (node (node (lf 1417261) (lf 14630469718) (lf 1417261) (lf 1417261)) (node (lf 12544308438262711230546) (lf 1044925280483049480) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2105589) (lf 7822338307344378200092))) (node (node (node (lf 42334217805837) (lf 105559827677236) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989973884518550) (lf 1130494775330652172) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17248821457) (lf 828744804740546580) (lf 17248821457) (lf 17248821457)) (lf 3473723)) (node (node (lf 116558232961156) (lf 14630469690) (lf 116558232961156) (lf 116558232961156)) (node (lf 1630279) (lf 1103478676869480486) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 7305658340891777351716) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3219847)) (node (node (lf 12013887651) (lf 1008918473160179788) (lf 12013887651) (lf 12013887651)) (node (lf 15906513101) (lf 765688905285599240) (lf 15906513101) (lf 15906513101)) (node (lf 1728691) (lf 936857586492899398) (lf 1728691) (lf 1728691)) (lf 1117009264881107028)) (node (node (lf 103915460010125) (lf 9150593986731289870426) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882133) (lf 101166881308680) (lf 66526426882133) (lf 66526426882133)) (lf 9445881521099734106302) (lf 981870487385358364)))) (node (node (node (node (lf 1335429) (lf 864785693166534700) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930389) (lf 1071965570347876360) (lf 136904298930389) (lf 136904298930389)) (lf 3326221)) (node (node (lf 1695889) (lf 1053958868151468084) (lf 1695889) (lf 1695889)) (node (lf 17114325167) (lf 1103500665894404116) (lf 17114325167) (lf 17114325167)) (node (lf 61029808365607) (lf 891813891221798932) (lf 61029808365607) (lf 61029808365607)) (lf 3490121)) (node (node (lf 120407060603027) (lf 8043735284817523802176) (lf 120407060603027) (lf 120407060603027)) (node (lf 57730333810761) (lf 1130534359763107882) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906480301) (lf 7674737337554715590692) (lf 15906480301) (lf 15906480301)) (lf 864785695783780396)) (node (node (lf 15503581351) (lf 1008922871206690900) (lf 15503581351) (lf 15503581351)) (node (lf 1958095) (lf 1071938082556772360) (lf 1958095) (lf 1958095)) (lf 2023655) (lf 15704612970))) (node (node (node (lf 2483134469) (lf 9150539918246993887276) (lf 2483134469) (lf 2483134469)) (node (lf 864788446912544912) (lf 137999715434504) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569883) (lf 7453151215494289850380) (lf 14698569883) (lf 14698569883)) (lf 3293467)) (node (node (lf 14026940557) (lf 1144042956669141044) (lf 14026940557) (lf 14026940557)) (node (lf 141300197695665) (lf 138001058578458) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143297191) (lf 828752501456273430) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 846763051944411276) (lf 128655746220096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 50032947060803) (lf 138001461477438) (lf 50032947060803) (lf 50032947060803)) (node (lf 1076488969238724782) (lf 909828290939273254) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 139647305891892)) (node (node (lf 58827831877675) (lf 14227898452) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 891797393312530440) (lf 5839167571) (lf 5839167571)) (lf 1007723) (lf 1035913683047710748))) (node (node (node (lf 139273) (lf 139649520484396) (lf 139273) (lf 139273)) (node (lf 12416606359) (lf 134704670638088) (lf 12416606359) (lf 12416606359)) (node (lf 15034171598) (lf 8560054939110678544396) (lf 15034171598) (lf 15034171598)) (lf 3326251)) (node (node (lf 7748434236364146507923) (lf 1008922871206674490) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14295834819) (lf 1103486373316771876) (lf 14295834819) (lf 14295834819)) (node (lf 7047258185) (lf 7969930271034297679894) (lf 7047258185) (lf 7047258185)) (lf 3342703)) (node (node (lf 2886000675) (lf 1035937872303915080) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 1130534361642156102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007267) (lf 8560262121186212380714) (lf 2007267) (lf 2007267)) (lf 109960491614280)) (node (node (lf 26941055082509) (lf 1117015860944044118) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262711230484) (lf 101166210138120) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 2007229) (lf 918820092602056732))) (node (node (node (lf 95118293082253) (lf 981894675969933364) (lf 95118293082253) (lf 95118293082253)) (node (lf 32439015923739) (lf 138001058463756) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 8781325800401094754324) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 10256777031044682629126) (lf 15033172026) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 98530627489893313900199942) (lf 1130507971215212582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411765419) (lf 8560036937906308562980) (lf 131407411765419) (lf 131407411765419)) (lf 3441021)) (node (node (lf 3557072931) (lf 13690912844) (lf 3557072931) (lf 3557072931)) (node (lf 1695823) (lf 909804095508938760) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 972891881070067792) (lf 958549) (lf 958549)) (lf 136348502523990)) (node (node (lf 8707655931444491223180) (lf 136354072559706) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510288983) (lf 936845484885409800) (lf 6510288983) (lf 6510288983)) (lf 17249018081) (lf 1035913683048103964))))) (node (node (node (node (node (lf 286725) (lf 864785690750517292) (lf 286725) (lf 286725)) (node (lf 3288719403) (lf 1117015860944076896) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 108863999754248) (lf 66526963769429) (lf 66526963769429)) (lf 3227907)) (node (node (lf 112711552966797) (lf 954875276826345524) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953559197) (lf 1130534357749841932) (lf 12953559197) (lf 12953559197)) (node (lf 15772442787) (lf 7305649324896429572116) (lf 15772442787) (lf 15772442787)) (lf 3440961)) (node (node (lf 5972860937) (lf 15435874362) (lf 5972860937) (lf 5972860937)) (node (lf 8486430125394151096454) (lf 972868787232243750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224435015574619766954) (lf 8560054952304818077732) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3383707)) (node (node (lf 94569074278532) (lf 1008918473428697164) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 738671705165299720) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 8560262132181328658494) (lf 8523817079) (lf 8523817079)) (lf 1117015861950873696))) (node (node (node (lf 1204363) (lf 8043681230626878980140) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 137998105485324) (lf 16040452267) (lf 16040452267)) (node (lf 136354476007636) (lf 1071975465952673800) (lf 136354476007636) (lf 136354476007636)) (lf 3293455)) (node (node (lf 1695919) (lf 139646433148980) (lf 1695919) (lf 1695919)) (node (lf 175926223028272) (lf 1130496975025029142) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643239) (lf 7674737328758622568468) (lf 128108608643239) (lf 128108608643239)) (lf 3211601)) (node (node (lf 1286173) (lf 981890277923536960) (lf 1286173) (lf 1286173)) (node (lf 12101532535098123534344) (lf 1103490772168654896) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13503584176538449985582) (lf 8781623046772594769956) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1053936877918584843)) (node (node (lf 3288653833) (lf 8265123246295321624660) (lf 3288653833) (lf 3288653833)) (node (lf 12396644407632502259728) (lf 101165136265224) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1693419988130267224) (lf 8043555121041219354652))) (node (node (node (lf 1220741) (lf 119858310889516) (lf 1220741) (lf 1220741)) (node (lf 105564995944592) (lf 134701985955848) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869901) (lf 6051207673089068548108) (lf 6241869901) (lf 6241869901)) (lf 3260711)) (node (node (lf 1812111379) (lf 12885426234) (lf 1812111379) (lf 1812111379)) (node (lf 5570617411) (lf 1130522264061280282) (lf 5570617411) (lf 5570617411)) (node (lf 9076870068535266164902) (lf 6494019608349008805910) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795)) (node (node (lf 15100780689) (lf 8265096218100487585864) (lf 15100780689) (lf 15100780689)) (node (lf 99740291233317385855918090) (lf 134705745166440) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 7674737338654227218470) (lf 974947) (lf 974947)) (lf 9328951354)) (node (node (lf 129204361732267) (lf 128657088397396) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698586323) (lf 792723697592205320) (lf 14698586323) (lf 14698586323)) (lf 2056411) (lf 85768618328092))) (node (node (node (lf 352267) (lf 6711361588) (lf 352267) (lf 352267)) (node (lf 12819259559) (lf 138004682096648) (lf 12819259559) (lf 12819259559)) (node (lf 1843297) (lf 936849886958714892) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 5704687637) (lf 1144030862041055290) (lf 5704687637) (lf 5704687637)) (node (lf 14295867525) (lf 1103496268921569316) (lf 14295867525) (lf 14295867525)) (node (lf 15638249672) (lf 8781442897289941483546) (lf 15638249672) (lf 15638249672)) (lf 3408249)) (node (node (lf 11208532131) (lf 9150639012831959007304) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140427) (lf 1103509466550960216) (lf 51132727140427) (lf 51132727140427)) (node (lf 2023635) (lf 1044936280431722544) (lf 2023635) (lf 2023635)) (lf 1117002668079775816)) (node (node (lf 103915460059301) (lf 15435874390) (lf 103915460059301) (lf 103915460059301)) (node (lf 1098997070630109332) (lf 972868784883023880) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1720444884832141422) (lf 954848889621086236)))) (node (node (node (node (lf 286739) (lf 1053936877918650412) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 128657893703776) (lf 3154468903) (lf 3154468903)) (node (lf 8120901717) (lf 127555697704968) (lf 8120901717) (lf 8120901717)) (lf 3514795)) (node (node (lf 7527046286980976582794) (lf 112156897542196) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 69823350956091) (lf 1130496974890811412) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134604255219359170596) (lf 828753600833699860) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3211591)) (node (node (lf 50029725442067) (lf 16643981370) (lf 50029725442067) (lf 50029725442067)) (node (lf 1646665) (lf 1130500274902138922) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 7453277329477995986980) (lf 7315742797) (lf 7315742797)) (lf 3539327)) (node (node (lf 94569074278532) (lf 13691027532) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712335) (lf 101165002031112) (lf 1712335) (lf 1712335)) (node (lf 8523800663) (lf 8560262136579375169606) (lf 8523800663) (lf 8523800663)) (lf 136348502524004))) (node (node (node (lf 1597587) (lf 112161729380396) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 138002266234954) (lf 1450033) (lf 1450033)) (node (lf 51133398212635) (lf 6051198665889813790732) (lf 51133398212635) (lf 51133398212635)) (lf 3277079)) (node (node (lf 3288473613) (lf 15033172020) (lf 3288473613) (lf 3288473613)) (node (lf 12953575609) (lf 1130507970141470742) (lf 12953575609) (lf 12953575609)) (node (lf 135805324288199) (lf 7969930269934786052116) (lf 135805324288199) (lf 135805324288199)) (lf 3473749)) (node (node (lf 10537361557) (lf 8265123235300205346880) (lf 10537361557) (lf 10537361557)) (node (lf 128107132035271) (lf 1103496269726875696) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407411994799) (lf 7305703377987562766374) (lf 131407411994799) (lf 131407411994799)) (lf 105562444922932)) (node (node (lf 7046832165) (lf 9150566961834990714964) (lf 7046832165) (lf 7046832165)) (node (lf 114912724066449) (lf 936831191234035720) (lf 114912724066449) (lf 114912724066449)) (lf 136904835801273) (lf 864776894657495068))) (node (node (node (lf 188423) (lf 1116987273641754668) (lf 188423) (lf 188423)) (node (lf 1466515) (lf 16845832200) (lf 1466515) (lf 1466515)) (node (lf 6510321693) (lf 828752500785184780) (lf 6510321693) (lf 6510321693)) (lf 3424553)) (node (node (lf 12013707411) (lf 981896874993221690) (lf 12013707411) (lf 12013707411)) (node (lf 1859779) (lf 1130494776941264932) (lf 1859779) (lf 1859779)) (node (lf 57731273498697) (lf 891813891356016662) (lf 57731273498697) (lf 57731273498697)) (lf 3457381)) (node (node (lf 15033663632) (lf 13422477384) (lf 15033663632) (lf 15033663632)) (node (lf 129206509478091) (lf 1130517868430622782) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007699) (lf 7969930279830390702118) (lf 1007699) (lf 1007699)) (lf 136348502523962)) (node (node (lf 1053937981860438154) (lf 1008926169741606998) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698569875) (lf 909817289648668680) (lf 14698569875) (lf 14698569875)) (lf 1711434936395595868) (lf 864776897073512476))) (node (node (node (lf 1400971) (lf 139646432919604) (lf 1400971) (lf 1400971)) (node (lf 1107989974287270038) (lf 1130484879725854732) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1843409) (lf 6124994653782087483412) (lf 1843409) (lf 1843409)) (lf 3522869)) (node (node (lf 85771907383428) (lf 1008926169741606970) (lf 85771907383428) (lf 85771907383428)) (node (lf 116561655906436) (lf 1103512761596231716) (lf 116561655906436) (lf 116561655906436)) (node (lf 61030211084331) (lf 8560262112390119358490) (lf 61030211084331) (lf 61030211084331)) (lf 3506553)) (node (node (lf 11476983971) (lf 8265096220299510841420) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 675616911396012040) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056371) (lf 7969930285327948841008) (lf 2056371) (lf 2056371)) (lf 1117004866834595916)) (node (node (lf 97318390243469) (lf 1008926170010091610) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 101166478606344) (lf 1777753) (lf 1777753)) (lf 17249067247) (lf 85768618557468)))) (node (node (node (node (lf 1106053) (lf 954857684640153644) (lf 1106053) (lf 1106053)) (node (lf 7449468967) (lf 15704342628) (lf 7449468967) (lf 7449468967)) (node (lf 8120901705) (lf 936857579513495560) (lf 8120901705) (lf 8120901705)) (lf 3244301)) (node (node (lf 1187979) (lf 981901273039798324) (lf 1187979) (lf 1187979)) (node (lf 11732696719070832476190) (lf 1130507970007253012) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029942616135) (lf 7969759133148945661972) (lf 61029942616135) (lf 61029942616135)) (lf 3342663)) (node (node (lf 85232590831888008332066826) (lf 918839883811356736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 57730333745223) (lf 1130514568553513002) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315497005) (lf 891813892295540772) (lf 7315497005) (lf 7315497005)) (lf 85770967482396)) (node (node (lf 10847144907794593103878) (lf 128656551526476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 936830091722391560) (lf 16040714443) (lf 16040714443)) (lf 2040055) (lf 1117019160754192486))) (node (node (node (lf 1409359877) (lf 8043735273822407524396) (lf 1409359877) (lf 1409359877)) (node (lf 11215908654132681342992) (lf 137998775795720) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765696388745191309338) (lf 828743704692031500) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3490073)) (node (node (lf 5436219409) (lf 15435874356) (lf 5436219409) (lf 5436219409)) (node (lf 12953559225) (lf 1130494776270176282) (lf 12953559225) (lf 12953559225)) (node (lf 131407143526567) (lf 6125057705276382412822) (lf 131407143526567) (lf 131407143526567)) (lf 3178841)) (node (node (lf 10537312397) (lf 1035933474257403968) (lf 10537312397) (lf 10537312397)) (node (lf 128107668971721) (lf 1103509463866605616) (lf 128107668971721) (lf 128107668971721)) (node (lf 140203773452463) (lf 8560081975002093977638) (lf 140203773452463) (lf 140203773452463)) (lf 1105972)) (node (node (lf 1333122666856742920) (lf 9150593983432754987092) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1008921229322158224) (lf 747682203089190920) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 9445854496202495295672) (lf 981870486713958428))) (node (node (node (lf 1368199) (lf 9150638997438796218412) (lf 1368199) (lf 1368199)) (node (lf 1387172460461588500) (lf 138002265882632) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 17114603739) (lf 7969741114352389636108) (lf 17114603739) (lf 17114603739)) (lf 3244331)) (node (node (lf 14161207443) (lf 13690830906) (lf 14161207443) (lf 14161207443)) (node (lf 14161633475) (lf 1130500274499485732) (lf 14161633475) (lf 14161633475)) (node (lf 7047274569) (lf 7674737329858134196246) (lf 7047274569) (lf 7047274569)) (lf 3457387)) (node (node (lf 1335331) (lf 1008916274405441608) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 1130517868967493702) (lf 129207314800843) (lf 129207314800843)) (node (lf 679987) (lf 7969786166841337839658) (lf 679987) (lf 679987)) (lf 1035933476740448320)) (node (node (lf 26941055131685) (lf 1144034160575987798) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632852) (lf 1071946878649925640) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105581) (lf 918820091662532636))) (node (node (node (lf 80999653353768227677749252) (lf 1053947873035026484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711688377) (lf 1130496974353940492) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 7010438369321756573716) (lf 1859683) (lf 1859683)) (lf 3506491)) (node (node (lf 116558702747780) (lf 1144034160575987770) (lf 116558702747780) (lf 116558702747780)) (node (lf 47833655337027) (lf 1130500274633703462) (lf 47833655337027) (lf 47833655337027)) (node (lf 109412288176133265261609002) (lf 7453232293481722200100) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375485)) (node (node (lf 15235113123) (lf 112156897624140) (lf 15235113123) (lf 15235113123)) (node (lf 14027432077) (lf 792710503452475400) (lf 14027432077) (lf 14027432077)) (node (lf 9224480056518695862450) (lf 972886383511928902) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 123154362794070)) (node (node (lf 130303739076749) (lf 14630551642) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973401685) (lf 855780690384781320) (lf 5973401685) (lf 5973401685)) (lf 17249067257) (lf 119857237147676)))) (node (node (node (node (lf 1597573) (lf 8633941012189639344172) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (node (lf 136903762026697) (lf 972888576092618760) (lf 136903762026697) (lf 136903762026697)) (lf 3162383)) (node (node (lf 1433739) (lf 14227767348) (lf 1433739) (lf 1433739)) (node (lf 139650863194286) (lf 1130534358286712852) (lf 139650863194286) (lf 139650863194286)) (node (lf 65428391780423) (lf 936849887495585812) (lf 65428391780423) (lf 65428391780423)) (lf 3162443)) (node (node (lf 85772310036618) (lf 8265096213702441074752) (lf 85772310036618) (lf 85772310036618)) (node (lf 48933703852041) (lf 134702523875376) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307833036972) (lf 7969885242734605287460) (lf 130307833036972) (lf 130307833036972)) (lf 900814492802809900)) (node (node (lf 1035923583015338118) (lf 116554944135252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 738672804676943880) (lf 1712209) (lf 1712209)) (lf 2039929) (lf 16644104312))) (node (node (node (lf 10000375941) (lf 9371900847131911159852) (lf 10000375941) (lf 10000375941)) (node (lf 105564995961004) (lf 134701314785288) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698504347) (lf 7674512144379207122956) (lf 14698504347) (lf 14698504347)) (lf 3440925)) (node (node (lf 1450129) (lf 16643981364) (lf 1450129) (lf 1450129)) (node (lf 17248559289) (lf 1130507970409906202) (lf 17248559289) (lf 17248559289)) (node (lf 9076870068535266394310) (lf 7969732112650693017622) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)) (node (node (lf 2080595991) (lf 136352327729216) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 138001998348358) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144045712696787118) (lf 936849888703545382) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 109960491499578)) (node (node (lf 90067113590792198824411146) (lf 1117009263874310228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 909811792090447880) (lf 6107603027) (lf 6107603027)) (lf 1007707) (lf 1053928081825628188))) (node (node (node (lf 598025) (lf 105557411708980) (lf 598025) (lf 598025)) (node (lf 12819308711) (lf 118755510910984) (lf 12819308711) (lf 12819308711)) (node (lf 17047486682) (lf 828759097855049740) (lf 17047486682) (lf 17047486682)) (lf 3457325)) (node (node (lf 1220629) (lf 116554944118842) (lf 1220629) (lf 1220629)) (node (lf 14295867587) (lf 1103490771363348516) (lf 14295867587) (lf 14295867587)) (node (lf 8121032777) (lf 8781623039076013375510) (lf 8121032777) (lf 8121032777)) (lf 3482023)) (node (node (lf 3422871587) (lf 13422592072) (lf 3422871587) (lf 3422871587)) (node (lf 8634058124478226456714) (lf 1130517869235929162) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007251) (lf 855785096081817648) (lf 2007251) (lf 2007251)) (lf 1008916276754251848)) (node (node (lf 59926403915789) (lf 1144037459110920278) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564368595) (lf 855775192826560520) (lf 14564368595) (lf 14564368595)) (lf 1941693) (lf 112160655638556))) (node (node (node (lf 112710479126669) (lf 1008916274136809524) (lf 112710479126669) (lf 112710479126669)) (node (lf 11585104751532957909034) (lf 1130507969470382092) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15772475619) (lf 6125057704176870785044) (lf 15772475619) (lf 15772475619)) (lf 3309887)) (node (node (lf 10134634630) (lf 128649974808634) (lf 10134634630) (lf 10134634630)) (node (lf 98531217785703672605851654) (lf 1130512369261789222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 8781397866791225835556) (lf 129207851638955) (lf 129207851638955)) (lf 3473789)) (node (node (lf 3557138469) (lf 1144026463994560588) (lf 3557138469) (lf 3557138469)) (node (lf 5436465227) (lf 936825693675814920) (lf 5436465227) (lf 5436465227)) (node (lf 958517) (lf 1044949475108126800) (lf 958517) (lf 958517)) (lf 1053962168901124186)) (node (node (lf 8707709976289488486540) (lf 139652607492186) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426882121) (lf 972874282441244680) (lf 66526426882121) (lf 66526426882121)) (lf 17249018049) (lf 10469802012))))) (node (node (node (node (node (lf 286727) (lf 900814488306352172) (lf 286727) (lf 286727)) (node (lf 3288719399) (lf 1144037459110953056) (lf 3288719399) (lf 3288719399)) (node (lf 6510288981) (lf 111063023042568) (lf 6510288981) (lf 6510288981)) (lf 3318163)) (node (node (lf 6346382602072256233604) (lf 112155958018100) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12684992669) (lf 1130488178797658132) (lf 12684992669) (lf 12684992669)) (node (lf 1053968771877191842) (lf 7674584206371291693076) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3522881)) (node (node (lf 153933104447496) (lf 15704342586) (lf 153933104447496) (lf 153933104447496)) (node (lf 1035937878814244998) (lf 1103509463195516966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9224444022773874507946) (lf 828759099465662500) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3408255)) (node (node (lf 11544076450) (lf 123158993305676) (lf 11544076450) (lf 11544076450)) (node (lf 7449731143) (lf 747678904554258440) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 7969903275824812474438) (lf 8121147495) (lf 8121147495)) (lf 126453166162020))) (node (node (node (lf 1335435) (lf 8265042159511796252716) (lf 1335435) (lf 1335435)) (node (lf 12819226791) (lf 137999716098084) (lf 12819226791) (lf 12819226791)) (node (lf 136354006204616) (lf 1071984262045827080) (lf 136354006204616) (lf 136354006204616)) (lf 3326223)) (node (node (lf 927837190414745734) (lf 1008926169741606964) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 21475369008) (lf 1103478675795738646) (lf 21475369008) (lf 21475369008)) (node (lf 135805726957799) (lf 7969885233938512265236) (lf 135805726957799) (lf 135805726957799)) (lf 3342673)) (node (node (lf 15944730714125) (lf 105559827857472) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101532535098593320968) (lf 1130512369932877872) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 13503584176538181550126) (lf 8781695104366632828964) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1053936880133685292)) (node (node (lf 7046832167) (lf 981901273710936148) (lf 7046832167) (lf 7046832167)) (node (lf 114912858317001) (lf 855766396733407240) (lf 114912858317001) (lf 114912858317001)) (lf 136905775456441) (lf 774704904525938716))) (node (node (node (lf 1351813) (lf 1008900881242652716) (lf 1351813) (lf 1351813)) (node (lf 1466419) (lf 138000520839176) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 6272568601973985820684) (lf 6241869853) (lf 6241869853)) (lf 3309863)) (node (node (lf 1812127763) (lf 13422362682) (lf 1812127763) (lf 1812127763)) (node (lf 1630403) (lf 1130531060154433562) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 7969759134248457289750) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461)) (node (node (lf 15101075613) (lf 954873078876897352) (lf 15101075613) (lf 15101075613)) (node (lf 99740291233317385788735498) (lf 138004682702958) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 7969885243834116915238) (lf 974931) (lf 974931)) (lf 126453166161978)) (node (node (lf 129204227498147) (lf 9371999948313946046548) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 101166075904008) (lf 14295916739) (lf 14295916739)) (lf 1007725) (lf 10469457948))) (node (node (node (lf 614411) (lf 128649974464564) (lf 614411) (lf 614411)) (node (lf 12819161239) (lf 666609718516678668) (lf 12819161239) (lf 12819161239)) (node (lf 193520556802136) (lf 7969885229540465754124) (lf 193520556802136) (lf 193520556802136)) (lf 3424565)) (node (node (lf 46732801187861) (lf 6711590970) (lf 46732801187861) (lf 46732801187861)) (node (lf 116561924391106) (lf 1130517866685792292) (lf 116561924391106) (lf 116561924391106)) (node (lf 136355080093896) (lf 891813891624452122) (lf 136355080093896) (lf 136355080093896)) (lf 3424633)) (node (node (lf 11476967587) (lf 136352864600136) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162635) (lf 1103512766159634536) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023603) (lf 7969885249331675054128) (lf 2023603) (lf 2023603)) (lf 112159514869836)) (node (node (lf 95119232770189) (lf 15704342614) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 1044926379994693640) (lf 48934106488855) (lf 48934106488855)) (lf 14093884496544902529086) (lf 8634031075386093895708)))) (node (node (node (node (lf 548883) (lf 11543150636) (lf 548883) (lf 548883)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769417) (lf 130854232637448) (lf 66526963769417) (lf 66526963769417)) (lf 3383707)) (node (node (lf 7527046286980775231620) (lf 13690830900) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 69823216705583) (lf 1103478675661520916) (lf 69823216705583) (lf 69823216705583)) (node (lf 13134604257418382426148) (lf 7674593213570546450452) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3227975)) (node (node (lf 50031738724379) (lf 17046683706) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933703852103) (lf 138001058709546) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742765) (lf 7969786163542802956324) (lf 7315742765) (lf 7315742765)) (lf 774704906874748956)) (node (node (lf 11544076420) (lf 1117004865827799116) (lf 11544076420) (lf 11544076420)) (node (lf 16040730831) (lf 855765297221763080) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 8560262142076933308496) (lf 7986798679) (lf 7986798679)) (lf 136348770959460))) (node (node (node (lf 1597603) (lf 9150503889449974857772) (lf 1597603) (lf 1597603)) (node (lf 4362477615) (lf 137998104625160) (lf 4362477615) (lf 4362477615)) (node (lf 50033349713947) (lf 6124985642184786214924) (lf 50033349713947) (lf 50033349713947)) (lf 3293463)) (node (node (lf 5435957261) (lf 819252) (lf 5435957261) (lf 5435957261)) (node (lf 12953575601) (lf 1130514567211335702) (lf 12953575601) (lf 12953575601)) (node (lf 135805324288167) (lf 8560226080294565445652) (lf 135805324288167) (lf 135805324288167)) (lf 3490133)) (node (node (lf 10537361549) (lf 119859653066816) (lf 10537361549) (lf 10537361549)) (node (lf 14564335817) (lf 1130517867491098672) (lf 14564335817) (lf 14564335817)) (node (lf 140203773485263) (lf 7453277330577507614758) (lf 140203773485263) (lf 140203773485263)) (lf 109960491499572)) (node (node (lf 7046733833) (lf 1008922871475208276) (lf 7046733833) (lf 7046733833)) (node (lf 123709085556881) (lf 972859988789870600) (lf 123709085556881) (lf 123709085556881)) (lf 9445854497302812360920) (lf 918820090991247388))) (node (node (node (lf 319495) (lf 1144008871808630828) (lf 319495) (lf 319495)) (node (lf 1387172460461703204) (lf 138001460477960) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241820749) (lf 7969732107153134878732) (lf 6241820749) (lf 6241820749)) (lf 3457321)) (node (node (lf 14161191059) (lf 112156897542202) (lf 14161191059) (lf 14161191059)) (node (lf 13624729795) (lf 1103475378200330276) (lf 13624729795) (lf 13624729795)) (node (lf 7047274597) (lf 936849887629803542) (lf 7047274597) (lf 7047274597)) (lf 3506533)) (node (node (lf 15033958556) (lf 1117002666804428872) (lf 15033958556) (lf 15033958556)) (node (lf 129206375243971) (lf 1130531062570352702) (lf 129206375243971) (lf 129206375243971)) (node (lf 1007667) (lf 8560262118987189125158) (lf 1007667) (lf 1007667)) (lf 139647305891898)) (node (node (lf 1053936882281627786) (lf 119853479051350) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 981901281160872082) (lf 936838887815544840) (lf 981901281160872082) (lf 981901281160872082)) (lf 2056429) (lf 105563585773596))) (node (node (node (lf 1663115) (lf 918839882200645684) (lf 1663115) (lf 1663115)) (node (lf 1107986675349635222) (lf 1130488178260787212) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2105569) (lf 6272568606372032331796) (lf 2105569) (lf 2105569)) (lf 3359035)) (node (node (lf 954848892909928580) (lf 119853479051322) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 116561924341892) (lf 1130534359360454692) (lf 116561924341892) (lf 116561924341892)) (node (lf 61030076801067) (lf 6494001601647080685604) (lf 61030076801067) (lf 61030076801067)) (lf 3539321)) (node (node (lf 12013854883) (lf 954875277900152908) (lf 12013854883) (lf 12013854883)) (node (lf 15906480331) (lf 738667307118723080) (lf 15906480331) (lf 15906480331)) (node (lf 1859795) (lf 8560262124484747264048) (lf 1859795) (lf 1859795)) (lf 116557292945492)) (node (node (lf 130304007577765) (lf 8634085152666482901082) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348821) (lf 936842186350477320) (lf 53332287348821) (lf 53332287348821)) (lf 17114783983) (lf 10469687324)))) (node (node (node (node (lf 1138821) (lf 1053936877918699564) (lf 1138821) (lf 1138821)) (node (lf 7449600047) (lf 16643981412) (lf 7449600047) (lf 7449600047)) (node (lf 103972048137830297584173128) (lf 972886377069330440) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3260685)) (node (node (lf 1187975) (lf 116554944118836) (lf 1187975) (lf 1187975)) (node (lf 17114341567) (lf 1130514567077117972) (lf 17114341567) (lf 17114341567)) (node (lf 61029942616103) (lf 828759098391920660) (lf 61029942616103) (lf 61029942616103)) (lf 3408201)) (node (node (lf 85232590957989897477251082) (lf 112163071557696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933166964745) (lf 1130517867088445482) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726093) (lf 972878685588357156) (lf 15906726093) (lf 15906726093)) (lf 1116978478555529244)) (node (node (lf 11745419427) (lf 136353133035596) (lf 11745419427) (lf 11745419427)) (node (lf 1695943) (lf 972858889278226440) (lf 1695943) (lf 1695943)) (lf 17114783975) (lf 1144040758518464614))) (node (node (node (lf 2483101701) (lf 954857685714108460) (lf 2483101701) (lf 2483101701)) (node (lf 106114751783085) (lf 137999044263944) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765696388194831515674) (lf 7010429357724455305228) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195163)) (node (node (lf 1187981) (lf 15704342580) (lf 1187981) (lf 1187981)) (node (lf 12953559217) (lf 1130496975293464602) (lf 12953559217) (lf 12953559217)) (node (lf 135805726941383) (lf 6272631657866327261206) (lf 135805726941383) (lf 135805726941383)) (lf 3359067)) (node (node (lf 12684861589) (lf 12885721152) (lf 12684861589) (lf 12684861589)) (node (lf 1044953874766045382) (lf 1103512762401538096) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1144045712696983758) (lf 855785095410728998) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1138740)) (node (node (lf 1333122667527831560) (lf 1035944469373681748) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1008921229187940496) (lf 792718200033984520) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2056315) (lf 1008892084880834588))) (node (node (node (lf 1630343) (lf 9371999926323713490988) (lf 1630343) (lf 1630343)) (node (lf 12819308723) (lf 134704133701640) (lf 12819308723) (lf 12819308723)) (node (lf 17114603727) (lf 828755799320117260) (lf 17114603727) (lf 17114603727)) (lf 3260715)) (node (node (lf 12013756563) (lf 1144026463994478650) (lf 12013756563) (lf 12013756563)) (node (lf 15235375299) (lf 134702523777060) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 7969885235038023893014) (lf 66527500738633) (lf 66527500738633)) (lf 3211631)) (node (node (lf 2617548835) (lf 123158724870216) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 1103500669249847366) (lf 129207314768067) (lf 129207314768067)) (node (lf 111830139851395718072385586) (lf 8560081977201117233194) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12886007872)) (node (node (lf 26941055131661) (lf 123152013983830) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308436063486623764) (lf 765703198936973320) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2105533) (lf 8043699236229295472668))) (node (node (node (lf 81000833945388945089052676) (lf 12885426228) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16644571321) (lf 1103478675124649996) (lf 16644571321) (lf 16644571321)) (node (lf 6913040483) (lf 7453160227091591118868) (lf 6913040483) (lf 6913040483)) (lf 3522875)) (node (node (lf 1237015) (lf 123152013983802) (lf 1237015) (lf 1237015)) (node (lf 56630687899719) (lf 134702523793446) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962059) (lf 7674593222366639472676) (lf 131407411962059) (lf 131407411962059)) (lf 3391869)) (node (node (lf 8338730055520019054755) (lf 1035940071327055948) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906480269) (lf 101164465094664) (lf 15906480269) (lf 15906480269)) (node (lf 991349) (lf 1044943977549987910) (lf 991349) (lf 991349)) (lf 1106006)) (node (node (lf 6936768500368374268044) (lf 126458467762266) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287348809) (lf 891809487940616200) (lf 53332287348809) (lf 53332287348809)) (lf 17249067233) (lf 1008892085149630492)))) (node (node (node (node (lf 1204359) (lf 105564659515436) (lf 1204359) (lf 1204359)) (node (lf 16040468655) (lf 136355146301546) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930377) (lf 972891874627551240) (lf 136904298930377) (lf 136904298930377)) (lf 3211535)) (node (node (lf 1695883) (lf 1144030862041055284) (lf 1695883) (lf 1695883)) (node (lf 1581121) (lf 1130488178931875862) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 972878684514615316) (lf 61029808136231) (lf 61029808136231)) (lf 3195211)) (node (node (lf 981870491076804746) (lf 954868680830386240) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 57729796874249) (lf 138001058758704) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 8560181053094384680996) (lf 1957999) (lf 1957999)) (lf 94567060389932)) (node (node (lf 3288653861) (lf 1053958868151484500) (lf 3288653861) (lf 3288653861)) (node (lf 53331750395977) (lf 747680004065902600) (lf 53331750395977) (lf 53331750395977)) (lf 13872496543863466164312) (lf 16644137080))) (node (node (node (lf 11074117765) (lf 11543429164) (lf 11074117765) (lf 11074117765)) (node (lf 97318457409680) (lf 137999849668616) (lf 97318457409680) (lf 97318457409680)) (node (lf 1126020317460381850) (lf 7969660049559096819724) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3490077)) (node (node (lf 1712273) (lf 17046683700) (lf 1712273) (lf 1712273)) (node (lf 17248559281) (lf 1130512368456482842) (lf 17248559281) (lf 17248559281)) (node (lf 9076870068535266394278) (lf 6494001593950499291158) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408225)) (node (node (lf 4228112411) (lf 139650862661696) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 138002266783818) (lf 58829979607107) (lf 58829979607107)) (node (lf 1144045712428351662) (lf 972878685722574886) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 116557292929082)) (node (node (lf 90068884478223274941366282) (lf 1144030862041186388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 972862187813158920) (lf 6107619411) (lf 6107619411)) (lf 1007675) (lf 10469408796))) (node (node (node (lf 1138699) (lf 112155286782004) (lf 1138699) (lf 1138699)) (node (lf 12819308695) (lf 138003205521416) (lf 12819308695) (lf 12819308695)) (node (lf 139653010899150) (lf 7969786150348663422988) (lf 139653010899150) (lf 139653010899150)) (lf 3244337)) (node (node (lf 3557007381) (lf 1035944469373550650) (lf 3557007381) (lf 3557007381)) (node (lf 14295867593) (lf 1130512369127571492) (lf 14295867593) (lf 14295867593)) (node (lf 136904835915977) (lf 6493992588950267789338) (lf 136904835915977) (lf 136904835915977)) (lf 3359091)) (node (node (lf 6644097059) (lf 1117002666804543560) (lf 6644097059) (lf 6644097059)) (node (lf 8634058123378647646346) (lf 1130534361910591562) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007219) (lf 891813893100847152) (lf 2007219) (lf 2007219)) (lf 13422878792)) (node (node (lf 11068532859376786292772) (lf 819286) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311307530389) (lf 891803990382395400) (lf 119311307530389) (lf 119311307530389)) (lf 1153058959936815292) (lf 9150503880653881835548))) (node (node (node (lf 112711552868493) (lf 1035937872303685684) (lf 112711552868493) (lf 112711552868493)) (node (lf 11585104751532957909018) (lf 1103490769752735756) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007363) (lf 6272631656766815633428) (lf 15504007363) (lf 15504007363)) (lf 3350935)) (node (node (lf 1543675913) (lf 819258) (lf 1543675913) (lf 1543675913)) (node (lf 98531217821735768226848774) (lf 1130514568285077542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023324234498250) (lf 6494019616045590200356) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3506557)) (node (node (lf 6778363941) (lf 8265123241897275113548) (lf 6778363941) (lf 6778363941)) (node (lf 5436465223) (lf 972854491231649800) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 1044953873154637912) (lf 2040053) (lf 2040053)) (lf 14630871130)) (node (node (lf 8707709974640019669132) (lf 1035951066443448416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973401673) (lf 1044931877552914440) (lf 5973401673) (lf 5973401673)) (lf 17248821441) (lf 1144000075715608604))))) (node (node (node (node (node (lf 155659) (lf 954857684640104492) (lf 155659) (lf 155659)) (node (lf 4228259887) (lf 8634112177562782056544) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 114361557975048) (lf 66526426865737) (lf 66526426865737)) (lf 3350935)) (node (node (lf 7526974222789667537028) (lf 981896874993221684) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105565801250972) (lf 1130493676355878932) (lf 105565801250972) (lf 105565801250972)) (node (lf 13134604257418583777378) (lf 7969732111551181389844) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3547567)) (node (node (lf 153937533632520) (lf 1117021358502264890) (lf 153937533632520) (lf 153937533632520)) (node (lf 1035941177416278150) (lf 1130534359494672422) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941613) (lf 7010555471708161441828) (lf 1941613) (lf 1941613)) (lf 3441023)) (node (node (lf 94569074278532) (lf 1035940071327170636) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448523) (lf 765693303332175880) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7969930297422576746566) (lf 8121147479) (lf 8121147479)) (lf 1106020))) (node (node (node (lf 1597579) (lf 109962706092076) (lf 1597579) (lf 1597579)) (node (lf 16040452263) (lf 137999850315814) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007624) (lf 5534689831825006821388) (lf 136354476007624) (lf 136354476007624)) (lf 3211543)) (node (node (lf 1187857) (lf 14630469684) (lf 1187857) (lf 1187857)) (node (lf 12953575613) (lf 134702523662358) (lf 12953575613) (lf 12953575613)) (node (lf 131407277777095) (lf 8560181044298291658772) (lf 131407277777095) (lf 131407277777095)) (lf 3391829)) (node (node (lf 1279072873654468628) (lf 12885606464) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 14564270279) (lf 1103492971191943216) (lf 14564270279) (lf 14564270279)) (node (lf 140203773485287) (lf 828755801064947750) (lf 140203773485287) (lf 140203773485287)) (lf 11543863340)) (node (node (lf 7046750217) (lf 8634058127770183745620) (lf 7046750217) (lf 7046750217)) (node (lf 123709085573325) (lf 891795194289242120) (lf 123709085573325) (lf 123709085573325)) (lf 141303956185305) (lf 94568469331996))) (node (node (node (lf 1105927) (lf 123156845821996) (lf 1105927) (lf 1105927)) (node (lf 3959857203) (lf 12348989448) (lf 3959857203) (lf 3959857203)) (node (lf 6510321749) (lf 6493929530858903093260) (lf 6510321749) (lf 6510321749)) (lf 3375401)) (node (node (lf 10134659219) (lf 1117002666804314170) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 1130534358689366042) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 828759098526138390) (lf 1908841) (lf 1908841)) (lf 3391845)) (node (node (lf 15101075601) (lf 116561655005256) (lf 15101075601) (lf 15101075601)) (node (lf 113813212455107) (lf 1130512370872401982) (lf 113813212455107) (lf 113813212455107)) (node (lf 974899) (lf 8560181054193896308774) (lf 974899) (lf 974899)) (lf 128652189450298)) (node (node (lf 783720904639398026) (lf 136353669906516) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 855774093314916360) (lf 14295916691) (lf 14295916691)) (lf 1007709) (lf 7822284264148849655836))) (node (node (node (lf 1155211) (lf 475188) (lf 1155211) (lf 1155211)) (node (lf 855785096216887446) (lf 1103463281961631756) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15101272273) (lf 8560262104693537964044) (lf 15101272273) (lf 15101272273)) (lf 3473717)) (node (node (lf 117108525670547) (lf 704570) (lf 117108525670547) (lf 117108525670547)) (node (lf 954875284611940484) (lf 1103500666968145956) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 16644907208) (lf 909828290133966874) (lf 16644907208) (lf 16644907208)) (lf 3449251)) (node (node (lf 12013838499) (lf 139651399532616) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 1130534363923857512) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 8560181059691454447664) (lf 2056419) (lf 2056419)) (lf 13691314252)) (node (node (lf 130303739125901) (lf 16643981398) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426780905495) (lf 1071947978161569800) (lf 65426780905495) (lf 65426780905495)) (lf 1720444884832141374) (lf 116558702215196)))) (node (node (node (node (lf 548899) (lf 1116987273641361452) (lf 548899) (lf 548899)) (node (lf 7449468971) (lf 139653010145376) (lf 7449468971) (lf 7449468971)) (node (lf 6510288969) (lf 972881979022753800) (lf 6510288969) (lf 6510288969)) (lf 3178765)) (node (node (lf 253969) (lf 1144026463994478644) (lf 253969) (lf 253969)) (node (lf 69823216705567) (lf 134702523645972) (lf 69823216705567) (lf 69823216705567)) (node (lf 13134604257418583777316) (lf 7969741118750436147220) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3260743)) (node (node (lf 50031738740763) (lf 1144050653250650170) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729796874311) (lf 1130507971483648042) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693645) (lf 8560081973902582349860) (lf 7315693645) (lf 7315693645)) (lf 85770967089180)) (node (node (lf 1368103) (lf 1144026463994675276) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 891794094777597960) (lf 13893198023) (lf 13893198023)) (lf 17114800375) (lf 139647305891940))) (node (node (node (lf 7158066364012550996100) (lf 9371864818334892130348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477613) (lf 134700106678280) (lf 4362477613) (lf 4362477613)) (node (lf 12765696388745191374922) (lf 6272559594774731063308) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3326231)) (node (node (lf 3288473609) (lf 136347495727156) (lf 3288473609) (lf 3288473609)) (node (lf 17248559295) (lf 1130534358420930582) (lf 17248559295) (lf 17248559295)) (node (lf 128108608413863) (lf 8560262109091584475156) (lf 128108608413863) (lf 128108608413863)) (lf 3539285)) (node (node (lf 12684861595) (lf 1008911876358930496) (lf 12684861595) (lf 12684861595)) (node (lf 15638077641) (lf 1103500667773452336) (lf 15638077641) (lf 15638077641)) (node (lf 140203773485231) (lf 7674638259462424887334) (lf 140203773485231) (lf 140203773485231)) (lf 9060401204)) (node (node (lf 7046832137) (lf 8634085149367948017748) (lf 7046832137) (lf 7046832137)) (node (lf 1008921229322191048) (lf 1071939182068416520) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 9445854497302812360888) (lf 954848888547082268))) (node (node (node (lf 581639) (lf 126455380754476) (lf 581639) (lf 581639)) (node (lf 1387172460461703188) (lf 134703462531080) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241820701) (lf 8560027917512914272268) (lf 6241820701) (lf 6241820701)) (lf 3522857)) (node (node (lf 10403111059) (lf 1035940071326974010) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 1130496975964553252) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 972878684648833046) (lf 66527500755017) (lf 66527500755017)) (lf 3539301)) (node (node (lf 123158188490896) (lf 119860189937736) (lf 123158188490896) (lf 123158188490896)) (node (lf 129207314784459) (lf 1130534361105285182) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 8781695105466144456742) (lf 811091) (lf 811091)) (lf 1008911878707740736)) (node (node (lf 1053937981793255562) (lf 1053962166686400598) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1744981) (lf 972867685371379720) (lf 1744981) (lf 1744981)) (lf 2056381) (lf 109961632350236))) (node (node (node (lf 1155085) (lf 105558888153140) (lf 1155085) (lf 1155085)) (node (lf 1107989974287171734) (lf 1130493675819008012) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101272273) (lf 6493929535256949604372) (lf 15101272273) (lf 15101272273)) (lf 3391803)) (node (node (lf 116558702747794) (lf 1035947767908483130) (lf 116558702747794) (lf 116558702747794)) (node (lf 116561924391044) (lf 1130496976098770982) (lf 116561924391044) (lf 116561924391044)) (node (lf 61030076604459) (lf 828753601907441700) (lf 61030076604459) (lf 61030076604459)) (lf 3187075)) (node (node (lf 15235080355) (lf 116561923440716) (lf 15235080355) (lf 15235080355)) (node (lf 13758980237) (lf 747674506507681800) (lf 13758980237) (lf 13758980237)) (node (lf 1859763) (lf 891817192172601406) (lf 1859763) (lf 1859763)) (lf 116557293060180)) (node (node (lf 130304007577741) (lf 123159932829786) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106603593) (lf 972870983906312200) (lf 48934106603593) (lf 48934106603593)) (lf 17114718399) (lf 8265123215508996046876)))) (node (node (node (node (lf 1204357) (lf 11543199788) (lf 1204357) (lf 1204357)) (node (lf 11879702699) (lf 17046683748) (lf 11879702699) (lf 11879702699)) (node (lf 123709622493385) (lf 1044943972181000200) (lf 123709622493385) (lf 123709622493385)) (lf 3293453)) (node (node (lf 1433745) (lf 1035944469373550644) (lf 1433745) (lf 1433745)) (node (lf 140200686117039) (lf 1130517865612050452) (lf 140200686117039) (lf 140200686117039)) (node (lf 57731273252903) (lf 7969786154746709934100) (lf 57731273252903) (lf 57731273252903)) (lf 3457353)) (node (node (lf 85232590957989897410068490) (lf 954868679890862144) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729259986953) (lf 1130531061228175402) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726061) (lf 1044936279626416164) (lf 15906726061) (lf 15906726061)) (lf 94567328596012)) (node (node (lf 15503515811) (lf 139651667968076) (lf 15503515811) (lf 15503515811)) (node (lf 16040714439) (lf 1044916484389896200) (lf 16040714439) (lf 16040714439)) (lf 2089207) (lf 15704580202))) (node (node (node (lf 1409392645) (lf 116559775957036) (lf 1409392645) (lf 1409392645)) (node (lf 106114751766673) (lf 134701180551176) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569931) (lf 7305577262904345001996) (lf 14698569931) (lf 14698569931)) (lf 3277083)) (node (node (lf 11879456909) (lf 1117021358502264884) (lf 11879456909) (lf 11879456909)) (node (lf 12953526449) (lf 1130500273828397082) (lf 12953526449) (lf 12953526449)) (node (lf 135805726941351) (lf 6493992586751244533782) (lf 135805726941351) (lf 135805726941351)) (lf 3391835)) (node (node (lf 12684861581) (lf 126456722931776) (lf 12684861581) (lf 12684861581)) (node (lf 1663051) (lf 1130534360165761072) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983726) (lf 891813892429758502) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 136348502523956)) (node (node (lf 1400875) (lf 1053958868151599188) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 101165404733448) (lf 1728595) (lf 1728595)) (lf 1040507) (lf 85768618278940))) (node (node (node (lf 73733) (lf 136350985551916) (lf 73733) (lf 73733)) (node (lf 12416606375) (lf 138002668584968) (lf 12416606375) (lf 12416606375)) (node (lf 17114554575) (lf 7969759128750899150860) (lf 17114554575) (lf 17114554575)) (lf 3309867)) (node (node (lf 14161240211) (lf 981901273039798330) (lf 14161240211) (lf 14161240211)) (node (lf 13758963907) (lf 138001058660388) (lf 13758963907) (lf 13758963907)) (node (lf 8121032805) (lf 7969903249436533407766) (lf 8121032805) (lf 8121032805)) (lf 3285391)) (node (node (lf 2885984291) (lf 9150593976835685220424) (lf 2885984291) (lf 2885984291)) (node (lf 8043708269824413548682) (lf 1103509465343000646) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023669) (lf 8781442906086034505770) (lf 2023669) (lf 2023669)) (lf 109960223178824)) (node (node (lf 24741897609229) (lf 15033172054) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509879316) (lf 792724797103849480) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007277) (lf 8265060165114212745244))) (node (node (node (lf 81000834017446539126980612) (lf 918844280247222324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638576050203) (lf 1130500272888872972) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 7674521155976508391444) (lf 7181475939) (lf 7181475939)) (lf 3211583)) (node (node (lf 5838725143) (lf 1035951066443415610) (lf 5838725143) (lf 5838725143)) (node (lf 56630687883331) (lf 138001058676774) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411962027) (lf 7969741127546529169444) (lf 131407411962027) (lf 131407411962027)) (lf 3416479)) (node (node (lf 1351717) (lf 1053954470104973388) (lf 1351717) (lf 1351717)) (node (lf 1062963875027697804) (lf 891789696731021320) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958565) (lf 1071965575314260038) (lf 958565) (lf 958565)) (lf 1138774)) (node (node (lf 8707709976289488486564) (lf 128657491050586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769431) (lf 909823886718533640) (lf 66526963769431) (lf 66526963769431)) (lf 17249067201) (lf 123155772080156)))) (node (node (node (node (lf 1335431) (lf 7822320301741961707564) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 139653681234026) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454554312) (lf 1044949469739221000) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244303)) (node (node (lf 1433735) (lf 6711590964) (lf 1433735) (lf 1433735)) (node (lf 175926223028272) (lf 1103472078725873686) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777123) (lf 1044936278552674324) (lf 131407277777123) (lf 131407277777123)) (lf 3342667)) (node (node (lf 119857237680266) (lf 116561118134336) (lf 119857237680266) (lf 119857237680266)) (node (lf 57730333745161) (lf 1103486374122078256) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324327) (lf 7969930278730879074340) (lf 69826438324327) (lf 69826438324327)) (lf 94567328825388)) (node (node (lf 2617548809) (lf 14227783764) (lf 2617548809) (lf 2617548809)) (node (lf 101553310987325458780586000) (lf 765694402843820040) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1693419988264583272) (lf 774704901304713244))) (node (node (node (lf 1155205) (lf 1116987273641639980) (lf 1155205) (lf 1155205)) (node (lf 864788446912544912) (lf 134701583253512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321755) (lf 8559955859918876213260) (lf 6510321755) (lf 6510321755)) (lf 3211559)) (node (node (lf 14027202705) (lf 918839882200645690) (lf 14027202705) (lf 14027202705)) (node (lf 9445602264933595545776) (lf 1130514567479771162) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8781695141208057757862) (lf 828753600967917590) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440993)) (node (node (lf 4228112407) (lf 112163608428616) (lf 4228112407) (lf 4228112407)) (node (lf 99739700883462732043010058) (lf 138002669437008) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372022478413690945710) (lf 1044936279760633894) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 119856096297018)) (node (node (lf 90068884532267570048622602) (lf 8634112170965712289876) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107586627) (lf 747687700647411720) (lf 6107586627) (lf 6107586627)) (lf 2089211) (lf 1144000075715215388))) (node (node (node (lf 106507) (lf 5771837492) (lf 106507) (lf 106507)) (node (lf 12416508055) (lf 134705744510984) (lf 12416508055) (lf 12416508055)) (node (lf 17047486670) (lf 8560081960708442816524) (lf 17047486670) (lf 17047486670)) (lf 3309873)) (node (node (lf 5704491029) (lf 1053958868151468090) (lf 5704491029) (lf 5704491029)) (node (lf 13758963845) (lf 1103492970386636836) (lf 13758963845) (lf 13758963845)) (node (lf 136355080093896) (lf 7969732114849716273178) (lf 136355080093896) (lf 136355080093896)) (lf 3252619)) (node (node (lf 3422904355) (lf 126457259802696) (lf 3422904355) (lf 3422904355)) (node (lf 8634058124478159274122) (lf 1103509466014089296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056439) (lf 936849889374634032) (lf 2056439) (lf 2056439)) (lf 13422911560)) (node (node (lf 97318390292645) (lf 139646433263702) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916693) (lf 909818389160312840) (lf 14295916693) (lf 14295916693)) (lf 2089087) (lf 954848888681562140))) (node (node (node (lf 95118293049477) (lf 13422362676) (lf 95118293049477) (lf 95118293049477)) (node (lf 11585104749883086422042) (lf 1130512367516958732) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007331) (lf 6493992585651732906004) (lf 15504007331) (lf 15504007331)) (lf 3375425)) (node (node (lf 5972877333) (lf 139646433263674) (lf 5972877333) (lf 5972877333)) (node (lf 127007486189767) (lf 1130517866820010022) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023324234498218) (lf 828755800930730020) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3539325)) (node (node (lf 6778429477) (lf 981896875664425036) (lf 6778429477) (lf 6778429477)) (node (lf 7449747535) (lf 675621309442588680) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 7969885257028256448574) (lf 2007253) (lf 2007253)) (lf 1117012563415990362)) (node (node (lf 8707709976289488437388) (lf 1053965465221365856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120901719) (lf 1071953475719790600) (lf 8120901719) (lf 8120901719)) (lf 1157564758855778496) (lf 136349911810076))))))
set_option maxRecDepth 524288 in
private def p25251 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aec05d8ac315663a340cf8211018e2ac402080eb024606140c481d103d6077c0a98a6d156a39240548031037a01cc30bc6570d76185a561c21904812a7674a868291332ae451a889904ea03f40818a9d1586097c2d58ab3034e2b1244cc89914693a9e0b5821f039d226655c80fd153a097c15b87e59566068c55b47bb8fca226406f87ba8fcb037407187e49d4b118c22d4ea38b3e3a862e586e30dee1bd274fc6670c9b1b6c3264e9d876a119274dc5830b3d3a6637b86b69d2f040407f8a309d2b1b9c37246238c460242749cabb0c0a2aaa71ece311c792aa65548e918c0a2ae2353c6f70d4d3a3e2bd8247049d3a362b5855f04e13a2e1548ab88cff0a7c336c67f0cd93a262c585e69d0f091c1264ad380d217040e680291c1d2b3e0db82b71c7e2b3c53b81d715a53a162648d9c9c2b02d470a4e8381fa38fc5354e818b7e1704114838d0a7539fe38187011c0139f655a84ef157d39ee1158e7b04ca190c57b81a3149539e61148e789cf708a42df8e798b8239de1cc853a9ceb0e340524e738b7e170429d4e638192383a72ec57b048e398a0c3ce0f0052005c0c34e33812238cc3284acf959e39745394e7180da39be163835e9cdb056424e81929cd71b7c3204e6995462a2c07e8a409ccf02bc0558a2c9c3706740d18a38959f07640ea8ace8c87386c3214e278096024471380f89ccb02cc0484e63849a37b413e4e618e0619b272fc57b049a37fc2cf4e5d83a629ba72dc56b0abe190c1364e5995fa12745a84e578de218426d1c5550b96368c36e460d8c1a179a72ace4f16a538962aa8e250d89394e05c803d0109394637886509c9f0e5453c4e4d812201d4725c61b0dde183a1b5c38706d538861c1838516a1181e34980910c0e189270bc61f012137d636f868c963b01340278afa86d7019c2e185c106d52b5e099814894f3170c2df84608e4b00a40e7460580d2385a132cdf51c7a388412d8b0d163a2d146fa825b1c7a08942df829b04ca29e4554805315ae04ec302465f8cbe0dfc52b4605809602ac0ea829d041e018c3928e4b014a0de43024e4b8b8616fc04c814708b91c962e0806d0e4a13bc59e4ad79572383c00b802903062b5a58ec25b163937d612d8df48c531b7c3144e418b8216fc49e89390a3e24da713c6290dbe187a6fac225016a39040338e2700a62d142df829b014a0a741328e3f1bea07447248e4b163a2aa402583790716197e1048e470c0b024431182330c0a197a725caa902762ae2724c06100c62ad2723c0b3015e295a6fac1631be9385603381331c2939160bf880c9c87096c58646378dae18da720c25b15af2b5c71dcb1d0352292a713c5c102d6073a4eac17f13a9388e1558148968b388c5318e3b1c4e05240998a9b168a03f412e8aae9c7f04b47164e298de218d2711ce291c7a086c2df829b1c52388c71ec5cf0b9a170471cc1fb03fe01ac1108e389c7738a42e785cd0b8216fc0498097053608dc05a81fb03fe38e60b281ce9c6f0e4423046898dde1a2271ac6351c671bc430e4e318b7e38be10d82ad053538b62e18e2b80d2047a321c5bf05560a6a315c62b0dae190a714ce29168a0aa459b818515da067412d8b069c5316fc14d822504362c1c59b819d030a2bb2713c2ab1689389638186dc9c470aa45a24e218b820636035818c86d70dac1ad4e1f80da3702322c6050c89387632280910c0a188a70bc5c31c2d063611081ca830b061400c818c9c37170c2df8e198146118270bc0cf0241385601d80849c272d646ef8b5c9c230f84078430380aa0c0a306c7010c1a1bce37985ca9c1f170c706c0690241382e1ca84608bcb160c2f24303858a0e541814ded9bda19b20b6c16d02de15ca704c57d083613742d64e078afe1772702c44b08c9380e08681269c03160c6f84dff8dc6198e37b86629bfb028c22f4dfb8b2615f42fd82730b6137e66e2802e8cff183433f4df782ca37d601e81869be71a9c37b86bc9be316dc2f346658cca0a84304c6090d0537be3808ded8e0619826f5c24f1b8f172c6e386648b4315d42d046a98dce1aa2319c5bf0b1e17c2305c60b0c6537a635c86c30ce51ad638186b48d631c0c358463b8c76379e37386649bcb00a401584848d7f08840e343b58dca1b9c35f43af875e02641da4de38be616ba6f0c39508b136c61668db09bbf01b41c782cd06bd377606380ea86270c4c60e830f182916ce2fc85b286270c6460f83131825376e07580290311376604c84589baf16fc2fb8dd5850217726e9c09902950c6618c830d182d374602a83009b9f1a3c6e6c6d70c5512ae25084ab0ae5372e04e80a1005d37262e586c91b8f1b9c37c4dc582ce05a42b94dc380aa0e3c1804dc187220d7a6dfc0550b5a16441844dbd873202926ddc38b08b136e620e85b29b6f15f42c785b09b6b11ac1c583b29b6702ec15b82409b6301b41c7835688e311c42ee4daf8bfa17726d5c06d058e36aa6d6c46b071611726d5c369070e0d5a6d4c2850bb9369e14185dc9b4b110c2dd833b0a1610bc2e586b51b471c0c3794da18446072a6cfc16b038d36762ba859f0912366e37186c78dee1b1a6ccc5bb086a0e0c2f145e58b3e17943708d978e061c026cac5750b0e0ffc2d04d9381ae04726c8cd9113620fc44eb4d9187ee100c4cf4d8f878a0f1c017459d8aea1672190c2f50641) (q (ReplayFast.packedGroup 6 0x17862df85c11c3110b61ca839916b105862e185bf08c20f041068061027a0124048861d0de218d4328869d150602345158a2700a6187c36f868d0c361bbc350827701460e2c5ad83111542070476482fb07420b0c6d2415f8132028c11e408d84ee083409e80610b6a16fc2e0842d08560cf4277834103821d1c0df890906c2144c005815702c2057c0e885e10222048c0388da31446289401e808c944f2a0c28e82f107820834030813d0092024430e86f10d3a194431a82770ace157c2628a2716bb39644814a278a3a157c1788567098a09dc106813d00c216d42e0842d08560cf42778341038224040df851302b205840af849b144e368a541c5bf0b8239dc5418b5d07323866113853a9507170c2df8e19150539de73b8edd15c139de2df85c11dc208645418e7716b92a0e02983c1041a018409e80490122187c36f868d0c3a1bc4328861b0dde1a8413b85c30b7e170476a8eb91d4a12441b0833b06ce3aa43a381bf08c2074404c839901122a0a770c5bf0b823b745ae8edf8732214a76ec3c1041a018409e80490122187437886510c361bbc35082771daa170c2df8ea506760704230815907322c1a76ac5c30b7e1184769c38b07322d82752c5c30b7e0c44752839e87830f04767c5c30b7e38da1e0cecb1d9e0f0410a813d00c201242e185bf0122186c37786a11daa1c047698edb8e02170c2df8a7907162c541888e6e9dab0f0410a813d1da2042c76a8ed69c17382c5a84ed79dae3b662e185bf1c162bea76bc5c30b7e382c0d18b249dab085409e8a6f94de2b8657e81a3165129be03085c30b7e0ce45798e1900d617040e7816503522b2a19cc0490122187c36f868d0b8616fc24e8eb908c20e2c0d18b2c821701ac03080490122170410b86b703c2072c0e781d102a6042c7278b510c3a1bc4300861b0dde183c030804915ba29fc01a83388217018402480910c3a1bc4300861b0dde183c5378035033e2bf453882c1021529be30e86f10c02186c377860f00c201245708a6f058200c4085c10b00e53b4610a8061027a0124048861f0dbe1a342e185bf16262bbc7688ed39c162c42768c5c30b7e127475c8dad16290f0676583c09d9f393c71043c1963201ac1e08b0715da068c59b4aed963201ac1e08b07033e2bb2766c20704222bca765c5c30b7e0e642304ec98b7e1704486851f12093b1e2628ec1893a24020f0c21703c10ce676080730672042e085801086b707541ad8ec08c87190c57b4b3b968e0a6c1548b3a9d8b16fc761caf91d860a6a75ac06d0b8617041c380bf1d6a0d7a761c2a915ed2d3e5a28b4e9d8300c403b4ebf8132090275ec25b16793ae61bd804905823ae275dc0491d730c4417d4a77815e02a453b4aa18092054c007815905f62a8457e4eb7871a39ca75ac02101493ace1c9853a9d630e342df85c1044614ea757c19f15c13ab623783b28c4b18940484eab959e3aaa709c5c30b82384a755cb0f041e2d3a1adc36106b52a160dd8a8505213aa600c819a9d4f047c74dce7d158d3a2e2778344959f08345674e6f9d4a0e8a25cc5bf0b8212e219ec20d04ee00340078117067a0702710ce2116b20e045ae4e5d8c36024259cc25f1671392e5908207161d39267248213042a2be2724cb0704222d3a149c277052538ee2e185c11cdd38d62778b0e9c1f056413b81d103752bb658c86b715d936661b7835a964308341018b20897312e429f4acf842a2c62550c49103352a1e36b8678950b0a740e8823894db086c13446578d76195a35bc1650d6d22e602880c701f521ce0b281fa90cb014407d46938cfa1a4a0f0c0670b8207840e5485586621092429c21d0a752106725809090371874048480b84ee024471a81108e470adc13a470180d60f02372ca9d05491ade2e0806b03be073233fc2a904e119be07e8a908ca709dc0dd464b887e0ef42184609817618142b5855f1c622b0c13843bf80c606ea08fc1eb023e061e30280690b9e15ac2af85cd1c7e38f41df826a82f315d474d411f83d618140bc8187154201a42e1811f025603f45434187830e07aa301c22f0549179e304864a877f09c41e081fb01760adc561417983d601a42df85c102ee05e47078e3f005219fc45c817b10a90a36145829e82f306b42f385751d361b943738683035205dc0f5860500d217043298e0f1c7e00a433f8ad302f205ec1528873159e0adc585417983d601a40bb8e3f1c1e00a433f85c3035a179c2ba8e9b0dc21c0c38086e30dee1adc3378583006a01242da85c110162104391881502f2091c13e827f051e0a340de8059077d179e0d4817703d6181403485b50b7e17047078e3f0052194c2f3817b0cfe215440a88530c0609cc40d467f8b9e17342e081ff03fa085c0e745e78b6a16fc2e088b9116e21941398873054a0a2c2f346538ad6157c1358e311c75180e145867e8783170475343bf8ca6194436f86f10c0618740488d99077e0f04008467f848e397413e81a90cfd226637b866e8bcf1a0434286f70d0e19bc385827d0a8e179a0f5ca3503d62adc0d48ab111322a1402081a31566058c0c441eb946a07ac74581eb0ad6157c5368ac5856e09aa536c1eb0ad6157c53682b704d12ad62d5827494db097c55c46a58176090230cc6a50cfa18620f5ca6d03d50c0602a8389058a0c02536c5bf04360a6a0f5c899150a) (ReplayFast.packedGroup 6 0x126c1c5855f0ace0bc426285c315fe29bc5b0449b82c2126c25cc13d143d126e25c849b02162c841d1808d00c201242e180910c3a1bc431a865103462be413b873f022e04540058123037607440ea81d314e2394c56544b98746126c758885289370e8c0b0849a8747042c541816182c20df41bf837b1d96384a161c1a30c8505860b0810b1d960b0c1328ed6858729e47658161011a0e8c38084b90b8617045a78b47161e377c16144b98e02058436b43a39d96058404683950ace157c1d18b5887830e642f043a3898a0f0213cc277119d058653c810b011a170c2e081610e020e641328279027a2d3c587839105872d2427789f684f3023408581610e020e641328eab0622018402485c30b6a16fc2e080910c36187c37786df0d421a3425c88cf04ee09e45a78a2913f627dc1d183a109da13ac28f84491d760bf42c582c31b45233e04686798b8623c225cc5c30b7e170458c89fb13ee147c75c839116250586178808d0ace157c1cc84c502c204f45a783c18b8616fc2e089fb13ee147c4fa416182160e640b08061009224020b0ce4911a22d12085c10b043219e41bc83c102c239cc7278a7282c30f041bc821905e20e0425c8eb502c2388225cc4b916b50f061bc837d06fe0dec70983c109722d4233cc679144e04f44674a2794fe19e45138a7894ff170c2df846114fe042c33c8701011a01840248399168a0e2c1c88b1516b6083c0488a2b11de187253fca7902161c04030804907323aac048861d0de21a7433c810b011a018453f838b07223b4c5158b5a8cf329e4718867894570b0474546798cf228ac1ca8b469457042c38086790daf02342e186d704ee23c236bc395162119e60858679027a04ec59c8aaa8cf3042c38083991d560234030804901221874378869d0cf22d3c1c88b49058228aa33cc10b0e020e6475580610092024431086d70cf2187437886510c6a026410c808d14fe09dc08b800b150929fe30d86ef0d423b6a085ce3102151dee2e185c100d638d43bd4a738b8638846d58b528217042c53c808d0b86159c2af838b072a0e647698a2715fe1314537c49d13e9042e0858a2386f229e2085c10b15f2170c2df8461011a01841ca839907222d1c5a78b49093a0b0475c8a2b0d1623be378869c8217042c1bc837d06fe0dec0b08e128217170c2df810b08c10cf603582170149042e09e808d00c201241ca839907223924048861b0c3a1bbc37886a10d3a0cf457d8afd160e0b040858ea4867b018409e804901221874378869d0ca218d42af83990ace0e542628391014202344778b5114460cf419f48ef80c204f402480910c3a1bc431a808d0b8629bc13b811711de0304062849d01f62aba537c061027a0124048861f0dbe1a345768ed1093a1adc75c8eae94573a2c19f8b0f06ce078453d4a238422026404e806106c20d9c53f81e1007e2c447078088867b04f4030833d1622067c35b8adc82173a2c1b38aef03c229c2046c08d021602bc0588a1f1c622a0a085c5c30b7e042c2304a1f8b8616fc6d68b4a919f170c2df8dad1c622d2a320c5c30b8210ae036835e821702341ca839902162d1c2158b2504ca068c57d442b8b7e028c04683951676042e04683990716042c5a5842b165a099424dc1a315fd10ae2df80a3011a0e2c0858b4b05360aa459f410b811a0e645a7839106f2018402485b50b7e1704188810b041e19044678265169228a421584ef120a287c08780910c36187c37786df0d421a341d08eb906ca126c30648cf873219040468b4f0216083c1c8837900c201242e08ae109de233c048810f1209190604683910c82288c75e8b48944728ac0468399169e042c2e08a2294570de4030808d07322d3c085820f0092043c480c091119f186c37786a10622170c2df8e6e8c8302340858391014616fc32088cf16920a6c1548b3c919f0e642af83950ace13140468b4f014616fc2e084ef120212747614641811a0e645a7810b041e0de405180610092043c048861f0dbe19047368ec482170e64046810b119e1c041328b0e919f0e64085808d169e0e441ca83790ace157c26288cf1456043c76489029457234453748d583462bf2468c20904262bca467cb0b10a7068c577410b811a042c3808e43161d042e0468399169e0e441ca838b0ace157c262810b16ba214c46781e11c622c3a467c08d1c6229ea429c5cd00de0d9c1bb85bf0b82234446a851f119d042e0468379014601842df810f021a214c351810b03c22c3c14d82a91619042e0468399169e0e441bc8a73021629c2429c08d07322d3c1c8837916262bf4085c21302151a8e018836700ea184437886a31d4902362e185bf011a02c44298dad1ca9289e1c5839516a5214e04680a901622a8403380af150628ac13b80a70b8617045138e0b1b32214a705c05304320292513c391144d2a862e185bf1b5a2a02429c5c30b7e05846d68b5b16c213bc4294a838b8616fc6d68b2c9457170c2df8dad1502078458a4a27811a02c405480af0b820e2c7698b5b165a2a040f08b15144b09dc511c4ef1209214e17885670abe17047638afe811b170c2df8e37011912e60368e3a811b170c2df808d06f211821e0c227097105862df85c110a502361e0820d027a018402485c30b7e024430e86f10c6a194434e8161144602347054a2382c2170c2df842d08c1))) (q (ReplayFast.packedGroup 6 0x1bd42e5469f8df6172a300c6f90b95155636e855480231804008429184ee04f410682908d3b15ec743464b8b76192a346c5b71d1119ee2c88e088cf301ac35f466f8afa378a32fc4691bc116ce2be85b28cb702f46da435780da0d5a044c06701110d66036835886bb01b41ae44ff8b8213fa0cdc0530335073e03581ce838f01ac0e341c980d607220e5c06b039519460358d9e839b01ac0e645f18b7e17c22d6c57d0b590f8e2bf83e28a071704281443d8b8610f2043c067010d021603380848a03170428045058b82141227ec5c109f916be2be85ae8b6315f42d8464380d2364a08ec0690239046e034811a860b0154182430780aa0c1a31ac2cd1b8518860068a5c8c3f003452b461d801a294230dc00d147918460068a328c13003453046058bea17722f0cb91024a2de22dac481005d13b633384eb8db6196a25cc0b500ce021c04281490972146414081f6897302d40338087010a052c0a4851903e236ba24dc46b1b7510b6234814a878311a40a6430980aa0c221d1c46908bd0dae35d867a86bf19f434f41e180be02ac0ec803900e502461af8091001a294c52680651c5a04ac0918e3f0c0a00342e185bf148a28cc7338a2d1462081c025813f006e0dac03986110de218740f08dad14ad0dae00681d103aa2b4c520435f812218142b5855f04d60adc3044343816e0902147c02b05d9048603481ba822b0034525409182420454048870107820034529828f14c50ce600682b714950bc604c8460858738cc0e0410b80d63682048c121022a0034529800d147a018409e810b1d9a3b2c2e185bf1b5a0ce413c82c304ca0bc402683830b8616fc6d68e470122187c36f868d068602d400685c30b7e36b452b804d0706393c52881510582127417d8469061a29721a1c00d14ae16fc2e68a2d06ee0d9c469828b132d0b0e76582c28673170c2df8dad027a018414e827905860994178c06b001a170451e804d0cbe07440e681651c350b0e13c828f801a17045128a4084f300345314265801a29120f5c621012107861bd8e648217042c090c00d1469042e0858115801a2932085c061022a042c2e0806b042e073c00f81cb03a2078435b813d03d60994006812114a5099605f8389014904860068a63070628f4026812083d7042c2e0806b042e073c00f86b703c2072c0e8811500c204f47108b1d001a294c09081bb817e05861c580a48243003451e8a57147228b4108803906ce02b408fc84100ed042e0858115023e3a6c0f5411f801a159c2af85c1147a29345298a6304ee13bc72784c51d822942085c00d148103ee052802301f5023610e8240801b0234006810b03760584132410b801a01b42e185c104f20484015835f01460a3a006c10b023e398c046825b0cde023412d800d155106ee718808c823f0234085825b001a2ae2085c00d023e06ec0468279051e088411482c3168a042c27788d4851f181472d808c84f306ec00687e483770234006856b0abe16fc10d829b05523a44136408d801a02347498abb0b8601a409080c901fa2a4a0b0c3930bc102367678ecb011a0e8c03486050b86048401480c904f229e2046cecb011a0a3c380836b085a0dac2e180690242032430282f11c420d0c2e185bf08c20194006811f0c0a06ec2e1806902420324716812302c21a8c74141bb83762aba161cb29161613bc59b428f9d96023472482c3051d09e62e080a3039e09e2147c2f10abe159c2628e21001a16fc5638abf1566127419c8903051e286a19cc065001a2adc0578338885b38fc53b410b8b8601a409080c90c0a2a2c07e8aa2811b003408f85c30b8204540858abb169e01a4090802b011a13bc6e08b48811b042c0468217161d0e8e0068e4f1579042e0858a7886d70034753410b821605821adc0631c4d0586051809d001a047c2e185c107163b4c1c88ac116b604842778029039e2c52085c16101460274006811f085a393c1c8810b09de2d4213cc00d023e39a413c84ef068509e655780fd1535058605180a1013a0454006811f0b8617040b08605024200a406481cf159e0b0c0cd8491072209e4058837901160d0e55680fd15290b0e3028e8c84f304fc5578aad037713bc5514161801a047c56381610e0206ea0b0c00d158e047c559816103770e4473e4161801a1adc0cf8ab0822b17042df8ede811b00342e185c115762c3c034808c821700342e185c1157a2c44046c7250241022e02480650c0e3ae2006c0591446042c1d1800d01160994161408b8b7e39e4006c3a302c2042c04680610092170c2e084b909361c0472580910c3a1bc431a86510d3a04540dd827909d62d2c5a78b471bbe2d243bd84ef1d160d0c006800f06c2044c0de812303a2075453d80b9011509e60dd811502c212e403080490746042c24d87011c96024430e86f10d3a186c377860f011a170c2e0827916962d3c5158b4900da0dac1c3835b14f509e613c81ba89d709dc33c41bb94f2126c380816107162c5208ac1610972018402483a30216126c3808e4b0122187437886510c6a16fc2e0822709d604545a5838d0a7e12a40d78b4c822b089c0b0808d00c2170c13b873f022e045400580c3024606ec0e881d503a63adc54b8a8115ca17840208099010913ae11387010b7e170458a838d0a7e12a40d78b168937126c76c81a30745126e53c808d02c2) (q (ReplayFast.packedGroup 6 0x36fa21ac5db05121ddc3ba84550bde0294338847b149613fc19b81b704f619cc35c8435021a29dc3f6467193ca36944bc83ad1b8209f433986b9086210d422283370fda01ee03d83768b03161c2a185450b02151c2c289e30eee1dd42fa85750be2115428e85330a4e029447389e51b4a25e46ea8519107a37043384dd5875a27942148dc10ce220f403e8dc39ce20dda6e0c10d1b7f050c3f64dbb90ca09c26dccdb901ba038c3f14db98f6e037c44a4c839906321c1f28c6881f7014407d4db780a6066c01280a4930f1b8c363848688f311dc23c89869b6b17f46ea448d8b26138c2d6425184a20f542a78553091a2d4c12742518d561abc35d866b04a136be23b84869b4715142a38b3c9b4310fc2174d9f850a146404181fa851f005c147490180da01ac4804d998af62d426c9cd271a7213bc6a04cdb8bf616ba66bc027002a0baa658c44f01be2cfa62ac1d918a932a60be848e98f3082c34d4b4580ce008c00a8069166e2d1235bc6b708c92de60368067004e005428a8b7898eb036c1eb4c6d8d5a0f425c8c6e30cc63a3a5bcc37707520baa5b0c24f16bb19ac37685a096b7019c0358b1903e92d662448b538d76199a5a8cdc70d392d3e3718b4d8cc61a725a5c47709112d260338023002a01a45a24b4787760f4a5a2c0f102712cde0368069166d2cfe1dc83f307a52cf61e98b3b849e2ce633586ae966f0f0c21e4b2d893e15ca594c28100ce00540358025164b06240fe46718a1a06e413f84f30d7e19c2590c69f0d76121a58ec1fb0136024c1204b19802a00940c44b178b7a1a8a587c5bd161d2c561238dea9627026c049823c950b2a143004b11843e05ac0cd4b0f8a1a06e43798e6104f52c360b881730ae52c2e0b1819a960f127417e4aff835e34fa57ec5890bd12bee1b685dc95f30adc11d4af381760292577c38907612bb610b81df15cb05940e34ae1818a04ec025881b1c2e389c0088e6b05ee064a4afc4d512bd2b7626784c912b52b5e73f86e095a7366c2cf4acf88ee1232565c04511a92b1e1688ac701fa040c66d84ef19892b1e563810118da13bc63c4ac7992613bc6584ac1987a04046134abf8a0a14541ab4abd817a02d461d4abb86ce01d21dfc1d5077d185e02080f0877f01cc30b83be8d6f1b0435b4ab980d608840524ab78a2a13fa559c04503112ac6022802e955f11f42cc857284870e1424982fa816f07bc05b80888477090c04b823a955b379c3414aab9176135c4564aa988ea1222551c3b907da0f4a550c68d0e1311943608708953717ec2ee40f38192046a077c0f3002e03ba368c41915250bbe36186d084a309442a8848c85cb0b9400d82ee952f1ab435b4a95887e1192549c3c307c52a2e35386c7090e153c1e84a858d520f4a541c5830b412a06110829a94ff100c1e84a7b953a0a8253bc143014929ce1f88a6094e30a241504a6f9d421672531c24704fd298675085a094bb019c05a80a494af0b141938dd094a700fc0434a5180820622513c0bd144d293672b868a82c302f40b04a4b88f613f2321c4390c852916064812b023528f605d8a3d15ad290615681508b6b120c2da44b588521162258c4b1096a15ca51ece15026600ec0f780f30afe0ad2168c2d101fa040c66b42d198ea040465442cf85a20b3c2b9480b80c6083440542c380c6083413b82c2856b0af415a85dc947302ec1568238946b02fc1204a3388d60542518c02901d50ac615885dc945b14542814a2b80a20292514c2ad04361a92513c46b029d289613b813d0221288e154821b0481287e29e853b120311ec28148d585960baa468c3950611233e1628853872a3742420c24704f51f9634e8ded04f51dee01681888e7f0e246e847258d020a7a381c0b502911bfe0f981f10bb91bf61628dd08df700b417446f9858a0c2237bcdc5031511c61cb830683f311c40a841f583f2176c0fa46f5858a0ca417546f1807a02d40f8813701091bbe28a85dc8dcf0b1417546df8a2e07ea36ec5cb0d0a0a82165c2cb059215ca36dc03d03e60dd404446778be636da25cc03b026612e2137ce510ced099e133856504dd047e02f811e8c1b16dc306408b8702022a329c0630ca51b660328a2a8daf013c73645e58b6e1792369c57d1b7d0c4e26383128d9701046ed431986360c62364c57d1b7113ce2dc84f289e316e427844358b7610d2219c5bb086510be2dd842e891715dc245448d8aee1232088c061022101de02f8076837b018c0de411380c2044a08bc061022d0bee02782fa80e7017c039434180ca0d0217cc04f05f10bf602782fc832701340c940f9809603e219fc065067d01d602f807484a315ec128424f8af6093a129c57b04a50f562bc83d487b315e41ec43d78af20f5a1e9c57907a509362bd824c8383018c0e0434580ca0d122cfc5750b3d178e2db85e284f716f413d44318b7610c213fc5bd04fd09f62de827c8b4715d42d143d18af20f422f4c5b70bd106fe03181be891f15dc24744878aee121a244c57709111b0e37386c88d471bdc351469b8dde3972343c6ef0d351a1634386848ceb1a1c33a466b8d0e19aa327c6870c9d1b0636186c08d731b0c35c46ad8d861ab234cc6c30d3118f6361863c8d7f1b6c36946978db61a5a35dc6db0d95155638185548cfb19f436c40118de200422e5c6ff0b951ade37e85ca8d47) (ReplayFast.packedGroup 6 0x82c0ac8ae08f0700e43b3878301fa03fc60447838ece07240288ba3062a333a3b3c30b012a11a40a88e43084d1d3e2348e3e8d330da41d841c99a5e1a6402a81c90616028404a874f1aea0c747568d708e9f34bc23481c900aa0c2c0288d2f182635c426383eb00a6393c3b387831b0e1d3c14482668e9f01546ae8d6f055a1d3c1518a9d0b45361e34c80550392014c0d18d369b0b11ac5f64d2f80721a6407e805500a2040c66a41c98d3234bc6e081c89a5f0adc6f04cd3826e1772655c28b16f507260e480551c6e31960cf8d088eaf03fc5d34699807201540288ba70d3203fc60a469988d21d5a191c59d0d320c8a3abc05506161d5c72c8c14982711bc5f64c118dd2168a15ccb85093a2e62158c2b905612bee3358252949f2e2c64c831119351e1e2c385a08ef3167c6ff824e89870c44655423f862235e20aec31b1ae1047e18a8311062e363201cc09f02ba130c7088039023e0c4418a8afb047e36cc6bc423f86161e1c236800d013e025400e8013149e17747368779047d2bee2618e110072047c57d8e8702b92dde5a9848e95f70c2c3c3846d15f600341858a4f0bb92bee18a831100a6352c0d18d6a823f05742618e11007211b402a80511cfe047c18d810119a5047e6978055001a0c2c04f8051008e0084009801f1ae633546c38b550162294468d8e87006a17746d982e91aca0d8457d851906ea08146c28c6506f6047a527c0a1012a398a0e4c22b034638da01cce11098605741858055003e29e473f8e83039234bc5288bc9007217f46f0871d833a2fd201cc055003e29445e48051174e293c609809f008e00840098e870bba36cc1748bf506c22bec1ba8519016608146088b7706f600e408fc1d90e3a047a0e4ce83013e014c00f81c917c629445e78db31d111c7607b871c9d1306745fd41c99d0629e41858051061a2eac1f2846d03912dee56b81788393295404f80210026007c74385dd1b660ba45fc83750a32145438e81c916f53a1e00e8013026a03aa741c055180630241868c069cff11ac2614e778b1e16b253cc0a114f139b600e8013050a03aa731c37107612d1e2208b469c2338440ae4b5d96ba3a3a708c01d00263842261c4c30f01396e2a3824e9a5f01540298d451a5e350a6c4cd8906360c746c54d899b0e0c7c6c4415d82ba015402d8b8e990b0c2c5f6415d82ba0c2c72d8bed0622398c6e08c849cc7014c0cf8c8c9cb7057418a831108d611a4655415d8616396c7278757084e2e520adc15d02b6155272dc46908d62e541868b928987118c2614779850603aa261ce4f0ef2393c3b384c30616028404a83b3084e30726f6c4770a12122234cc6990dd5130e72d84c2994723bc31f44c399460c5426187670616028404a8053003e0ecc6a58a51033e347a651ce4f0ef21d9c18580a1012a01541d98d868f37109c6c544c38ece0c2c05080951cc6130c18b83b319591e5e331825289871d9c18580a1012a01543cb44bf8986158425f47978766328a3c3c021002615fc17547678ece01543c38c030636396c6b947879cee0c7418d8767061639b4727809500aa37b40a8842705762d542ee87870042004c17447878a0e1e5c3cd878708ee261c2d14e7d8b06178a73cc34f09f939de7278e770ef310341fa87789cef01543b38e5b18291d9e3b38e639c9e0c2c27347679c9e1e6c187830d0b461bac36086e30d8e0e743b383111cda02546058e770f0e11940a885c90576121c73184770f2d39de187830d062230841858e4f083d39ce1458e009cdf158c2b882709cdb02842df85c308b939a63718e678cc60932732c17f0d392e465c885a29cc715fc15985dc9cbb1b1c0c08511091d396e1858e599c9e109a72ac02100260baa729c6651d1d393e7218e3e9c970ee41ea86a70d7a111c23247978a2a1e5a337c58f0cdd32a62888ca89c87390c72485ab164a38b2526ca4d00e939262c9827319b5391e1dc83d09c8737ec71fc09502a138ee5e18101196d32ce1f28cb29c6f01540298bdd19e333c40d48d2a9a5f0154029830d06362f7267ac05317c233d40d48d2e9c6b06740cf8bfa9c672d4c1264e2d8142117a710cb8301fe2e6a70cc1a3020631fa709cba101fe2e223b9c05300a21dcc5ce810318d51dce029810101fe2e123adc05300a22efc0808cb28eaf1d6c3b9840f0ead1d6e1fc83fd0eb5383e1f287749c13064c31580f89bdb02540a88283029537a6342870a9bc7198c1274de1813e0254120472182f605fc3904ddb96723a3a6eac1a3033e34126e0c013003e06225f6c0a1012a0eca592c05300a20a54133465781c62a8a31cc5d91649185604c8150877f0b1c1ab41118b2e17c2001c4391c19000613b81d500060444000800b077d000e31c86370cae1854329800300e507260e881d503922fb21dfc203077d36fe09d80c501f1369616a8572961f032c3f6c01901d51dde04a8093058e010c01746b98416064a339c04305d20bb41f083348ce304fc07c458194f6168a21ac587086a114c4e844358b0a161c4f185f50b7e151c2a285410aea1604144829911ce10d422a85ef0ce211ec33986b90a0e172c37986750d6a09ec21781b7066e141235cc47b0a8e151452584ff066e06dc2178de904f519ce221844112f2267c28a8e068ce31ddc3ba80a511ce27943388da512f2146441e8b0f088a)))) (q (q (ReplayFast.packedGroup 6 0x2122279c47709e53d6e22388369e97111c7a54f59888e10fc4d24f5783023d567198b4a9ea716ec2dc89f69ea32ab41274edb8cc618c21d5c3990c650e961d283aa9b5f0f5c76d8dae96b309342638b589df315dc77c4b3b81c62cea7a7c5950be13d3605e81509cff15d473f4f099e12172a35ac6b508613d067a0843c9e9710fc4d44f49805200b41e64f0781c63c1a7a3c09908bd3c461c883589e1f11344c24e8d807e04e26f7c44912dd29ce2058f0e9347161c539496b9e2225ac224843f12d125ae4b58443134527c6223844113e1250e117829e9257111c220892a87df0fbc746841117da26821f7c9431bde0fba4d5c43f1355250e4cc89b307f6250a1f7c95707de27627a2c86504cd3d0e2ba86a29e830e4422f4e778aea39da79fc39908b13cf6049815092930ffc20989489e7700e43ae4f3980d2019c09c4deb8af637aa79bc139016a054279ac5d30be12146428850b0a1a20aa799c39d129d392e0bd824c87db0fb472549a7888e10fc4d34f318b2a34ba428c9930a262142797c2c706b93cb6509851110a136766ce86e30aa2399a795c5471c653ca65a98aa89e4f112421f897e9e4b166423f85729e47016c0834a618aea29824c1c983088627aa4e9c5830b0e274a537c57514dd3c866cd859c9e3f2a4c1638f1d80860ba278dcf0b159d3c665ac82528feb1fd4224844b0fb11fd64c184510fe91ed678c888908a21ed278cc44908961eb2569c50915a636ba78bc22b054931b628886a28d9b31b43664f1581c60f4a4f6c441088e27b2341c6c30d053c4e02282ea914b110422388a49e231104226844712f93c3e0718ed4810b02d40424f0d8aae156425d4e8588ea16147424f0b96a6094a784c6850c053c1e59d8e0e9b4b0b4c6d24afb95f6172a782c4031e07039476a4f01807a021a76acda31da937fe6ff859c9dff05fc5544efd8cd219ac35685cb0a960f5a741ce8307ad3bee60f81f69df316e423b85091b9337242444ef78b22131277ac06d1b1e0f8c16380e7005d3bce26a887e9de301b4163802e9ddf1044776c41312a50ed623283b50b393bae1408a9a9dd30324075476180721d8239bc5750af61cda736c5871cd93b9e014802b039e028c2154a638212298a772c02b003603c276fc40314fe168a1d5c3ab014900860108ede9dc715f42fc85dc8dcb1b942d04ee181b6042409c4edf814210aa53fc6e30d4e29fa76ec5bd162b15ec58a4edb8d5a1b3276cce8f1bfe05e2757c39304463aba76bc59509893abe0e7802d08551c1e75787069bdf101c4aa45e99bde17a276ac5a11da71b8c743c6630d4e3a1a768c55307a53b3e05e83b29cd339a42d1495d8b6e257272dc6a30c021b8c6f38e5b0b3d2a5e54b83d69413147c5044ecd8a3e22ca18cc7970dc5047e08f83189d972ab41524b7b89aa2dea764c01b03113b1e2ab85dc9d8b007c04f81ce9d8708dc0ff4a9b8afa2a6a760c3b50b452b5e56b85a09d7b0a2c4734ebb8b0e228a75bc4c5097a13746e84eb5813e00ba758c66b049d3abe74a81789d571ffc07289c692bb1a8c371817888031004201895c9d53085c1204ea78dc61672752c3d91d432ce41294e9b82d6087c0e74e93812e073c748c02902353a36200840307da2532745c16503113a26459851f11793a1e1e98e838aa6093a73fc5b70b06298273bcea10b4539b61fb8a609cc722b428488b48003081c000480b827a202a161c13d0585072626481c88c73175c31c4293841a0a4a045c0b10115290605d8a408caf111c32b4e598a1236ba583c385160d257e264895e95df02fc5774e5584362bca219c43f0865194e10686528db30e0436c46d7841e1b5a2f2c5750bc9393610e8db2959f14245674e43819e2192551c44715451b262fc86c89b1b17dc6c64c858946321271bc5f31ced18ce2f986328ca3087c3284e1187322fde11180a497972fdc5e581a31a152fde0ce819f17ed383e0718b3e9c0710642d84d8d852a04426c4c4cd02fa14445544d87899a05f42888d8583662aa43638648983f00a400b8188957f2afc27f4a3d8ae209b225cca3d09711ae60ac86b8862711041894add95ba284c287899295bb142c284898a8627113c22687d4823f047c1894319823e307c18c8c20823f047c6c4495992ba2b744ac400381ae000a6b7c4451c0534be2b982cb19e311fc0174c6599e2068c632445d872210ec22e47a58a2a12041a684fc8a6f14dc3cf817f0f4914de0bd817d0f6d14d629a80a30a6d32162b085590ace15b40b68c138432066a5fec03f01092fb61f983f907fe26ca4c3c14b1b6a05223b3c50f090d07262c28475130e167a01cc0510616072401c876717fa0c541888cd917da01443b3803903922ff418a831108d633625fec051175a0c345d5846b19092b860ce8b9a953b11041dd83d080731d9c01c478388d2109a236cbe517fa06745e8412f88ce12d202fc3cd0ae500e601c80fd00be383c0e4405f80721e0c06d809500be0544155830b00a60144097405f861600e406d878300a6014402f82ab025f395473783e280bf0c2c0e480390f06361460e837d00a62f8c04f8095008e00840098149024604bc2368db317f60ba410280b306c20dd43ba8b7d01ee017c01b8e4c88db2964310846d0bb904be1be805317c6027c00f8137025e0a145be8bbd038e017c01b80ad17de) (q (ReplayFast.packedGroup 6 0xdcc5294401937610045014953880e40424a2c95308022512808c40d13591b9e2bf86e69f87156c04e8fc308b1403e0bf8f8ca01b33e46c6500b88f6402629384fea00f15fc6d4500585a610dc215500384da3ea4432500181e610f27ffc1810ec13ff65458ea69ff715cc13184c49ff3149c25d4d19979a0c5468c46fb80321bea7a8c17f0ec134ce2938d8c99f30e647a8446d88da33e40d1819f1a1d33e667c81a91a652e9e024804b009e2e9a7fbc5c30bb9190632082c701213fd62c18ad29f33158c7cc4ff3873214e27f5c223039d3fa62fc84190b593af64938ebd13d13f9e2688fe6915f05ec0be88ae89a3134426b8a109fcf28542668a189fc7136450a4ed5833609840b64e4f804e0ba2716cf9101d532b66e28a50994f32b41888ca6877f0e441df4d9d808603aa678c59b09cd2d4620c8dfa8f03005c3c0478b901a3a3c40b478180560ba21c7c2850a2e3b8a166c38f059a0c223bac34f08791dbe0718de28ec31d842a18cf08ec336742cf46bf889e3b5233ec04503150b562b6843d05aa3c4232cc5c10a2a2a6a306c57508a22572279c4770d761afc27984888a47011477845218bf210742d6436587e23f6c5414363856a052217cc12d0236007452e41bf8a3208ea002c0b309de083c1bd8061000a206c1af867d1ca20d042908523037e0d8c1b2858904ee1832002c6590c4a00140de42af87020b0417c42a7855e0a9c2ee47419fd61a02388c7110ee91cf67478b3915451c4671f80a108b238b43a08e4f0e661e047f187610e96365437186a70cae1c4439e47618e6e1e047fa876f0ec21e2c3b8476f8f020fe46ca8ff30dc6036c071866315261a740bf876e8e831ccc72784231c5a3f8c3c08b510e2315fc2fb8a7900a6014414a874b04e236542c382450dc62d84363871105061774283874109ae3f660bf848e96a3393c21184270f023f6439b878b8b7a0b743b5878b089205fc2878b509fb338b414a8d8d048e15fc2fb878114f236542c38b610dc60cc43318fd90d3a3fa414185dd1fce1c827fac44716753fce2c38b5c9fe337a47d84fef88921a8a7f6c33709f93fae44c8fe49fd305fc389464b821a192a7f3c0a1013e145c29c4fe5848e09f25b0c41116c13f8e2cb8e2c9fc3014c0288fdf8ade158413645558b7a091c2aa44f389e605dc0db81f69fbb11347234fdb8dc61a9c7234fd980aa014c02885991f8215bc1384fd78b3213127eacb0d039d0a4e09e829289e3142427844f38a1213ca757c4f91d5d2bbe1958aee99ff16dc67f4e19833e38627e9cecb1d1d31b62bb8c6c9fa308dc11a80a49f9f110c3004b3b9c1e091c59d4fcd8a0e18027e5c0dd1d1d3f262ca85330be13f1e0728e8e9ceb02f473a4d6f9ade18ee31d8e8e9f8b091c5b0c0dd16c13d4610e8af29d870a5c0524ccf9ea23ec264ecc9d181203f46674d6180f23b0a68acd611a2a067469e4fc380d201b421e4665848e0a2c33240ab8ac6159406c40018156000275ac09b1d6938c67188090896f12dc2b94fc18b3213027dfc3c3078e38327dec09702a13ebe6908c21033e35322f4c28b0bd21a720eec1b903b939ee73d82649aa7091c7de4d5184ea35d2680c17b1f5d33fe2de85b9121123ce2dd85bd11e531566a88c5519fd315e6268d5318ba075c6864c4d989a074c0ec8c56989b31340ea8d009f7b0a2c13e4fbb8126026c11c4d69842e087427f4d499a92306c0d18d6890d308840e7480f90d2203a7dcc4ef0379190632080909f6f0b4c1ab4fb590ca09b2332c66504993ece112819a9f630a2c1504faf92862ab434e4fad87960464668cf11087932866688ca09f0316647cb85729bab3e045e28dd519dd252620889489f5705ec34e4fa984da3e9e0698572916f025c14d486990d206e445b4fa5861e0c746014f9784923e927c4c053013e3e227c0cf811f2d3e96125802e9f47089c0cd4fa1823210f27c0c1a9033a2f62490cf811241358e6058d63034634fa7cfcd8f005e039c1f14f9d81060dda7ccc57104d133467cc8cd09f370a2c13d4f9981fa303a7cbcd291baa2fc27cac04301e13e4e2c98f8e9f23032c066857287db038c1f64f8f849609a27c3cf871a52069c5f84f8d969e05e27c5c15905853e26028829b04cd3e1e0d281af17b13e16446839d10fd1c1e3838e7c9253145c2e08db4924324a44904f8188163e021fdc8a107f621fa78cc1811e313e0e1f889d09063102c4184f8187fe245a1a3c34706ed26764e383f313cd24a61f98928868f39c41a38e1e9043102c410483187fe2672410c3ff133d207e40f840707e2208240fc83107f6207a5bbcb7704993dfe2c18f7d8b0e27a27bdc8651ef309d41334f7789ce12ea7bac45514ed13c623b84f08997132c50c4f7388861b72491c3bb0772248a7b8c05b179d1bce42b818111751ad635a86f29edf16442fc841d1edb13742d64f2b875a0e9c0524e6d8aea39b2678cf2b091111f623e8cf09ed7154c2184ad78b062b5a7b4c44711353d9e1fb84031061366e343860e98231aec6084b4b8b46366c5a54f658d6a19827b1c14101492d665ac8e36959f11dc2dc8577077215543628ace9ec31a9c59f4f5f93de11044d84f5d87561162504ca09141d1c263848df0902305fc4084ed1830208bc0ee46a9880a038c3008deb0d523b42664c0fd19913cb6796850d0a12) (ReplayFast.packedGroup 6 0x260048bc1186900261068399041a2f6c61680d301a229ac5338009094a30fc0d38b68801307ac31b820d0716033c614813d17b630b406980d1018200ac01482cd068a30e432a81cf1c3e30bc2148008868b00ac1068901186e0e2c0678c2900c2080409e8bdb185a013406880d3059a18941af81eb150e00a41608345039e14fc61785df05250d160268a6b14ce13a41a28429189215cc27b84b0989317b42304655809a13a427c84b19f1630ba166ca6b14ce240461b8655070230e20f5c20d0716033c614813d17b630b4026806101a603441008a6b14ce07ac624837d06f630dc61c84b1059931265ed8c2d0046007461d81bb15db2f1c618473f89f2073a32ac5390a7a13d42f685728717007401180a719da02941c68c3a841b0074011820d0707029c67680a5071630ea106cc41041a084c01588d1186e2f6c616849d009a033c6148061040204f431186450d72064c6178155178e30ac5768c3084270e141c18c48841b166462080cf185204f45ed8c2d009a018406980d104020304015802914d6299c2b9847b039e30bc0ac8277041a07042778c39042607ac31b81170852387a109c02b003a008c1bc837f070a0d6461d8c37074a1cfa106c0610402030432a8e510c6e206c08b8385070610a461b8ddf187108066b18c41041a084c5358a67049608042938529096e0f2c2304201842608046d4c0290335358e10a8c3517aa084a540c0f91b9e0aba106c213040200a40e78c2f041a002a25bc4b3096d084e61682051862008c1008d63042230d400e80a5041630bc1098c41005219e411b85ef1501358e61682131a170e646204c1987963e0257cc21d1b7907e661a813f184e04f460c41e996d202fc5358a67185a067c6198c2b15f20adc0f681e903f1341e1078fb899fb124467e8c2d043209042708273186533f624e8c411c9a30ca677c6450d7133b60588b6899cf02bc5b44cdd86663ab20efc1df04792afe21b8abf2009002e5ea8c34801309dc08b4007827e012c0038e171c4e39ac0058192800f001c0048e088c57080410c8c2d02b2064c3158dbe999f03447d34c4998720b3461b4c4780c6083470b4c439866097c6164ab185962ac260cce4318512fce1888b6897b7097c6194bd584b630ca5e3c1a316d12f0612e8c32965b18d461c44a5894a2cb2417c5110a1e20ba5cfc40b082226b25c3c91d0516236a5b9cb8701fe2e7a5b8cb7103ae074c6234b719886075465b479f96e21e84071879e96e3037406f880696db108c5a04a1f808a0bb2501c03f0afe0b1c5014901872e0c221d0c61907411b9e01f86e68343068468b8d3f033e302a0d0c901034e06845e2490199de06b45ec47999f0e358a3cac0e301be1efa3c9c1a1034e2f4a392c0d5023511b623687950e4a1e4c23687950e4a2f0a3cac46d035606b40d08bd68f2706945df478f89f20dda3c6c019005a0baa1e9c3b907e20f4a02ec78909ae01723c2c06700d61b7a3a9c02700460f3202ec05d0f391d26033806b0ba617540fe405d80ba1d24263809d08be295c71b475183ae075463f474980ba0274013879d1ba23dbc18447458a2e2402398c5191b511cae0868ce68c0f15942b784ba8473287c2804157848e333a02ec1570136024c3ce872b00ba09045ad405d8e56024c04d8239035a06bc024806d00ce017400a806b004a01a40c187311a0a342c66e8d09189233f40cd825f04b60e0416083170152124465b8d0705f604ec10686068e87027459b841908b11cc604d8093002a009411c81830e491cae2638e488e4b069c0d781ad19d9194e24b8c1889833a7c34e426f96e209bc5b681d316e509be0ea81d71785055e39584c11f761c9424984970bbe026c033801500d60094034819b03122efc5ea8bb316de2f9c0ab81d70bde2f6c149826f0ca51c9604d801500d6009403484c70f0a1e4c3a28e490ea6066c0c4873102fe1a745d88bc1177e198c13b81a50e491cae260809b098e1cac3c987950e8a392414d87530516026c00a8025033606245ed81a1178d1cae2608fbb098e125c266809b004a1e343c787431c920a6c3a8828b03362f6a260c7990e921cac0368069098e10f42b1856d0976130412d809d013601b403584c7143e174c2d7879c8f331d24812474d87c20baa395c7490e561e7239cc09d08bd1cae2638e4901262fcc39c872b0e86136439d8f6f02a11cae00a8025031201ac034828b0ea21e643954739802a00940c4806b00d21e3c3a687390f3305fc3cc4bf3802a00940c48bc70136024c0d5824117e51e665d8827717811d263ce84c70cde09cc2638ff90136024c00a806b004a06241208749178206ac5f4474980ce01ac0fa87270f3206e43a44b7196e22f040ec8be89ff3165423d8ff89f773eec3ce5025813a11827ddc0670136024c00a806b004a131c724818917923eec811c24103e93eee7dd81ab17e90c6626b817f063205e2810c5b90a1611443514eb19cb22b4c36785471d613c867908e58a03b17247a8c4d71ea118162df860496bf297c80e8b5ea03f058c559501d86222d5a733c6c70aa3399c2a8848aa03710ec22c50198a1e1d8280bce0b097940561c8839909f922a6454817d10111dee022877b05d521160bf817b1089404e2a8824ca02315f42734a498afa09d45244e258a223ffa529ce25090d280e1b782ec9377))) (q (q (ReplayFast.packedGroup 6 0x8ec0e886b90c7e39446838b2c81b308642578db6811b02ac61f805701b22bba02bc0ab187e04bc02b808d065e0ec406cc371022d02360a780ab187e015c097808d18720cbc34c408d986e02ac02b804b18820e1409780cf0582023417d868b1ca2090411d821703a230bc0ac8d06811b2da41858315076611bc61e4057825e30dc0678c3b011a30e402b8c2f00d60cf47058c2d02b601446138b69021e022c10880d8821f04fc06c4057986e033c5b48c3b011a30e475c86910c8a015c35c8c2c80af06dc61b80cf16d230ec0468c391d721a2c477812f015630fc64280571c1614146208069041e13bc36c8c290116043c3a3414f958630b2046cc3718760df45b48ced025e01240368e0b185a05540ad8c2f0482023410d8c41186a07e40a7415b9bc20cf20aac2b71865053e6238e6b0dad04be0518db31865045e5358a67056230ca06cc2ad1869033e24880ab187e019467e8c3681572da40558053034e30b2055c05d16d2001c5358a67034e06b46168c2b1866058c13080aa818305b40cd40ab84ae2ac2047cc311856085c0ef4065872a1be2025c04b187d015e11384a91b6d012e02b804b1879015e05e838d19b9012e5b4800707d62194560400f862e090a005c21d0375001e5358a670056033c61b80ab1852035406b800706f20e141c0837d188230e461d843b085613d42b985ed1b59001e0038c41001630b400e802319f22bb2004c1a31861001e00381eb1862003c0048c27001630b40f48201019e30dc24e812e800f003c0058c2d019e30dc0048c270402015c0258c41093a001c61a821b15d9015e007800b185a033c61b8009184e03040478ce71862087410b80f9188230bc316849d19dd012e0078009184e08040608229044630d4617813f06b5003e0058c2d019e30dc0048c2707ca30f40078ced19ce07a461d8c310146119c10e821708b23104617849d0d72328c06c400f819e30dc0048c2707ca30f40058c2d015630a400e8023001e04fc61a846916d2012c0d18c3115e60ab430a404b88d2025c05183a308b20a5c08c814e801f033c61b8009184e012c100815b001e310408b881b00ca0bdc0058c2d0012309c02580c10322004402b8b6880cb002461382010096385c7358df5001630b40678155186d003e0ad800b185a02ac61480cf186e0024613804b0402007424e80651c2e37d47358bc7032630c4007812105f62fcc61d4065819e30dc0058c2d093a14740558c2900560074011806300ca1e446178c39072210ec21580a505e213ec76b415b82b630c40f5c00b02c32f1c616415b801630b40678c370012309c0258201043a085c6208c2f093a018c07bce1d0d7103660558c29019e30dc214843b0db230e2005c00b043e30bc0318201043230c46738009184e012c1128c35027e18941af82271882028c0558c29019e30dc06c83e5187a11a40f58459187210a436c40d9801608646188ce70012309c1128c35027e087c617806304020362005c0f702c2033c61b8009184e03045b483111b52124417e868f1b9a19c400540f782c202ac61480cf186e0024613820100520f9461e80f716d211a40f58c3902b6022a0f5c3912035058600e802302c230ea0adc491033504be0038c3518660aa435241178052018c0328c2f0e7e30e206cc0c11c4d02ae0558c2d15da0364620801d004608745798d0b01b303646188ce702b5036606c80a3019e30dc0558c2d093a0024613813b0182085c10d8c2f186a18ac13b83e50dae056c61e863f19da38a461d812f022d056e0678c37070a0024613813b0402018402586250d26188c32280ab185a12740aac193001e0bec02d8b6881b3033c61b8385015630b424e80090212309c09d806100960804060801d00462994534824b01b20edc0f486230c4a389c322869307ce2f1c0c98c31001e05540ad81bb05f6191c61d805b061e06d20f4c01d00460e0a055c029015607a46738c13186107a60f5820d043e089461781e9186908360558da883d7033c61b801d00460e141be8c411876089c73a40ab97aa02aa0e0c5ef05e102ae0048109015607046768ce7187630c410c8a3504962b120e0c1c1187e128c25480cf186e31041c28009021202ac613813b00c20804060802b002e0074011802914d6299c71383e5187a092c7c0826b1b1e16ac42a41e9819e30dc0048c2700c204ec06082011c4e0f9461e804b0c460dac40d8e29144a0a44091829d0781070661a8109019e30dc004801d0046131c0e0822703d20de41be8abd014907a600480cf0212131c0e08227071612cc2488c270276018461b804b040200ac00b801d004629ac53386230c4a0dac3498399014a2af418782fb058230e40f485df183211820f4c293185e13e474d41c18156181c25d856d01b1033e1ca800916d2295c56040098012033c6208227185a087457640cf83d600240678c2900c2034c068820114d6299c1068c31043230b40e0821316d2069c61f81e9095630da0f4cc2d009a0e1440d8ced03d230ea109c1c1001208346188219185a01340678c2903d601841008213103601645b441c1819e30a4004820d1862086c61a8217185e09dc10c8c2d02b207ac0518201018200ac7288e290382045c27484ef085210ac61c420d978e310a0f5c0090146033c614801d004604f461a8e55044a2da461881a31859) (ReplayFast.packedGroup 6 0x29c4133475d80721d747c48677083a38fa61ac1891ba930ce0298dd4986311ec2938ed6985f06a45f14c2d87fe2a0a615c0431d192a5e761834a8ad708842b548ef91de093c2a68553152d22a62e48ea489e315fc7c883df00810bbe17784f0908b21144544c2980d2029226dcc2909ae136c4ad4c299fc625920e9c1d31895309e21b83911f6d30661f889c8870b2164117893c85fb0e1417e452586fe08242924b91845e215a30cc37b06ce0e7c30c807695770ef448c47d38fa611623eec5c30fb9257e2fa8fc88fbb15cc1e4c3cb079200ba3e9c4610bea17c23e8c7d10fba1f4c189895e946b00dc0928aba921f28d40518bf2807b00f40c4420b87fe2e420dec5b70b7a243a0acc159041606f2609c5170906071427f4a099412282a5fbc06b1c212d3e5a7859c902305f44084a8589ca2a123a8c751000d080e03182031c2d2fce05f83b292af25241fc89568c5b18b4510498d9d3e06d24a6c949129a103c4ec40f3800603cc1f1482d905a2634289884a905b1444287882c97db1444287882a97b705fc73284cd1e512f560bb869c978f0a143ff4009869e00225e0c52f09fd2e3614c8fc88e8304243a04b8781ba35ba5bbc5ad07d629aa430c5bb0b7a21825b8c5db1b852da606e8e8f1db6103c7914b2d81c629aa58acdff1d1d2bfe2ba8e5a8a8f151c6f14aef8a4e292a13ec28b04f92bb600a8e4e95af1af42324ac583560a323a0c74105410d5e1c98356913b2e340808c728fd3019c0fa47958f2a1fa406e889c9587008c0754ac182fe2d32285c9050a16234a55ec8d30a1e23f2545c1eb0ef118de08680e50c6d2a1e0868f651d1d1d360bf836a84fb0434222827c844b045c112874c8deb011437a4a8580ae35f2000c125000129ae6ed8b4683f3037422781f90aa637aa534cd9715f913be2b784ee94cf091c532c17f12b1293622780e5162928f64e48447141d18ee5c389bc8c6f18ec31b4a2591c21f14072886694470a0413a49f19d2607d24e9c875087622f24ddc7fb115a26e47818a148ad715942ae856b0ae23f524d9c56f0aca12f413185f08cab143c32a41dd8a1a07724d5c4d7201d04f61418d60800304f400049a383462bfa148c55905210a4e2e082929343118c0f541e583ca37da1c7c5c1071d00ee099803a817302e44dd49998b7e3cc24afc579134525761258fa892b314247aa49018a1236ba477c5791df921562c88eb68fdb14347ab47c784923c923c9c44f1e091e4631a830106ed0e5e27e8503072e2fda020c0411bf10dbe01f82c706de0ba234cc3870d311d362b18a3c852315842b7856705211d1e07480e708f91cfe22484031ff91b6620886d79d82381235ace9d0f0d1aa60b28fea8d3f161c20184471fb6168219ac6f906691a0e6c486830c051a466f48df08d1f10641f1468d8832031e43280c701a60f8a345c445021a1ad2338c519200d19562268a8a83f315e40fc46478aea2572322c299022118fe03e83468c6f039422781268c5b286428f8a1c8c5705ec0be88ac8c4b165c7da462388f611fc0e74607826a0acc0a645ed87c20caa2d9c0430e990c3e1878b71188914fe05d81508a7b3c2c55444ef84d609b411280c089ab10642d944cf8af22a12265c5751d4513260bf84b38af61a7c2e586bb0cd6404c24444b181b215b43ba443b85162b5a1f3cb4f15050f06223857b0d510ec61fb878687170a2c346433386660eba1c1c0dd01c61f1a1c0c01b090a37943f6436b848e2dda1b1c34f20010d7e05d836286b713242c28e5e869717dc15f834599f217c213ece010e0a226474c8f6b04f90cf61c88e708657010c77282ea861f01bc5b88cb503b2330a17dc0ad0062293475c42f780de075462a42cf859e3742166c09702910aa63008549090d0a4e28b8eea807702d401d808685230b3c18242779e66260202bc05704ee13542678a1084ef132c50a42618a2a39e20e6c02d038e073411187a4848705fc10682528427120c06c421182fe091c72f420f841e353c692819f1849083e3c98be7035a33ea106cb53091507ae0f589d2840314640fa8eaf06ed07e622780df150907ae21a89ee803700ac00d80ea83d307a406f80e30f7907a63f380dd1135077e0ef87e101ba224a0efc0df01c61eca0b0cbed02c2102c2088998837701b41c880a4811b023462f8c4f03a631620c9c7ff01ba22ea0c8c5d30bb60afa0b0cbed13b22fb420289a082b7333464d80fd180d05564c0850f13e5053e21382dd084504be64e812f18e2040c5d1412f820203fc5c541178ac615c4135406580a60192087c4ed049903de21383e281b30d3c51640cf85b600ba055c9f1135626ca047c5191f3902360468d5503ae343a046c1d903aa340a02bc95912be2592025c5350a7a0e4c28140498696002628a8a4a800f00246168b6900920254049800714d6299c02b8c311866095c130804b00cb058c558405781760122004c04916d202ec0044049809205840248b690352407c615404b835230aa024cc31015630fc02b8049185a12bc0324049809630ec618805700aa023c024837f06f6310461c821d00da0292024c0d9011a30bc105806316d2012c61d8ced1862033c02480f681b330cc6188a2303f1023e0978c30811b2da40cf808e809730c40558c3f00ae0e2406c8c2d011a015419e8c2f02b20cac0258c41019e)) (q (ReplayFast.packedGroup 6 0x11ce4ad80fb0c6e11cc4b282310b461bac36084870b9211944aa44878462000c1e18763050a0f7c79b447392ca03ec11885970c6e03ec4ad80f701d2039c06d857f0b7e109c24382db08e60104017872f161a19fa243c6370afe16fc1748755059609143ac447387be03a407385970afe16fc16d8a7900822ad42b98999161a11cc38d867f090e30443964763817e168c73b86e30ec63974412843f104520a678b874a8ec721ec21f88788eb302fc2d18e770dc6198c127887b089221da39dcb4b11691c6e38d876112c91cb641488808cff0a1433f40fb8c6e17d407d80db0e5a04bc07381110e76089c7bd473b81f6036c390872d80ba1cec3b1875904161cb238dc8811d0a21f2097c45505321db207dc63712b603ec097872f1712017438d4b898bea03ec088863708aa09d4234876d07c6089c7cc412f88aa17d42df828517123ce45b785630be2089c1118bb081f7115413a8299028611a407d812e976315fc1428b6f0ada15c41e28fbf027211a437f807f02ea2ad238dc7630e5a3ffc38d4b89850a2dde79c876c905306044144b6f88d20f8a278c5870995004e00984f096bb004c5fb4b53802630a254bc013152d1f7600987dc8793004c1e44041802601021a2c01306890e5e00983968e8f004c3a3434b80260d2a0ddc013037511f6009847c9563004c55845238026148a005c01300152be60098af8819f004c0674b2d80263d8a592c0131f012c1e009900c95e7004c7e84ae180263b0a55cc01319f12ad60098f9e9503004c7954a7980263e5a1d2c01307492666009899894ef004c77a4a5d80263bc2517c0131a5d255e0098af2929b004c55c4773802639523b8c01314b91db60098a768243004c09040a580260292017c013005d1d9e0098d8e8eb73a8470747558a1e24fa399c50912c11cbe28888268e43004c7ba47158c6a131231bc637128d1c4e06e8e528c6f18dc22988c512aa111c4a58b3b10fd1c4628c8dd6853f0a7c0db822b1b3d1c3e28c8eea8d9b113439785430a8a1b343b346558caa3a9a386ce6516a63622110c1cf1fd608842f8465985061962349c515201118de4a386930b1e17cc31b84c7118a253c43f80e316ed18de34982e5118a18dc4a7844112b6209c43f8511030202fc259469b8a2a2bba31bc94f0be615f42df873110fe18dc3e74693928e2594462894f10fe102c596467f8a32020c0fe462f88f6149c28245b58b2a149c79a8aee8a7715cc136c0130b6908c64ab894c845b145c2ee4183884e2a4a05fc5bd1189028601d8133013f0b74077409581763aa2043c0bf1c1501566678864804311ec28b85050ca23bda009c013004209cc317405381c62d72028c19d1475007e5f08bcd033a2fe200ec51709fd004e388801d00a2004c02a87148027014c00f80130306027c04a823d08da131c02a870d0e1e38943894055828a0082028c02100aa29e40298051010e36d42ae8557055609c2043c02100aa0adc0108dc1028a146428b80950026021c76281f480ab00842fe8a7900a6004c00f80a1045a0a042ee8055186908b604f809500a6004c00f823d03063752050c05300a215742ab826c80ab3f840108b250142027c02a80530a2e07b429d81a11fae138200ec2310c5e00846e08013003a048c07586930cfe0adc116469381ba1cca33fc0130042007409180eb14f20254029867f010e14646da8a2f033e2a2233fc67f0a2e008404f801f039e0adc0fa467f80420a0453c805300a236d40ff855d0aae19fa317cdc11866014c0108051055a099a118c09f012a08f4091801d0026007c399818301d608c406e822c84631c84399422d80a631ec5c181a318fd05666448b89033e31fa089cbcb19e634b40d48bde81e310746fd402181e21dc455a8dc10041011e6648c96804300840238bcf0eda37845fd4047808e068c6f08c36808f008404f805319ee1a943b68d308043027c6e086a5004230dc0d181a90eb5008604f8dc10d4a014c0288021174200e65708b9c8043027c6e087730d4a02540a481330256048c388875500aa014c023802117ae2f745d98b6f0eb608c4116806102760784307869b06fa11ac67a4021813e37043b986a5012a0524099812b024601545d8819d17ea2ed41f280c5027601545fa803901f22a04313862f17963944714869302262c1c2148bff00423abc274826f02b22fa25d8c09f1b821dcc3528095029204ac388875500aa2f245e18bb107ca08c4116806102760314713837d08d62f323b9c09f00a21dcc61e86a5187206747104c3d820604040cf8c689877040c0808c6e987301447094c3780a630dc0808d0d033e34c261bc05300a232dc53dc19f197929c61378c5702020c3a3bfcfe90832158c1f14771813e025402982411b8211b23b6c053035206745f1476b89c211b23aec5bb1f9d1ad61fb86b48e9f11d4121474b850a020c39fc51903fd1cde2fa8f4e8e5f143c39f40f180a20074009872f079e03c43a7812e8e5f1d5402980510e6e1cbc3b5876c8e5f1cdc7c48f3b0eaa1d2c028812f01b6014c028875d0e5e1dae1338d95051229ea3aec053003a1d7412782450c491d7602980510cc61a0453847379f123cec3ae87710e6e1d2e20b87108e6f15fc3aa875d0e6e3cec04a805300a204bc0a88149026a1814283826705120b74229874b0ed61dfc2de8f7294e3) (ReplayFast.packedGroup 6 0x19c58e43d78a9e0f5a345c3b90d152026035806703f91f2622787c886271724189456b935a3d6422089ea8acb15947f5856b0be1201e403844710112ffe5ff86e2981b1eb422187b297ff15d43de90211119248e3de8445114d1f2622087c8922f248c48b4bf7878633425d1c0dd04a606a40834abf845e20f255dc74b012a19fa53fc4271af9200e52e808e8fc305fc0be88028fab1f843ea45558af61552366c4030d9928d62e186ee872302b451a42d387220b4a066c3df019928ce05e8a3293db00ac7d649af888e3b7a345c44714fd135e2de868a855315dc154421189ae084217bc22b05ed0bee1b382fa85a70b4c55f49998b7a36624c1c5111da1221e222888692bf3c9c4c1435992be26641ac496b9ea625ac73b49a785ba109a46cc9ed134d235e46b843f11b126b67ac89ac934f269c4d749179576245a4bfccff08a63d4a4b4c9d7089225e2441ce891169171e5d1845112fd0c4e18985c708a211144b447e1887e1f5a3e8c7d10f5e11343d647d1889e114444145c78b8e0c4c3f087d087a703941e94beb88a21fea5f4c3ff11412f7e2088a0a97af1044500496d92da1f9c22589b092db111c22787f6925f22ac201889a91d33064474491d925e111c48e47d98fb225b43f14bcd931e11344de47d9889e11343ec4bcb85fe11625dac95f15252ece28c8e0697633e9460383171ae12e8e3f884430fb125fe222897e971323d422488cc8a1b25842868826902b16f42dc881481db3e440764b87944a094a5b0c5971b752d2e5858270962b165c1b185f1044e09c2562c17b106d2ab62fe8da6952f2a5c6f789b0952f111c78740cd819a3e52543cde51f21266e1ff840b1335291e16c8ab49473143c7f7496d88a225b2396c5bd0e5926661c8895e87030e04716495f878640023f0c4430fc123ee2bf85c3078615ca475c877005d22062bf8767164921f614c80a490f715b43a383e2807b07dc01e81fa90f3110422388ea90ef010c1f14825886a3dfa411c3991b191e9621f86b480a7135c02947638b7a31b235fc2e114f10f9e20883ff13ad03261de86be80a7166c7f389dd07ce1fec02980c9142e22b422980dd13e60ef447e86bf888a2a1a064c9dd07ce014c2cd84db07fe1fec06489f3088a0ef461686e31d3210c408688fc819316643fd88ad0192037435f89b885ab113c22087f08193170c2bf841705ba2a4c6ce80c91f2211ec16a47598d3a0a36556828c87cf166c7f3805d00a60f9c3aac4730e410f9e4ee8053028a3654376868507fe24d450b88fd115a2b141f3405380a62802268c1971f81014e45684d10b36136c3aa805d13ba161c1fb83b111fa1bac360805313721d6454a89f28eb315fc2e183c30f8e0b8416e82d9005e2c9423d8fac8a6714cc29880a48eab28043fd88fd115a091c4ee858716c11cb62dc88fa8e2b01fc17444f38a1213ca1aac35509f9014e20580528d371a6c04181828a5714a429580a48def1c54525467d83f6371401e465f81ba2c5231bc57f1b4d0f761ff894a86c73fcc2f841e78a0e381a002c1e7000a18dc05f83dd118a256c4aa87cf10fe112c5c3824701ba253c6f583c315261ccc1b1875487bb001422988c50f9e21fc5c3894e83e71d9c1f141e787d6001431b81e70832256c3e788c512aa21fc2258ac115ad079e1f584db12b623144b285a30dc6198c732887e81f7149c3d28dd11ff103de04c8148800b03ec07b80051bf5060e54983e3078e16d2002c63707c218dc07d80f7083200141e18182800b03ec07b858f0c6e0a0c79c82ad028216fc2fb80050e1e15fc2ee82e30dee0dd409c81f303cd0ab62fb82ad068907ce2d582ab0c660eac5a98089844e11b2002c0f701f637ec07d80f70b1e18dc2fb8005028216fc141857f0bba0f743a1808903cf0a541a540898076163c2df82ab056e32b431983ab16ba02940fa852f0a35001631b80fb01ee0a0c33e83c7078616d434d856d08320ebc79c85f70b7e15fc2ee814110ca38347ae829705560ab4570839102b6197c2f78ba7011207440f981e70e5a001407e8c8103523252396ccc7197206a45d140898a3602242828019038d00165238c0d18062edc6028beb17e20b0409d80048cfb1e04141869b08323ce40a0867d0272163c706845704e62a5a33ec36f025a10f40c1c2951eb903de07d8637030603dc1ef85970b7e18dc2bf80fb030603dc07487110dee29140738145050617dc2ee842704620b6c1b6843d08b2028c6e5839902da17c41558a391a2903de0a280f70b7e0a0c2bf85f70bba0f0c1e383750b6b383409c41838e5a18dc07d81830b7e0a0c2bf85f70bba146c3ac8231084e1bec33e863701d229dc07d82951b1a16d47d184e709b63eba3acc283084e1a6e54983e3078e0f14706869a830718dc3ac83c303061cb42138f1f025610f23acc72d01f61cbe79f8d8c83071cb431b81830ac603da0c1c6370e5a060c07d82831e721cbc09c87811c191cbe2df80fb050618dc2bf85f70bba01fc0f981ef05d20b2c14a834b09ce095c236472d828a03ea38dc177105103ee488871b12b603ec2f986370afe16fc462887f12aa1cb4398882703021a7433186810c051cb62bb80bf0eaa24fc4a5844907f21ada38dc0fb0c6e10642f984550ebe12343b684738532257a07dc0fb1e7a136c239469b98560ba2243c34f0d35))))) (q (q (q (ReplayFast.packedGroup 6 0x151609e805306b605046c68b5d104605142cd84e112a614b405282270a8a07d403f812d08b2363414a814110460294113852d13da2d842b88aaf14f115160a280530b7e146c63e885109af0a542fb89ed0e3215745b0435b827a363432a835b1ea2135c45586d90f790d6e56e8465157a149c0bf824706b6264226bc655027a114c3948f510aea21843d984cb0a8a161c4d0885f09ae1ec2394c50f15ba1da46424655827a19543fa87290e6e15045eb8e768e6f132c2de88fc8e5330cc36c87fa8cab114c2e38655187e15d426585450b0e268447284d70fd5195656e878919091196287888c8633149c39b413d80a6119418c813d1ea2143c4cb4465942e0c6609e84650fa20c6432a89a4863304f42328319135623e2232c98b0e5211240bc86eb0d821044232472986322802289c98b0c8e11344dc4319828a04f418c85130e521f4628789a48a271fd43238c330822160c55e8fc50ff50c6609e8513063215fc4948add1ea2262c2bf892917d61f4218cc13d0fb207a418c47d98fb229cc4dc49a59356234a3e8c5830b6e2b74265413d827a22f23a4c57f1251102e75d84ca827b166c55588ad027a3fd445a4351934a1b8a09ec88d0a26102c45687d117fe04f42bf85c10a2e0ad209ec5170b82401c3a4813d050207dc0ff81c3038a01fc1a887078a3a1c1a1a8c5c10b36333c23d888114960d440524ccf96221daa205c513115a05e437186c7111a102c2bf8929163b396445a440b8b06102a3e8c7d1111a1ed458e4bff91561b3444d47d18fa215fc49488b517fe05e23e8c7d1163a2232205c40b1135144e6678cd119ba144c7a84cdd917a33466678cd117da014c0bc86e30d8e3f62668cccf101a014c0bc86e30d8e32a2667ca17109222b402981790dc6198c665cfab11f91ca63238f510f691c661418ff68e2f1ca438b828b0e3133260bd8d048c3302b430c4cc78a3a3fb2661c2751af933067d888d28aab0ef42aa4cbd984e13f265ac0a3053532be632871d179125ae0cb827090a33644428896a89df15b42b384ee99473a6c0e780291e890d665da8a93058e0d6264ec01701d216d208fc303023d32267c78f44990b36340a3852c86970a542cb834a98fb17dc31b46558892191a1eec0e51b463b4c2ce435588260f7203cc07900fe14ac1aa440b88161952639c3f91c0914ee2e0853a98e3069c6984c4f9eb6211a5d8c5bd11c1254e049809b013a36dc236462f88f61a4c3174403986e254c627840313711e16049809b04821e12317c5bf08f618bc2b9418d80d6019c049809b2045042e08581cb031a2ec2598c025004e1212581c77118b918be613862e8e3b319438e8bdc8def11ec37b4a5b9662296c0d18b0297232e4449d452d8a5e14b40524bcb8b2a2f2c25d4c6f8b7e2c3411042978bee0a5c7e449919322143c5084c6d8a1e25ba633c50f11a5317e293851706a9254e4a98a0098bb2a041bb4c59943a142450a426b8b2e21941354c57883219da483c5bd0b72241a629c10b031a17c2619ca010a1e2612449cc5d16fa068c629482f8ea231f202fc2cb00bd144e4178512839b09b40e6802e86ab30cc035826d06aa00ba178c2f1029120ce449844f08821fca3d0c7a1089e11144194c4f92a614447b34c4b91fa144440b47a391a6113447047a18f4211043d14c498b2a12f247ac44711e9311e47c844711c1311628a860492c73d2c7af481d903a144449a49419e3e2ed2289c98f0a26213219dc96312820cec4a8499d889a262a25ec47b156e194425e430f90422672137c30f01fa09ba61bcc3710ad254e2888846928b29741bb47a78a221e9a1d1c615074512066228a14869b12040e6c1cd069910064a28953080131162878994838f145451681c709f916c62fc85b08ddf17043774c0f9b02303c1888d7e92fb112c4be4c438aee3722620c4a909fd30fe2dd85bd11d930f62dd85bd11e10d361a68a2c987316f447f4bed97da2124289898a986f144450a497187fe10444b84b8383ea07fc28b8fd488e311c408f460989ce136c30440019ada33ac6ac8d83195e00046334839970606745c2481f903e102441c4c0b80560baa5f3cbfb1ad60c446b2423f82ea2d74262415d82ba08fa4a4cc3717b1103e07e8cca8463103c11844978e1e139a207c949081d125669e8101197d124e2498495092e35da249cd3709263502329c65317ba124c5f34c099842302c6a6423f9ae608fc6044c379a6e0c4469d4c3586a213f20e3c223038d30ce27f850100da09b2617cc2f1c6a2f3c0d18d0c985f34c46178cf681db010c0764c2d979e347c1888d1a9853010c17540479852068c0234c29991e03f46604653892a194a5f0cc2917c20c345ee4c29862a0c6c6a14be397c635141888d4a9817068c6b64bb181461f4a177c2ef1bd900ce0198031000d20fe1fe883e93b32ec4605440f881e0ff44ec415d82ba301c1868c0282bb0c540ae4c0b981635ec1888d749833087429c4c0d9ba63b3a449c9a9088a1f9a3f7c449088611443f7488787fe277a3d9cc0d08a2221a3d7c8930f6611043d74893889e111444949a58d8e396216ac2d5134a11143f14aaf858e10f23ebc44508861f5a23ecaaf08fa2c92451c5831145085e3a5867f042e3f52608c9a7152529be2c383f714dd2c762878646935b167c154c6e31d2a1b1c154454f80d6) (q (ReplayFast.packedGroup 6 0x15c42b1896a8023106424883c70786052417885df000a21943218011188201cc07e8cd506223362039c4c3194900462b48011183a01865d580ff172500465d380a7047e01843178be7175a2e5460a80c50276049401b837d00e603e417980110daa206c2928207184607046074011806e04940308e57002207841c88153185a148c60d407382762e9c31386291cae080c03981e117de07445728c2c8c5f0c343ab8b8e8ad3001c5e58b7c847f2ef41868bb882eb2f7426e83db02ea08dc11d417597ba137431783c50d861d9c174856914662f741e283c7078615c42b6823f0c2a05d22b4c1651b3e06120bacabb02ea12a40b58ab716e216d20bac85502ea088c0e585150f1d08fe26e87e10ae215b42b485630bf2050c3388185032e08fa3f0c3c510a51b0e5ee84dd07b6011417183c3046e131c26e88050d8624d43f0892707fa3dc2361c4c717da1b0c4568849164205ec02d8bc28d8715dc47f848f0d9e1b0c34282a517ea1d74117882a97eb08bc421480597da256c402848f0d9e1a1461f891097bb158c7f4814d07b616b42ea81828c5f02741e184610be619ec2bf806b0ae218bc04e809307862bb40a48f3909362dc25cec45508e60292438c59304e920d641a8871182e06945ee4871835e068c6a348359ace2fd40d38d2a896f089c76a8257096d20663f0887102f620623b0c83502f6225239dc7610e752e6e033806d06ed2bee2bd8afa94f71bec55947898dc61b8474c8d970f11018e0318c788e3b3d246e243e594f631845cd819d0e3a0f945ce4b9b97920f945cd4c6198ca06a40d18cb297d7040c70c810118d52e8641b822f123d29ee5f583e5196e29ec5d04c498a5a18ca5f7cc9317de03f46624abf957e249a620c1030636040463b4c3f8c06209a61cc5270ded2e960518ebe913b328444e810301fe2e92605c01718152ffe30a8ece8437086c3194bf9861a2fe25f5c71d1a112f2e07f8b6a8b63164c2d84bb7976e33a41888ce4976b31845ba831118c52c9627d81f490d7158c43545e580a61792590c22f10912bfe0a28160812b07f404a81fe95f33ecc7d18632844b170c3874117844a045a567c57d0b7e17cc39843d3889e0f4a55ec5930bf216ba4d6c59313591c262c48708956b0a0c1a54aaf88f6194462040c18182066a551c7fd154622c2060cf4901812a8e07289bc94df15e42bd8894947315dc51c4a69941a294e22389c6937708c469049ad8bf2380a402c17f02fa20124d2c17f1df126465518df318e525f614980830e1e1d2c33f82351c7a328a4a9c5b70d6d24ae7b488aa923724c4223891e923308bc406480782fa05fc40348ff82fa391245fc5710492092c43b83e3148e03aa452cf2d0cb22fb2447c4a31fbd1d46003875103b23242135c029049209aa444c0551bca2192442cda506b921be7c98f4490db2834224899490d715b42b8900290d321dc523486385b60b8c55a48618302091c56747ef84c203647a38b5c89af1fbc26b45659156219c43088a089af159426b897c90c316f453747d992561f6242fcecd116915062e0854083db14640f6840a845b1704116485d80fe327242dc1971f6909a64348e9b04d1214677c88b4822f0a6c08b47e980d61fa2245c48b091e11d44c847f78baa3cda3edc56d04da04643ba47d9923210fc48d40418faa0102005c00b1d66023a2afc55f1d8d1f5e452889a8fab00b476447d1830a04f23e0c34f17691efe3de844f1135020604082ea8f6b149c23d8bca8f5b149c62447a98a2220323c4ce7d198e36823bcc779087e11143fb477993de112c3f946c58e0e098234dcaa914d21b12205c40b1316102c5f5840b00a61de43c487a90b0e132c2de869b10c51ea6029889f0d37037434d478980a61fac2c384cb0b7a1f0a3bcc40b00a61c643fd87790b0e167c37186631f9623f23bcc40b13b9197e4ef85870cbd1da637686851f611d6e2cd899b137518362db8c38822317d4296811109e3115443e440b881613c43068f5110ba1ed444485bd1cda2212306c4f10b92102c61986b512f113c6205860d0eb63d44029885d111e16f422988850f6613c23adc7db0e32014c3b4859f0dc6198c3ad4769886a265a3adcfcb15791836029840b0c1a05e43768685027a330443688bf0e6f037476c472f81ca3a0a306c7c113561eb21a8c3510b45082e06e820a8817143c7a8840a8a8311ec592440b8e5e014c2a0850f0c1a1d6c2de86470815150639b85408eb7114465587be8e6f1ed422987b28c1b1ea4306886a8e5f04f428780531ea21eac42d84510b7a132c2c3886e8a83143c02985408a87143c2a0c575135a150c2a08b208e5316dc300471988ca22b232fc7fd110e197c47f469b95fe15042a687788d27038c3ad462f8b2a18ba2b2c7ef0fa905c60b885648cab16fc63e454588f61a4a26bc43f0fad0b4e2b682d286b715dc5294237850a1a6a010c021149504f609e805306b636342a2865509ae08dc1418719028a1cba38ccb4515f1135e6c68527043a014c2cd823d0a361ca42df8c7d1b1a149c2fb84530e32135c211816109522d8a32ac13d1b1a151410e882300a60d6c1418c190caa145c583877100d607f2394c1451bb1195609e805306b615146c6821d028208f22a2c13d00a60d6c4118d8d050616fc0a08b5d0a8a0a5c2938771014a07d428d8c7d1691) (ReplayFast.packedGroup 6 0x22e46458bd90206008c69e878310ca00ac00b886f14821a3417540238616089445c8c8b18a2390c670812502ea219401180d9006e01740818d3d066234fc02981211a72077424984bf14321b24520886e82430d9c09042259172322c46783271a7a040c5ec41dd843a0e4c515417597b205d40554041963201020bacbd907362bd457b81dd197e05d4185831d129234fc16280d1060a21ac25541759baa05d45ec8d29044a34e416389a3008a0cc40c282e91d16367a112c175024631445ec803106ce0dec09041dd82ea048c5ec80fd19161e641f081dd0dea37520eec33117b2314469b85b309c60b1c24882fb1a7106e602d807083230c74038417580ba10b40558bd8824302b41d08074821f18c408340d986fe2ae46a040d181a2219202ecbd900ba02ae69e8495020622e4645405d8126026404b895700ba01c4198879880bb02f469d80990616017469e830d0dfa34da02ec05d0132295a02ec0bd1291002e02e8c4704d2002c1178225147a1d64495405d81b2014c534896d152e002c0e88963015624ac02e84c7021e38dc11d842102ea04840c881dd069a0d3c16f81850792084c0b5846c82eb133438940ab9256131c54b800b03a202ac3d686d503222362055ca97090e24ac087800b1236311c0ba80aa8323043c0058175123503660c8892b0e26036400541919256002c2e48191030206e41b581208373311c00581810d3a199c27582470fda2a5c08780ab090e15143ec81b71305064654b810f001624742b581b9090e1d040ba819084d3043c48d4225801607444038845088e1d820dcc9fd088e26d2087c10f0e264074495410f9256043c389419193fe111c4db410f92da258c14185c3021e2a6c534410f94d22a5c00581810a2a311c12380ab0372043c14487e4821f043c1158273032107765038447137d048646e844711ed043e123800b0302043c0ee40d98302172455486cf0cd61a7462340ab9386111c505400b844a002c05587330ad5002e6278a97079625b406c800b1b1a0d2c15b86a8801703644b683cb152e313c041851905061ce4005855b0ba215742ab8121056e367c3a58e391d36307c6dd4121810614641418269046a2bcc1a481211e8109a671c82be801703644b683cb0b862a5c627851905063fdc15d800b0ada15bc2b082171b8a09a415e8d9e801725b41e58c4f152e146404182831fee0aec39c80d90016089422f80a3069218bc18d87910b323dda06cc96d0796170c54b8c4f0a320a0c08c87510e721d5c3c78ff709ee03643bb875e8f1f15643f74777838a2aca3afc2bd0e9513de2b78561090613dc558867e8eaf020c08c834f0b8614641308c130a0215b42b785590ac2070c3ba812115622e0a3a8c5190e222ca40a085590a5a09823a0c8f511b50d2e1418b49069508966278a97079608944b1472f827206dc53143cb87961d04529872e8e831d0439747338b921cca3a0c713088e17247a8889a8e5f0f2c3978a0c8e7b156413047339ea21f5a397c7130b923d44455469b848e168c734869b0dd91a663a5822b1fa50f261e48fa1005d0f2e34c8c4e823304641e587748d3325b454b8acf12da0a1448d8c470e5e111c507869911551cbe142889b0d322722389c9b9088e2802005c6a9043a002a354c74b0d52367a36ac87911ad12c60c2823b1a1d083e10784b108d91b0e4a68b5d0fa50486090808e8d3705dc3428828853f1a6c06d8e8f0cc2198c7308681053e210234dc083050a1d0409c46998516020c7d886810cc622647478ee11fc9190e2bc88ee8c7b0e9416f88028c5f0e9404743d78d5a0f5a314c43f0d6d189e2bd8b1686d30da46d58699075e1bec17287810eee1b42128c0e3115209422b4cd4b1ad6068c60e452587ca30ba291c4411fb61e1a286c57714dd09be1378751105d006600c8a3089872f845f143ef8852116a18dc3ef083e2a1211fc18515d202fe37988af109501c6038823f12c901c643f88c506362554038894701c602fa258cba5183104a6223812781c610147438ad6817f1cf44a540718636255405f857b0962209c26187cf089603746b78e8f129e19a433583c30c7a049c094810900e224fc3ba850d0b95130e2588827048e1d7c26189671c96198c34084ed0c062442276c2731569130e2588827048e15ec18d89550b2615f427689110bf609cc66d8dfb0506131c1f588a512b6254c3f6844912c21bbc49f44b18962091c18d8955000a259c261891109db0e444a544c3800a259c4ad857b0b260a4c1398cdb1bf6258439984c707d6254c4ac844902ee25f449f44b1848e0c6c4aa80bf0f9e112c06e800512b6259c0ab8deb12220a4c39943919fe20e2a18dc94b0722251c5a8831a872321fc0718247049e19a435686611cc20e444b385f90afa0fcc59d858b196229ac22687cf129e24fc2e18731104e12c4488865912c221844ad44b1848e354c7cd8109036e06e42588960872321fc0718453129e29ac1f9894a8637244418d800512cd0c6e43f82470b263fa4263828b1a021c4c41387cf071e2584532895a847f00144b3858312b621fc10888c4840f1a9c331844f0e5d080e28f85090d3507860bb813c82eb08bc0ba41c18dc605dc5a6417582f607742768faa81f32c8449a40c5985a346418d830d179100461e18bdd09ba1f840ba814d059a1a9424d801080e7))) (q (ReplayFast.packedGroup 6 0xa1c609818902b108862df863304e213d402a41bf80be0b747f384e1037e07a464f82b304e906fe2ec85db0b7e0a1455680b880bf017c23483a908aa138419a405f85ba17d42df857d1dc6311428c888900be15cc59882cb06ea0b7c1be816f161a08840df80fb0e4108860c281450559017e2df8ee30a3206142be85f5188a222416e84530ada1d4c7a48af906ea017c06b8139044206fc156c2ad03d205620dfc519030a06fc137879f02b1011e0238e1317f5011e61d8046822730bc6578525082a1acc34482af022500e60ac8beb071a03fc01c415982b220e40d481a318f50e365f58e12871306a4689421b843a086a1c3c22f108d0e0e0e8851a86ff1a7447c437d8afa3b8c2b982ed0a2a12120dac22f00b606d42f3860286b316447b64131883215f42fc86ef0da20f0c09887c0845b0a1411642fb8afe166417d435185ba0d62121c44f01ca05fc129824307ae19a21a6c50f089213221a5c6c702fe154200dc01b1e390d2620c868d08aa17e445f876d01f7025c14c8111162902562e9809480c7012407d404d809a018a1a1c28510b90c8e2b08322868315fc6da433f88fe1342193c10d11750126294804880f3145c03c43238ab213ba190c30b103d0c7620e8676863705dc5a742fd8d4e2a7217dc8bf0ae50b064c6869c857f26c40058692857b2884145893a854f3a841ea426d87061eaa134c281045904be0978632826304c43ba42619ad20d0a092cbb5176e04945274225902221340bd88b083df0b6c47541e5889e0f720eec147052e1154052419180a6167a086c1ef115607940ee88751142043444d83f1032107be450810d0d3e226a0f2c8a1021a226c1f88523114d0776086889b11420fc43c386e30d4e07740058e4683bb2284086889b07e21e1c37186a7196205143de414b87761e22086c8ad11420434446814b11560fdc3c386e310ce16f451c41cb80a62b4a0a5cbe90295065e43a81758516219a0a5c14b114e05d443a81918396114c45e417580a622b408687190afe04f40c2817712521cea0a5c10d111a16ec221814b117a160c38c8a60829710d42d08e95115a0434446857508ca1d72086c59b021a052c2e08515032205d432a8671017106460a5810d0e6a22f40cb88ab0822014c0bc81910dd6229c3608a94839710ec4334197821a052c2cd85c10a2a15fc5568aab02f21b846cb81dd10e9064608c86c505c609b20a5c14b032222f20a5c14b114e114c45688b500a622ac2088350829722d402985b91cc6052c4558411087e39da0a5c8ad116a014c21a8ad2821b065c731814b021a22f20cbc2dd07f622b402981e511561cd4412859d0dc2365c0e588a711420ef428a85c105ba0b6c17181ef08f622042cc819718721bdc45e851d1cf907be43f8053104a167437086b10dd21a5c450859b11660c1426f82f50642362c1f48323073617b407e8ca683cb22b40e588a700a610442d186e31d3222843de864b10cd077673988668397072c28385c30f7a15fc3d48e630f82219c1f581dd08a636d44e941dd80a61b6445541cb8f7a052c45e805308a6159422588aa829722b40e588ab03ca105c0ee8a830dc61b1c7798b1d03ba39fc491814b08f61b120f2c1dd1cfe248c1e18a830dc61b1c2bf873505b60b7443b88ad1de639640e488b50a8222ca0eec2dd07f5052e4598585150639fc37089231b2e0f0c16e887f115a2dec144814a83971ef422584111cfd06460298583116a2b4c456410d832222ac0868453124504365f481911156228421a87bd0b421b8c74c8453114e0ef4218810d10cd06463de844b0d6a22820bac5f51156104402985a30dd61b040ba8e050f7905d62fa88ab032210440298174832317d4497889b1156014c2d1868b114105d645085a30dc61cd43d288a705c617ac0ba87db04c105d636388b51cb222b20a5c053069e14543ba86c51c8615bc2b0847b0bc609c428e8b110a0104ce02282e90836287a06cc28501061cbc33f40d185161792061caa90d9e19ac126854d096502e60c280b9109222b413a80d08173036406188ff017220340998e670dc504ce2cf8587107902e647f8185047604cc43a8919017104ce0618e2501b3014c06140d1847603e466440c384762e440c280bf017309d468240b789662142055c54d16b102a66408c9503522e2a03ac097043a405a02ecd9b067d013e1ce807080470b74273400f97b202ac02e80231a7611bc0a580231a7611bc0278c5117b200c4054805d15ee048c05b8bff07660ebc051837907120e1c1c683611a6e34e46a080750582184c3078df50d0e003c1a08d3f09d2364c24b81ca816f008c1968d3a809f008c69d8373016e008c69d83af004634ec027813319162f64081832d1a7902de06c804f804602e469d402380ba013c0a4804f00462f6405b8e15010a322c00b80fd10ca32fa05bcaf715ea0174011804f016e17f437f898703de375205bc05d0296013e0688d3706fa013c011805d024604cc0968c8b19c2030c0ba815117b202c457a8af7016e0a9c15a8d351016349c0f28dd4816f00fc02e86db06ea02dc6ea4175804603660998c8b17b2040c2348d3c81a32f64011805d15ea2bdc06c8c8b01fa040c65f8d3d01a20c9c43583030956064469f40d9807604cc70a8375130d008e01180d902e904866fa82fc81b328a4133402382ea) (q (ReplayFast.packedGroup 6 0x23c20dac8a7041606d44d4840902fe09420dac9fb0be6082c2df88a70efa06d41f5841913de13640bf805b039e23c45b482c10fe613b43388bf5125909de34e88f0839f016c26c830b04ee0c941a58694836b37ec49681cf13de27ec4538e37098e082c0bf81b5108630f4478834d16d2260456787f2839f229c0bf89fb13a2082c1fe877d0be60c2c246847300b62f3c53d81850be616fc3908bb30d96073a105c9fb041627e4038831b076226a445389f302fe3dbc4fa877d05ba0d240aa87f307ae037478543b1914e0c6c4f98f6f13ea05fc07183b104a6172433386bb07ad0ec645389f302fe1a4c4e8431b93e617cc18d867b13ea0ec4478431b863627dc2848f5313de26a41e088a686370c6c4fa89ef11e20ec44d48129114d0ec64538bdb05ba0552055c5c501550c6e26e87b4813f027c02f420b88620c6c029820b13de0ec436c87f28763229c2fb85bf13e60e6c80e8a73108619c44d4420b80a6229c47889d1041605143f9431b91e20c6c09e89ef0762229a18dc8f11342229c02989d1027a0ffc18d44318862229c0aa843a876305dc34e866b0dda0ec44e8443b9ea227ca218c005114e23c4496842b048e014c16e89a908621fcc7c1869a88631e4c0728a8a8857014c45388431c4a27ca20bc09701321db2100c2010815036606c866d1051105614a8e4904e61374135c58f04d62be4644441181c63a1a0ebc553135d07560ea81d703b22c220eacacd03aa2b4217bcc5505ee075c68243fb87f6068c0d78d4c87f731c46b6430d861a01c21f8cbe5182e127461243e9890e13821eec29708ae02921ebc4cd1dfd0f5606d80d88797105c52343b3851623e21d0c4a91f450d0e1e383c3078a0e341a1802e873b166c05c439b8b36014c71283268473005456140c1818222aa04dc06b00da026c04e8238872b0e340c440ad858a3c7202ec0ad06ce017403b415d82ba01c20cec67d03ed031606284c3033a067c6178bf9195d0e4e43981fe871b00b428b848307190d5e0358356871b07141abc4ff06ae140a1bfcf8d11950df679e802e86bf23fc424435186fe22aa1a3ca8f1522177208fc11f00e10cee19d8852868b0ca4429433d87e60fe44d8433b872a234426e86d2863b05ec0bf884885f7102403842f985ca0bac01f873e85e305fc266853c856713346c242af8202040c63442ad88f6129c6d884fc8263307c30b40c7818e073c14085d50bb6173c803814d01ee0b342bf89870ee2024c62e801a81d7277c472828b1249031e0e782810baa176c2e79007029a03dc37e80c700ca0b342bf89870ee202ec20c85d50bb6173c80382810afe03ac1788131128103ae2e7858f008603ac0148f9114a22c920e7c2810baa173c2ed900701ee1bf4063814d0d1e0b343b8801109c61dfa063c2810baa176c2e79007029a139c13a807108d6276205bc773068901962ea85db0b9e401c140814d08d2031c37881770baa176c2e79007050203dc0a6857f12fe073c15683e3008a158c2b883c5078e10ac157837702920bc4049806505d2189413a8add0cf638dc26382b309161b3c33580b706d6094c06e87c4816f1ecc05b42b3915a23f42e38998855f0a0451342ad8baa173c2ed90070d96031a0e7c0c70baa176c2e790070d962a4a063c5d50bb6173c8038281059a03dc0a680c7166e255c234877103ea2a4c00c81ce818f17542ed85cf200e0a040a6846b018d072e4388fe8818f0ab42ea85db0b9e401c14080f7059a053423183471ce2031c20b8149017607d474d81cf005221940e582751ba9072e185840b079e19ec37c8112824b0b442f08bba818f0a042ea85db0b9e401c15680f7059a072c0a68e71068e102c37e81251446106406381490176006c0fa8e9b026d04962ed85d50b9e401c140834705662f1c09282ae8567315c178412582ba10641f08125178d0abe19d88c70e562542156c5d50bb6173c80382810e05072e5a982f9017627c20e4c005081a3bb20dfc1bf07fe27720dfc3ff0392104c038882105ba06fc029854312ed07261f385090b7206fc0298825099506fe41081bf055e114c1f580531526036c0e4888707fe239476c889e83930fac1578a9301b606fc22985c900a607241ff82ad03963ac445142ad855a0abc1e18b370b860fac20989e1129621ec17d42af855e0c741598443037e0ab42e483ff0eca25dc0e481cb12ea160c3aa897a855f0cd4157431d855e0c7419ac2dd06a90c76159844313150ace15981bf1342072c1ff89ce85670ffc4e642af933620c40df8053055e11044d08ad2855f267c2c381ca855b0ffc15682af088a2742157c2af203a1ec2157c2ad0ff611144f942ad86aa0fac1a8899b0b9208867a8810c837f002c1f58053082206fc54980db11562f7c7588bd6837f166c118800b08220ffc4e5844305ba25c2060ce8f11f1017e2cb805f075217d422a8469066a138418e80c1012e02d412a824904960d8c28a82df128904de01c8c2e8183017c2b783a908aa114c36184690bea0cd40608a2d09c20c7416e82d705be04dc2ed8a7901362d247118362826f2e6c53c40c183760db45e0833c80bf0ea402f82dd037e04dc0f480c0826f176c5cd84530e4204dc0a1829918920d1a060c1bf063a017c15983a90bb60b7c22a85bf0bb22e6c16e845306be052416680b501822c0c1a382210bde) (ReplayFast.packedGroup 6 0xcbc0128234847b08f40ecc0750afa08fc2738a5f15d22d8c18081d8847f15f42bf846f083d08f61978a5e83b301c401285d90afa15fc2eb831516460b941b981ff14fa076419042359666069e0d48ae8834b00940d381a5148508662be857f061d00f601e818480eb011401285d90afe175c0c287d503120bb41b98392804b01d410c80250afa136c52f4219804a08642eb82350dce1e4211ac0250afe0b9210cc02520220094038857d0afe08645ab8315084a2d8a10cc57f004a01c42be831f062e10945aa4075a022009603a801500d600940338639162501d62ec85d10afe175c03a80ef02be0adc0f4834682bf02ec0a4407580ea057c524857d04ea0cc45a085d90ba2175c0808103154e22e41a3415f8afa15fc15b821880eb15f4391815f00e908660a28aff16d9057e0298b4280eb15f405d8075017e086405282411046057c7f383e9075101d62be80bb0bb217442bf85d700ea086412082b716862b5455589c7183e0f7210cc57d043208d413a83d682bf0bfc1cc8f0c80eb02ec2ac85570afa057c11e823f00ea3f9a1f4c5590bae40521eec61701c60d1a1ebc5570aba29b211fc57d047d0ea62be85350c5a2d921cec57d072f05fc19343519426147c50b4349838635a436f408f828a020c142808f069e2aec60f83138c2e16d217ec28b0db90be606f899081b3036c06c42f78b920f5c0bf8e328397072c26a42d59f0a22aa148c635072e11ec14842a983221b8c331810d0d3a312a0ebc6790ca239ba0e9c1910dc6198c0e981d7052e04340bf8e65144a1e5a14bc053052b2e7c046425180d601b45164223915623e4619862683af088c00081d7123e08e40c886ed0d0a1b8c331810d11c21c6c34e4239906e0e6c4dc41d78b360c9c00081d30446075c0bb81ed0a7e1d2a0ebc1910dc6198c1a881910dc6198c02981d70499088e11c81d3001609441118a730e31088e2de822284a323e446980530d9a23f211cc1d313622ec40c886e312de28e44dc422383221b8c0058f4284031cb435141d383a607b41428b490eaa08e42eb855d082e13c41428b49040217d42cb85f1000a0d8c58a822318323bec432423983da16fc0e9828516921d541008597111211540f681d3050a2d2420b85f50002166c05286450532089c7bc4201882e04420f6c001073907963d087af1c4a0b520e9c1910dc6074c0f285c9021a1d6c3d38511040e20da0f2c1d30322114c371857510661a8c2dd842a83a7064437181d30b360c9c20581770869074e22985f500a600040e98b7902220eb403e859703221b8c35386ed0d0a145c04b8c5d058e079414485f109f213d418c80990b7e255c0fd82010bb2011402a8a79169507962cd81e5054224820f2c581123e1f2448b83d083bb109466141d388a63d4c0c886e30b3615d40e98add06261a8a0e9c46b0a32074c00081dd01ee1464229863f0149077600082cc83a7335c1d48b9a837711542fa8b8d0a32114c5ce807d1ce231720a3c251028e39242548d8c828f09cc14a886e8283315417b81d318b5046e0a381bb18b903064f582fd136100161cc85f0800300040a2811a8003000400280c1023634cc04f40c1832200046c6852f0dc6208c06085df000a0c2c10585bb081607740a0818483bb102c0bb86630aea135c0c586a30e321a74633418b881605dc33185750d461c640bec69d11f90006000811a82c321141a8400182c2014c00280c10b3617dc715859710460a546c68363183206fc270809f0446025c2058f010d9610b40004161852a16542fb85f102c20a040c5817d0a65062e5ad8b1903da20220bec5950bee17c429880c1028e11620b0c0050fa2030416e817c800b00146c6408d8ff604340f289b8800b196c0468cf1000a166c3c1847082173c4c17c408d8b2a03040b08e2b1a66042c14a805319e200142cd81dd002a019c0498b13047210b40468025031507760ee811a82c3046c22a82970283051c0528b5b03da2ca208dc82308b203060a0845708a6166c2fb85bf01820a0402981911b1a1ba428e811b0a322ecc3888b2902c2108c5b18af301de0fa454c87bb09e636e208dc0c1028217dc2058c1f0faa046c50f857f04d22fda060c1410fa2114c2cd805303221b8c33182a9069206fc7968c1101b6030436c853704a61cec3db434988a6269c3e042a988a6014c0c886e30cc6166c1548c4b021a100c21f835f0d390aa600581910dc61a9c02985750d460aa42de854b173e0f4446d414185062d141a484570bee0f74579814115c202942cb8645044e1aa44f6813d1b761f540228a7887bb0504232818505062d1422b859b0bee02941ee8645044e1daa232c283168a2c1a1a4c28308ae05041a485f70a2e2ca42af852d15c217c21a4c7d10506115c22985f706921bbc2978fc31659112e2ca8c3887e3194c1f8431b898206ca0c0c1810635111e6f58553099d111618a8070887f17243b189b903ca1fea0bec053037e3cb47a98e7705aa1e840be873a887707a474744358cc61a745c343e783221b8c02985750d46191c47941918876014c2d18191086a0f9a21dc05302f23df40c84431916e1902204c2e30ecd02360468001037e20fa1e0ceb503350ec665a80908697115436143498e7a28d2192c39908bd0c6e28884b2858330542d58c16836b06d44f9425184e60a5413541cf9f56)))) (q (q (ReplayFast.packedGroup 6 0x19dc12d80131bf6001c038823b14660312018caf9032a36da009c185000f114c24d800701b202243ea85f90675001e04480d91c6e37ec2c785bf0bf2011458c87d5031202fc0b48167000e0c2c15a801302620044271400781b2022402287d50b7e163c0c4816302d22c642fc807100620bb4009868d08aa02dc003856900c2011c0d181031919001e06c8089163201140c481670faa01c401882ed0b7e05a42c780130bf204c422a80b708a60e54165816303a2001c23180370066224c30c8d48806f2df45ca8037183500c62df85f903aa01da003c0d9011201143ea818902c605940b38169183e2c646fd81d108a6163c2df85f905da0e5416580130d1a04c422a80fb024604740918463024a05c40a4837b000e029c1b38619073e00c43508b8116e62e145bf813b009903ee34685bf011217e409880d91c6e01c4229839515ba163c0c4816705960d640b18b19098e05dc0e8846300ca03ec5bb81710a721f14003812f043600cc30c82d084370ae45c74171820603fc5b58ba9006f00dc30c412f8f720dac3fc40d988ce16fc04485f90262114c2c78419059e10741728045181614644a24089811202ec044821b01b237ec12040d98112115420e84190436036400a802705ce085412040d984360292044c58f011207d406c84530695036605e8469012e1fa4044872102e1022606c87e90bf204bc03e8455014a09ac044864484d716ac5ce887d04d504be06c841d08320b9206cc7e908aa1dc404b8b9d0bf20a3c3f484530b1e11543b880970d8608b42df80d9056204bc1138136851f37ec38141718bf2114c71b817100e20d642318077077e0c7c432868d051d0c7e0fa8b1100e20ca42cd831f01de04da18fc3cf022505c618584530b1e11540fa86c3012e1bf471b86770b7e17e418f862300aa0c8429384a90bde05c413843218c66096c77b431f861611540fa86fd1622031218ec11b1e390c5e01a85c303a90c5634e8e8f02ee0f52187c45300690096012838086030094543419d804a0672134c02504d108b6012822c85ff009425b42cf804a1c72165c02511090ad60128aca856300944444041804a010214ec0250a8109de0128c6e847f009429d423d804a2e0a11ac025095508ce0128ff681db00940764217804a085a10fc02508f908660128aac80ab009402a4215804a1c42105c0250fb9082601282ce840b009455841ff804a12920f5c0250c09077e0128ffa83b7009465641d9804a3b520eac0250e61073e0128cd2836b009446a41ad804a25720d5c0250f8d069e0128a2e834b0094158416d804a36d20aac02502d904fe0128b0c8263009437f4121804a0ad208dc0250595036601284b8817f00946e240b3804a177204fc0250ae501de7b7809e80eb164c2d74035806a01d403b8e49098e02fc32c89f713e602cc45340bf80ea01dc72484c713e6229c47881550e9901de496807713a20e4447840b394ce23c203bc1b500eb27cc03b807481630b841e5407782fe229a03ac8a713f20644371866304ed01be01285990a823e4406b813880b7036434c403d8b26148201ac7f3114e037401e820b006a24b40ab88f0807b00f44fc87f3114e016c23181eb082601bc37285a10dc61bac331860b174501be01a892c80b727bc3bc803d13f21ad44e8403d91e200d449681b50722274201ac8a7007a00d44fc81910dc6198c0e7884280a316640298707097900f601a89f9000227ec029805100b600f4205817720320dfa02dc051006a27e400089fb00a623b439b87f0807b009401e82810bfa1bbc01a89f9000227ec2c1805313ee06fc7904051806a04344fc403d93de00d44fc8053000227ec231858313a21de41fb83b4806b00d40a3845a806b03c40388dfb083209cc077805b03be2e2a012c06f007a00d403a8051004a01dc52a8a3b147e0814059818503a21244524829d0d7239ac32e823280ef15f42bf81af03462c1427381311512040c1988b00804b009401a80510afa290c57881a51666139c1988b2f004a15fc0818131151901be0378165156501be01a805180de014451b81a3159101460d4805080df00945218ad1033e2bc201ec035004a15f42708fe714be2ccc0d18b04806b00942be803509c23f9c5888a5f1666069c01285d90bae058c01e40358afa01dc0378185006a28dc045c31d064d00d60d58077016201bc0458034816301d42be830b09ce2d7a045c185011612a40d3408b80e206142ac855709760cc40d4821915cd01de01a81ab095e01dc52f406f835600942ac85d90afa175c0378a5f0952139c80f8331146e07fc52c839d1406285427e81be80df00d403781a9203e2b6a037c035035601bc2548077a03e069a037c035092201d401285d90bae407c0ff8a0300de06a4571406f80de06a4575406f841206a456f8ad50116096c12f8ad9027e2a7a01ac1ab092201d40128b331656290c25784a916462cd401a8a751636096c12f8b1f154a085409f808b03b100d60128b33165602c480f8ad1006a0c4403885d90afa15fc2eb806f03fe02e405f81d3027a08941b08b9b06622cbc03b81db03aa191c10f811b001501de03b861307fe04820d5d01f004a06ac0d68a4283b3280c59341ab835e06ac80f8a3680eb08d40ec81af00ea076401281ad835a2b4211ac1d9004a290c03a81ab146d076611e81d900ea) (q (ReplayFast.packedGroup 6 0x5f4086401d801201dc0c886e3003a0204306818b050a018428b82451132198c23d85c10b3615d447e85ff0d46401c1198719006a1a740bb80c5036e09ec31d83bb02910206004801d03221b8c03b80610a2e092c124824520162bbc0db816511fa16f40c5889904fe04246158a5c803b00241258249048a0644371889900c211ec2e080770b36002c3fa895f1712023c559806f0a2e0a1480380c50bfe06dc62f827f021230aa004c01d001201be2cd87d10171002603782dd03a6018400e847b0b32170404f81910dc2365c03b82d7027611ec55b80091e920f3406981d680df018400e80770b3602e4273800100a2285a00ec06108f616642e0809f0b361d1400e8049018203440308081003a170402380530b3601bc27381dc811301dc046406f83a6170402380770e8a11ec2cc809f05ae0b7c0448035079a01bc50b87fb126a09f447e406f8e8a11ec2e08285010601ba044c089014d034603b899b066a007607d801d00ee03444cd40fb80a601dc2e480d103a603ec5e6401d803a0346030874508f616642e0809f078e23ec06c838d040a102a00ec0770102018423d85990b82027c1db81910dc6074c097860d0a2e0644371889900a611ec2e0807702da39dc0b3801d0a3a23f4068893482cf05b403b81b70e3223f41238f9b126905960f18285081504be0e980770d4e0f444de408180c202040c8812f001601dc5cf86e31d3a088a0a4c6e11b2e1b8c74c8077006a10bc19b8a4b0277147473e8a16825f11ec2cc85c1013e0644371807711f6036401a895f0b76062a040c0610e8a11ec2cc85c1013e166c024808101830b7410480c10811042e27380628183139c19f40818b32064437586c10dc601dc5cf812f050a020401a8a95018102062e0811b00921d1423d8089069e029c0408bf3021504be03b8296824b198c21d88e082330264218406180c201dc47e811900ee014c0bc86e30cc6166c3fd8fcb064d04763b488da8233047408c806100a601dc08688fd024305e437188990cc63e3418a81e0823b018402981790dc6198c03b807d115a3eac424406180c201dc50b411980c201dc076ca1701da044e0298cab00f903ee03b851280fb01dc47e406183a601f407d80010b7e166c05c8093050a044c2fa81e708a600d42df85f503aa064474a86e100ee15d420b875d173a23344c4888b12e611e4030411380ee280203ec0fb00ee28040e9859b000202e40df809303221b8c2df80530bea114c08982dd0a32381c273845508a601f40dd85f5014a191410e82270a3a04645b88467181104660f8820e80fb026403e83ad16e1044e03b857515ba171c10040fb83da000403b893501f6044c0df81910dc6014c03b8575115a23f4100869b15b9044e0c886e31132198c03b8449115a262c18a88fc81f701dc3fd81bf00a61b5a076c077126903661e183c50ada145c1ab834280ef01dc2878220818b145c0fb826103f9023e559813c80ef01dc04788d3132e26ac086407780ee023c000891480ef031406c808f021a03b403b897b0b0e0842076c08f081607040c8407780ee03b428b810d00a6023c14281eb12f226142c383f702fe2d3a076c053011e064437186c71cb2264a06cc05302f21b846cb808f1ce6234a062c08f11a502de0b6800a811f023c086819115821b8a047c10d02fe014c0c886e3011e1b1c6f68904811f04340c886e300a6023c0bb8e66811f02dc047810d00a6166c27382750189020628c808106ed02de2e08077008e023c038810d03221b8c44c866300a614642cd84e7016e0c543a581a511f2103453f40c582fe345a05bc0770b82011c000808f0b36109c05b87c108b5023e03b82dd018a04340c886e31132198c18a82851692020c37686851d32014c28c80d90b062b4c076879701b6038c09c88df0212061c07d8d9f0726070c31e862f074a046419b808f006a10cc47c40fb84560484152891e81db05fc08640d9821a064437188990cc601dc062831505ba074c1428b490d4e014c47188e901c6151c5a38ad3006a242416f82d7069e02241e440c585ba02de0f4810d03221b8c0bf8796814f0b7c105409396320632044c1c5042501de1cd81910dc6198c47f88170d3a0432030c5870aa9017e02981e507cd016e02d85cd05060ce40fb870104ca386c30d405b822a0a0c1558091056e016c1b782b7050602442e185cd0b820e4c0fd8ee714a216d202dc5c30b823cbc2e185c105ba020c6cf8ee7062501566fd85ab022901364cc817700b5011e28c816c806f0f7c6144033894612b404f403197a62f2424e82b28057001c4cb844d13d22cec486400788d238dc0038013858a0d12003c6771c6e163c2df80330c66001c45c868d10ca015412c80170056127c0da805f05d9001e01880330c6619dc71b80131bf63934381803709522c445388e371bf6001c14381eb0a0e131c01cc849101a1d3440b40378cee37ec0188149012600cc3198e4d08d6004c2c785bf04e203142b78071117e03b409b4031806618cc33b8e370026001c2c7846b1c9a050c0188271185e0314292824b00e200e470a8f95006e22fa018c633075612a40184033800e19dc0198dfb0476097412d80130a4a2afc493830b08aa0a641448453006a166c231877105461a0435380370e4201dc1df8113026e11041dd8c74806f01ac538871e8067) (ReplayFast.packedGroup 6 0x3861998c0d06e218da010c13f1bf610b4009802080e32f1465c80fd190100866fd828307c213745a885ab00aa0f6c2fd8637025a04e47218507098e0084387818502b601740e18bc480bb18ac01c40219bf60a0c1f084dd16a216ac02a83db0bf618dc09681391c861bec0a38ab302b6390c26e82d5034e2e2c6018bc516ea03840e8807107de11741928c0500420e0c02e41d193aa013c4bc41a7836a103c64c412d86de04b40a383ef006905761318032827f2d440a38f4680ab015408a85bf09ba04fc31a83b10df904fe2d586210ace13742c8861d061a187c1b4809104b63a0426240658a3213742c880cb03fe00cc37b806481970b6c171870f0a3213742c880b31dc6153c2d485a703a20f8c09f802f0196307c11a80331baa243c0ae413f805204fc05f81a70cfe2c3a0e8c519016616a4387854f08120f1c2b8859110b5073620c814c83973c4401a41c98d0a0a920e3c30f012e35ba0a4c59714f2027a08ec1bd133101b60368034816300a40588780812b0b740a440478bfa07242708fe7038e0a04023811d04d2025429a8b66838f3f9c0848001038203040e341c98002031408481c105e20c9a0e3c47500a23c6419340c9838201f403080c90111071622682fb07b107060a281c103d1070e0da8d1283832d440a28096837f0b6416d83ae837b0e5c00041bb80820f8a0dbcb51039505e60bc81c71d2200d2038c2f300e106d618880708343134c038419d89b201c20cac3fd00e1064e17a807083230fd4038418d885211820c5c4290799061e214835c82fb10a47064035887a00d20bcc34f006905c61a9803482db10dc01a416988ae00d20b3c439006905962e1803480bb0dec02e4151800e054208cc5bf023100de1648036829716ec3144149884e218a09ec14b000205242e48061027a0c9a0a5c07f08a201f20a4c05f089e01f209ec2dd00e213643a6413b8ada32f2097c5bf024302fc559411d8a3207aa089c7051be100060008a148223000415e410d800221b2084c001143103ee000880e81db000437940d380023aaa068c001120d031600084808183000461b40b7800206f2053c0011059025e0008192812b0004316408f80023162046c0010f39022600089e68103000449d407f8002265203ec0010ffd01e60008a1c80ef0004506406f80022882030c0011215017e00089c680a7038c76e40518002215a024c351142101061e180348013262c2248a008003014402080010092002403b859b1fce285c47e8121064d014603b800101d9012e28b8483182607141a4804a800307b4024828500c2145c0f5859b00a2109c028800106aa00242cd8275150901460e9804900c20004142878505ba0d0c170859b04ea165c28b81eb00121704270853f033a2c440e281890341012602481d300a20b740c8807700a6072437586c1140238143fd405183221b8c33180510219014e020804900c2074c2cd8001021a00240c886e309c2024c3318111012e014416e8a8100e20c0c13a89d880a3102c5ea807c8093012403080410a2e170403b81910dc61834028834100a61fd40c5405380c2010428b85c1068201dc004859b05ba01c42728eef0606014c4ee807705ea2842029c0530b361e6a028c0770092018408680410a2e170405b80510ffa1f8c1b287ea80a3064437186a70cc6014c2e0807700a2236c34e81770816011c14a405180ee0f4c7e388e4809301240c886e30d4e043403b808100a21f0c1e988e480a3064404086e30cc6043403b8e8f1f8e2a8c02887ca80930644371866300a601dc004810d0092044c49988c1124a1a740bb840b0012166c16e807109ca0c0c17a8d5080a3014c03b8cab0f85012608680770cbd010608681910dc6198c03b8ccb10910076427822f126d0026030847b0b82166c2cc80090ae2007402080010632149c2fa845303be26cc05c8517014e0ab2020c04100de007400480610e8a01041258249048a0644371866308f6012403e805f0e320934127817701b604f42058285018a16d40e1807f00a229e202fc03503221b846cb8e9500ee15d43ae808f131e39cc48940518e8a105c28b847b0eda14ac61a4049803a002403087450a2e01041258249048a064437186630b8205b4086824d02ee102c1168079050a09340bb80948083014c030847b00ee01043628a1680830184004801d08f60944028805f00e21704023824b0ae216640248083050a2aec02085b480bf0b7c16b8a7880930644024801d00c21704028804700be020603b89bd023a247a02fc053080e0222028c07700c20024124801d0092145412281910dc6198c23d85c10b36071c05c834f0432017c08682a9049e1d8407285368093007403082dd08f609440048249049615c40f78071009217042cd84e700a2011c13a86fd08ce2762028c59b05ba139c0308009048a0644371866300a2020200ec0090496092412281910dc6198c030847b0b3600741288515011a05840e380b9039a0d3c00080350102052c1718238811b018400e847b04a2002412582490ae2166c05380c1011a109c0f7408d80a601dc2cd8401011a166c27380610b8207542ff80610a2a014c2e0859b084e35f46108257034a0fea060c47b04a215c416b82df0539029e030859b03a60b74085408180ee213472588b0803b01bc0c886e30cc601dc00e813d02ee))) (q (q (ReplayFast.packedGroup 6 0x1c5a0f2c00d1e79078e006881c83c31dfc00041df801a0b320eec00d1031074e3a1800083a33fa400041cf871e00020e6c00d1d79071e0068a32838719dc00041c18a4200020dec3ab000106be0068f36834f215400041a59dc600020cbc00d0d4906463378000830338dc0004179801a18520b9c67b0001057e319800082bb0034720415b883a00020a7c5ad000105362d48000829717cc00041478bf200020a2c5a5000104fe2c98000827b1644000413988360002092c00d123d047600687cc821f003414d410d801a24d2085c00d1271042626e800081f7003411d40f78b560002078c00d126103b6006893c81c3003446140d382aa0f0201ec03d00010346006815e819301f43f340c580fa1f7a060c00d074502e620283f9112102de0068926814f01240bf8882812f0dd40e74075980e06e4000800d012e301c72188b91936040c6bc841d029a00040068c071936040c6bc841d06621fdc03a4097980e33340808d79066200040068c07199a04046bc841d0a7e357c0d78d7a812b16c4000408f82e607d2045c00d011e06ec0208877044a06146ee8385047638ec045408f800200340e6408d801a0a1429f8fbd0479022e0068185044a0e1411d8d0c8113003400080070299020e0068874810300340cb404b801a012a03ec001001a247c04089b1000e01f444d408181021af4231899f067a3812040c125113501fe0068ba080fb07a44e4807982ae238203bc30d195d01be006814c80432664470400d800209cc000800d1bf60cc4724400d8002008400680ef1bf610840e081b9171501a62838f2d155e112a006c001028e003202dc5890b16278a006c00d00ee00040108145001601a42db8e49098e01bc02d896f069a26e202dc0011c92131c0108145001601bc02d8837030226e2006c90d028a008400589c9000201bc2de857b1bf60fac2fd80e300c23a3c00680e11bce3f3203bc021028a002c03789b111f2091c03b8f0713b501de0a2800100de00844d8800b0af637ec1f585fb01c60184747800d01c2379c283872880d300042db806f1bf60fac2fd80e300c2111c006806880df01bc446802111360004450807701e222ac010800b1bf60fac7ee86a715ad01de01082e500df01e403b805b115a01bc4064079800201dc02d865900421434796800101e222ac010800b1bf60fac20a89531179016e00085fb00b6075203bc8ad0002008403b80f11156228444d82f90f7901de0ce8001004237ec21081c111421efc44d83b9167e240435588b50d760a4c654880c80df00046fd81b9033a18ac0c28bd10b562f12036cb8b036a3262010c0011c9200846fd841b09c5013e027884680d3141c0704063857e275a030c0e30822043a02fcb3b11f1015e6008d110352356a029c17f11f901462468000809b00042fc8b51000e10645d9801b0376012e07b818c808f01a4036402383722fc2000c00100de014c030839101110006026811d05ba0004084804b0002013408e82dd09be015c02883030b7e008c0ea85f5029e08c46c5402380c20c9c01180470299008e0e3807c800302242ca804d023a0b7401180510002042c03c4001823a16fc0ea85f5009a0b74000857709d2142402f80770322052a02fc11d0b7e0134020812f042d014e0238080804704f4026811d05ba00042bb802300c6023c06883270c02379c03080971d1d008e02680230239014605c804780a601e4028811d009a0854045800105ba136c02385950bee314c0c284e71a0603ec533806080a7014408e804d05ba042c023405180a60704028807901060c9a028c04708f6023405b804d00be010402981c100a20c9c03f813d02f205ec0538afa811b013402981c1064e1d2403c8083800205fc78d405f80be01fe0a2805280bf0c9c0648053837a0c9c02980c500c204344cc4053809a0b7427384db00a6022c0c284271375014e02682dd09b6139c14080531766109c11882bb1af9014e02682dd0c11012e0c98088808f3f9c023811d042a022c1938109000211d408e82150182014a023c06f009604f42db804702123f9c2708327000211d4026808900ee0d340de89a5188601fc03c850705ba170418181931a3a35d40d28dfd161620d2025c5b7008e04247f3805f064e0a04000804d011a01dc030834d14ce01fc03c80830096025202fc00108ea022c060832700a71224367866b0d3a0182026c32700c2017c026807d0b7a04fc526404d80c216f4026800b00a6017c2bc813f0b9619ac33a80d3062a0c9a069c04d00020184005813f064e03b44cc404d809a017c0308145027a04e4044405380be01fc226813f064e014c030404d864e0134069805f027a04fc32141118b6e0bf2026c13f00be0204088806f023a056c1938061009a0444037832700be056c09f808b1331044619380810bbe017c09f80610222057403f844d00a50576030829f1a0201420adc00b08820c3a09fc08900c2017c2e4813996760c9a08ec07f0272112403080c5023a0c9a09cc08900fe01dc1878443064e15ec03085bd018a371c09c8051064e3eac030413980ee17d409c822d00f2000423b80c5061e0ef40308327048e02342de8143173a04247f3858d06b504e603b830f00fe110c0308327018a025c76e40e1850602ca002c4b5000a0fba010c05509ba37ec2fd8b5101c20082096c15d1ba9) (ReplayFast.packedGroup 6 0x140108209000601bc11b81f705c9000e07d801d0296008410481850006004c0a880bd003d004e00e801303010086044800500060074003820f02f207fc3b8802107c60f1c0c18865050a061409b4021800e07fc001801d004222ac02280b9000e002c0c084c7185e296c0bb8719038622b2022c089000e07fc001801d029616fc0ea8045030a30ba022c021000e22ac2028837112a049434188968043022400381ff008a07dc02780e3000e002c4dc817f18da0082027c089000e07fc02281f700160014001801d0302131c0ac8177009e01744dc8c6d0186270202ec007080a23e46198998809f2e5464b81a3191d01160028003008a038c0c28158808b00740c084c7024a01fc1528681106e39744dc4005803a01140a58209009e001440688b3115a1a0c0414005809e001c002800b003a050c06d87970d0201740f18c4b00320a9202ec99915f623f42a480aa809f0014077804f029608b2027c005003a01140a582090b7e04fc1808f94808b0cac002c0cd0002001c0a585bf000a181c0594005827e01140a5800505ba16fc0ed82770a36013c00381fe809f02840fa4005809e00740c085bf0112039c074800709c600140d582db0415001600085bf027e0c7412a8004809f007404480e701d2000c0278b61049229dc5228034809f000400e8047027e16fc04480e701d201140a582550236087c02882dd148a072a022c01d00060604003813f008a010443b8047009e22fc11f80e700dd013e27188cf18610116003802d82f212d2001c001003a06042df813f04b6057c1d08155019a00042df813f003a060412d815f0742055404480030952052c113836302de05ac0168029000e01140c5816d0a06176c0d74045800204fc00e825b000a06ea00ec00101ee011400e8001000e04fc0ff846d04b6001200ec00703fe000407b8045000e11b400e80cd02ce05b4027806f050a06ba027c001008a03dc236825b02be089c003805d08420074066856d076e16fc09f8257023606f412f850d065a002c1f5806f03ca06bc32880a50bb6140c03d8f2d05da013c01f86b704de205202ec001008a03dc00383db003a07fc23640458b7e04fc02283db024101160c28045000e052c2df8421065a01740328519031204c403b406580ba0b24099405d808a16fc09f80bf0311013e003800b115626c40b08b391e290016003814b0009007600085bf04b60bfc0af4019845e00bc42c8007108e052c1238129106e006409c817305ba060400e80f902862fb426382f701850066000822f0e4e001c4238129106e07c41fc81b9003203dc0c280f9028606745e84019800e01bc1008151183a006402788631055015e2c5828b048e1dbc089402f81f239943308d97071607c2013c22f102d008e00a8017800e01f42278017040e05fc3408693039a0a8200bc007089e22f44338fb10d023d844504015800e22b450b815711f9003e56e822d17d90006007819100020cc404a4001812a003c00080070841000600a800f000e052c2df813f012a0f6c1f0812f042a2e340d580011c86015c04f80d50e4a009c00b802f019e06fc03a807105aa07fc3b8817f0046023407c4027801e05f40b44001801e16fc04a83db042a04fc0978191000207ec09681bc8003003c003809507b6000416384b50069000604a800f0b7e0f6c00a8215027e04bc0c88017029229e417480010946019200bc00f012a08541ed813f025e001c2df83e10322131c00b803f10ca01bc038808d00d2017200ac095002a009c0e982ea80af003c0c8888f0645003e036800f042e07bc0f5809502b6051c08a84e301522194447805703f6019c03583a700ea035c5e281e903aa050a035c1ef012a056c17240578152025410b815b03d6138c08a813f022e027c0cf819904c6019c0cb805680cf02540ad81ef0ef5015e02b808700d6019c3f4814103cd021e10b876d010d067e7eb82670452043a054c095042e056c0f584e3022a04fc25784a1094e02a40d387d51baa38bc0d640a9827e08440d64087842e003c0f781e880db085c04a815b03de302a007c095042e06d4049800f02b617b2007c09502b607ac27181ef0ef632040f5809502b62e2c054819f03f6003c257808700da01d20dac217036a03ec04a815b030a06e45e281dd02fe24645f841b5812a056c07d80f90bda325206bc1b501ad085e060809481330c1c04c82908393195c34980610d5e06a40e4421589c606420a1c62b06bd025604a81428387310c2648475116506b60d68f448287070c08cc17908bd035e1c48d5c81ab035c06a809e80ef00b4014818b02da0dda032c0fb1ba900663c68065013201dc0a1801880ef3d1c032c0b5023201943c681ab006e0042032c4e30301007e00f8077185d00660c680190375007e2b48caf088a007a019c25700650036006826c8003019400040cb8196000202ac055000104660068118800f001c0004093801a024a00ec00d003900ae0158000836f06dc00040ab81560002109c2c1000108460068cb4841f00347de420b801a0df2104c359000103ae00680ea826704cc0004011800200340084151800200340a840f9801a03e2102c00d1e9908060068bfe83ff003429f41fd801a12c20fdc00d174907de567800083e3003455f4117801a045a0f7c9ad000107b60068aba83d72af400041e7801a)) (q (ReplayFast.packedGroup 6 0x40c00f8bed05ba009c63f80ef026a02ca013c0010012006c012801f03c6040c26380f90e9e2462012c143030a03ec2638bc301f200940c78329004d00960d98d87056619244068bed0f2e038c16e88368047141c00480010286061407d851d003e2f0c07c83290061007e00480010286061407d801b098e040c080801f196e22e463f401f828603e455486cf0cd6094c48c80828037002401680010026131c248851d01f606140a18d0d01f230bc5e7801b162200942838cbb155203f43678c870cd63854626878a803717046178bcf1622009428082d3197600a407e820f03be321c09a81a4802f0074009849100a100260008009037200b428b85c1003a131c00d886711ce005c01183ed003d005e070886700a623f409180dd0f2e094c35e866718e61aec47c8aa9002e0b74633401b805e006c086839113b9006e00084c708ea05fc00d40098012219c017c08307222282004c001001200bc0bf810c805f0384263831b0932043400dc20d0d39002601685170b82000400e800901c6037400d86650047238480387c48037002406e802d0a2e1704000801d02fe006c80387fa8037038c4dc40098012055c0294009805a145c2ef809b0002006c00984c70cca094c33386690cc6193430586810366063c00488e7020a0a8408380f50512065445f8270801319944708665005a002409181cf0016049c00f40098cca23f412986630d02199c35d802d0002131c55485c9001200bc011801e805f0ecc150402d8a3e22d408585df092201240bf86651209009e5df849d179100060138001005a06840dc802f06562e5a017c1b903d20b940f6814317a100b601380010ef5009e0138001137204fc45681c10016049c5004027807a000401388ab02fe018a013c0330002002c013889b080a05d4384402780660004005817f0013199409388e08003147c24885df0b6e14740db800900020b74013885f009228240168992804f304c0db809300de04e416e80d910d1000600484910a3a024c01380010a2e02640d081b9005e22844ee817f17a100be0d08193182d000628f81a1092200044f2402789221f541828ab302c606e41f84009806616dc00481a1028607f448c802f004d00260db82dd02722fb401a88ad109200242bd8f08806b050c0c28bed092213340e181fd1a4225a41fc83868067124401981a1016e00060c9819503720c0c00040338a3e124428e813f03820574085808301e200d40a785d300660b7405b810d07f213340bf8d2102760482019c13f038200ca01ac139006702dc092800b16760382016c4cd0699007e3e281cf11f10046008801f005a06ea00fc01100660f8c2b183c70ada06ec16e82e105b2001400381c1098e21946138ba7031a0de41cc8dcb03f6054c01a818f02c6007c58885051f7e227401b80a7007606a402c8ac719c60b0c6ab403b97322ebc07f8c22806f0f8c2b6850515ba2e9c0038037091e1b3c32781b1036602bc1578ac717de0b0c66f403781d601246418d2302062f4a01ac01107c6158c00381bb031a028c1e388650ae2043c138403385b20014184832903c205e2008c2d9000a2344008400184260002014c1d90001009612f8000803f096c000401d829a000200dc1450001004e07b80008023003416e82d900260f7c021801b0022071c339401185ba007400881ca803b004401a800102e205140ed804705ba00ec45c8005000622fc00f845f013e00a405884fb03be03440fa819b011609c402d82891be21c2c3428c2f07ca0a8405b401b801a0b7416c801b003a00041ef8043028a000c02580e7003e02740c6401f917e08fa00dc01b017605440fd818c8037003416e82d900360076339813f0382081200dc00105ba0b6400983df008622e40028145029a0c04069801b004a04d413880b30d7e024c28d401b8002076c01d8005004a04d412a80b3013e146c0478484802717040b28187012238c473d401182563ba2006c005038e138c08f4005800204f400980f7021200fc006800500aa2bb453d801100360c74056874704ae3f5c726801e802300040098109001a1bec57680f7000a0f8c00e81f2800b00340028012801b000400880130212302c07b832b10ca0032008c0010026053407b8055008a004401980410256039c074800100aa0534703800305b604241b68037035600d46e5818c808300040098055029a00cc703800301ee012c079804106da00d2019c001002603dc02a814d008a0044084803f1c2a061407d85db0f2200dc019801e808b00040098055021205340638bb2807f004c084865a807323840bf86648027004c234813d029e051c0bc818108bd0036022804d007e00340c280fb098e04fc2b68571009e09c403984a903ae29c455b8f2d0071013e000800d030a03ec12d8136808b0004022800d030a03ec0198136809b0004022814d001a00fc05a809717f900461f182e30022025c042403f821200141f183c505d2007601f8010801b0004084814d008a003400e806f009e031c026404f800204240a682e5001b011400181d50a3201bc0ef81a5021e031c44e804f019200340dc8b94801b000c3ca8a2501be0a2c006404f85f6065406240458c423a5c308401d8026007400240218006272200ec28502122dbc1e2805501961c54008401380060462002c10905c9000e0a58007003a) (ReplayFast.packedGroup 5 0x280190002002400b80e3000e005c00181570002240a001c0010006286a004c00d13810016002801a800f005c0868013001a00240bf8125098e090c08e80e114ce0dac085822d03c50006003810d001a005c0038003001e002c00089b9140a10140e489de800300840008405140100060068001001610443828afd051623f2007c015002e004400387fb000612440e785350092007c007801c803f002413c81d4801f0024007801f133a008600689b8803f15ec08888fc802b048c037800d000e005c091807d01ca0052008c0070022000c50b4011803e0044003801701f2038c00b81431d96094a00fc0070219004600b8011001a2b1400b4011801a049400085890bd22382003c00d003e04940038001002e16240bf85e90022008428788c88043003400f8125000e000400b858902fe17a426680110b6e132400687a280230024006801f024a001c0008589002e13340bf85e9004200440ea822d11be080c1778289066e0242010c00d003e04940038001002e16240bf85e9001a04943418812800f007c00b8011000e0084001800d10761c344714007802e007c00689c9001a05fc2668007001631b40614021801200340fb822d11c6133453389c4803f005c0718017099a1d3a00ec00d1372285c00381291401006e271801280330424009c00d00260064071801b1372003401c81248037003400c801301c6008200cc01b010200340018019001622ac45e889b080a2a84450401980322284001880d117a020c4a1858b0d21006600d80191141006e00188bc8033003444d858b1be20fcc00987050d4e00647ee888c80330034382814703d21a9c54e83168027004c00bc867000600bc45e4013801a004c09280b707e60ee4086800d024a05fc1534013801a004c005801d0036017c4eb4013803a005c09f81c105f6004c00c881711ce05ec1dc82a680333a3c00c828c8027007409f81c105f606e400f8147002e004c0e781570f89007e22780608027007400b801f02ae007417d80170b6e2414009850911f9004e00981f908820c5c3e2401f801a0bec00f850b0f46004a00fce8f0cd21ab40e2805712f100760068079002d006e00b8129001a01e200bc00d0006272400b80030036051c00e83b907e600ac00f890d14d62cec0b2844f03aa200200fc85902f60a9a00ec00313d1006e4f4800d00160fcc0e48a0e802f000c0764013888e152c2a68b3c80230324006c003001a04e4008400d801a04fc00481d10182053a006c013001900260a5814702f2051c22f40018002005c00480010286061407d801b005a170400e8023004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25251 : (runProg 6 (evenMask 217) (s25251,get4 s25251 0) p25251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h56 h64 h68 h76 h80 h84 h90 h91 h93 h98 h107 h110 h111 h114 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u79 := (R u111 (R u80 (R u71 Z740 71) 80) 111)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s25251 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5055 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,(R (R (R Z5840 u56 56) u114 114) u120 120),Z1129,Z1129⟩,⟨Z2253,(R (R Z6839 u28 28) u68 68),Z2253,Z2253⟩,Z3319⟩,⟨⟨Z292,(R Z5361 u90 90),Z292,Z292⟩,⟨(R u126 Z1541 126),Z6084,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2550 121),(R Z7085 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3615⟩,⟨⟨(R u12 Z555 12),(R Z5577 u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1813 u107 107),Z6434,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2769,Z7508,Z2769,Z2769⟩,Z3880⟩,⟨⟨Z882,(R (R Z5729 u56 56) u120 120),Z882,Z882⟩,⟨(R u7 Z1990 7),(R Z6732 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z7787,Z3018,Z3018⟩,(R (R Z4662 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5249 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1169 71),(R (R Z5872 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6879 u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3386⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6180,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2642,Z7141,Z2642,Z2642⟩,Z3689⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5615,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1839 u34 34),Z6500,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R Z2848 u56 56),Z7562,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4230 u114 114)⟩,⟨⟨(R u20 Z974 20),(R Z5759 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2053 u56 56),(R Z6753 u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3094 u28 28) u64 64),Z4927⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5288,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5984 u68 68),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2354 62),Z6900,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3501⟩,⟨⟨Z387,(R (R Z5515 u93 93) u114 114),Z387,Z387⟩,⟨(R u1 Z1672 1),Z6276,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,Z7223,Z2663,Z2663⟩,Z3762⟩,⟨⟨(R u80 Z798 80),Z5661,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1894,(R Z6554 u28 28),Z1894,Z1894⟩,⟨(R u57 Z2938 57),(R Z7596 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4398 u93 93) u114 114)⟩,⟨⟨Z1049,(R (R Z5780 u56 56) u120 120),Z1049,Z1049⟩,⟨(R u57 Z2102 57),(R Z6794 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5332 u90 90) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1376 91),(R Z6024 u68 68),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u111 (R (R Z2453 u79 79) u107 107) 111),(R Z6994 u28 28),(R u111 (R (R Z2453 u79 79) u107 107) 111),(R u111 (R (R Z2453 u79 79) u107 107) 111)⟩,Z3563⟩,⟨⟨(R u12 Z454 12),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u98 Z1753 98),Z6380,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7322 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3858⟩,⟨⟨(R u1 Z830 1),(R (R Z5702 u56 56) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1924,Z6688,Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z7693 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4506⟩,⟨⟨Z1105,(R Z5807 u107 107),Z1105,Z1105⟩,⟨(R u98 Z2177 98),(R Z6813 u68 68),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3229,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5201 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1139 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u12 Z2257 12),(R (R Z6844 u28 28) u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3333⟩,⟨⟨Z296,(R Z5366 u90 90),Z296,Z296⟩,⟨Z1553,Z6118,Z1553,Z1553⟩,⟨Z2582,Z7096,Z2582,Z2582⟩,Z3642⟩,⟨⟨Z599,(R Z5583 u93 93),Z599,Z599⟩,⟨(R Z1817 u107 107),Z6450,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2777 62),Z7515,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3885⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5739 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2010 71),(R Z6737 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),Z7825,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4684 u56 56) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5256,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1175 71),Z5918,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,Z3425⟩,⟨⟨(R u7 Z335 7),(R (R Z5397 u90 90) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1637,(R Z6196 u28 28),Z1637,Z1637⟩,⟨Z2646,Z7159,Z2646,Z2646⟩,Z3710⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5623 u107 107),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u98 Z1847 98),Z6512,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2863,(R Z7578 u28 28),Z2863,Z2863⟩,Z4252⟩,⟨⟨(R u20 Z982 20),(R (R Z5765 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2067,(R Z6758 u68 68),Z2067,Z2067⟩,Z3115,(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5300 u56 56) u114 114) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5990 u28 28) u68 68),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u62 Z2362 62),Z6948,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3509⟩,⟨⟨(R u65 Z418 65),(R Z5532 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6350,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2668,Z7244,Z2668,Z2668⟩,Z3778⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z5673 u107 107),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1899,Z6580,Z1899,Z1899⟩,⟨(R u57 Z2942 57),Z7619,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩,⟨⟨Z1072,(R (R Z5787 u56 56) u120 120),Z1072,Z1072⟩,⟨(R u121 Z2126 121),(R Z6799 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 Z3191 62),Z4983⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5338 u90 90) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z1389 91),Z6031,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 (R u80 Z2487 80) 111),Z7039,(R u111 (R u80 Z2487 80) 111),(R u111 (R u80 Z2487 80) 111)⟩,Z3569⟩,⟨⟨Z484,(R (R Z5558 u93 93) u107 107),Z484,Z484⟩,⟨(R (R u98 Z1761 98) u114 114),Z6394,(R (R u98 Z1761 98) u114 114),(R (R u98 Z1761 98) u114 114)⟩,⟨Z2719,(R Z7357 u28 28),Z2719,Z2719⟩,Z3862⟩,⟨⟨(R u65 Z847 65),Z5709,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1951 98),(R Z6713 u68 68),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2959 121),Z7719,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4544 u56 56) u120 120)⟩,⟨⟨Z1113,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1113,Z1113⟩,⟨Z2213,(R Z6818 u68 68),Z2213,Z2213⟩,(R Z3237 u47 47),Z5020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5207 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2261 12),(R Z6863 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3373⟩,⟨⟨(R u7 Z317 7),(R (R Z5373 u90 90) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1574 u27 27),(R Z6132 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2613,Z7107,Z2613,Z2613⟩,Z3649⟩,⟨⟨Z620,(R (R Z5595 u56 56) u120 120),Z620,Z620⟩,⟨Z1825,Z6468,Z1825,Z1825⟩,⟨(R u62 Z2790 62),(R Z7522 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4066 u93 93)⟩,⟨⟨(R u20 Z921 20),(R (R Z5744 u56 56) u120 120),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6742 u68 68),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u121 Z3046 121),(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5268 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1199 20),(R Z5960 u68 68),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2318 u47 47),Z6890,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3433⟩,⟨⟨(R u7 Z341 7),(R (R Z5407 u90 90) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1643,Z6240,Z1643,Z1643⟩,⟨Z2651,Z7169,Z2651,Z2651⟩,Z3716⟩,⟨⟨Z684,(R (R Z5635 u56 56) u120 120),Z684,Z684⟩,⟨(R u98 Z1858 98),Z6519,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2868,Z7584,Z2868,Z2868⟩,(R Z4296 u90 90)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5771 u56 56) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z2079 u120 120),(R Z6765 u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3120,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5307 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1312 u28 28),(R Z6004 u68 68),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2368 62),(R Z6961 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3519⟩,⟨⟨(R u65 Z427 65),(R Z5538 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1701 65),Z6358,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2675 20),Z7261,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3805⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),Z5685,(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1909,Z6632,Z1909,Z1909⟩,⟨(R u57 Z2946 57),(R Z7633 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4448 u114 114)⟩,⟨⟨Z1076,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1076,Z1076⟩,⟨(R Z2157 u34 34),(R Z6804 u68 68),(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u126 Z3200 126),Z5002⟩⟩,⟨⟨⟨Z267,(R (R Z5346 u90 90) u114 114),Z267,Z267⟩,⟨(R u91 Z1393 91),Z6052,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u80 Z2500 80),(R Z7043 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3594⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5563 u56 56) u93 93) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,⟨Z2740,Z7494,Z2740,Z2740⟩,Z3868⟩,⟨⟨(R u65 Z854 65),(R Z5718 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1962 98),(R Z6719 u68 68),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2963 121),(R Z7749 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4582⟩,⟨⟨Z1119,Z5821,Z1119,Z1119⟩,⟨Z2245,(R (R Z6829 u28 28) u68 68),Z2245,Z2245⟩,Z3259,(R Z5030 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5241 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1161 71),(R (R Z5866 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2280,(R Z6868 u68 68),Z2280,Z2280⟩,Z3380⟩,⟨⟨(R u71 Z322 71),(R Z5378 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1597 91),Z6154,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2626,(R Z7130 u28 28),Z2626,Z2626⟩,Z3658⟩,⟨⟨Z632,Z5609,Z632,Z632⟩,⟨Z1835,Z6492,Z1835,Z1835⟩,⟨(R u126 Z2818 126),Z7547,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4204⟩,⟨⟨(R u91 Z961 91),(R Z5754 u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z6747 u68 68),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u121 (R u91 Z3059 91) 121),(R (R Z4712 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5275,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1229 u84 84),(R Z5976 u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u111 Z2334 111),Z6895,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3447⟩,⟨⟨(R u71 Z364 71),(R Z5414 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1650,(R Z6256 u28 28),Z1650,Z1650⟩,⟨Z2658,(R Z7205 u28 28),Z2658,Z2658⟩,Z3739⟩,⟨⟨(R Z703 u110 110),(R (R Z5647 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1876,(R Z6536 u28 28),Z1876,Z1876⟩,⟨(R Z2874 u120 120),(R Z7591 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4312 u90 90)⟩,⟨⟨Z1032,(R (R (R Z5776 u56 56) u114 114) u120 120),Z1032,Z1032⟩,⟨(R u57 Z2086 57),(R Z6772 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5311 u56 56) u120 120),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u91 Z1370 91),(R Z6014 u68 68),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 (R (R Z2449 u79 79) u107 107) 111),Z6980,(R u111 (R (R Z2449 u79 79) u107 107) 111),(R u111 (R (R Z2449 u79 79) u107 107) 111)⟩,Z3525⟩,⟨⟨Z436,(R Z5544 u93 93),Z436,Z436⟩,⟨(R u98 Z1740 98),Z6366,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u20 Z2682 20),Z7283,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3825⟩,⟨⟨(R u1 Z823 1),(R Z5693 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,Z6652,Z1920,Z1920⟩,⟨(R u121 Z2951 121),Z7683,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4480 u107 107)⟩,⟨⟨Z1088,(R Z5800 u107 107),Z1088,Z1088⟩,⟨(R Z2162 u34 34),(R (R Z6808 u28 28) u68 68),(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u126 Z3206 126),(R Z5006 u114 114)⟩⟩,⟨⟨⟨Z287,(R Z5355 u90 90),Z287,Z287⟩,⟨Z1464,(R Z6064 u28 28),Z1464,Z1464⟩,⟨(R u57 Z2518 57),Z7052,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨(R Z519 u27 27),(R (R (R Z5569 u56 56) u93 93) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1787,Z6416,Z1787,Z1787⟩,⟨Z2761,Z7499,Z2761,Z2761⟩,Z3876⟩,⟨⟨(R u20 Z866 20),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1977,(R Z6725 u68 68),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7759 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4614 u107 107)⟩,⟨⟨Z1125,(R (R Z5835 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u12 Z2249 12),(R Z6834 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u126 Z3302 126),(R Z5042 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5195 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1132 7),(R Z5841 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,(R (R Z6841 u28 28) u68 68),Z2254,Z2254⟩,Z3321⟩,⟨⟨Z293,(R Z5363 u90 90),Z293,Z293⟩,⟨(R u126 Z1542 126),Z6100,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2551 121),Z7088,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3616⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1814,Z6435,Z1814,Z1814⟩,⟨Z2770,Z7510,Z2770,Z2770⟩,Z3881⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5732 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z6734 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),Z7792,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5250,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1171 71),Z5878,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6880 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3388⟩,⟨⟨(R u71 Z332 71),(R (R Z5389 u90 90) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6188,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2643,Z7153,Z2643,Z2643⟩,Z3690⟩,⟨⟨Z652,(R Z5617 u107 107),Z652,Z652⟩,⟨(R Z1842 u34 34),Z6506,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R Z2849 u56 56),Z7563,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4239⟩,⟨⟨(R u20 Z976 20),Z5761,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2055 u56 56),(R (R Z6754 u28 28) u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3097 u28 28) u64 64),Z4929⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5289 u56 56) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5986 u68 68),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),Z6903,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3503⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1674 1),Z6280,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2664,Z7227,Z2664,Z2664⟩,Z3763⟩,⟨⟨(R u80 Z799 80),Z5665,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1895,(R Z6562 u28 28),Z1895,Z1895⟩,⟨(R u57 Z2939 57),Z7613,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4400 u93 93) u114 114)⟩,⟨⟨Z1053,(R (R Z5783 u56 56) u120 120),Z1053,Z1053⟩,⟨(R u121 Z2115 121),(R Z6795 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4973 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5334 u90 90) u93 93) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1378 91),(R Z6028 u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2454,(R Z6996 u28 28),Z2454,Z2454⟩,Z3564⟩,⟨⟨(R u12 Z456 12),(R Z5550 u93 93),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u98 Z1756 98),Z6382,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7352,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3859⟩,⟨⟨(R u65 Z840 65),Z5703,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1926,Z6694,Z1926,Z1926⟩,⟨(R u121 Z2956 121),(R Z7695 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4508⟩,⟨⟨Z1107,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1107,Z1107⟩,⟨(R Z2185 u110 110),(R Z6814 u68 68),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R Z3232 u47 47) u64 64),(R Z5015 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5204 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),(R (R Z5847 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2258 12),(R (R Z6846 u28 28) u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3337⟩,⟨⟨Z297,(R (R Z5367 u90 90) u114 114),Z297,Z297⟩,⟨Z1557,Z6124,Z1557,Z1557⟩,⟨(R Z2584 u34 34),(R Z7097 u28 28),(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3644⟩,⟨⟨Z606,(R (R (R Z5584 u56 56) u93 93) u120 120),Z606,Z606⟩,⟨Z1818,Z6452,Z1818,Z1818⟩,⟨(R u62 Z2780 62),Z7516,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3886⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5740 u56 56) u114 114) u120 120),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z6738 u28 28) u68 68),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z3030 57),Z7828,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5265 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,Z5930,Z1182,Z1182⟩,⟨Z2304,Z6887,Z2304,Z2304⟩,Z3427⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u80 Z1638 80),Z6200,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2647,Z7163,Z2647,Z2647⟩,Z3712⟩,⟨⟨(R u80 Z679 80),Z5625,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1850,Z6514,Z1850,Z1850⟩,⟨Z2864,Z7581,Z2864,Z2864⟩,(R Z4264 u90 90)⟩,⟨⟨(R u20 Z983 20),Z5766,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2069,(R Z6759 u68 68),Z2069,Z2069⟩,Z3117,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5301 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5992 u28 28) u68 68),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u62 Z2364 62),(R Z6949 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3510⟩,⟨⟨(R u65 Z421 65),(R Z5534 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6352,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2669,(R Z7250 u28 28),Z2669,Z2669⟩,Z3780⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1900,Z6584,Z1900,Z1900⟩,⟨(R u57 Z2943 57),Z7623,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4414 u93 93)⟩,⟨⟨(R Z1073 u93 93),(R Z5789 u107 107),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2128 121),(R Z6800 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5339 u90 90) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1390 91),Z6032,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 (R u80 Z2489 80) 111),Z7040,(R u111 (R u80 Z2489 80) 111),(R u111 (R u80 Z2489 80) 111)⟩,Z3570⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5559 u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R u98 Z1762 98) u114 114),Z6398,(R (R u98 Z1762 98) u114 114),(R (R u98 Z1762 98) u114 114)⟩,⟨Z2723,Z7393,Z2723,Z2723⟩,Z3863⟩,⟨⟨(R u65 Z849 65),Z5710,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,(R Z6714 u68 68),Z1954,Z1954⟩,⟨(R u121 Z2960 121),Z7723,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4546⟩,⟨⟨Z1114,(R Z5817 u114 114),Z1114,Z1114⟩,⟨Z2242,(R (R Z6819 u28 28) u68 68),Z2242,Z2242⟩,(R u111 Z3245 111),(R (R Z5023 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5225 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5857 u56 56) u114 114) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2262 12),(R Z6864 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3375⟩,⟨⟨(R u71 Z318 71),(R Z5374 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1579 u27 27),Z6136,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2619,Z7114,Z2619,Z2619⟩,Z3651⟩,⟨⟨Z621,(R Z5602 u114 114),Z621,Z621⟩,⟨Z1826,Z6472,Z1826,Z1826⟩,⟨(R u62 Z2792 62),(R Z7524 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4098 u114 114)⟩,⟨⟨(R Z943 u27 27),(R (R Z5747 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2019 71),(R Z6743 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u91 Z3048 91) 121),Z4704⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5269,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1206 u56 56),(R Z5964 u68 68),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2319 u47 47),(R Z6891 u28 28),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3437⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u80 Z1644 80),Z6244,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2652,Z7202,Z2652,Z2652⟩,Z3725⟩,⟨⟨(R u80 Z689 80),(R Z5638 u114 114),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1861,Z6526,Z1861,Z1861⟩,⟨Z2869,Z7586,Z2869,Z2869⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z5772,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z2081 u120 120),(R Z6766 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3123,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5308,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6008 u68 68),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u111 Z2430 111),Z6967,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3521⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1703 65),Z6360,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2676 20),Z7273,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3806⟩,⟨⟨Z811,(R Z5687 u114 114),Z811,Z811⟩,⟨Z1911,Z6636,Z1911,Z1911⟩,⟨(R u57 Z2947 57),Z7639,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4452⟩,⟨⟨Z1077,(R Z5795 u107 107),Z1077,Z1077⟩,⟨Z2159,(R Z6805 u68 68),Z2159,Z2159⟩,(R u126 Z3201 126),(R Z5003 u107 107)⟩⟩,⟨⟨⟨Z268,(R Z5348 u90 90),Z268,Z268⟩,⟨(R u91 Z1427 91),Z6056,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2507,Z7044,Z2507,Z2507⟩,Z3595⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5565 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1767,Z6408,Z1767,Z1767⟩,⟨Z2741,Z7495,Z2741,Z2741⟩,Z3873⟩,⟨⟨(R u65 Z856 65),(R (R Z5719 u107 107) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1963 98),(R Z6720 u68 68),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2964 121),(R Z7750 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4594 u107 107)⟩,⟨⟨Z1121,(R (R (R Z5825 u56 56) u114 114) u120 120),Z1121,Z1121⟩,⟨(R u12 Z2246 12),(R Z6830 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u126 Z3291 126),(R (R Z5033 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5243,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1163 71),(R (R Z5867 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2282,(R Z6870 u68 68),Z2282,Z2282⟩,Z3382⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1603 u79 79) u93 93),Z6168,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨Z2630,(R Z7132 u28 28),Z2630,Z2630⟩,Z3661⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5610,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1836,(R Z6494 u28 28),Z1836,Z1836⟩,⟨(R (R Z2821 u114 114) u120 120),Z7548,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z4208⟩,⟨⟨(R Z966 u84 84),(R (R Z5755 u107 107) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2030,(R Z6750 u68 68),Z2030,Z2030⟩,Z3071,(R (R Z4722 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5276,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5978 u68 68),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u111 Z2336 111),Z6896,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3454⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u80 Z1651 80),Z6260,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2660,Z7211,Z2660,Z2660⟩,Z3756⟩,⟨⟨(R u7 Z716 7),(R (R Z5650 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,(R Z6544 u28 28),Z1879,Z1879⟩,⟨(R Z2875 u120 120),(R Z7592 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩,(R Z4376 u93 93)⟩,⟨⟨Z1044,(R Z5777 u114 114),Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R Z6773 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4948 u90 90)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5327 u90 90) u93 93),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u91 Z1372 91),(R Z6015 u68 68),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 (R (R Z2450 u79 79) u107 107) 111),(R Z6982 u28 28),(R u111 (R (R Z2450 u79 79) u107 107) 111),(R u111 (R (R Z2450 u79 79) u107 107) 111)⟩,Z3531⟩,⟨⟨Z440,(R (R Z5545 u93 93) u114 114),Z440,Z440⟩,⟨(R u98 Z1743 98),Z6374,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u20 Z2686 20),Z7289,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3830⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1921,Z6656,Z1921,Z1921⟩,⟨(R u121 Z2952 121),(R Z7688 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4486⟩,⟨⟨Z1095,(R Z5801 u107 107),Z1095,Z1095⟩,⟨(R u98 Z2164 98),(R Z6809 u68 68),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u126 Z3208 126),(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨Z288,(R Z5356 u90 90),Z288,Z288⟩,⟨(R Z1469 u30 30),Z6068,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2544 121),Z7082,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3611⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z5573 u93 93) u114 114),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1788,Z6424,Z1788,Z1788⟩,⟨Z2764,Z7500,Z2764,Z2764⟩,Z3877⟩,⟨⟨(R u20 Z875 20),(R Z5724 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u7 Z1981 7),(R Z6726 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7761 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4636⟩,⟨⟨Z1126,(R (R Z5836 u56 56) u120 120),Z1126,Z1126⟩,⟨Z2250,(R Z6835 u68 68),Z2250,Z2250⟩,(R u126 Z3303 126),(R (R (R Z5044 u56 56) u114 114) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5196 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z1135 7),(R Z5842 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2255 12),(R (R Z6842 u28 28) u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3326⟩,⟨⟨Z294,(R (R Z5364 u90 90) u107 107),Z294,Z294⟩,⟨(R u126 Z1546 126),Z6108,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2556 u114 114),Z7090,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3619⟩,⟨⟨(R (R (R u12 Z567 12) u16 16) u28 28),(R (R (R Z5581 u56 56) u93 93) u120 120),(R (R (R u12 Z567 12) u16 16) u28 28),(R (R (R u12 Z567 12) u16 16) u28 28)⟩,⟨(R Z1815 u107 107),Z6442,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2771,(R Z7512 u28 28),Z2771,Z2771⟩,Z3882⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5735 u56 56) u120 120),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1996 7),(R Z6735 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z7819,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5251,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1172 71),Z5898,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6883 u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3390⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5390 u90 90),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6190,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2644,Z7154,Z2644,Z2644⟩,Z3696⟩,⟨⟨Z657,(R (R Z5619 u107 107) u114 114),Z657,Z657⟩,⟨(R Z1844 u34 34),Z6508,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2850 u56 56),Z7566,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4240⟩,⟨⟨(R u20 Z977 20),(R Z5762 u114 114),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2057,(R Z6755 u68 68),Z2057,Z2057⟩,Z3106,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5292 u114 114),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1235,(R Z5988 u68 68),Z1235,Z1235⟩,⟨(R u62 Z2358 62),Z6905,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3505⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6288,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2665,Z7234,Z2665,Z2665⟩,Z3775⟩,⟨⟨(R u80 Z800 80),(R Z5666 u114 114),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1897,(R Z6568 u28 28),Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z7614,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4404 u93 93)⟩,⟨⟨Z1056,Z5785,Z1056,Z1056⟩,⟨(R u121 Z2117 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3181 62),(R (R (R Z4976 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5336 u90 90) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1384 91),Z6029,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),Z7018,(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,Z3566⟩,⟨⟨Z459,(R (R (R Z5553 u93 93) u107 107) u114 114),Z459,Z459⟩,⟨(R (R u98 Z1759 98) u114 114),Z6384,(R (R u98 Z1759 98) u114 114),(R (R u98 Z1759 98) u114 114)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7355 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3860⟩,⟨⟨(R u65 Z843 65),(R (R Z5705 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1927,Z6710,Z1927,Z1927⟩,⟨(R u121 Z2957 121),Z7714,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4520 u107 107)⟩,⟨⟨Z1108,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1108,Z1108⟩,⟨Z2198,(R Z6816 u68 68),Z2198,Z2198⟩,(R Z3233 u64 64),Z5017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1143 7),(R (R Z5850 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2259,(R (R Z6847 u28 28) u68 68),Z2259,Z2259⟩,Z3341⟩,⟨⟨Z298,(R (R (R Z5370 u56 56) u90 90) u120 120),Z298,Z298⟩,⟨Z1568,Z6126,Z1568,Z1568⟩,⟨(R Z2585 u34 34),Z7102,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3645⟩,⟨⟨Z609,(R (R (R Z5585 u56 56) u93 93) u120 120),Z609,Z609⟩,⟨Z1823,(R Z6456 u28 28),Z1823,Z1823⟩,⟨(R u62 Z2781 62),Z7518,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4054⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5741 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2013 71),(R Z6739 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z7844,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5266,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z1187 20),(R Z5956 u68 68),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2313,Z6888,Z2313,Z2313⟩,Z3428⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u80 Z1640 80),Z6212,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2648,Z7165,Z2648,Z2648⟩,Z3713⟩,⟨⟨(R u80 Z680 80),(R (R Z5629 u56 56) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u98 Z1855 98),Z6516,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2865,Z7582,Z2865,Z2865⟩,(R Z4268 u90 90)⟩,⟨⟨(R u20 Z986 20),(R Z5768 u114 114),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2071,(R Z6760 u68 68),Z2071,Z2071⟩,Z3118,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5302 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5996 u68 68),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2365 62),Z6955,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3512⟩,⟨⟨(R u65 Z422 65),(R (R Z5536 u93 93) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1698 65),Z6354,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2670 20),(R Z7252 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3782⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R Z5678 u107 107),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1903,Z6596,Z1903,Z1903⟩,⟨(R u57 Z2944 57),Z7628,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4420 u93 93)⟩,⟨⟨(R Z1074 u93 93),(R (R Z5790 u107 107) u114 114),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2131 u107 107),(R Z6801 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3197 126),(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5341 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1391 91),Z6040,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 (R u80 Z2490 80) 111),Z7041,(R u111 (R u80 Z2490 80) 111),(R u111 (R u80 Z2490 80) 111)⟩,Z3589⟩,⟨⟨(R Z488 u76 76),(R (R Z5560 u93 93) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R u98 Z1763 98) u114 114),Z6400,(R (R u98 Z1763 98) u114 114),(R (R u98 Z1763 98) u114 114)⟩,⟨Z2732,Z7490,Z2732,Z2732⟩,Z3864⟩,⟨⟨(R u65 Z851 65),(R Z5711 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1956 98),(R Z6717 u68 68),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u121 Z2961 121),Z7728,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4554 u107 107)⟩,⟨⟨Z1115,Z5819,Z1115,Z1115⟩,⟨Z2243,(R Z6824 u68 68),Z2243,Z2243⟩,(R u111 Z3254 111),(R (R (R Z5026 u56 56) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5231 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2263,(R Z6865 u68 68),Z2263,Z2263⟩,Z3376⟩,⟨⟨(R u71 Z319 71),(R (R Z5376 u90 90) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1586 91),Z6148,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2620,(R Z7118 u28 28),Z2620,Z2620⟩,Z3653⟩,⟨⟨Z623,(R (R Z5605 u56 56) u120 120),Z623,Z623⟩,⟨Z1827,Z6476,Z1827,Z1827⟩,⟨(R u126 Z2806 126),(R Z7527 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4114⟩,⟨⟨(R u91 Z954 91),(R (R Z5750 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6744 u68 68),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u121 Z3055 121),Z4708⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5271 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1210,(R Z5968 u68 68),Z1210,Z1210⟩,⟨(R Z2321 u47 47),Z6892,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3443⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u80 Z1646 80),Z6248,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2656,Z7203,Z2656,Z2656⟩,Z3733⟩,⟨⟨(R u80 Z690 80),(R (R (R Z5640 u56 56) u114 114) u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R Z1869 u68 68),Z6530,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2872 u120 120),(R Z7588 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z5774 u114 114),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z2082 u120 120),(R Z6768 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3124,(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5309,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z1368 91),(R Z6010 u68 68),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2435 111),(R Z6972 u28 28),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3522⟩,⟨⟨(R u65 Z430 65),(R Z5541 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1704 65),(R Z6362 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,Z7274,Z2680,Z2680⟩,Z3820⟩,⟨⟨(R u1 Z814 1),(R (R Z5690 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,Z6638,Z1914,Z1914⟩,⟨(R u57 Z2948 57),Z7641,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4458 u56 56) u120 120)⟩,⟨⟨Z1079,(R (R Z5796 u107 107) u114 114),Z1079,Z1079⟩,⟨(R Z2160 u34 34),(R Z6806 u68 68),(R Z2160 u34 34),(R Z2160 u34 34)⟩,(R u126 Z3203 126),Z5004⟩⟩,⟨⟨⟨Z269,(R (R (R Z5349 u56 56) u90 90) u120 120),Z269,Z269⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6058,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z7047,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3596⟩,⟨⟨Z493,(R (R Z5566 u93 93) u114 114),Z493,Z493⟩,⟨Z1773,(R Z6410 u28 28),Z1773,Z1773⟩,⟨Z2757,Z7496,Z2757,Z2757⟩,Z3874⟩,⟨⟨Z859,(R Z5720 u107 107),Z859,Z859⟩,⟨(R u98 Z1969 98),(R (R Z6721 u28 28) u68 68),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7752 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨Z1123,(R (R Z5829 u56 56) u120 120),Z1123,Z1123⟩,⟨Z2247,(R Z6832 u68 68),Z2247,Z2247⟩,(R u126 Z3293 126),(R Z5036 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5244 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1165 71),(R (R Z5869 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2285,(R Z6874 u68 68),Z2285,Z2285⟩,Z3384⟩,⟨⟨(R u71 Z326 71),(R Z5381 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1606,Z6172,Z1606,Z1606⟩,⟨Z2632,(R Z7133 u28 28),Z2632,Z2632⟩,Z3663⟩,⟨⟨(R Z647 u79 79),(R Z5611 u114 114),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1837,(R Z6496 u28 28),Z1837,Z1837⟩,⟨Z2825,Z7550,Z2825,Z2825⟩,(R Z4218 u107 107)⟩,⟨⟨(R u20 Z971 20),(R Z5757 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2041,(R Z6751 u68 68),Z2041,Z2041⟩,(R Z3092 u64 64),(R (R Z4724 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5980 u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2346 u110 110),Z6897,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3456⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u80 Z1652 80),Z6268,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2661,Z7216,Z2661,Z2661⟩,Z3759⟩,⟨⟨(R u7 Z719 7),(R (R Z5651 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,(R Z6548 u28 28),Z1888,Z1888⟩,⟨(R Z2876 u120 120),(R Z7593 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4382 u93 93)⟩,⟨⟨Z1046,(R Z5778 u114 114),Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R Z6775 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z5329 u90 90) u93 93),Z194,Z194⟩,⟨(R u91 Z1373 91),(R Z6016 u68 68),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6988,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3547⟩,⟨⟨(R u12 Z452 12),(R Z5546 u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u98 Z1749 98),Z6376,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2700,Z7309,Z2700,Z2700⟩,Z3833⟩,⟨⟨(R u1 Z827 1),(R Z5696 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1922,Z6672,Z1922,Z1922⟩,⟨(R u121 Z2953 121),(R Z7690 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4502 u56 56) u120 120)⟩,⟨⟨(R Z1098 u30 30),(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2166,(R Z6811 u68 68),Z2166,Z2166⟩,(R u126 (R Z3210 u110 110) 126),Z5010⟩⟩,⟨⟨⟨Z289,(R Z5358 u90 90),Z289,Z289⟩,⟨(R Z1470 u30 30),Z6074,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2547 121),Z7083,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩,⟨⟨(R u12 Z548 12),(R (R (R (R Z5574 u56 56) u93 93) u114 114) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1790,Z6428,Z1790,Z1790⟩,⟨Z2766,Z7501,Z2766,Z2766⟩,Z3878⟩,⟨⟨(R u20 Z877 20),Z5725,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1984 7),(R Z6727 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7764 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4640 u56 56) u120 120)⟩,⟨⟨Z1127,(R Z5838 u114 114),Z1127,Z1127⟩,⟨(R u12 Z2251 12),(R Z6837 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u126 Z3306 126),(R Z5046 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5198 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1137 7),Z5843,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,(R (R Z6843 u28 28) u68 68),Z2256,Z2256⟩,Z3328⟩,⟨⟨Z295,(R Z5365 u90 90),Z295,Z295⟩,⟨(R (R Z1547 u90 90) u93 93),Z6116,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2581 u34 34),Z7091,(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3620⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z5582 u93 93),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R Z1816 u107 107),Z6448,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2772,Z7513,Z2772,Z2772⟩,Z3883⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5738 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u71 Z2007 71),(R Z6736 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z7823,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4682 u56 56) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5255 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1174 71),Z5902,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6884,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3424⟩,⟨⟨Z334,(R (R (R Z5394 u56 56) u90 90) u120 120),Z334,Z334⟩,⟨(R u80 Z1635 80),(R Z6194 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2645,Z7156,Z2645,Z2645⟩,Z3708⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u98 Z1846 98),Z6510,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2862,(R Z7568 u28 28),Z2862,Z2862⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),Z5764,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2058,(R Z6757 u68 68),Z2058,Z2058⟩,Z3114,(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5295 u56 56) u120 120),Z88,Z88⟩,⟨(R u57 Z1242 57),(R (R Z5989 u28 28) u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2360 62),Z6906,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3508⟩,⟨⟨(R u65 Z415 65),(R Z5530 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6292,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2666,(R Z7238 u28 28),Z2666,Z2666⟩,Z3776⟩,⟨⟨(R u80 Z804 80),(R (R Z5669 u56 56) u120 120),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1898,Z6576,Z1898,Z1898⟩,⟨(R u57 Z2941 57),Z7616,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4408 u93 93)⟩,⟨⟨(R Z1070 u93 93),(R (R Z5786 u56 56) u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2119 121),(R Z6797 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3182 62),Z4981⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z1388 91),Z6030,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 Z2485 111),Z7032,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3568⟩,⟨⟨Z473,(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),Z473,Z473⟩,⟨(R u98 Z1760 98),Z6386,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7356 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3861⟩,⟨⟨(R u65 Z845 65),(R (R Z5706 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z6712,Z1928,Z1928⟩,⟨(R u121 Z2958 121),Z7716,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4542 u56 56) u120 120)⟩,⟨⟨Z1112,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1112,Z1112⟩,⟨Z2209,(R Z6817 u68 68),Z2209,Z2209⟩,(R (R Z3234 u47 47) u64 64),(R (R Z5018 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5206 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1145 7),(R (R Z5851 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u12 Z2260 12),(R Z6852 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3372⟩,⟨⟨(R u7 Z304 7),(R Z5372 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1569,(R Z6130 u28 28),Z1569,Z1569⟩,⟨(R Z2586 u34 34),Z7103,(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3647⟩,⟨⟨Z615,(R Z5586 u93 93),Z615,Z615⟩,⟨Z1824,Z6460,Z1824,Z1824⟩,⟨(R u62 Z2789 62),Z7520,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4058 u90 90)⟩,⟨⟨Z917,(R Z5742 u114 114),Z917,Z917⟩,⟨(R u71 Z2016 71),(R Z6741 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3045 121),(R Z4692 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5267,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1193 20),(R Z5958 u68 68),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2316 u47 47),Z6889,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3430⟩,⟨⟨(R u7 Z340 7),(R (R Z5406 u90 90) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u80 Z1642 80),Z6232,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2649,Z7168,Z2649,Z2649⟩,Z3715⟩,⟨⟨(R u80 Z681 80),(R Z5632 u114 114),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u98 Z1856 98),Z6518,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2866,Z7583,Z2866,Z2866⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u20 Z989 20),Z5770,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2077 u120 120),(R Z6763 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3119,(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5304 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6002 u68 68),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2367 62),Z6957,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3515⟩,⟨⟨(R u65 Z424 65),(R Z5537 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),Z6356,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,(R Z7253 u28 28),Z2674,Z2674⟩,Z3783⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z5684 u56 56) u120 120),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1905,Z6600,Z1905,Z1905⟩,⟨(R u57 Z2945 57),Z7632,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4442⟩,⟨⟨(R Z1075 u93 93),(R Z5792 u107 107),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2136,(R Z6802 u68 68),Z2136,Z2136⟩,(R u126 Z3199 126),(R (R Z4999 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z5343 u90 90) u107 107),Z247,Z247⟩,⟨(R u91 Z1392 91),Z6048,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u80 Z2498 80),Z7042,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3591⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5561 u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R u98 Z1764 98) u114 114),Z6404,(R (R u98 Z1764 98) u114 114),(R (R u98 Z1764 98) u114 114)⟩,⟨Z2735,(R Z7491 u28 28),Z2735,Z2735⟩,Z3866⟩,⟨⟨(R u65 Z853 65),(R (R Z5714 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1957 98),(R Z6718 u68 68),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2962 121),(R Z7734 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4566 u114 114)⟩,⟨⟨Z1118,(R (R Z5820 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2244,(R Z6825 u68 68),Z2244,Z2244⟩,(R u111 Z3257 111),Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5861 u56 56) u114 114) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2279,(R Z6867 u68 68),Z2279,Z2279⟩,Z3378⟩,⟨⟨(R u71 Z321 71),(R Z5377 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1588,Z6152,Z1588,Z1588⟩,⟨Z2623,Z7124,Z2623,Z2623⟩,Z3656⟩,⟨⟨Z625,(R Z5608 u107 107),Z625,Z625⟩,⟨Z1828,Z6488,Z1828,Z1828⟩,⟨(R u126 Z2807 126),(R Z7529 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u91 Z958 91),(R (R Z5751 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2022 71),(R Z6746 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u91 Z3057 91) 121),(R (R Z4710 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5274 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1222,(R Z5974 u68 68),Z1222,Z1222⟩,⟨(R u111 Z2332 111),Z6894,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3446⟩,⟨⟨(R u71 Z363 71),(R Z5413 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u80 Z1649 80),Z6252,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2657,Z7204,Z2657,Z2657⟩,Z3735⟩,⟨⟨(R u80 Z692 80),(R (R Z5644 u56 56) u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1871,Z6532,Z1871,Z1871⟩,⟨(R Z2873 u120 120),(R Z7590 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R Z4306 u90 90)⟩,⟨⟨Z1023,(R Z5775 u114 114),Z1023,Z1023⟩,⟨Z2083,(R (R Z6769 u28 28) u68 68),Z2083,Z2083⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4946 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z5310 u56 56) u120 120),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u91 Z1369 91),(R Z6012 u68 68),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u111 Z2441 111),Z6978,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3524⟩,⟨⟨(R u65 Z431 65),(R Z5543 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u98 Z1739 98),(R Z6364 u28 28),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u20 Z2681 20),Z7279,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3823⟩,⟨⟨(R u1 Z817 1),Z5691,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1919,Z6646,Z1919,Z1919⟩,⟨(R u121 Z2949 121),Z7642,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4478 u107 107)⟩,⟨⟨Z1082,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1082,Z1082⟩,⟨(R Z2161 u34 34),(R Z6807 u68 68),(R Z2161 u34 34),(R Z2161 u34 34)⟩,(R u126 Z3204 126),Z5005⟩⟩,⟨⟨⟨Z270,(R Z5352 u90 90),Z270,Z270⟩,⟨Z1461,Z6060,Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z7048,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3608⟩,⟨⟨(R u12 Z500 12),(R Z5567 u93 93),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1779,(R Z6412 u28 28),Z1779,Z1779⟩,⟨Z2758,Z7497,Z2758,Z2758⟩,Z3875⟩,⟨⟨Z864,(R Z5721 u107 107),Z864,Z864⟩,⟨(R Z1974 u110 110),(R Z6724 u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7753 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4612 u56 56) u107 107) u120 120)⟩,⟨⟨Z1124,(R (R Z5832 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2248,(R Z6833 u68 68),Z2248,Z2248⟩,(R u126 Z3294 126),(R (R Z5039 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5248,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1167 71),(R (R Z5870 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2289 u107 107),(R Z6876 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3385⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6178,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2640,(R Z7135 u28 28),Z2640,Z2640⟩,Z3670⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5614 u56 56) u120 120),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1838,Z6498,Z1838,Z1838⟩,⟨Z2836,Z7557,Z2836,Z2836⟩,(R Z4220 u107 107)⟩,⟨⟨(R u20 Z973 20),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2052,(R Z6752 u68 68),Z2052,Z2052⟩,(R (R Z3093 u28 28) u64 64),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5283 u107 107),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1232 u120 120),(R Z5982 u68 68),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2351 62),Z6899,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3500⟩,⟨⟨(R u71 Z370 71),(R Z5510 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1654,Z6272,Z1654,Z1654⟩,⟨Z2662,(R Z7217 u28 28),Z2662,Z2662⟩,Z3760⟩,⟨⟨(R u7 Z722 7),(R (R Z5660 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1893,(R Z6552 u28 28),Z1893,Z1893⟩,⟨Z2877,(R Z7595 u28 28),Z2877,Z2877⟩,(R Z4392 u93 93)⟩,⟨⟨Z1047,Z5779,Z1047,Z1047⟩,⟨(R u57 Z2100 57),(R Z6793 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1375 91),(R Z6022 u68 68),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u111 (R (R Z2452 u79 79) u107 107) 111),Z6990,(R u111 (R (R Z2452 u79 79) u107 107) 111),(R u111 (R (R Z2452 u79 79) u107 107) 111)⟩,Z3550⟩,⟨⟨(R u12 Z453 12),(R Z5547 u93 93),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u98 Z1751 98),Z6378,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7316,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3854⟩,⟨⟨(R u1 Z828 1),(R (R Z5699 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1923,Z6682,Z1923,Z1923⟩,⟨(R u121 Z2954 121),(R Z7692 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4504 u56 56) u120 120)⟩,⟨⟨Z1103,(R (R Z5806 u107 107) u114 114),Z1103,Z1103⟩,⟨(R u98 Z2171 98),(R Z6812 u68 68),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3211,(R Z5012 u107 107)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5360 u56 56) u90 90) u120 120),Z290,Z290⟩,⟨(R Z1472 u30 30),Z6076,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2548 121),Z7084,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3614⟩,⟨⟨(R u12 Z550 12),(R (R Z5576 u93 93) u114 114),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1797,Z6432,Z1797,Z1797⟩,⟨Z2767,(R Z7502 u28 28),Z2767,Z2767⟩,Z3879⟩,⟨⟨(R u20 Z879 20),(R Z5726 u114 114),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1987 7),(R Z6731 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7778,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4642⟩,⟨⟨Z1128,(R Z5839 u114 114),Z1128,Z1128⟩,⟨(R u12 Z2252 12),(R Z6838 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R Z3315 u120 120),(R (R Z5054 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25251 ok25251)
