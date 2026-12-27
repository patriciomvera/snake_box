import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s37158 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008889888475185176) (lf 108856349163542) (lf 90117)) (node (lf 1351139265060642858) (lf 9150539918246993887276) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 15101206733) (lf 134702925594632) (lf 15101206733) (lf 15101206733)) (node (lf 16712130743) (lf 909808493555515400) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400971) (lf 17046683659) (lf 909820588183601184) (lf 1400971)) (node (lf 106115288719513) (lf 136353669906516) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765570287955624935450) (lf 138001460477974) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3350935) (lf 107756703318024) (lf 3350935) (lf 3350935))) (node (node (lf 5570256915) (lf 1117019160754192486) (lf 936849888703545382) (lf 5570256915)) (node (lf 13624729795) (lf 9150503900445091135552) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490641) (lf 134704134389840) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359031) (lf 90169348980748) (lf 3359031) (lf 3359031))) (node (node (lf 14966841503) (lf 1026930672914726952) (lf 7674755366246876266558) (lf 14966841503)) (node (lf 120410416455883) (lf 9371972922318135263308) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742765) (lf 138003608961118) (lf 7315742765) (lf 7315742765)) (node (lf 3457381) (lf 7231871355800711905300) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597573) (lf 123154362794024) (lf 999906875724562454) (lf 1597573)) (node (lf 3154468903) (lf 9150620983040286703660) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 137998104789004) (lf 1728659) (lf 1728659)) (node (lf 2089211) (lf 130849265860616) (lf 2089211) (lf 2089211))) (node (node (lf 253969) (lf 1008911876090232843) (lf 936856480001851424) (lf 253969)) (node (lf 172627486654490) (lf 15435907174) (lf 172627486654490) (lf 172627486654490)) (node (lf 6510321741) (lf 1130496975293464602) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 1071961172301299720) (lf 3326221) (lf 3326221))) (node (node (lf 954846693886673028) (lf 116558433779736) (lf 855785095679164458) (lf 954846693886673028)) (node (lf 125908377182403) (lf 1026926275271098432) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603345246266892386) (lf 1130512369261789222) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3227973) (lf 7010528436916257636364) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 1117015860944044072) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114897932) (lf 9371972926716181774420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718415) (lf 1130517868833275972) (lf 17114718415) (lf 17114718415)) (node (lf 3482023) (lf 882806691967041556) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 1008900883859898412) (lf 765696602269892634) (lf 1409392645)) (node (lf 35737416605713) (lf 109964048269376) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728711) (lf 134700106776596) (lf 1728711) (lf 1728711)) (node (lf 69826975096895) (lf 107756703186952) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1302667) (lf 981896874993221643) (lf 12349374512) (lf 1302667)) (node (lf 140200686117023) (lf 9371846809433940754486) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701855) (lf 137999849668640) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162395) (lf 5682263784414951669772) (lf 3162395) (lf 3162395))) (node (node (lf 6107127827) (lf 9150620972045170425880) (lf 936856480001851440) (lf 6107127827)) (node (lf 12027736542807803314182) (lf 8486457146985404858440) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 1103492970789290026) (lf 16040911015) (lf 16040911015)) (node (lf 3391821) (lf 8781559983183671934988) (lf 3391821) (lf 3391821))) (node (node (lf 56628003282983) (lf 11543593004) (lf 56628003282983) (lf 56628003282983)) (node (lf 6376005711) (lf 1026943867457142880) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 1130525565817438282) (lf 679987) (lf 679987)) (node (lf 3391869) (lf 8781559987581718446100) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1630343) (lf 14630838362) (lf 7453367395972985421850) (lf 1630343)) (node (lf 65425170161687) (lf 13422641224) (lf 65425170161687) (lf 65425170161687)) (node (lf 2039961) (lf 1130517865612050452) (lf 2039961) (lf 2039961)) (node (lf 2105599) (lf 101166210138120) (lf 2105599) (lf 2105599))) (node (node (lf 3288473609) (lf 1026940571136852058) (lf 936857585150722118) (lf 3288473609)) (node (lf 106115624304824) (lf 9371972910223507357750) (lf 106115624304824) (lf 106115624304824)) (node (lf 140202699612319) (lf 134701315817510) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424553) (lf 747674506507763724) (lf 3424553) (lf 3424553))) (node (node (lf 120958896783500) (lf 15033172008) (lf 999906881764573252) (lf 120958896783500)) (node (lf 13490512069) (lf 8265096220299510841420) (lf 13490512069) (lf 13490512069)) (node (lf 2040009) (lf 138002668585008) (lf 2040009) (lf 2040009)) (node (lf 3490139) (lf 81367081943060) (lf 3490139) (lf 3490139))) (node (node (lf 26940786663433) (lf 7527172396562072010796) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 137998641561608) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 882782497342062600) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 112159246352395) (lf 122052099178518) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 548871) (lf 83571944275992) (lf 107764488110102) (lf 548871)) (node (lf 95119232770189) (lf 8486484153190006341676) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 134703462531080) (lf 15101206673) (lf 15101206673)) (node (lf 2023655) (lf 84664140349448) (lf 2023655) (lf 2023655))) (node (node (lf 9887797105876965343236) (lf 918834388870463542) (lf 111055640854560) (lf 9887797105876965343236)) (node (lf 105565532897432) (lf 126458467762266) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610245066907) (lf 138001997414422) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 130849266073608) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 774702701744554008) (lf 7305766428382346068006) (lf 12013756563)) (node (lf 8338874188302428700867) (lf 8412670166292385923136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 1103475378334548006) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 909804095509102604) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293657) (lf 1026937269984591912) (lf 8191291225207982391364) (lf 53330676293657)) (node (lf 927853687049044106) (lf 8265123246295321624660) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 1103490773108179006) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 8781397857995132813332) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597575) (lf 126450682626059) (lf 936859778536783894) (lf 1597575)) (node (lf 7449468967) (lf 9372062976718496792620) (lf 7449468967) (lf 7449468967)) (node (lf 51132995625029) (lf 134699570036748) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105595) (lf 101165404733448) (lf 2105595) (lf 2105595))) (node (node (lf 385035) (lf 918844284206678088) (lf 1071978764487606304) (lf 385035)) (node (lf 1581245) (lf 17046683754) (lf 1581245) (lf 1581245)) (node (lf 14832853197) (lf 1130507970409906202) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 999906875724562440) (lf 3260687) (lf 3260687))) (node (node (lf 10256524826167014998022) (lf 126454038577176) (lf 1071957877793341482) (lf 10256524826167014998022)) (node (lf 125907840311429) (lf 9371981922920320254016) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789605) (lf 1130517866820010022) (lf 15369789605) (lf 15369789605)) (node (lf 3260743) (lf 891789696731316236) (lf 3260743) (lf 3260743))) (node (node (lf 8338730055520019054755) (lf 136347495776296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 9372062998708729348180) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712428351662) (lf 1130534361507938372) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3473779) (lf 1071957876316946452) (lf 3473779) (lf 3473779)))) (node (node (node (lf 11074117765) (lf 94567060553772) (lf 7453250302382673575962) (lf 11074117765)) (node (lf 11215908654132681342992) (lf 123158187999296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967005383) (lf 1130494775867523092) (lf 14967005383) (lf 14967005383)) (node (lf 1720444884563509310) (lf 122052099178504) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433735) (lf 112159515033676) (lf 111061680865328) (lf 1433735)) (node (lf 1144019871287656622) (lf 9150503894947532996662) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12913288357382577569822) (lf 16443179040) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326235) (lf 6272559594774731063308) (lf 3326235) (lf 3326235))) (node (node (lf 14698111123) (lf 11543085096) (lf 936857579513495600) (lf 14698111123)) (node (lf 15503843527) (lf 981894677043822664) (lf 15503843527) (lf 15503843527)) (node (lf 127008828350631) (lf 1103512761998884906) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211601) (lf 747678904554274836) (lf 3211601) (lf 3211601))) (node (node (lf 56628540203047) (lf 7527091331768779194412) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 1144037459111002208) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 1130534362313244752) (lf 2007251) (lf 2007251)) (node (lf 3506557) (lf 882790193923571734) (lf 3506557) (lf 3506557)))) (node (node (node (lf 40134926082057) (lf 15301640203) (lf 91270471270432) (lf 40134926082057)) (node (lf 105015777091763) (lf 119860458373196) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711852185) (lf 137999044263958) (lf 16711852185) (lf 16711852185)) (node (lf 17249018049) (lf 909818389160312840) (lf 17249018049) (lf 17249018049))) (node (node (lf 5436219409) (lf 1026943869671735392) (lf 828755801064947750) (lf 5436219409)) (node (lf 140750441922744) (lf 9372062982216054931510) (lf 140750441922744) (lf 140750441922744)) (node (lf 1843297) (lf 16443015216) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 882782497342144524) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 16643981352) (lf 999907981276201030) (lf 2214846491)) (node (lf 14027399365) (lf 9150539935839179931724) (lf 14027399365) (lf 14027399365)) (node (lf 59930565173291) (lf 138004682096688) (lf 59930565173291) (lf 59930565173291)) (node (lf 3244383) (lf 909808493555613716) (lf 3244383) (lf 3244383))) (node (node (lf 3020251171) (lf 9371846803936382615596) (lf 3020251171) (lf 3020251171)) (node (lf 53331750412361) (lf 137999044263944) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040053) (lf 999876089398525960) (lf 2040053) (lf 2040053)) (node (lf 126452897726475) (lf 107763145932822) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 286739) (lf 1105960) (lf 122058139484182) (lf 286739)) (node (lf 103365704237196) (lf 8412724198492798189612) (lf 103365704237196) (lf 103365704237196)) (node (lf 5704933395) (lf 134704133701640) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161204) (lf 93461307113480) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11611021453) (lf 1026920777309929483) (lf 111063023042592) (lf 11611021453)) (node (lf 1116998273120780440) (lf 125359358771296) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9224371956933029675162) (lf 138002668584982) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 111063023042568) (lf 3260681) (lf 3260681))) (node (node (lf 1243006692703223812) (lf 94568200896536) (lf 7674728331454972461094) (lf 1243006692703223812)) (node (lf 55530505183301) (lf 8265123235300205346880) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024067) (lf 101166210785318) (lf 6913024067) (lf 6913024067)) (node (lf 3522875) (lf 891802895568650252) (lf 3522875) (lf 3522875))) (node (node (lf 87046201075363972919787536) (lf 1144030862041055272) (lf 8191291228506517274698) (lf 87046201075363972919787536)) (node (lf 1679437) (lf 9150566961834990714964) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 1130525565012131902) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359083) (lf 7453250299084138692628) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335443) (lf 11543863340) (lf 765696601867157530) (lf 1335443)) (node (lf 16040452267) (lf 116560447045686) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509764628) (lf 909804098395127820) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105565) (lf 999883785980035080) (lf 2105565) (lf 2105565))) (node (node (lf 647199) (lf 1026930675263766600) (lf 891803996690890790) (lf 647199)) (node (lf 4362592303) (lf 8043645207327418089526) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 1103492969715548186) (lf 1843421) (lf 1843421)) (node (lf 3195157) (lf 999907975236206600) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 7379517368183718068248) (lf 108863999754288) (lf 18143619768341)) (node (lf 8412634141899923931268) (lf 7822338331533634011208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 56631493189671) (lf 1130534359494672422) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457353) (lf 999900281742016524) (lf 3457353) (lf 3457353))) (node (node (lf 125355869642914) (lf 105564659515436) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793800333) (lf 9371954915616207143002) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181819088) (lf 1130517868967493702) (lf 17181819088) (lf 17181819088)) (node (lf 3424633) (lf 7674728321559367811092) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221798021) (lf 12214255627) (lf 909811792090628122) (lf 13221798021)) (node (lf 417811) (lf 136352327729216) (lf 417811) (lf 417811)) (node (lf 1745097) (lf 134702523645972) (lf 1745097) (lf 1745097)) (node (lf 140204310388927) (lf 11006246920) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1695919) (lf 981901276328181844) (lf 108864000524358) (lf 1695919)) (node (lf 1144019320927797406) (lf 9150539923744552026166) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114603743) (lf 134703462531104) (lf 17114603743) (lf 17114603743)) (node (lf 3277089) (lf 7231790286609372577804) (lf 3277089) (lf 3277089))) (node (node (lf 14832328853) (lf 94565113888808) (lf 891817192172601406) (lf 14832328853)) (node (lf 40136939708425) (lf 9150593976835685220424) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 134702925594672) (lf 1892581) (lf 1892581)) (node (lf 3391829) (lf 882786895388655636) (lf 3391829) (lf 3391829))) (node (node (lf 88859811120685952419553286) (lf 7527136367765052981292) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448523) (lf 1144050653250650218) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 76967290437640) (lf 2023635) (lf 2023635)) (node (lf 3408255) (lf 11006115862) (lf 3408255) (lf 3408255)))) (node (node (node (lf 79791760605869320014209030) (lf 868359) (lf 108862657576992) (lf 79791760605869320014209030)) (node (lf 105015642841255) (lf 13691076684) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 16845668374) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 93461709930504) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 1117015862219309152) (lf 101166210220070) (lf 1543675923)) (node (lf 5033730115) (lf 9150485886046581620800) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348688) (lf 134702926430270) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457325) (lf 693631310576697356) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 1144014369366392872) (lf 1071967774337515594) (lf 2080595991)) (node (lf 1663051) (lf 9150566957436944203852) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 138001864130628) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375457) (lf 101166076821524) (lf 3375457) (lf 3375457))) (node (node (lf 783720904639398026) (lf 8412634126500250615852) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396576851988690042896) (lf 16845668360) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 81366008102920) (lf 8523817079) (lf 8523817079)) (node (lf 10201653272) (lf 101166210138134) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 1106053) (lf 109960223064104) (lf 936853181466918934) (lf 1106053)) (node (lf 3288719403) (lf 8486529189186280128556) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 134706147213320) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 108856348950536) (lf 2040055) (lf 2040055))) (node (node (lf 13758472325) (lf 1144014369366392843) (lf 882809985133166624) (lf 13758472325)) (node (lf 4228210715) (lf 139653010145376) (lf 4228210715) (lf 4228210715)) (node (lf 6510321755) (lf 138004682096662) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 882809985133166600) (lf 3195149) (lf 3195149))) (node (node (lf 14295408787) (lf 100065759117336) (lf 8781559997477323096102) (lf 14295408787)) (node (lf 97926681079912863791333380) (lf 8486511185782886891584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 1130507971215212582) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7231871351402665394188) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 1144034160575987752) (lf 11476967587) (lf 11476967587)) (node (lf 59928551710789) (lf 9371954912317672259668) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538181550126) (lf 1103492972534120516) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3162479) (lf 909808493555744788) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1089541) (lf 954857688062918700) (lf 909817295017689114) (lf 1089541)) (node (lf 1071961176664260774) (lf 126456051843126) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832803989) (lf 1130534357749841932) (lf 14832803989) (lf 14832803989)) (node (lf 1810621) (lf 93461307195400) (lf 1810621) (lf 1810621))) (node (node (lf 1187975) (lf 1117002668079775816) (lf 855777398695116842) (lf 1187975)) (node (lf 106115691372719) (lf 9150449851752004452406) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 1130534358689366042) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 1071967769371164680) (lf 3227927) (lf 3227927))) (node (node (lf 12416393365) (lf 9150485864056349065240) (lf 130854232637488) (lf 12416393365)) (node (lf 1630279) (lf 9150503904843137646664) (lf 1630279) (lf 1630279)) (node (lf 16040911075) (lf 1130507971483648042) (lf 16040911075) (lf 16040911075)) (node (lf 3244363) (lf 7453367388276404027404) (lf 3244363) (lf 3244363))) (node (node (lf 125355869642884) (lf 119858310889516) (lf 125355869642884) (lf 125355869642884)) (node (lf 990906280989720716) (lf 1117012562409242714) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974931) (lf 1130534361642156102) (lf 974931) (lf 974931)) (node (lf 3539321) (lf 7674737328758622568468) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 13690830859) (lf 999900282681540634) (lf 188423)) (node (lf 1499191) (lf 119860189937736) (lf 1499191) (lf 1499191)) (node (lf 2040033) (lf 1103489670777962516) (lf 2040033) (lf 2040033)) (node (lf 9445881521099733975230) (lf 111061680865288) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2214731789) (lf 1144030862041055243) (lf 130854233079918) (lf 2214731789)) (node (lf 175926223028256) (lf 8412724203990356328502) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967070927) (lf 134705073340448) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 8191020978444014092300) (lf 3227943) (lf 3227943))) (node (node (lf 14832279693) (lf 13422362664) (lf 1071961177267748926) (lf 14832279693)) (node (lf 1477224663142154248) (lf 1035937872572366920) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1892553) (lf 138001997414448) (lf 1892553) (lf 1892553)) (node (lf 3359067) (lf 999880487445118996) (lf 3359067) (lf 3359067))) (node (node (lf 1035923583015338118) (lf 8412580083304722071596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 134699569741832) (lf 13893198023) (lf 13893198023)) (node (lf 2056371) (lf 747674506507681800) (lf 2056371) (lf 2056371)) (node (lf 3539327) (lf 107756703186966) (lf 3539327) (lf 3539327)))) (node (node (node (lf 352267) (lf 16644104312) (lf 882796790993436704) (lf 352267)) (node (lf 1107989974287311026) (lf 123159530176596) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 52232909840411) (lf 16442064918) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 909820588183601160) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 855785095410728998) (lf 1812127763)) (node (lf 13356277955) (lf 8265060184905422045248) (lf 13356277955) (lf 13356277955)) (node (lf 15101321437) (lf 134703463301190) (lf 15101321437) (lf 15101321437)) (node (lf 3244337) (lf 7453178237092054122508) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 1144019866924613672) (lf 7453367415764194721854) (lf 6375596055)) (node (lf 99740291179273090748661770) (lf 9150593979034708475980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355929156955920744490) (lf 134703731900490) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3514795) (lf 999889287162609684) (lf 3514795) (lf 3514795))) (node (node (lf 1417261) (lf 8043735273822407524396) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 16442064904) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 101165002031112) (lf 8523800631) (lf 8523800631)) (node (lf 900803497418096664) (lf 936839987327189014) (lf 900803497418096664) (lf 900803497418096664)))))) (node (node (node (node (node (lf 155653) (lf 1008889885857349643) (lf 111055640854550) (lf 155653)) (node (lf 1351139264859291660) (lf 9371900847131911159852) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14027432081) (lf 138001460477960) (lf 14027432081) (lf 14027432081)) (node (lf 17114783975) (lf 936830091722391560) (lf 17114783975) (lf 17114783975))) (node (node (lf 1663115) (lf 864791188308672523) (lf 12348424224) (lf 1663115)) (node (lf 136902151184567) (lf 139652204838996) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765561280206010400794) (lf 134703328296982) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3449251) (lf 108856349163528) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 1144040757645852683) (lf 999900283486847014) (lf 10403094675)) (node (lf 14161600707) (lf 9371864829330008408128) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 138002669273168) (lf 15101305041) (lf 15101305041)) (node (lf 3424567) (lf 765688905285763084) (lf 3424567) (lf 3424567))) (node (node (lf 122058542669978) (lf 109958276907048) (lf 8191264200311683235902) (lf 122058542669978)) (node (lf 120410282221763) (lf 1117004865827848268) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693645) (lf 134706147819630) (lf 7315693645) (lf 7315693645)) (node (lf 3506533) (lf 7305658332095684329492) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1138823) (lf 123151745089547) (lf 1071964470836232214) (lf 1138823)) (node (lf 4228243499) (lf 9371981911925203976236) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1103473177566429196) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 84664543035400) (lf 2056411) (lf 2056411))) (node (node (lf 385041) (lf 1116998269764829248) (lf 999906875724562464) (lf 385041)) (node (lf 172626681348122) (lf 136354877866086) (lf 172626681348122) (lf 172626681348122)) (node (lf 6241820749) (lf 137999044444186) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 891820483057057800) (lf 3162383) (lf 3162383))) (node (node (lf 30238247673875) (lf 119856968712216) (lf 882806693443436586) (lf 30238247673875)) (node (lf 125907840344261) (lf 9371972915721065496640) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603345245797105732) (lf 1103492970520854566) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3162439) (lf 7453250294686092181516) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 1144037459110920232) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 9150621005030519259220) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 1103503967650562116) (lf 17114718383) (lf 17114718383)) (node (lf 3359091) (lf 891813891221798932) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 1026915279751708679) (lf 828755800259641370) (lf 4630618117)) (node (lf 35737416572945) (lf 112163071557696) (lf 35737416572945) (lf 35737416572945)) (node (lf 1827015) (lf 137998641659924) (lf 1827015) (lf 1827015)) (node (lf 69826438225983) (lf 108856349032456) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433739) (lf 981896878281670732) (lf 104464611000368) (lf 1433739)) (node (lf 140200551833775) (lf 7822338321638029361206) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451359) (lf 138000118136864) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 666609712812425228) (lf 3195163) (lf 3195163))) (node (node (lf 10404368998033136959498) (lf 1116976278525526040) (lf 999906875724562480) (lf 10404368998033136959498)) (node (lf 12027736546106405347334) (lf 954873079279550536) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16577781959) (lf 1130514568553513002) (lf 16577781959) (lf 16577781959)) (node (lf 3457357) (lf 693635708220522516) (lf 3457357) (lf 3457357))) (node (node (lf 56628540153895) (lf 136350985551916) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 9371972933313251541088) (lf 7449747535) (lf 7449747535)) (node (lf 13651122103079349665842) (lf 1103512764146368586) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3416479) (lf 747682203089190934) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666164741) (lf 14630469643) (lf 7453376403172240179226) (lf 22541666164741)) (node (lf 65424633159703) (lf 136352864600136) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101239497) (lf 1130525562193559572) (lf 15101239497) (lf 15101239497)) (node (lf 17249067233) (lf 855775192826560520) (lf 17249067233) (lf 17249067233))) (node (node (lf 5435957257) (lf 1035947770123173978) (lf 999910178957279306) (lf 5435957257)) (node (lf 1153027620231151800) (lf 9150620988537844842550) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114587343) (lf 137999850700838) (lf 17114587343) (lf 17114587343)) (node (lf 3457321) (lf 765688905285681164) (lf 3457321) (lf 3457321))) (node (node (lf 990895282450497676) (lf 15301640232) (lf 1071964475802632260) (lf 990895282450497676)) (node (lf 14027399367) (lf 8412670172889455689804) (lf 14027399367) (lf 14027399367)) (node (lf 136354878750920) (lf 134705073340464) (lf 136354878750920) (lf 136354878750920)) (node (lf 3539291) (lf 101165002129428) (lf 3539291) (lf 3539291))) (node (node (lf 162730942472230) (lf 8412616112101741101100) (lf 162730942472230) (lf 162730942472230)) (node (lf 16040845519) (lf 16441851912) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 891789696731021320) (lf 991349) (lf 991349)) (node (lf 116557292929035) (lf 91270471270422) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 155659) (lf 1116976279532273688) (lf 108863999754262) (lf 155659)) (node (lf 103915460059277) (lf 981879283881033772) (lf 103915460059277) (lf 103915460059277)) (node (lf 8265082710607389065360) (lf 138001997414408) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 2147663880) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017446539126980612) (lf 954863185889493046) (lf 104465953177632) (lf 81000834017446539126980612)) (node (lf 136352328261814) (lf 14630600794) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 134703730999318) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 104465953177608) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 10200875032) (lf 7453340380972290916390) (lf 14161240211)) (node (lf 1613893) (lf 954868681233039424) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1130496976098770982) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 747687707492532236) (lf 3440955) (lf 3440955))) (node (node (lf 10625612834976808763408) (lf 1035944469373550632) (lf 7674755370644922777670) (lf 10625612834976808763408)) (node (lf 981897982156300426) (lf 8412697198885266473044) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324327) (lf 1130512370872401982) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424615) (lf 765693303735009300) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204363) (lf 136348502523944) (lf 999913472794427414) (lf 1204363)) (node (lf 7449600047) (lf 105565330604086) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262509879364) (lf 1130507969470382092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056413) (lf 882790193923571720) (lf 2056413) (lf 2056413))) (node (node (lf 647179) (lf 918844284475113544) (lf 765703207124287526) (lf 647179)) (node (lf 1548461) (lf 139654620758136) (lf 1548461) (lf 1548461)) (node (lf 1810651) (lf 1103489671180615706) (lf 1810651) (lf 1810651)) (node (lf 3293455) (lf 1071964470836232200) (lf 3293455) (lf 3293455))) (node (node (lf 10256632915856673923078) (lf 10201415704) (lf 7453340383171314171946) (lf 10256632915856673923078)) (node (lf 125908377182341) (lf 1116998268758081600) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 1103503965637296166) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 909804095509233676) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565667) (lf 139646433312808) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301381) (lf 8486511200076538052698) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105583) (lf 1103492972668338246) (lf 2105583) (lf 2105583)) (node (lf 3252619) (lf 7453340371076686266388) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 94567328989228) (lf 7674611231267590848538) (lf 13221601413)) (node (lf 11215908654132681310224) (lf 125357211287616) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16577716423) (lf 1130496974890811412) (lf 16577716423) (lf 16577716423)) (node (lf 1720444884026638398) (lf 130849265942536) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1695879) (lf 1117004867103031372) (lf 114360215797808) (lf 1695879)) (node (lf 1144019871287656606) (lf 9371864823832450269238) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101321435) (lf 16845832224) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 666609713886167052) (lf 3178785) (lf 3178785))) (node (node (lf 981871590588432522) (lf 864785690750451752) (lf 936859778536783920) (lf 981871590588432522)) (node (lf 8486430125394151096454) (lf 9150566955237920948296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 1130534359763107882) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 765693303332192276) (lf 3244369) (lf 3244369))) (node (node (lf 88858040197222780681601030) (lf 819749697295401004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989319) (lf 9372063005305799114848) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 1103512765488545886) (lf 2007219) (lf 2007219)) (node (lf 3539325) (lf 891797393312530454) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79790579942186610048679940) (lf 15301959780) (lf 11006246944) (lf 79790579942186610048679940)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101141145) (lf 16441933846) (lf 15101141145) (lf 15101141145)) (node (lf 2105569) (lf 936839987327189000) (lf 2105569) (lf 2105569))) (node (node (lf 14026940557) (lf 1035951068658057312) (lf 7231889380094826070054) (lf 14026940557)) (node (lf 140750441906360) (lf 7527172407557188288576) (lf 140750441906360) (lf 140750441906360)) (node (lf 53332690051105) (lf 16845668400) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260715) (lf 891789696731103244) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 17046683688) (lf 1071965575314260038) (lf 2214846487)) (node (lf 14027399365) (lf 9371900864724097204300) (lf 14027399365) (lf 14027399365)) (node (lf 59930564976683) (lf 134702926594110) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277151) (lf 936830091722489876) (lf 3277151) (lf 3277151))) (node (node (lf 7181017131) (lf 7822338316140471222316) (lf 7181017131) (lf 7181017131)) (node (lf 53331750395977) (lf 16441933832) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007269) (lf 1071933684510195720) (lf 2007269) (lf 2007269)) (node (lf 83571943735320) (lf 108862657576982) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 548883) (lf 1138728) (lf 130854232637462) (lf 548883)) (node (lf 846771849111306380) (lf 1008900881645305900) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586627) (lf 138002668584968) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161204) (lf 3221405704) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 13758505101) (lf 1035927978913873974) (lf 114361557975072) (lf 13758505101)) (node (lf 136352328261784) (lf 126458870415456) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029609626) (lf 134705073340438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 114361557975048) (lf 3293449) (lf 3293449))) (node (node (lf 10182981044251920580612) (lf 7084324427007554584600) (lf 8191237165519779430438) (lf 10182981044251920580612)) (node (lf 55531042054213) (lf 9150566950839874437184) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 134702523793446) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 909817294078165004) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 1035947767908483112) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 9371927890719907987540) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 1130534361105285182) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391851) (lf 101165002260500) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597587) (lf 819749699509993516) (lf 882790193923620890) (lf 1597587)) (node (lf 12819226791) (lf 119858981978166) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 1130514566540247052) (lf 14295916741) (lf 14295916741)) (node (lf 2105533) (lf 1071941381091704840) (lf 2105533) (lf 2105533))) (node (node (lf 647215) (lf 1035937874518523976) (lf 936839992964677670) (lf 647215)) (node (lf 8523358271) (lf 8412580088802280210486) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 1130514567479771162) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 1071965570347876360) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 864774698452910104) (lf 111063023042608) (lf 13745439023113)) (node (lf 8412670170696942895236) (lf 8043699260418551283784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 134701583302698) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 1071957875780075532) (lf 3490121) (lf 3490121))) (node (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990906280989769924) (lf 1035947768177016922) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974965) (lf 1103503967784779846) (lf 974965) (lf 974965)) (node (lf 3449251) (lf 8191237155624174780436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 882795696851353733) (lf 12885426187) (lf 855785094605422618) (lf 882795696851353733)) (node (lf 12282388643) (lf 139650862661696) (lf 12282388643) (lf 12282388643)) (node (lf 2040021) (lf 138001058529300) (lf 2040021) (lf 2040021)) (node (lf 140203773386943) (lf 12349374472) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7600842271574581133446) (lf 1026937272333533268) (lf 111063023779914) (lf 7600842271574581133446)) (node (lf 1581121) (lf 9371900852629469298742) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 138001997414432) (lf 15101321375) (lf 15101321375)) (node (lf 3293473) (lf 7305577262904345001996) (lf 3293473) (lf 3293473))) (node (node (lf 12684845197) (lf 1116987273641295912) (lf 909831590682116158) (lf 12684845197)) (node (lf 44535120453641) (lf 8486529204579442917448) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999717) (lf 138001460478000) (lf 16711999717) (lf 16711999717)) (node (lf 3424597) (lf 891794094777614356) (lf 3424597) (lf 3424597))) (node (node (lf 88859811120685952352403462) (lf 7822284272944942678060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448519) (lf 16845283336) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 693631310173929480) (lf 2023603) (lf 2023603)) (node (lf 3441023) (lf 91262015504406) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1138699) (lf 1106026) (lf 111061680865312) (lf 1138699)) (node (lf 135802505322663) (lf 136353133035596) (lf 135802505322663) (lf 135802505322663)) (node (lf 52233044189259) (lf 134701314785302) (lf 52233044189259) (lf 52233044189259)) (node (lf 3187075) (lf 101166478606344) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 1144037459715145824) (lf 882796790993518630) (lf 1812111379)) (node (lf 5033746499) (lf 9371846814931498893376) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457348640) (lf 138001461313598) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522861) (lf 6272586616372495335436) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 954868679756480552) (lf 999913478834339920) (lf 4228112411)) (node (lf 58829979623499) (lf 9371927886321861476428) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535475786) (lf 134703463465030) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3408225) (lf 891802896105521172) (lf 3408225) (lf 3408225))) (node (node (lf 95669055742090) (lf 918828889097732140) (lf 95669055742090) (lf 95669055742090)) (node (lf 12396644407632502292496) (lf 134701314785288) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147495) (lf 90169885753352) (lf 8121147495) (lf 8121147495)) (node (lf 10201686040) (lf 882796790993436694) (lf 10201686040) (lf 10201686040))))) (node (node (node (node (lf 1138821) (lf 109960491499560) (lf 999903577189629974) (lf 1138821)) (node (lf 3288719399) (lf 1026915280154820652) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 138004682096648) (lf 14295916691) (lf 14295916691)) (node (lf 2105593) (lf 111055640641544) (lf 2105593) (lf 2105593))) (node (node (lf 13758734477) (lf 900825487650652224) (lf 909831583300042784) (lf 13758734477)) (node (lf 3422904347) (lf 15301689444) (lf 3422904347) (lf 3422904347)) (node (lf 6241869909) (lf 137999044313114) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 909831583300042760) (lf 3244301) (lf 3244301))) (node (node (lf 10268876933) (lf 105563317338136) (lf 8781650069469870669862) (lf 10268876933)) (node (lf 117111478853827) (lf 1008911876761583680) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 1103489671985922086) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 7305658327697637818380) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 1026943867054456872) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 8486529211176512684116) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 1130514570298343492) (lf 17114718439) (lf 17114718439)) (node (lf 3244399) (lf 936830091722620948) (lf 3244399) (lf 3244399)))) (node (node (node (lf 872488965) (lf 954857688331354156) (lf 6272640667264605274138) (lf 872488965)) (node (lf 35737416622125) (lf 12214681654) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295802005) (lf 134700106694676) (lf 14295802005) (lf 14295802005)) (node (lf 1153058959936684220) (lf 3221487624) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1302673) (lf 1144024265575612488) (lf 882798996459388970) (lf 1302673)) (node (lf 106115691372703) (lf 9371810780636921724982) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034767) (lf 16443015200) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 999913472794427400) (lf 3277079) (lf 3277079))) (node (node (lf 12349284500) (lf 9371846792941266337816) (lf 909831583300042800) (lf 12349284500)) (node (lf 56630151028807) (lf 8043735289215570313288) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007367) (lf 1130511270018580522) (lf 15504007367) (lf 15504007367)) (node (lf 3260747) (lf 7453376395475658784780) (lf 3260747) (lf 3260747))) (node (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1144034160576118874) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 1103496271471706186) (lf 974899) (lf 974899)) (node (lf 3187075) (lf 8191246162823429537812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 13691347020) (lf 1071957876719599642) (lf 319495)) (node (lf 34638307680279) (lf 123158724870216) (lf 34638307680279) (lf 34638307680279)) (node (lf 1843353) (lf 1130512368053829652) (lf 1843353) (lf 1843353)) (node (lf 9445881521099197104318) (lf 114360215797768) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3288473613) (lf 1008926169741606923) (lf 909831589339938878) (lf 3288473613)) (node (lf 175926222913568) (lf 9150593966940080570422) (lf 175926222913568) (lf 175926222913568)) (node (lf 17114587355) (lf 138003608223776) (lf 17114587355) (lf 17114587355)) (node (lf 3260711) (lf 8781316788803793485836) (lf 3260711) (lf 3260711))) (node (node (lf 103364428988556) (lf 13690830888) (lf 891820490707484740) (lf 103364428988556)) (node (lf 1477224663142137864) (lf 1117002666804592712) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16711999689) (lf 134703730999344) (lf 16711999689) (lf 16711999689)) (node (lf 3391835) (lf 1071938082556788756) (lf 3391835) (lf 3391835))) (node (node (lf 1035927981061849222) (lf 8486367059599694495788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 137998104625160) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 765688905285599240) (lf 1859795) (lf 1859795)) (node (lf 83571943604235) (lf 108856349032470) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 614411) (lf 16643981323) (lf 891803990382395424) (lf 614411)) (node (lf 1107986675685277862) (lf 125358553464916) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 50033349713947) (lf 16844718102) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 936842186350477320) (lf 3252619) (lf 3252619))) (node (node (lf 3422740499) (lf 1144039658134208523) (lf 882806693175001126) (lf 3422740499)) (node (lf 13624713411) (lf 8412634137495366893632) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 138001998184518) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260721) (lf 7674539165976971395084) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 918844280247222312) (lf 7674728344649111994430) (lf 6375858207)) (node (lf 99740291233317385855918090) (lf 9371954907919625748556) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164155175485482) (lf 138002266783818) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375461) (lf 6272640663966070390804) (lf 3375461) (lf 3375461))) (node (node (lf 26941055131661) (lf 8265096202707324796972) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206735) (lf 16844718088) (lf 15101206735) (lf 15101206735)) (node (lf 7986798647) (lf 855765297221763080) (lf 7986798647) (lf 7986798647)) (node (lf 918817895927611416) (lf 882798990016725014) (lf 918817895927611416) (lf 918817895927611416)))))) (node (node (node (node (node (lf 286725) (lf 1026904286984699928) (lf 114354578391062) (lf 286725)) (node (lf 1351139265060642828) (lf 8265123224305089069100) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 15101206729) (lf 134703328296968) (lf 15101206729) (lf 15101206729)) (node (lf 2089207) (lf 999880487445102600) (lf 2089207) (lf 2089207))) (node (node (lf 1155085) (lf 900819990092513334) (lf 107756703318048) (lf 1155085)) (node (lf 136901614297241) (lf 123159932829786) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733373595) (lf 138001863180310) (lf 121510733373595) (lf 121510733373595)) (node (lf 3514795) (lf 111055640854536) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 136348770959466) (lf 1071957877524906022) (lf 12013707411)) (node (lf 15235342531) (lf 8043735284817523802176) (lf 15235342531) (lf 15235342531)) (node (lf 17248821457) (lf 138003608797278) (lf 17248821457) (lf 17248821457)) (node (lf 3522871) (lf 76969035431948) (lf 3522871) (lf 3522871))) (node (node (lf 35736342749209) (lf 954875276826345512) (lf 7674737355146901635140) (lf 35736342749209)) (node (lf 120410416439491) (lf 1144026463994724428) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315693613) (lf 138004682702958) (lf 7315693613) (lf 7315693613)) (node (lf 3539301) (lf 7453232284685629177876) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1204359) (lf 125353386082344) (lf 936857579513495574) (lf 1204359)) (node (lf 7449468971) (lf 1116987273641803820) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1130494775330652172) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 747682203089190920) (lf 893021) (lf 893021))) (node (node (lf 647185) (lf 1144019867529101376) (lf 1071964470836232224) (lf 647185)) (node (lf 1414164371210584090) (lf 139653412798566) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 15101305051) (lf 134702523695130) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 909834881834975240) (lf 3211535) (lf 3211535))) (node (node (lf 30238650343447) (lf 123155503644696) (lf 909828291207708714) (lf 30238650343447)) (node (lf 125908377247941) (lf 1035933474525855808) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603345246266892356) (lf 1130514568285077542) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3211591) (lf 8191120057635816423436) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 1117018059967332392) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301387) (lf 1117009263874359380) (lf 121510062301387) (lf 121510062301387)) (node (lf 140203773452495) (lf 1130525565414785092) (lf 140203773452495) (lf 140203773452495)) (node (lf 3391859) (lf 909828289731313684) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630683653) (lf 1026915282100977708) (lf 7231889373497756303386) (lf 4630683653)) (node (lf 91880723694654925561987088) (lf 116561118134336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 2023647) (lf 134701181468692) (lf 2023647) (lf 2023647)) (node (lf 1720444884563640414) (lf 111055640723464) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695883) (lf 1008918476045942860) (lf 107763145932848) (lf 1695883)) (node (lf 140200551833759) (lf 8265060179407863906358) (lf 140200551833759) (lf 140200551833759)) (node (lf 12913153249393756454942) (lf 16442064928) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 738671712144621580) (lf 3244315) (lf 3244315))) (node (node (lf 10671579283) (lf 1143997876692402200) (lf 1071964470836232240) (lf 10671579283)) (node (lf 12027736546106338197510) (lf 9150539933640156676168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 1130517867088445482) (lf 16577781927) (lf 16577781927)) (node (lf 3490125) (lf 81366008119316) (lf 3490125) (lf 3490125))) (node (node (lf 30239724199971) (lf 139649520484396) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302214727) (lf 9150621011627589025888) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1130534361910591562) (lf 2023669) (lf 2023669)) (node (lf 3441021) (lf 765696601867108374) (lf 3441021) (lf 3441021)))) (node (node (node (lf 40133852209157) (lf 14630871130) (lf 7674737332057157451802) (lf 40133852209157)) (node (lf 11437512784544503578662) (lf 139651399532616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950549) (lf 1103512760522489876) (lf 16711950549) (lf 16711950549)) (node (lf 17249067201) (lf 882796790993436680) (lf 17249067201) (lf 17249067201))) (node (node (lf 3288604689) (lf 1117012563684425818) (lf 1071967772995338314) (lf 3288604689)) (node (lf 1153027620231151800) (lf 9371981917422762115126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114587295) (lf 134701584252970) (lf 17114587295) (lf 17114587295)) (node (lf 3162411) (lf 76969035350028) (lf 3162411) (lf 3162411))) (node (node (lf 120958896734348) (lf 15435874344) (lf 909835988728627270) (lf 120958896734348)) (node (lf 14027399367) (lf 8486457149184428113996) (lf 14027399367) (lf 14027399367)) (node (lf 61030211084363) (lf 138003608223792) (lf 61030211084363) (lf 61030211084363)) (node (lf 3162463) (lf 882786895388737556) (lf 3162463) (lf 3162463))) (node (node (lf 162730942472200) (lf 900814490588217388) (lf 162730942472200) (lf 162730942472200)) (node (lf 8781650092566125297862) (lf 16844505096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958565) (lf 909804095508938760) (lf 958565) (lf 958565)) (node (lf 119855827861515) (lf 11006246934) (lf 119855827861515) (lf 119855827861515))))) (node (node (node (node (lf 286731) (lf 1143997877296545816) (lf 111063023042582) (lf 286731)) (node (lf 103915460010125) (lf 9150566939844758159404) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 134703730999304) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 11006033928) (lf 2023607) (lf 2023607))) (node (node (lf 9887797121270329483274) (lf 981884783653765174) (lf 107764488110112) (lf 9887797121270329483274)) (node (lf 1116998273120780440) (lf 136354072559706) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 120410684874907) (lf 138002265882646) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 107764488110088) (lf 3211529) (lf 3211529))) (node (node (lf 945853788618653843) (lf 83569997578264) (lf 7305793449980110340134) (lf 945853788618653843)) (node (lf 46734143692867) (lf 9150539929242110165056) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181475939) (lf 134701314867238) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 90169349111820) (lf 3473723) (lf 3473723))) (node (node (lf 10625756950164884619280) (lf 116555346772008) (lf 8191264204709729747014) (lf 10625756950164884619280)) (node (lf 981896882577490058) (lf 8486484175180238897236) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833871) (lf 1130514569895690302) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457383) (lf 828755799856988180) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335435) (lf 136348770959400) (lf 1071978764487606294) (lf 1335435)) (node (lf 11745452199) (lf 109963377180726) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879316) (lf 1103489670241091596) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056381) (lf 891797393312530440) (lf 2056381) (lf 2056381))) (node (node (lf 253959) (lf 954873081225707592) (lf 101166211170342) (lf 253959)) (node (lf 1564735) (lf 7379562420672666271798) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1130511268944838682) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 909835981346619400) (lf 3326223) (lf 3326223))) (node (node (lf 10256632915856606773254) (lf 136349643374616) (lf 104465953177648) (lf 10256632915856606773254)) (node (lf 8412670172896167502018) (lf 1144019866924957760) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099004218327990436) (lf 1130525563401519142) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 891813890684928012) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565637) (lf 1144050653250650152) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 1008926170412744794) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958097) (lf 1130514570432561222) (lf 1958097) (lf 1958097)) (node (lf 3375481) (lf 7305793440084505690132) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 8191120065332397817882) (lf 11074183301)) (node (lf 1466419) (lf 126456722931776) (lf 1466419) (lf 1466419)) (node (lf 135254830104774) (lf 134700106907668) (lf 135254830104774) (lf 135254830104774)) (node (lf 141304358887615) (lf 91270471270408) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1433759) (lf 1144026463994478603) (lf 104465954013246) (lf 1433759)) (node (lf 1144019871287591070) (lf 8265096208204882935862) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862875) (lf 138001460477984) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211553) (lf 828743704692031500) (lf 3211553) (lf 3211553))) (node (node (lf 10403094669) (lf 981879282806915112) (lf 1071978764487606320) (lf 10403094669)) (node (lf 1646665) (lf 9371927884122838220872) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 16443179056) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 81367081861140) (lf 3342673) (lf 3342673))) (node (node (lf 88859811084653856798556166) (lf 9371765739143089799212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 1117018059967381604) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 1130534363252768862) (lf 2056439) (lf 2056439)) (node (lf 3359103) (lf 909811792090447894) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760533807327459983364) (lf 15435874315) (lf 12349374496) (lf 79791760533807327459983364)) (node (lf 105015777091751) (lf 125358016593996) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950489) (lf 16844587030) (lf 16711950489) (lf 16711950489)) (node (lf 2105537) (lf 999890383049900040) (lf 2105537) (lf 2105537))) (node (node (lf 13959831692) (lf 123152416636939) (lf 7453250308979743342630) (lf 13959831692)) (node (lf 1597507) (lf 8043681241621995257920) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 16443179172) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 909804095509020684) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 864791188308672552) (lf 936859785516154954) (lf 4228128799)) (node (lf 1646789) (lf 8265123241897275113548) (lf 1646789) (lf 1646789)) (node (lf 61030076801099) (lf 138001461477438) (lf 61030076801099) (lf 61030076801099)) (node (lf 3318163) (lf 999880487445200916) (lf 3318163) (lf 3318163))) (node (node (lf 90068884478223274941366282) (lf 8043699245025388494892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 16844587016) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007253) (lf 81365337014280) (lf 2007253) (lf 2007253)) (node (lf 83565568262155) (lf 114360215797782) (lf 83565568262155) (lf 83565568262155))))) (node (node (node (node (lf 548899) (lf 100064618266664) (lf 891817184522125334) (lf 548899)) (node (lf 103365704188044) (lf 9150593961442522431532) (lf 103365704188044) (lf 103365704188044)) (node (lf 1745107) (lf 134705073340424) (lf 1745107) (lf 1745107)) (node (lf 206716307161204) (lf 12348211208) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 112711552868493) (lf 100064887128118) (lf 122058139484192) (lf 112711552868493)) (node (lf 4228276267) (lf 15033253984) (lf 4228276267) (lf 4228276267)) (node (lf 9224362949183415074970) (lf 138003608223766) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 122058139484168) (lf 3326217) (lf 3326217))) (node (node (lf 1243039678253408260) (lf 9150359763266782461976) (lf 8781532975879558823974) (lf 1243039678253408260)) (node (lf 55531042086981) (lf 9371927879724791709760) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 138001058676774) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 747674507178983436) (lf 3375425) (lf 3375425))) (node (node (lf 2886000675) (lf 119853881704488) (lf 2886000675) (lf 2886000675)) (node (lf 59928820162635) (lf 8412724220483030745172) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503516619794991923246) (lf 1103490773510832196) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441003) (lf 882786895388868628) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597603) (lf 900814492534374444) (lf 909811792090497050) (lf 1597603)) (node (lf 16040452263) (lf 123157516910646) (lf 16040452263) (lf 16040452263)) (node (lf 14295916693) (lf 1103503963892465676) (lf 14295916693) (lf 14295916693)) (node (lf 2007261) (lf 11006115848) (lf 2007261) (lf 2007261))) (node (node (lf 81605370723245044590002182) (lf 109960223342664) (lf 93469494607914) (lf 81605370723245044590002182)) (node (lf 69823350956087) (lf 8486367065097252634678) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 1130517866014703642) (lf 1810645) (lf 1810645)) (node (lf 3162391) (lf 936859778536783880) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 8043681219631762702360) (lf 114361557975088) (lf 18143619768329)) (node (lf 8412670172895966150788) (lf 8412634141893413404744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65427854647335) (lf 138000118186026) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162443) (lf 7305766414088694906892) (lf 3162443) (lf 3162443))) (node (node (lf 125355399856260) (lf 112161729380396) (lf 125355399856260) (lf 125355399856260)) (node (lf 990906280989769868) (lf 9150621008329054142554) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 958547) (lf 1130525565549002822) (lf 958547) (lf 958547)) (node (lf 3473785) (lf 8781532965983954173972) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1105927) (lf 13422878792) (lf 891813891624452122) (lf 1105927)) (node (lf 12282388627) (lf 112163608428616) (lf 12282388627) (lf 12282388627)) (node (lf 1745049) (lf 1103486372243030036) (lf 1745049) (lf 1745049)) (node (lf 9445881521099734106334) (lf 104464611000328) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1187857) (lf 1035944471588290644) (lf 114361558663248) (lf 1187857)) (node (lf 35738356162593) (lf 9150566945342316298294) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862863) (lf 134703730999328) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162407) (lf 7453151215494289850380) (lf 3162407) (lf 3162407))) (node (node (lf 14832328845) (lf 1144008871808172072) (lf 936853188446388286) (lf 14832328845)) (node (lf 44535120437257) (lf 1026930673317609544) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504023753) (lf 134703328297008) (lf 15504023753) (lf 15504023753)) (node (lf 3473749) (lf 909808493555531796) (lf 3473749) (lf 3473749))) (node (node (lf 100617059360931) (lf 8043645201829859950636) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966989007) (lf 137999850315814) (lf 14966989007) (lf 14966989007)) (node (lf 2056419) (lf 76967961526280) (lf 2056419) (lf 2056419)) (node (lf 3473791) (lf 3221487638) (lf 3473791) (lf 3473791)))) (node (node (node (lf 106507) (lf 868363) (lf 114360215797792) (lf 106507)) (node (lf 855785096552530086) (lf 139651667968076) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 51133398212635) (lf 137999849668630) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 882798990016725000) (lf 3195139) (lf 3195139))) (node (node (lf 3422724115) (lf 1144037459110920203) (lf 891803990382477350) (lf 3422724115)) (node (lf 5570617411) (lf 7822338327135587500096) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457250336) (lf 134703329083460) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 7010456379322219577356) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 981890277923356712) (lf 1071971072872398928) (lf 6375596059)) (node (lf 58829979639883) (lf 8412724216084984234060) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164705535475754) (lf 138001998348358) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3440993) (lf 909817294615035924) (lf 3440993) (lf 3440993))) (node (node (lf 94569476931722) (lf 9150503889449974857772) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396644407632502259728) (lf 137999849668616) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 747678904554258440) (lf 8121147447) (lf 8121147447)) (node (lf 819738704125280280) (lf 891803990382395414) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 1204357) (lf 116557292929064) (lf 891820483057057814) (lf 1204357)) (node (lf 4228259887) (lf 9150611975841031946284) (lf 4228259887) (lf 4228259887)) (node (lf 1794259) (lf 1103463281961631756) (lf 1794259) (lf 1794259)) (node (lf 17249018041) (lf 114354578178056) (lf 17249018041) (lf 17249018041))) (node (node (lf 7527046280383705464964) (lf 918839886160166976) (lf 891820483057057824) (lf 7527046280383705464964)) (node (lf 172627486720042) (lf 136354743648356) (lf 172627486720042) (lf 172627486720042)) (node (lf 6241869901) (lf 137999716401178) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 936853181466918920) (lf 3260685) (lf 3260685))) (node (node (lf 14295441557) (lf 109961363914776) (lf 101166478655530) (lf 14295441557)) (node (lf 117111747289283) (lf 9150593972437638709312) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7453232280287582666764) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 1035951066443415592) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 1026937270387376212) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 936856482484977732) (lf 16040911055) (lf 16040911055)) (node (lf 3285391) (lf 1071938082557001748) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 981879286095626284) (lf 828753601236353050) (lf 1409359877)) (node (lf 35737416622121) (lf 136351656640566) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 137998641578004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 12348293128) (lf 2089087) (lf 2089087))) (node (node (lf 1433745) (lf 954875280248963148) (lf 891806195714146346) (lf 1433745)) (node (lf 140200686117047) (lf 7527172402059630149686) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701915) (lf 16845668384) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 1071978764487606280) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 8412670144302153367576) (lf 891820483057057840) (lf 1269787)) (node (lf 12027628456416746422278) (lf 8265096218100487585864) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504007335) (lf 1130512369530224682) (lf 15504007335) (lf 15504007335)) (node (lf 3293515) (lf 7674755338759085572108) (lf 3293515) (lf 3293515))) (node (node (lf 30239321546787) (lf 125355869110316) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465227) (lf 9372063002007264231514) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 1130517869235929162) (lf 811091) (lf 811091)) (node (lf 3219847) (lf 8781541973183208931348) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 14227767307) (lf 7453340374375221149722) (lf 581639)) (node (lf 30239992635415) (lf 125357748158536) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040009) (lf 1130514567077117972) (lf 2040009) (lf 2040009)) (node (lf 9408965512754617893054) (lf 122056797306888) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5435957261) (lf 1008926172627337306) (lf 936856485639094340) (lf 5435957261)) (node (lf 106115691421881) (lf 9371954895824997842998) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070879) (lf 134706147213344) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 693631310174011404) (lf 3309863) (lf 3309863))) (node (node (lf 120956615032972) (lf 14227767336) (lf 909834889216999492) (lf 120956615032972)) (node (lf 114912455614661) (lf 9372062992111659581512) (lf 114912455614661) (lf 114912455614661)) (node (lf 2040037) (lf 138002265882672) (lf 2040037) (lf 2040037)) (node (lf 3440987) (lf 7453178241490100633620) (lf 3440987) (lf 3440987))) (node (node (lf 1035927981531652230) (lf 864785693569187884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 81371712356360) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 76969035268104) (lf 1859763) (lf 1859763)) (node (lf 9060024331) (lf 111055640723478) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1155211) (lf 16644137080) (lf 909818389160312864) (lf 1155211)) (node (lf 1107989974287311014) (lf 126458065109076) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12765570287955625001034) (lf 16443179030) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3285391) (lf 12348424200) (lf 3285391) (lf 3285391))) (node (node (lf 5570224147) (lf 126452897759334) (lf 891813892429758502) (lf 5570224147)) (node (lf 14161584323) (lf 8486421113790339317824) (lf 14161584323) (lf 14161584323)) (node (lf 15101321425) (lf 134703731736650) (lf 15101321425) (lf 15101321425)) (node (lf 3309873) (lf 8191048000041778364428) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 954873077803057192) (lf 7453376422963449479230) (lf 12819095707)) (node (lf 99740291233317385788735498) (lf 1026932872340865100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 134704134553680) (lf 7315742821) (lf 7315742821)) (node (lf 3391845) (lf 747678905225494548) (lf 3391845) (lf 3391845))) (node (node (lf 59926672416811) (lf 8412670155297269645356) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027432137) (lf 16443179016) (lf 14027432137) (lf 14027432137)) (node (lf 17114800375) (lf 882786895388639240) (lf 17114800375) (lf 17114800375)) (node (lf 954846692946640920) (lf 909820588183601174) (lf 954846692946640920) (lf 954846692946640920)))))) (node (node (node (node (node (lf 548869) (lf 1035911486239457304) (lf 104465953177622) (lf 548869)) (node (lf 103915460059301) (lf 8412697176895033917484) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399313) (lf 138001863180296) (lf 14027399313) (lf 14027399313)) (node (lf 17114783927) (lf 1071938082556772360) (lf 17114783927) (lf 17114783927))) (node (node (lf 9887652990688889487364) (lf 900819990360948790) (lf 108856349163552) (lf 9887652990688889487364)) (node (lf 136902151184537) (lf 125358956118106) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066955) (lf 134703462531094) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 114354578391048) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 139646433312779) (lf 7231979452087373643814) (lf 14161191059)) (node (lf 15235375299) (lf 8265096213702441074752) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942032) (lf 138004682539118) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359035) (lf 891789696731185164) (lf 3359035) (lf 3359035))) (node (node (lf 35736342700049) (lf 1026932871938015272) (lf 8191246189211708604484) (lf 35736342700049)) (node (lf 8043708269824413548682) (lf 9372062994310682837068) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 1130511271360757822) (lf 7315497005) (lf 7315497005)) (node (lf 3359079) (lf 7674593213570546450452) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335431) (lf 126452897726504) (lf 999907975236206614) (lf 1335431)) (node (lf 4228243495) (lf 1144008871808679980) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1130496974353940492) (lf 1744981) (lf 1744981)) (node (lf 208914994790492) (lf 765696601867108360) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 253963) (lf 1144019866924613643) (lf 936857579513495584) (lf 253963)) (node (lf 12953559213) (lf 16643981418) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 138001058578458) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 936856480001851400) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 125354526933016) (lf 999900283755282474) (lf 84022336846697872777953286)) (node (lf 117111747289221) (lf 9150620994035402981440) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789637) (lf 1103496269055787046) (lf 15369789637) (lf 15369789637)) (node (lf 3227975) (lf 882782497342357516) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 126450951569448) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 1144030862041235540) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 1103512763743715396) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424627) (lf 936849887495585812) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000375941) (lf 1035922481355735084) (lf 7305676349792728727578) (lf 10000375941)) (node (lf 11215841098488869093392) (lf 119859653066816) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2023623) (lf 1103473178103300116) (lf 2023623) (lf 2023623)) (node (lf 1720444884563640382) (lf 114354578259976) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302663) (lf 1026932874287022156) (lf 108862657577008) (lf 1302663)) (node (lf 864796144030826654) (lf 918834386655871030) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913288357932668928030) (lf 16844718112) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 6124985642184786214924) (lf 3277083) (lf 3277083))) (node (node (lf 14698143899) (lf 9372062965723380514840) (lf 909835981346619440) (lf 14698143899)) (node (lf 15503777987) (lf 8412697192288196706376) (lf 15503777987) (lf 15503777987)) (node (lf 15503777959) (lf 1130525563669954602) (lf 15503777959) (lf 15503777959)) (node (lf 3178833) (lf 90169885769748) (lf 3178833) (lf 3178833))) (node (node (lf 56628540137507) (lf 7084369473998944649260) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989323) (lf 1117015860944126048) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 1130525566220091472) (lf 2007267) (lf 2007267)) (node (lf 3473789) (lf 855768595756695574) (lf 3473789) (lf 3473789)))) (node (node (node (lf 40134926016521) (lf 15033491552) (lf 7674755346455666966554) (lf 40134926016521)) (node (lf 11437512784544503578646) (lf 116561923440716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101239449) (lf 1130534358286712852) (lf 15101239449) (lf 15101239449)) (node (lf 2105593) (lf 891803990382395400) (lf 2105593) (lf 2105593))) (node (node (lf 5436088337) (lf 1144034160575987723) (lf 999913477492162640) (lf 5436088337)) (node (lf 140750441922748) (lf 1144014369366818870) (lf 140750441922748) (lf 140750441922748)) (node (lf 9371954918371161129118) (lf 138000119136298) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195179) (lf 101164465176588) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 868392) (lf 936857586492899398) (lf 1302559)) (node (lf 1646791) (lf 954875278302806092) (lf 1646791) (lf 1646791)) (node (lf 61030211084331) (lf 134706147213360) (lf 61030211084331) (lf 61030211084331)) (node (lf 3211615) (lf 891794094777696276) (lf 3211615) (lf 3211615))) (node (node (lf 1400875) (lf 9150485875051465343020) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 134700509380616) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 936825693675814920) (lf 958549) (lf 958549)) (node (lf 123154362793995) (lf 12349374486) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548875) (lf 94560953106443) (lf 114361557975062) (lf 548875)) (node (lf 103365704237220) (lf 9371927868729675431980) (lf 103365704237220) (lf 103365704237220)) (node (lf 6107603027) (lf 138002265882632) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 91262015422472) (lf 2039929) (lf 2039929))) (node (node (lf 9731940485) (lf 1008906381418037302) (lf 108863999754272) (lf 9731940485)) (node (lf 136351858475160) (lf 139652607492186) (lf 136351858475160) (lf 136351858475160)) (node (lf 9224371956933029675210) (lf 134704133701654) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 108863999754248) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 1143997876691861528) (lf 7453367402570055188518) (lf 1220629)) (node (lf 46734412161093) (lf 9371900858127027437632) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 137999849750566) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 101166076755980) (lf 3506491) (lf 3506491))) (node (node (lf 10625756967207516225552) (lf 1117009263874179112) (lf 8191291226307494019142) (lf 10625756967207516225552)) (node (lf 981897982089117834) (lf 981901274113589332) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076833839) (lf 1130517868430622782) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539303) (lf 7231889370199221420052) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1597579) (lf 139647037456424) (lf 747682203089240090) (lf 1597579)) (node (lf 12819226795) (lf 112162400469046) (lf 12819226795) (lf 12819226795)) (node (lf 12544308434414017740820) (lf 1130512367516958732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105589) (lf 909811792090447880) (lf 2105589) (lf 2105589))) (node (node (lf 385055) (lf 1008916276754251848) (lf 882796797436133414) (lf 385055)) (node (lf 4362592311) (lf 7822284278442500816950) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1130512368456482842) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 936857579513495560) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 139648178307096) (lf 107764488110128) (lf 1253401)) (node (lf 7822338331541218279556) (lf 9372062987713613070400) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1103512761730449446) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 909828289194442764) (lf 3424585) (lf 3424585))) (node (node (lf 94569074278532) (lf 100067101294636) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510062301325) (lf 9150593986731289870426) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105553) (lf 1103496271203270726) (lf 2105553) (lf 2105553)) (node (lf 3408249) (lf 7453367392674450538516) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221666949) (lf 1144008871808172043) (lf 101165404913690) (lf 13221666949)) (node (lf 450611) (lf 12885770304) (lf 450611) (lf 450611)) (node (lf 1843413) (lf 137998641790996) (lf 1843413) (lf 1843413)) (node (lf 141304358756543) (lf 93469494558728) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1695903) (lf 981901273039798283) (lf 107764488896580) (lf 1695903)) (node (lf 9371810785588483047582) (lf 8412670160794827784246) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025195679) (lf 134703328296992) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 7010429357724455305228) (lf 3244321) (lf 3244321))) (node (node (lf 12684845205) (lf 1035922479140667432) (lf 882809992917844030) (lf 12684845205)) (node (lf 44535120453701) (lf 1008916274808094792) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 16845832240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 101165002047508) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120682653817520134) (lf 7379562415175108132908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449862223) (lf 1117019159479009382) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 666609712007053320) (lf 2023651) (lf 2023651)) (node (lf 3383707) (lf 999883785980035094) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605864921497911300) (lf 15436177510) (lf 107763145932832) (lf 79791760605864921497911300)) (node (lf 135802505339063) (lf 126457528238156) (lf 135802505339063) (lf 135802505339063)) (node (lf 1117015867118911640) (lf 16443015190) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17248821441) (lf 1071947978161569800) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 1117015861950873696) (lf 8781415882289246978086) (lf 1204243)) (node (lf 4765294659) (lf 8265042170506912530496) (lf 4765294659) (lf 4765294659)) (node (lf 53332555735073) (lf 16845832356) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391789) (lf 999876089398607884) (lf 3391789) (lf 3391789))) (node (node (lf 6375612447) (lf 1116992771199516712) (lf 999910180299456586) (lf 6375612447)) (node (lf 1712329) (lf 981896876067078220) (lf 1712329) (lf 1712329)) (node (lf 61030076604459) (lf 134703329247300) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 1071938082556870676) (lf 3342687) (lf 3342687))) (node (node (lf 783720904639398026) (lf 8265060173910305767468) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553310987325458780586000) (lf 16443015176) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 693635708220506120) (lf 2023543) (lf 2023543)) (node (lf 774702701744422923) (lf 122056797306902) (lf 774702701744422923) (lf 774702701744422923))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176487464) (lf 909831583300042774) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 9371954890327439704108) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 138003608223752) (lf 14698586323) (lf 14698586323)) (node (lf 25233924212) (lf 107756703105032) (lf 25233924212) (lf 25233924212))) (node (node (lf 11610988677) (lf 1116992772475125814) (lf 130854232637472) (lf 11610988677)) (node (lf 4228276251) (lf 136354475212896) (lf 4228276251) (lf 4228276251)) (node (lf 1810525) (lf 134706147213334) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 130854232637448) (lf 3178765) (lf 3178765))) (node (node (lf 10268876947) (lf 9371720692151699734552) (lf 7674737338654227218470) (lf 10268876947)) (node (lf 97926090784102505085681668) (lf 8412724209487914467392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 1103486373450989606) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 828753600296828940) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 1117012562409111592) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 9150593983432754987092) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538449985582) (lf 1130512371275055172) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3457387) (lf 891794094777827348) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7158066364012550996100) (lf 918828891312324652) (lf 101166076870682) (lf 7158066364012550996100)) (node (lf 16040583343) (lf 125356540198966) (lf 16040583343) (lf 16040583343)) (node (lf 14832804037) (lf 1130525561656688652) (lf 14832804037) (lf 14832804037)) (node (lf 2007229) (lf 91262015504392) (lf 2007229) (lf 2007229))) (node (node (lf 1187979) (lf 1117002667811340360) (lf 101166479605802) (lf 1187979)) (node (lf 8523341879) (lf 864791191127326774) (lf 8523341879) (lf 8523341879)) (node (lf 1810637) (lf 1130525562596212762) (lf 1810637) (lf 1810637)) (node (lf 3211543) (lf 999910174259494920) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 8265042148516679974936) (lf 122058139484208) (lf 18143619751945)) (node (lf 8412670172896167501956) (lf 918844282260521032) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400242012121219110) (lf 138001058709546) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195211) (lf 7453340366678639755276) (lf 3195211) (lf 3195211))) (node (node (lf 1026915284114751620) (lf 116559775957036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990904631520952460) (lf 9371981937213971415130) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 1103512763877933126) (lf 974947) (lf 974947)) (node (lf 3506553) (lf 7453376399873705295892) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 13422362635) (lf 909828290133966874) (lf 73735)) (node (lf 100067571941522) (lf 116561655005256) (lf 100067571941522) (lf 100067571941522)) (node (lf 1843401) (lf 1130507970007253012) (lf 1843401) (lf 1843401)) (node (lf 9445881521099734106302) (lf 107763145932808) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1140957193) (lf 1117009265149542484) (lf 122058140057694) (lf 1140957193)) (node (lf 175926223028272) (lf 9371927874227233570870) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862815) (lf 138002265882656) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211559) (lf 7674512144379207122956) (lf 3211559) (lf 3211559))) (node (node (lf 12684796045) (lf 12214255656) (lf 999903583229689918) (lf 12684796045)) (node (lf 1477224663142154308) (lf 9150611991234194735176) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2040039) (lf 134703462531120) (lf 2040039) (lf 2040039)) (node (lf 3490133) (lf 936830091722407956) (lf 3490133) (lf 3490133))) (node (node (lf 819750800901554310) (lf 8265006130714777223212) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040730831) (lf 16845283376) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 90169348816904) (lf 2056403) (lf 2056403)) (node (lf 3506559) (lf 12348293142) (lf 3506559) (lf 3506559)))) (node (node (node (lf 221195) (lf 1138794) (lf 101166210138144) (lf 221195)) (node (lf 9076653869361651925158) (lf 119860995244116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905995) (lf 138000118136854) (lf 52232909905995) (lf 52232909905995)) (node (lf 3219847) (lf 891806189405683720) (lf 3219847) (lf 3219847))) (node (node (lf 5570207763) (lf 125351439925259) (lf 909818389160394790) (lf 5570207763)) (node (lf 6644359235) (lf 8043699256020504772672) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401323032608) (lf 138001863966788) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211569) (lf 7305604284502109274124) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 1008911876090232872) (lf 1071978769453793374) (lf 4228112407)) (node (lf 99739700883462732043010058) (lf 1008918473831350348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164705535279146) (lf 111063023394890) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3490145) (lf 936838892379308052) (lf 3490145) (lf 3490145))) (node (node (lf 95668988559498) (lf 9371864818334892130348) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448525) (lf 138000118136840) (lf 14027448525) (lf 14027448525)) (node (lf 8523800679) (lf 81367081844744) (lf 8523800679) (lf 8523800679)) (node (lf 864774700399067160) (lf 909818389160312854) (lf 864774700399067160) (lf 864774700399067160))))) (node (node (node (node (lf 1335429) (lf 123151745089543) (lf 936856480001851414) (lf 1335429)) (node (lf 7449485359) (lf 9371972904725949218860) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 1130484879725854732) (lf 1728707) (lf 1728707)) (node (lf 2039993) (lf 122052099096584) (lf 2039993) (lf 2039993))) (node (node (lf 139275) (lf 981890277923356683) (lf 909834881834975264) (lf 139275)) (node (lf 172627486720026) (lf 139653278580836) (lf 172627486720026) (lf 172627486720026)) (node (lf 6510321749) (lf 1130494776270176282) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 999903577189629960) (lf 3293453) (lf 3293453))) (node (node (lf 14295408773) (lf 112160387203096) (lf 909820588183650346) (lf 14295408773)) (node (lf 125907840311491) (lf 9371954901322555981888) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418382426180) (lf 1103490771497566246) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195205) (lf 828755799320117260) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 123152416636968) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947140) (lf 9150611997831264501844) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 1103496271069052996) (lf 16040911023) (lf 16040911023)) (node (lf 3309935) (lf 855785094202769428) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630585349) (lf 1008900880973791243) (lf 7453232287984164061210) (lf 4630585349)) (node (lf 35737416605737) (lf 139650191573046) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827027) (lf 1130488178797658132) (lf 1827027) (lf 1827027)) (node (lf 69826975227967) (lf 104457765650440) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1695889) (lf 954875280517398604) (lf 909820594223661098) (lf 1695889)) (node (lf 140200686117039) (lf 9150485880549023481910) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701903) (lf 134701314785312) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 666609712141336588) (lf 3326231) (lf 3326231))) (node (node (lf 6107160603) (lf 9150566928849641881624) (lf 909834881834975280) (lf 6107160603)) (node (lf 98531217785703672605851654) (lf 8412670170690432434248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 909820591069544490) (lf 16040911047) (lf 16040911047)) (node (lf 3342667) (lf 8191264172823892541452) (lf 3342667) (lf 3342667))) (node (node (lf 30239724216359) (lf 126455380754476) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465223) (lf 8486529217773582450784) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 1103503968053215306) (lf 811059) (lf 811059)) (node (lf 3375485) (lf 7674755343157132083220) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1368199) (lf 14228217940) (lf 8191210137324945391642) (lf 1368199)) (node (lf 34638307581975) (lf 126457259802696) (lf 34638307581975) (lf 34638307581975)) (node (lf 1646745) (lf 936830094205911060) (lf 1646745) (lf 1646745)) (node (lf 17249067257) (lf 91262686642184) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214731785) (lf 1026940568519524363) (lf 909835987386449990) (lf 2214731785)) (node (lf 141300197744825) (lf 8486529194683838267446) (lf 141300197744825) (lf 141300197744825)) (node (lf 140202699612367) (lf 138004682096672) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326247) (lf 90169348898828) (lf 3326247) (lf 3326247))) (node (node (lf 120958896783508) (lf 14630469672) (lf 936856486981271620) (lf 120958896783508)) (node (lf 13490512069) (lf 8043735291414593568844) (lf 13490512069) (lf 13490512069)) (node (lf 1876169) (lf 134704133701680) (lf 1876169) (lf 1876169)) (node (lf 3473755) (lf 765693303332274196) (lf 3473755) (lf 3473755))) (node (node (lf 8486322024707295297670) (lf 9371810775139363586092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 134700106678280) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 101164465094664) (lf 1728691) (lf 1728691)) (node (lf 100064618266635) (lf 114354578259990) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1269899) (lf 17046757502) (lf 891806189405683744) (lf 1269899)) (node (lf 1107989974220161190) (lf 14227947604) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765570287955625000986) (lf 16845832214) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3318163) (lf 104457765781512) (lf 3318163) (lf 3318163))) (node (node (lf 3422773267) (lf 1117019160485757030) (lf 909828290939273254) (lf 3422773267)) (node (lf 15235326147) (lf 918839884214009920) (lf 15235326147) (lf 15235326147)) (node (lf 17248821471) (lf 138002266619978) (lf 17248821471) (lf 17248821471)) (node (lf 3326257) (lf 8781343810401557757964) (lf 3326257) (lf 3326257))) (node (node (lf 14966579355) (lf 981894675969933352) (lf 7674737351848366751806) (lf 14966579355)) (node (lf 113813212455107) (lf 9150611993433217990732) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742797) (lf 134705074077790) (lf 7315742797) (lf 7315742797)) (node (lf 3424613) (lf 828753600833699860) (lf 3424613) (lf 3424613))) (node (node (lf 59926672416781) (lf 954857686116761644) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724066449) (lf 16845832200) (lf 114912724066449) (lf 114912724066449)) (node (lf 2040055) (lf 891794094777597960) (lf 2040055) (lf 2040055)) (node (lf 981868290710913048) (lf 107756703318038) (lf 981868290710913048) (lf 981868290710913048)))))))
set_option maxRecDepth 524288 in
private def p37158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16410f80e11996329c6c0813501f24ac635491d5024d4abe119862d0c52188491c52ad816a1a9c33d86b902594aae10f9295255302d435582490dfb19fc37e52a7a54e32dc0bc8c68a54f05c40ba8c94a54b001c19f52a380ee01e4650529581d203846094cfb846618b4314862119f64a524dfc58b137d4a86650817118ed4a4e3dd86b499f733ec119807d25221a0c0b3818102fa4a4c03c822519d631c464e8cbd1a0a03941e7926f026a2fc2937c05924dd4a7e0359241816a49043454d8198fe360402c83cf01694a76119805f253709b40eb52938466017c0eb826d1a6d33ee316823300fa4a4410786830c46007c018803524ce4a6405d80cf02ce060404e838f072233ec018926700f208949498c708d8f1e74363529399d6327465e8d0519fe03e40729292a53318b411986290c424a5616682d104da0baa67dd29518ed33de67b8bf106a233ea94bc62112a225542c5894ea52b330c69a8ca11a8e350c072821f00ee03e4949c3cf08f20022948c19f03ed4a3629783448d071a0c683528584b20b4c9455225a3be091237dc21b00b6188405a92450d4e0b4c33d82c90db209640e54683a50a1a0c0fc86210412352c6b4807904321bec0b381811b9a326466f923b00b2039405a86a70cf61b649128d31251a4914923928f85a60964164528d83c2306a912c05f0466065c91281d6a4cb05c409346fb99be1bec60d52638ce61ad409446fba50a1a0c1048d4b0df608cc6988d690432188493282c905a6498a932d2850d0635a40f082091a96065410c825924ca3262945c24523be072a944c7bb0da91bee94286831ad208246a5862d0c52188416686fb05d54a1e0be8160a50b49fc34152838f7a1b0a940c12f031549fe316927d84220854040822f24f149ee10a9279833207da93bc7bb0e4549d61df805d02ea361605a86a70cf61c9c19e473b828602d4361867d8f7a1a92004c1430d861b1c33b867d0d4a1cec05a800906ed1a0e3418d84a4e71b1c3ce873aa4e319cc924c6cb03191a0e6b4924b1a961a0c66f86fb9836015c0729249043201e437d818102fa373464c8cb9247604d4937c0f924db02d4935c6a724d319ec35c81288df7086431082d1059a09b41698c991a6204d437d526782fa48a2341c621042e08cc6988d690d060b241698cdf1836498e37d813519311bee0f080e52492062c368867d0df6092a341d24b1a961a0c6b48d0703f630e41198d31032a085c066825924c63262932c05b03961b54339868b01c249249308135000601aa931c049035e00c49148cb902e203e466f8c1b24c3016c09a81e1024e072c92fc6bb0f3a1b6a92ec62d0c56057a92dc12700d6496635a87bb0d15495e3de86b08d071a0c0d88d06a49702049255255874e0e2a8e4c0832391494e33f86dca4a3478c226524f8fa21e4e3e18792a49b1b7405a867f0d55492e11781f2836306c400f81b8a49305ac64c40ad815e02b4923c195039549161229243816a1bd4920c7bb0d4548fe273923d89d2063a91dc62307960f1c91bcdb923c637123e9c0c701920b423c5c05f0466065c0eb468988760482341c6830c3e3612341c6890c4228a451282ad1836254c2a88a210a1e17dc91b878b0d061f4c3235237a46e14da344c621055a48d434485f30aa2288a91cc2eb05991a2615692350c42289c30887ad0d121e1c2a889551446143c29b8c1b246f07846b452358be248443235233804248c601a81aea45f17dc916c64724571f3434487bf8f7e189a914c623244f01fc0a551998be24662912c26d1b090b2e06884e685930b2c06682c8a447188411b85a92443033c16647058cc2166c32b46878d0e1c1290fc1a1034617828f9c2a9096e47ca342c6850f6d487690292118f9a1a24908521b855217b431d521981260ee290bc5f30c2148562f88648a3eb47d438352138f621a0c38c82d6a4231eb4308520f87ce16c2906c253006d482e2f88614a413067401b52078d121c52902c5f90c91480e0c482d88e031f3c380520189e21d443e18772a3ff1a0c38c51fd896a18ea8fdc4030b611d4e3d98752a3f318842fe8656a3ef1d843bc870e8e9f1d3c3acc7cf0eb147d63e787ac8f4f170c3ae87b30f4d47ce0498160a35f17542e391aea3e30aa431d41ef845e07ba8f7c22d03e147b62598325076547ae27891e98f621ecc3ba51e7803a00cc19751e58332081c0f74501860214028f1c08307b20c041c751e1848e477e36a87bb0de94776310866523b70a9c31d51d980c218241a551d78e5247563ce86baa3a70d2c29d85430bc1474606280cb006d473e2f28525239b189c3bf87b30f8906760cd819d0bc1472e0418c1723930f6c1c751c787c6034a8e2c4af0769470e1de83f28ecb1eec3b251c1895e0ee28dfc723237b1eec3a3450181060f641c344fb8a0213ec31d51bb981e11e460b51b781060bec8db51b987a601841ae82f9069546de1d183d1070d46d631382d70f821f0c38b51b3896e0aac31d51b18bae17248d7c2a9235b12dc31d51ab893a0dcc2bf91a988fa189c3ac91a78f9e1efa8d2c23103e5468e2f186130a4246863d7877d8f861df28cfc4af0c75467624e83730905466e24c847ea333184c32387ad232f1f3c3e646178bc6185a20dc5e30bea185220cc419083600da8cac24f055e0a728c9c19f045a077a308c5e30c21) (ReplayFast.packedGroup 6 0x188c31082c905a20b4c06781810b52150463a8d0b261e34b402c821925524a5e1e583c7260948962a5844ca3c34b1c11b862102fa499c1688031003a09b40d78ce292a3040c933494d815a2534963480f8272057a33bc5410b5105163108950815b02b433b924b0c5a18ac97d8145003a499c95191e1101e1bec98a804902c1478633b894d846e18844a641458cee08dc3108145129b25344a8c2d105020b324a6c2370b9a18842eb80cf030216a40dcc53f08990516925814524ce4a8c33b823725f602b410d805b101e1bec98a861f03720a4c16985510c4224562d483bb2551242631089172332187c48a480f97ee330c63b81e1026a242237dc2370436016c31081950df60eec2d4852f23c24b420a2c677046e4bec056924b0c42203c06785a90a5e00ac0198623019e0e3c018821b0376016c0a292a3035e4c544a6895125de0dd4912480f806600ac0188677046e4bec056821b0376016c92586230c420b3416981af262a25344a8880f248a0eec1ba85a9071e14bc912d2e11a8502b633b82370436492c310816701421b9c16882cd04b20b4c4879229006200740d79315244a02b233bc677121e059c914803300fe188c4e08683249618a4373856f134e0e3c947c3d10b61269e66b816b1919243e97b8c6902d231b2373ccc302d631da33dc54f23c64b8233bc67b03c21a0c92592fb17ee19dc955467b8cf61a0c10d81bb00b6188c2ea85cd252e2544407854f0b22478c97792f901ca15bc66b467f816a19f4373467b8c422712339c629241d164e4d38683258e164c339867787920f3497f46738d064b1c4d3859301ca016c10f867317ee01e405a93290d4a1a9c35586770cf619fc37387370db21e7c48792ab03f62f6c03e928ea557016c341821f00f202d4353867b0db21a9433b86e7032a18840f6856f25fe14cc0e9825925520b4c164528fa62a01e410f862900924a3c607856f0b2a14bc2998c0b00c216c407583d306ca02741a5839105da0de2947c62924aa16c2487c19500f2016c10f862103f249fc0f6856f181e4bfc92a853325564a3c0e94673810208bc0f981f703f249fc104803103264c5493386fb00ee2fa22c9c0e503c2164c040822f03e607dc93f8027006200d49338673265a01dc3f6813518d119ce31183bb07860f241e7838f1b7a3704075818101a5164e0f080e500b61884998932b07760f0c1e483cd2666164c339868b266a323409a890f0b22243299ac62323c630bc644803b026a01aa999c6231a86478c69e533180f21fb409a8c76a6570784072805b043e188405a86a30d4e19cc33d868b0db24ca463b813500d6243c48680050b160732994c05b043e02d4353867b0db21a8c33986f52651269e963805b0d06087c63f86230baa173497d8bed03c24cac66b91e30a9e334c1e685331052269c9968cc3265f07ac977532b80b6087c03d83c9016a1a8c35386730cf61bd436c932b19864cb6040822f03e607dc0fc81930df54cae02d821f26531884923825905924c9e169824aa64b188c1c58c2f072200ec0445323832a14cc0e9532180b6491c0e885331a794c7e6c09246a63b1eac36c531b81f24ab298ccc7718962fdc98bc133024d4c560f08bf0a6271b3c988c7ab0d1d164e02d821f0c421a8c36a80b507920f3497f81e125a216342c989aaa5ff188c60791e318154bd602d81e125e94b1e63f92c7261e31d497f816b19814b1e039807700f2327c685817d258d4c3e0728cc0a5ff31fc63a80590d064c1c10f80b50d4e19ec35c92ff19814c3612c92aca5ff4bfc09a8bf4a5ff4bfc985c05902514c2609a818aa60f188c1e483cd260b34948f18d20a55b016495652ff81de03e497f53038f9e1c1a980c0e101b64a5492a8bdaa5ff499c64f52fd819e0b42617c6230106478c1c58c2f074e36c297dc0e501c22fb297cd24b01ca330a97bc16b02e2326a957c6e7255e091a97ac03d00d54bce69285331b594ade95b808aa5e31ef434c52efa486091a976c259248d4bae3118c9f196614cc8f18caea34f170c31391a70f4548ae9158648a5d301ec02d86a50d4e19dc33d86c30db207340088142a5cf07b436bc6d725cb1ef43734d819b021b62971c05b25a14b866928c0f25a203848f052df82d202d404492dd8d461eec34b525587a2495296dc3c9079a36b2340c72d016a1a0435652a58daa1b74339867f0d161cac95252d98d4e02d296bc0b50d461a9c339867b0d161c9c952d2a500dd4b563d58726a5a7064c0fb52d1832a0732967c5332595495603e862324a94b3631686290c4217642e6827b05d60b22965c2f306894b2603b8079194634d4963d229045e4b1601881f6a58708bc0fb52c1998e4afe0b58c7a9a6f188c1e483cd19f735748f18d589997478c6da4c7f999649fc9258cfb18fe34da6a7c0ef01f2499c6504c7f8d06332c67d82330c5a18a431080791a9e0bac16482cd04b2059c0c0817d18fd4af665791e319654aee0358003024d4ae607483c325514aae95583c318254ade34c92af8f7a1bda6a7cccb19f6353a94dc08307a2034a67dc2330c5a18ac310826d250e0b42665c23300be33ec0cb929b04661a0c31686290c424abc0b3818102fa0bac164825919954ad695980b4a5634ac405a52918f561ae2665c07d2522332c6a752b38d7236063d586a699974a8c63fcc7f17fe)) (q (ReplayFast.packedGroup 6 0x4f40f180cf019a031c060862303ae00d4969838f1b9a15bc6e05345837603340609345252e4e4e685938f83ee0664671529783764a5c0be8d1926ce04f40f18167019e033402b862100f2088c05a86a70f561c9c9c78d250ade34c42d4852f259614fc6905391807600f4612814d18914e3e0dd9297019e030402b862323c60e3c69082ed05f60cf41a88d1ca52f188c94b523b879e4b4c91d53878456352a9c0c2d504954d1612c817f019a031c2e685d7268a077297bc17f192a4c940be8c81037631d499e8c77044631b406f816700ae01e405a86ab0eda1e7c09e81e3019e033406380c10c464b4c64c856f191a0e3c01a92f70a5e07629bdc4ed07e94bde3218598a5a7033c06686210ced1a6606680c1248e072c9698c76837705f497b8c81044e31b406f86990bb217340dd827f00ae18b431482e718f6078416a888327014bde97b933f81be4bec66352f78d3204f40f1817f02ce033c066805725ee07846638ceb26f61e749c352f78d3205fc0b380cf0182015c97b822724b6329c09a8c4319b605346108075271a4cfc36e538d819a030492381cb27174b4c661525b80ae4aec3b686dd03960044002925aa577015c34986bd25754d561e7923a9b0336040e852f78d3205f40b3805725ee333406f813526aa01aa9c4c6230c420acc56b4cd399ae478c66953878d76059c9c2c057026a04aa9c1c16726111a660be938304be1a640f08d52a70705f402b862d0c4218a46368c8101be089c173937d03c20b549c082b7114d4e06636817d19020b540bf8c95264a059c9bfc0b50d461eec37a824aa64b188c1e383cb191a478c644469982fa015c12f92f7199a037c09a806b0d161a343dd87bd0d461ad434c93250436354a992c17d199a04d40b38057264a315c0788128a64b05f466680df02fe36440b380cf0182015c0a68c2b00ea02d41e383c107964c946c6537d9aa6097c63d537b8442065403c86210d521b6c05a81d30a5e16342d4923b1b994de694886c48cfb005c05a867d0ce91bb63b686ec99d733ac69a9279810249e29bbc2991a954dd61c78d5c8e431eac3905373836206d49b8c19904214dbe389872ca5bb4b7405a536d809208240cc81aea6d71a9405a51bd816a0fd48de86a2a6cf037c660536581e231d29b0cd3526bb0a646a9533d81024d32653c133194d4c4e989818aa53b065c94e52bf81f230fe09a93588f9b015c06b808700da1b8e988869a8cff03e409341e392664dac9b192c926ca06d42ec85cd03c6031c066817d04fe15440ec41e392664dac9648967267a4d9c61f935d26c2178c0fc807f00ae18b431585d90b9a48a408181650412078c13f82ad028a466410b82372682078495f8d35032a19fa0f1d36726d6259c9648933267a18b431592290206059410480ef187e4d7414093612416293c3da87a10dc604bc12c8057037609b40f180e1047a1f341598ccc8f9b482c3d687cf0f9a178c16a8c811a72466490a816b024e01e41e792b4a417178c905536b92664d9c03f92c90c5a17642e68c3f26ba4dac13f934d041d4dae316817d028a08bc107536792664b244b39367187e4d74140936b04da338c0f08ceaa6d733cc9988ceb047e293a9b4d229020605929b3c93325924d8c0d793658bb21734018819724ce09fa16dc23f05b54d8e316862b23ff013402481648dc347fc370536192664b2461f935d050a2a9a9afc2b305ad4d762ec85cd0276254413c533f8eda1aac34f80b507820f1c1e5932519ad489691285a8987f24cc9ae817d267e30fa9aec93324ba24aa9adc7d10e131f0c384535980ae037c0b5818b024e4aae94886cea4bb48a408192ab187a329e09b8c6c987f24cc96485d90b9a18849ab827904f605f411982cc92674b244b3862d0c52328c61f8c9b17d207846538c9f04da32a41738c69026a24ca61fd25d187e04e465353578c3e0a4a350c74d0e261a829aac68b0f761ad409549338c4224ca9a9c6ed26a31db434f49458f621c62499c945056624ca92ec10f24b94d3e13682e6a69b067c11681f6a6970d4465646138c264d2631387af0f861f029a3c18b24d349a436753458a8e1132964d2c915ce0ab499fc62d0c520b9a30ac5e30c291a163428756a5934cfc51d52bf998e07845f6467fa5924afc69a8d3717f607b406f867ea68749a43745341a58e343a3adc7c30eb54cfe99e9341154e4d0c902933f0fa14d0e3118a8b097a116454a53418bf2178c30987af267f1f0c38492cca67b1884554533b8aae2a823d8c7b30f614ce635580b4a66f1f0c384829e8c2b1854207849b0f5e10b43a8c7c30ea14cd61698ae6a663188451382b313b94b9e0ca92e7248d2b9e3108ae7055e0adc5964ae78c422b9c1598ab6a40f0b5c383d2070e0d4cae20085b0a61f36341e48d92a5f301fc97c530582fa0b4297cc1f503e600c40669228a5ef00ec01e8c2b029a315a966c24f056e0a7a955c1350266310a91cc7cf0f9a4852056c0ad1291353e650856f196502b66a78c7f015a34540f08bfe9a9f02b431686210c5208dc6a79238a37746ec5f451e1827e130c65b4d4f846e02b42e686210bae033c0c085a9244a4b324a6c2190436342a487c3e309cd242602c8d471a9e05e409640ad815a4b1c4a68589055a243c1368bd518ea33045fa81351211243e05692c723c208dc487924b2546) (q (ReplayFast.packedGroup 6 0x91449952bda63631da673c1bb03724cf49518167019a031c02b862d0c524af463f85b1249a339c0fc820f0422065c92a81d903ae151c12c92bf016a4aa435382d50f5632a464086b90cff04d433f52bfa5b636e41e28dc499cf06e499e81bb257e339c67952bf8372033406392bea68b1a8c05a5325a4aa3632673cc9d0532339a95fc19703b215440d852bda5a606e2926d397043a34e28efd2a31942065434c4cd38c460f1c1e592bc999714fc6ac4cc1998208a41158d18998334c41138d92994f332c6e04c718ade334a122c299198506e60dc80cd0182091463b81f7033231c2642c36706951a6692681cc848b06e41228c95264a31d434c81bb18d201dc0b380cf019a015c3108221190a32642d4852f194e073436e876d0d563302642c1b918ea08841228c95264a06ec634807702ce015c6428c8d08f215bc63680df016a1a943de86c30e6e334e1be8013028532160dd8c6900ee059c06780c100ae188c8f1838f19120bb417d8533190a0d4419f87270f561a9c660c0b501be31b2122c1b918ea0914653c1e118f509160dc8181190231b412282d518f509160dc8c750d32060464082270bb2173413f8057048a073463d8699037631a403b8c6d01be32040b380570c5a18a41738ae723be32642c692be8d3303340608193032a07dc63b424580ae06e40c08c81037631a463a8c6d01be091411386d50f761bd4125937c848b089c06680c10d321b543dd86f5053231dc0f981f9048a31ea362c62307920f3466941b983721b146608ca6a5ef07e40f952c7998e0742653c1b9194e333295fc22900ae03849bf51df8436033c06686210b5214bc0e68cc7a3be092a653c1b9258e336c95f86c5194e4bdc0dd8c9b00ee059c06780cd0182015c3108cc701c24d1466f85a90a5e092c37c87ab0db20734968938aa68b331c1e7932d2652330a95fc1b903764afc64d52c78302333295fc6c50372329c0dc92bf05a64b1c66647a58f861e942e152c78d8a06e431082c904b24b1c97bc21b198d4b1e02b80f902ce4e3436e876d0d7a04b295fc6c5037233060dd8cc119354a5e0cc8214a4d34d4436e526383c2359291dc2991a8d330612f822701f2059c02b812d0d761e7436d938d194f078466346c5837233020e7c2af271106f6311862115620adc58a41b98d8a06040e781bd019e03343108d0f258e16a42e685d7037106f60c0813501be06ec0b380cf0182015c3118ca724761b3c36887ab0f3a19e434786b90d52498c03581e1037e06f46518d6500ee03e405a8017078e0bb49ba5263826a059c02b8003025148ee09a80df02ce062a653c1bb02ce1a7491d46c5994e059c362869d039e06ec91dd2bf1945329e36281bb039e04d464f80f926b11b160e786c5194e3462918d3110df1329e0dd8c9f019a030414c93928d8b06ec09a80df02ce015c12f8ca901f24d1a0e7c2d3039e329c362522580ae01b467bd2630d15329e0dd862104b20b2412f8ca901f204d406f816700ae329c934818c994f18b431581bb02c2188412c82c904be32a407c8183026a059c06780bb00ae13a409486b50f761a2c653834d0886362c1a883531b0e363c1d6840a994f188412c82c9026a037c02b807103c24df2362c2d30c42073c12c82c9055e346234ec13501be078410d925a856314bc2d441cf85621a7403b8057026a059c34e867f194e078435c87ab0d8a03e406681cf028611e46758d6503ce06049b04ca7826a037c0b380cd24b6086c1108cea8d3b04d406f81bb02ce1a7492d8c218436328a34ec1bb03c2328a0e7c13502ce015c0e7879d0d7604aa0e7c13501be1a4434e86db0d5218b431581bb02c2037c0b380cf019a030402b8623007e073c8f1838b24aa0ea404d8d971b4207cc1df8d3b044202d20e7c005039e07846ae41cf826a037c0b380cf019a015c310925b039e089c114852f1b1a16a4341469d8c5a18ac0dd816102be015c035806d03c2357402380cf0182188c8f1838b071e0ea467b809b24610ac6316862b0376058409a80df02ce033c06080570c46327c03b80f90cfe1ad435d86b90f761e743d5868b0d521b140a182b11a4a478c1c59255075234846948d1d06a600fc03642b180ee059c2ec85cd08f234b40c0827f1a324cd41588375016906ee0b380cf019a0304311817d02fe06ec97b9345184234646968cc1252e342c97c81f703f200d41c78d2500f61a7416a8d0e8d3b04d49c8936703164d6436893650f3a312434e814d010e3092610c17f267a4e0c621923b1841310e31185cd0bae01e403d92511a85308699e817f02fa059c02b8c211a72330c06f8ca7188602d2653d33d019e03342e686210bae08ac9128d4a98874bdc99e8cc3026a310a610d2f702fa059c02b933f2732329c09a8ccd1842088c01d80b50d461eec34b808703f24d8c65e5399a67e05f49cb816700ae310c05a5397844608646a94c43a68a4bdc0b38057272e1a9a610cc21029a310a9b1c19726c606ba9cbc7ab0d7204aa9c1d33d25ee05fc0be816700ae364466d8d4701be01e41119397016a1a8c3dd86cb27060b546b25397a67a05fc6a3807925ee336c09a80cf0182188c9cb8dc123c60e3c6da82fb077e36946e3803f06a2495461b87cd03f635929cbc0cf019a18841e283c91b6a37349cac54b0b514d169a2817f04b206ec696933d1a8e) (ReplayFast.packedGroup 6 0x1a8c35387bb0f561a2c393938d1a3a4efc6904d1d80ae0cf41a283510a66347267fc6230c4206e41ed84e709d2020c1c782fb05da0e2c1c8837100ae4ccc69d8cff06a21c8c39387bb0f561d1c35383ef016a351410b9383269547860a08d0523c2110c95f51e1a76a08ac0b9814100ee015c05a86a70f561c9c8f0933d1a864ee42218d3ca7734cf402b82f3277233fe0dc80570c461884273833d06a633fa9dcc3d51a8a0d4c19e51e1a76a05048f093b9028205cc03b93c12787110c69053c18456015c05a8443277f020435387ab0db21a8c3dd86f50456015c6ac81e1277a07e40fa81930396097c64453bd8456091a9ddc1e1048d4ee6115807702e6015c05a86a70f561b643938339277234949798d5d03c2073400a8344a77301dc02b80b50d4e1eac39381b90c46188417993b1271e0344273833d06a64ede27e8d28a71f02049c753b185e6015c05a86a70f561c9c9d851e1845601dc0b991e0a76b050468282ad0bb217346a58dc501024d3469893b506ea09fc64c933501f2097c61f8cdea76b352c040934d1a620ab4660817300ee30dc64c4d058c420f8c68293b3846a19da682d2631a0a110c9d053ab84be496a9d0d2d71b5a0ef42d68db0a5af0f141df85ad1b79498e10e82271a1d34161f1817300ee015c31080b50d4e1eac39386d91a0a498c69e8da504620ac2931c3e302e601dc6e391e19a1630dc63b4dc78c4208c429f85a89b4b015c6908d3d1ab2020411881f703c2064c0e64d058c4618840dc83e309ce015c9cd82f3068a0cf429783530b5208c467fc4fd1a8930de07c89ab84be4ab20a0c62319fe05044d591e31b6a341461b82991b224eac6e691e1044a0f3403b8057032a14cc9318698986f035c0718c369a0b33fc0a08dcd0c4626ac8f18db5079a020c03b8d47269a34b411485331a0a48ec6c881731b4934160a08d049b4b020c9a68d2d1b4a188c8f18db524c64b5a6d2c62323c636d41a883531b4a46dc6e349ab828226ac682c0e11ac926ae67f81411b9a37041e48d051b2248ec6a3856f1356478663f8d2c935733fc0a08dcd2476351c03b813d0c4235940f089ab23c24ca291dc081045e4e82682c1411a0a4cf491d4d05828248ec0a08d2d19fe37341e4807702e6015c6b281e11a094b3e05a86a70f561c9c96753b18a660d12682c08104564bbc0fc8d0503e94d9e0fd93670cfd49d693a838e8283188c0a091e325a5364e3418d9292131ae40dc862105a209644848c76a73314cc355538d80ae34c46dc8d691b52078401f835100dd366e1c883f08cff00ec045414188f233fc9aa817500ee371433f81411a86366c6c68233276a4ec26cdc47902820a646a1414199fe4d5403b81750cfe085c02b84791aba038405a86a50f7a19d4061934d1a4a37141178d8d0c86034406493b302821aac29792f32372366c1b2803f06960bb400b81c7255a4e32355c0b50d561db43cf85988cff33fc23c8dc52732350c112935502ea01dc02b867f016a4ed60708d5c8cff11e49cc8d4302ea06e402b86210cfd4e6623c9398a76733fc9d653b19a4a35749d7c1e126514eb631485b08cff1a9c3d586b9053236341688259271a19fc66b539981024e629c1c08307ba188c9c151bf877e038c31085a90a5e0fc48df93a8a75705a466d4cc783c2331a9d3c3bd00ae0bcc9d353a980ae4e9e1a9833ea74b024410a4cc7998e491a9cad39501694e8e3dd874707e14e4e3119392a73f0d4c1a88da0a4c306e431082d104b235742a082191a4a06549308cd6a727020c9c1c38f00524e0a9c3c08103ee009c9c353838c46020c9c1838aa70f18b404081f303ee034c0cc939ea64b015c1a9834299ff050467f9325046e4e8c6c85325992a06e431093a31b220b44166825905a630fc66d52758052034a67fc5ad19fe01dc3158623274a020c1ee838b071e0bb417d83b9010a4e4c10b8237264a49d49c35393a74a020c31183dd071618ac1c782fb077200a49c953a599fe11e40a081b90c424e346c6823705a20b3412c82d3187e335a9d1c2991a8e020411893a183ee34160cc8d04a72706e404980d2a707100c0694cff88f20a649c99383010208c40fb8199273a33fa9cfc0eb04294e76040823103ee00d431183dd071d4e4e14c85ad08f218ac311939b01060f741c5838f006a0bb417d83b9010a4e749cf9393046207da9cfc07724eb038c1a99274a73b085c10e81f71a694e6e6a1808104624e660fb819919fd4e56353931100dd30de61b92551b8d30e661c92551b914c966c88d8f185611e499253939a8e309c6a2847924aa350a0dcd33f03711ab635680b4a71b325423c8c8ca71734f414c8d8aa7134ccc1e48d4aa6ff4d2c9bf52378c4648da9c3c6231b1636448f184791b194e0e99984791a8d4dfe69c82251b254dd632184c8a6cf0e441c55365826604a29b1c057026a04a29acc1e31a9f353c65c53518ade0df29a5c223270d4c6e19c92d38b9a175c22651bd8c5a18ac0b04ce784b2075a0ddc4ed237906e60dc8ce70376354c9698c7ea5b718849ca41bb8376339c65181b9267a0a6469a4ce783724b4c67352d780ae4b5a673cce719be015c0dd81b919ce31fc99e924d199a4a8c0b380cf0182188c96d8cc30ade1b1405a86a70f561c9c14c8cb323c60e3c657826185da0bec9a5833c84b7098412d91a6a5b7)))) (q (q (ReplayFast.packedGroup 6 0x4bcc675d3751a592ede068938e976704fc1a085cd0baa0ce42a7939b00ee015c66080b50d4e1eac36c86a30f761bd415881e117660204977824b03f2073c0fa82590326072a5d9c3390c4618846a593210a660adc5db4341868216b45a6c1410532363a1a0c5ad056205046948d451b1e089c040823103ee07cc0b9819303f20d02158c141027e06e43118d6105622d346b48bb31ab219cc1e98ca71a6a15bc5454ca7845e4e1a5d9cc7f1a1e35a431686230baa173419c85330a9e2ecc65381e70ade07ac6ae8a0924aa0842653cd35045e33aa158c07700ae354c0b98b4d1ad208ac05a86a90f3a1dac1588d591aa635a40b9813f08864dd46b242b19aa605cc03b8057169a35a411580b50d4e1eac3938141027e0ac499e9360856335a46b082b107aa4bca5a6c1410b5a35820a0c62302820eec05983bf07860ef46539237256e1cb45a691e31b1a0a646824b4d87860efc1de92371b1636b49ce8299270519ce3118cfa82830f9c31481410b610dee0f09340868301dc02b80b50d4e1eac36c813f03c249140e58259039d05060a081b90c420d0411b82d106f636a41368d7486f70dec339872d129a086c6e38d208ce706e4310823705a2096403b805707c60f846908db503c2086c0ba932d016a4c7c69e437b9ab20f846e38db90e5a4f1469a434182820d0499e8da907c24e2a1a0d39b02820d04339813f00ee015c3118621169a362c68c91e31b8e078410d8d8d1a7202d40ca86a519fe1ef42d48737018602f497781f903f630ac6798049013a0e440f5837a969b0a6403b805702820d0410e80b50d4e1eac36c8673169a34f49e580610a7e0d341aa834b05f234ea5a6c6210462371c2d4852f1b4919ce09f807700ae031406883e307c24e346908d8b044e078405a86a30d4e1eec3d586f50db24bbc12581f9039e07cc12c92471a790d066ac83e11b8e4d820a0c3e70c5205042d842b1867217342ea854f0c4618846a98d0f1ad235943218533176d05069d48353027e188c310858902820ab411b85a90ab215442ab8b4d168e2d2c2f2919882834ea46d481b90c4618840a08173271a139c274872282830d4c03b805702824e5c05a86a30d4e1eec3d5868b0e4e4d7414c8d1903c20d0403741418ce60504931821b1a31050633993a906a601dc02b8621016a4f2c9ce8231056205029e5c07700ae02d435387ab0db21a8c3dd86f50d16342c69c81e100de00140e582af049519ce6a98d35273a19ca9d4c3e70c524ea42d852db99824b6c34153c981a203140fb81f3032607e494553c7929a4f161108d0e8ce70d4c03b805724c619cc05a53c19b1e0f4c6c553bf816a368435253bd897211326bac3e11ae94ece1799350a753175c2e6833907c611329cdc17302e232029c6c17302ea364291dc3e107c64b4a0a0c6a70f561c9c9d393a9028236325d6d23b1a8d2eae5d6858b175536066c080b49b6308849234d1d827a18b431592bf1a3a36c2994c7251b431ef439b438b81060e2a653c62307820ef46534c2f80ae02d435187bb0d1601bc00286988ce7015c35387ab0e4e0cf40a0c2f305324e6a09fd33f0c424e3409f8673046619dc63f413f9b4204fc31181410c4206e49c684e7185e19cc27e80770c4634a46b08db1192207848f181711b7a0f24994932d1a894e4e069807d02c130be6d0813f271a30bc6c98673258e34a46b0821b0e594b1e2d68d92a4e349c435a4da1a71a36846d48c7f0ce536861f386290b6204fc9c686211b42085c2d4853f1996086c6904da1a71a04fc339872d8372015c3108237059a0b442d482d304b214bc29f8ccb1a4207849634673827e050461784431b1504fe0a086230c4206e49c684e7185e19cc09f8da918fe4eca37fc0b50d461a9c3dd87ab0d161c9c0368341800e0cf209fc673271a30bc0a0807700ae0d046c983cd25e64b6c09f43418ce6188c0a0862103724e342738c2f277e1cb41e2834106a230e49d98083071e08dc17d93931b410d069c68673277e1cb41e28c2f027a18b43158341046e363c68e8d8c86834efc0dc80570c4216a429785ad1b1e34a46b093bd059a07841a082d30dfd4efe2d68d2904363582396c6730282188c31081b9271a139c6178057276608dc16685a905a614bc2d693bd1a5235841a281e10dff1cb412587130dfd4ef617682f3277236f29d9c4fd1b1d19ce31181410c4206e49c684e709d230bc339872386a60efc02b93b3046e1c8c19e82ed05e64ee46c653b5889e0cba9d9c3bf0c4216a429793b2827f1c9c3d586a7027e02d2979c3cd0672188c31081b909ce015c9da82ed05e64ee49798c3906854ee631193b781060e3a9dac3cd0c4618840dc84e700ae0d1429993b6a7670d0c391c7230f761d1c1fa538d828218a41ea83e30b614b6e10f82291a1d30be99f8299185d4ade31083c3276648da8f0c35507dd36e611a92da9b5318849d94d97888636e267fc0570a5e1a640f08cca986f05cc03b8c3698730d4c27e8dbc985f05cc0a080770c4647841b8808323c60f6c1c5838f072200d417d8cff27064d349ce81f503f230e491b8d211ab2365c1e181e1007e30bc95b93bc9873188c8f183cd077e36a461c938d007e1b8c045538386e204f4316862b26660efc6a28d1da4aa058267fc62307b6020c1c782fb05da478c156805719fe4d349ce8cc1016a) (ReplayFast.packedGroup 6 0x78c316862906ea33aa1a0d23b0d4a32dc03f81b90c46052c01280330682348429f8c84868348ec3528cb700fe06e499f8623029600940818cd3046203bc01992630682078463b8c5b190a318c6468d1d18b9316e6448d1d18b5318e0ca807900ae14bc67f92d1078e1b7464a8c630eda097c09992ba868335749be8c7b068201ec9564cd3a4c618842d4853f1996348461e8c891a5a316a63bcc4b1a3a31da65bd263016632cc6578c9f088602cc6578dc71942078c03d8ca303c2038402b81cf196e334c997447788ee11cc8d346a5a47636a4352497f81d60592352d23b12fe30f499f862300fe06e40a581030bb21734931827f1a0a08c43528d5d1a6f34946468c5d1a5b078468ec25f0266496a61ec17702da31b2352c2f3078a01ec931862300fe06e40a5810301de015c05a86a30d4a1a9c3dd87bd0f561a2c33a86b90db2337c61e8c7526ca312261ec62300fe06e40a5810301de015c0ca8017007a313c61e81e104be491a66fc62300fe06e40a581031a6a312c63b8cdf1a153416311807f0372052c019801d0c4216a42ac85510b5a4c6c273844f08b60ccc92e939f126125fe91d80b3196636a40598ca3037218b431185d90b9a18843148c9f12fe139c27e845718d209fc65a82e71936097c1a982d5155925fe0598c9f03c225fc1188ca1078a01ec10e80e103c6015c0e7932e92ff0bcc05981e30c4618842d485590b5a32d41a991bf06e625fa67dd397249a34d266fc13325e9331e1f0844c9987188c03f81b90296040c07780b303c6015c03d83c90ade342c6258c770266097c09386bb0f3a1aa405a80df19852eb60e7862300fe06e40a5810301de015c6a58dcd175a01e49aa86bb0f3a1aa466380b49263188449882b71275331e06f8cde994f02cc9ac4c6180f24ab25dbcc77187e330a33dc3bb0166078c02b867b00f202d435387ab0d722eb42b78d25191a264c62e4bad80ae326463389931a6119ee1dd80d1018a015c33d8d0b18ee01ec12f80b525664c625a6c177193232344cac56f18ed264e12f9316920702cc65c8c9f0a660ce42e685d50a9e08ac07183bb00ae18840e78cb70c86240c05a86a70f561c9c99246fba6ca3182362d2770d151b0e05981b90c4632a469c82b180fe0ac233dc0b30372188c6598d4305634b140a541cf82ee05ec64a4141816a4e8c351413f80ae01ec34093a681674cfc09f81b905620eec05981cf02821a0c63f890913260f349838ca72712078433d41418b5a05021a0cd5d078e35920a0c1410562073c1a083bb016204fc03b86231ac236a469481e10df619de0f589948683162415683bb03720d049638676839f1b0c14c82b1039e0504311930f1b26478c1e68d1c839f16b45a686c2837b073c0de46c38562050409f862d0c4617642e686290d8624244ba83cd07924e24040934d1a3a0b9c36291e304fe363416a81bc92eb18b431186291b26352c040934d1a620b9c66f81e105aa25d24c9c2b10282188c6e483cd079234748f18dbc921334dc6b446c385620dec69c86c326660dc41e38d051a8d1b0e9c192d686f70eec9ce8dc727410d066b08d3504624e1a158c13f05620d04361868318fe4b6c484837b0cf7015c31185d50b9a18844cc89950b1607ac2b7867b132524261a086c318fe4b6c34182b1028204fc03b813d0372015c31185d50b9a188433b8909194e342c0f08999132a162c4c9854f06724ccc95092e9016924260a082b1068219dc3618c7f25b601dc02b83d5121202d40ba8bac921306e4310834101a20b4412c82cd05a60504158867707aa1b0c63f92db0d4e1eac4848bb718e3015c0f093c88cef351411786768d870d0415881410372188411b82d10d8608642d6825900ee3244615c0f902e24ab25d9c23705a2096416682d30e6f015c66346c3868208dc15881410b5a19de0dc862105a2096416682d300ae3514040934d249607dc69481f90326078410d928a86830ac409f807700ae188c9cd8341267a493405a86a50f7a1b0c39b8677176630ac14c8d931b16478c6388d8c98572ecc33b8141273601dc02b82b106824cf492680b50d4a1ef439b86a30f761a5c09f862319f6363c6c993b31b1a020c92a83d126ce30aa67dc29917670d0499e8d3927360ac4926813f0c5a18a45d98ceb839e0b9c0de4bb3a67a01dc12c92bc8cef05041a08621046a2ecc14c86771b1d2ece11a933d0c42351433bc3d70ced0d060a0939b056204fc03b80570c460d0466080b50d4a1a9c3de87ab0e6e1b645d98ceb0532363c6c58d191b26478c0f08d8d25a24d4429782f12372361a675cbb302824e6c03b80570682330405a86a90f3a1dac35287bd0e6e1a8c3dd868b056204fc0dc862319d6363c6c593c11a3234e48f1938703c2363405e8cfb2372361c01f82f100de0ddc1a683910816110c27484c51b2133ee040852f19f533ae5d9939b00ee015c1a08cc1016a1aa43ce876b027e34b469893c319d534b69cd807700ae0d0466080b50d461eec37a82b1027e188c31081e113320acc1254bb3a73601dc02b8341198202d435387ab0db20ac45d982991a32364c0f0853325a12ece1a08cc127360ac403b80571766346469c8d9303c202042998cfb8d3233ce0c981f503f24bba5d9c13f02820d049cd807700ae330405a86a90f3a1dac35387ab0e4e2ecc6988d0b176e)) (q (ReplayFast.packedGroup 6 0xd0404180a1029600cc1c780d107b60b3416882d304b219ca050c3410106098405080af025202cc0dc86230c42327c65181e3194208bc16682d103ee0b4c12c803518e20e3a0f1c0b31946327c0f086230682478c657837104c202c405080af0252078c02b85d50b9a19ec341854f25d607ac4a792d124fe4a9492a8353196919ee13080a1015e04a40dc862117650d0609481b90c460d0403f814b00624b0c1a081290cf61a0c13080b303c61b9c2b789a68cf704a40dc8261014202bc15686230c42162411b82cd05a20b4c12c86e7258219cc1f192c709ce1cb427487230e6e34a2339c62300fe06e40a580ef04c219cc61f817919b519ce636816f19290d0613080a1015e04a405981b900ae188464f8ca303c20d04040924b045e07dc0fc82cd05a2064c94243418166098405080af025206e43108ca717663282130c12904c24cfc1a086bb18fd0d0613080830372188c339814b00660e3c06883bb07ba4b6c1a0467384c2188c8f181290166015c2ea85cd193e32bc65181e1043619ec341854f079a14cc8ef88292659098609482610b1b06e494c4261a67e04a40dc86230c42098410b82cd05a20b4c12c858d00fe052c01880ef03ee4f1c5db458d8166308464f4261825206e4311826100fe052c01892c30ce604a405981e300ae1b0c34186a5079a0f24983858d266607840f592e08d8719cc1dd862304c201fc0dc814b01de04a431082370b520b3416882d304b22edc39683c524c23232339c26102520d04117867300f201ec6a146738166078c0948261068208bc11b86a50d06015c05a86a30f761a2c66f856f275e34921a0c62300fe06e40a580ef006204a402b8621059a0b440fb82d304b249745db8079016a1a8c35387bb0f561b2c35c818b024e31b2130c129055a02cc6518cb3193e09841e483bd258e32d2130c1e1016632cc03d81290372015c31080b5265a1a9c6538ca10f5608dc36c92ed05a104a605981b900ae188c1308ca9190201fc0a5933f006200cc0778103025236348f1838f071a362c06883bb07ba0f441ed83910d8607dc9bf8d9100f205e437a80b4825302cc1308c811952188c03f81b90296040c62b813301de0094018933f03c601ec0948d19267a34e467d856f1b2608d4339834102f236441f18da88683015c1a080b48ce70eec1e28db91b150d0602b86a70f561ae4673812682530984640812902d63332094c2611aa602cc6408ca90c4601fc0dc814b0206315c099933f25ea1a2c3dd86b501de015c0944261868219cc99e8cfb0d7630f431191e3010602cc0dc85cd0bae098436e8cae84c3188c8f18083037217342eb86dd04c11bd602b86a30d4e1eec3d587470d721bd437d8c908deb0d4c1f842618166015c65192a3197203841e680b50d4e1eac39386f504c24ee237ac629251d1aee1ee8da88ce730f493186230682478c0418371016606e435d8673195e3484070814b03c2040c62d46bb8682188c8f18083037217342eb86bb0dbb052c019838f07b6113235dd2630cf60dc405980571972328c64f92eb079a03840f086bb27720bec6568351185e4a9400681cc8d7702cc1e883db120632d233dc62323c602cc0dc805707ba4e749dc803305f648a46568ca3195e327c951803f06a203840f0806f0d161eec35180b5077e16b465a43418166078c1a086bb267a2d341a086bb267a329c311807f0372052c08180ef267e4d2c33d80570dba36b46468c5d1a8604cc03c86f5016a4d542218dc08deb015c93546dd86821aec99e8ca70c4601fc0dc814b020603bc99f934b00ae01ec36e80b5257e0f1c1e484431b991b7605981e3267a24c402b86a70f561ae436e856f13291b7635387ab0d72015c62446bb987a0d0433d8cc10d76188c03f81b90296040c99f86dd1a6e19ca36ec341198219ec35d80b303c61b740f386f512120f241ba89748deb4be40fc807b0c4601fc0dc814b020603bc99f8057016a1a8c35387bb0f561a5c35c89930dea4e440438c250412338a37ac07b00ae02d435187bb0dea07e49dd499380ae31ec62789931a1d1b766618d9717591aee0598cb9194e328c6598c9f00f60f2435d81e101c202040598057016a1a9c3d586d918d2097c67981ca8cf70d0405981e30cf64cf499f8b4d26961b7261cc2d503151b76653862300fe06e40a5810301de0ce495f80b303c6015c36e807b016a1a9c3d586b9126230e42b78c49a6ca319a61cc057132b4d946254931932a326236ec0571a86323462e8079026649b2352cd5d1a6a15bc6b4467b987a0d0466086a50c4601fc0dc814b020603bc01885d90b9a09fc99f8339257e188433d931b09ce115c27e845b24ba24c41a98c391b9234a403d93b08cf703440fb867a8d4b0ce495f80b3197232cc64f86a50d7705b464d46a580f602cc65180e127610d0691d8da9187a48ec3528cb700fe06e499f86230296040c669823101de498c02b83411a1631d46248d2500f204cc09486bb0f3a1aa463180b4868348ec311862103720d0427386a5196e01fc99f814b004a040c077803324c61b7463b81e10886316a63bcd5d1ab24df463d807b06964ab420283bd1ac11b7691d862303721a9465b807f267e052c0818cd3046203bc93180570a5e332c0f08c7725a201e40ca86dd19fe1db435e8c63191a321612f812c98c717642e6827f0166) (q (ReplayFast.packedGroup 6 0x222046c075011910be2f3842e8863179c218442d8bce10b21bec07b06f910ae2f3842a8a4b1794292451f8bca147a290c5e50a411cbe3d9872e8e071ecc381477f8f661dfa3cbc7c30f811d063e187408ddf1f0c37740178f56005a359c7ab0d651de63dd93448ce31eec33847358f761e6238ec7bb0e691c6e38e871a8e231c7438846f38e3a1bca3bbc7790eed1d863bc87608eaf1de43ab47458ef21d12399c7790e651e463d087968f1b1e843c647438f421d0a398c7a10e611e063d087808cf31f3c33c47878f9e1e423b7c7cf0f0d1c4e389876e8e9b1c4c3a6476d8eda1e7a368c79d0da119d63de86748e3f1ef438f46278f96189a3e2c7c90c4d1f063e086268f531f1c31347a38f8a189a2e1c7a90b8519e63d185c2802f19e400b46758cea005a338c671002d1b0e06f80570d85240e11781f69053016c6d8476b81f2016493247058c421c1239fc08123dd07be04081ee8e5b02048f2438781060e1a04ec07d0139075e02f81d68713020c1c4438d81060e320efc05f03bd076e02f81da83b3017c0ec41dd80be07720fbc08103ed07c604081f083e702040f941f5810207d232ec6210cb9196e310865a8caf188432b46558c42195232cc6210cb1124631184908927188c24944958c461252247c623091d0d2e030834a8a5b17ac296443d8bda10f2393c0a125fd1c8e02f91928df7028460d46f58142305a378c0a118251b9e0508c0e8dcb028460546dd8142301a36cc0a117ed1b560508bf48d8302845f646b181422f92347c0a117c114460508bda8827198c31d41fd83c203940b4819500ee086c02d80f3026e00f497a868b0d1a1a3c3dd87bd0f5619c436086d50dca1ac4367801702864b4492381ed022606342888413053617ec0fe849f234d1b0e989806a8d7707e40d746b98d1e1eac37c824a8d6b1e8437846a781c24bd2352c2a7041d05762d5863a82b7057431c815a8d4701649a142e98d4a0ba4885913b20ba44ac74d90170d4604d484d46a38d463eac023817101c2065403b81e10436016c84d86a900d601c435390db007e0d34075809322f246041a9917d05f214ac19846a981f205c434587bb0d6a4d8a353c0e10d4e0384035803f22f201c403e81f9013a0e441d6918108ee0d4c8c1844322f91a8e07c817101c2016c67b92f488ef11dc1e084ed0d461eec2b8c74707e50ba635c82e90ae238bc8288fcd02ee1a7481a46a58d521a9417486b9a1da0a6481f42e984be0ba47e646a58d521a943548571053243b22b8c5710532447a2b8c29902e63ff42b88e788d53442c89d905d22563a6c79b821b00ee06540f080e103f61a9e95781ec8d4b40fc71790511df2412402d822703c201d40fd92e68ae31a74840456b89ce107424a42e984be0a647fe42e185d218cc170414ba1fe097c80641298e261cfa05ac2950142300c0508c0f016a4cf4314862d05ce04a40508bfb25f62f945f6817705aa052c5f080f1026202845f2837580b24d1a0a5c0a117ee2fec5e9862d0c4618840a6810317b6084491481fb266227540bf89df0ad615c40a58c16816b028460180a1181e04a42ec85cd04fe18a431682e7016906f6365818a816b06f409e92c906ea01ec931824501422fec97d8be517da05dc16a80b50d461eec3659281051111ee0788131024d0a560508bfe848b016402d8c748253091499e8295196604a423d8caf078a0bcc99e92a31952326c0b6847b195e017465082231946039405a86a70f561c9c11a805f193a065c94681d88cf7065c339c2350b23017c2a081d88b1b065c0da4295852e091499e82948adb02d4354879d0ed6131223dc3e11b7109161228260868302048d2426181422fa2122c245052d096e11885a8848b1634931817300ee18b42ec85cd0c4218a417386a5018203341228d251aba371466b805b05aa039413f8c8d15ce097c55d82990b22350c97b92a8848b1a9406680c10c5218b4173858d068212e412281f30ce6082465e81f90bb2173413f81bd08ea11ec931817300ee19ec16a80e515ce0dd4683856d0aca1ae45ea8c7504b6098235cc05b255119ee2ec85cd04fe06f423d8d0f17ae35a49be8261266a46ac31082b301362b2a130c1bd08ea11ec310826115cd09162ec85cd04fe18a431682e724c64d8412281bd01ca2b9c1ba893126ee15bc61b8d0a868318a431682e70cf60d046b246a58142303c2c680a1052a18fc33d91bd0d4a2fb2130c56d0aca098455d46a5a4c605cc03b86230c420b5407286a51a624c1c35c84e7247a1b443ce86a9016a016463a46b98c521902352c0e505aa05cc03b86230c42016c35283c9016a1a8c3dd86cb247e016c04080d107aa07cc0fc82092572340a352c05b01ca0b540b986230c421a94273923d0d9e1eac35c8c9901f23212352c08101a207cc1048d068cf718a431682e70b1a0284311862118362fb48dd8c1705aa190c58a4673810218b493d81f2868317642e683408c830f542d8458d8b1a0a5231fc0a117f51636040823103e607dc0cc81f924c605cc03b80a106f62fec0508bf517da4bec98a805b05aa491223bc0e9078202d21c7c6a901690d0623c827f03790a5e0508c02852b028414c8bf684c30a5c31f91a683c702845f841b9a5ba022a0a5c641052a11da094cd4f126502ce0508bed01ce304a050c1290b1a04a40dc86230c42) (ReplayFast.packedGroup 6 0x150c219819d03690b7e1e9840a831f1b9c174818f21da350473c82df1f223ff4840869d04b2056430e81570c750b7e82480f3007a420409b8c490d4d063e3738be9032a063c16f81e1181a38bc63b86d30e0705640ab8c708dd7083431d46d39c0232147178e011c3608640b480f301ca32540f6823f06e90b7e0c780eb17d21b9c17482ad1896039416f8e2f0e063d740238fcd026a05ac41481f9013a055c0ac83ad20c200fc035813917a90b7e0c78c4b17d21b9c17486d30dd6313c09781350c3e055c0ac8c0f05be0a4a627c04701d620a40fc809d02ae05641d68c4f0b5e303a627c0e50d3a096464c8d990c3a18ea60bc03f00d51bae64880e501d6065410c8c4f0092305c0fc809d075e0eb40af8c5705521a2c0d89289039609642ae828a831f2fa40ca805b0dce0ba40c780bd017e03544b381e1181a38bc75a8e4502d232b47008e1b01f21bac0978ca6995b05a40798c850dd7086403c86eb03da08fc0c586cb0ef20efc1e183c11d5a3ae475b853f1953194c2d446eb8dd21bac9488259024e386a64cc03f0d5201aa5f0cbe10d15320612c828a98db00d41984c5d8ef21ab4345936f190124363458c6d0d25063e5f4819500b6086403c807d05d2063c097890d03c238bc75a8c7702d203a45fd877926721b2c37681ed17cb08fc0c5490d831e2fa417482ad18962434717870302723d725a6c6910da20632486c18f189604bc5f486d3121a011c0248c4e921b04e4072812f032a313c5a681f9013a12dc5f283b2831f2fa40ca805b043201e4373807d05d224340f08e59181a38bc75a804918ee05a40748bfb0ef24ce436586ed03da07e411f809d0722063c0a084e909da0d3475b861f08de47b420a844518b924366258c991c5e3f3409a890c8e07065410c8137007a1a9c345868d2512495c0e592e30bf6093c14f870b02221c0c07882669933312c37382e90da6326448681351916329e30f829302ae056416f863a99332434648c137026a3d52640c06f000e0cf25eac0e5032a0864345869125121b440e5818b04b20b4c1468bd50bd218ea625cc4b2069302e955930a97d32fa481f482981ca305a369c2e917d231dc36980e502d2016c10c80791c3603e4414812f24da302c60686e702ae056431d82df059219343278c8099131de4924482985d22fa463b86d302d2386c07c8c0d0dce055c0ac863b10522f525fdc3bb07820efc1e18eb71d5a3ae40c0806117f51b4e644812f0da6322409780e502d2065402d821900f2380460580f31cb201246488eb5192a07b40fc809d096e0eb40af8ea50552011464c8c9d99464b6264ccc0b1c0203cc0b482c91d4a01140728c991d6e386c64e818d0d9e328e3598110993b12ec64dd30b26f2050a64cc6531d720f342218eac992b05a437492912616386a648c0e5043201e437581ed03f202741c884b708ee057c75b82a9059218f43298eb907864ce463dc76d0b2d1bae37592e50da24dac0c583c1078631ea646c113132a1aba369c0bb017a03940b48c0b058e0b4c369818a981709646058e1a8da702ec05e82190da61b2c636c6fd264e31b2644cc891219310e62182c699133804642c1311c35320675b83cf1d7131ee75b8eb905a6194c1644c7797d2312c0f08e4498eb009c0d74c718b5e18ea625cbe9032a39140708c4b1e1207ec5a64c6d832a4a24633c1cb18c709641634c4ba1220ba45f48e451896319c7b4812f1fba03e40b88c63105309644ba882898d30a6c8d34c6782663f72625ce4517d20ba462590911fba302c12c813918c7028466a815702b22f5431d4c4b9c8a2fa46258f6898bb06740db4c5b85f20d2a62bc0e10d4e01ac01f8fae989f3dd4625c0f30d4e00f4624c68d24ae0442621c2370ca930f63028654986f05c407c930a984b01040434c2185f20d841994c1b8e8e0fba60bc195169b08645a64c13a39a147a607cc8d191618ea605c82924be1daa5fdc23701a52fa683e8e6917d22fec734461d85be1872603c52b06652fee87f8bfb1f0a3fdc601c0f917ff04e430f828f052609641698c3e97f703cc7fb8be1007a03cc5fbc6af02212fd63ac847c97e34a443d04bed85a60b1a5f4c1351fed2f9629581b097c34a4c3d04bdb81d60eb404e4bd785f20cca5eac2df051a197c1644bd3810e4d4c0f646a38d4607b25dbc69b17674a449854bada4b201aa5a6d2af03d92b9e3138abb8e360b6217fc2ff05fa178230ec61d0515269e331860509a219524cad2932615264e3e2877709e125d636d91d50259253e09a876a9267183413f427584ea174c13e447781d211da498c17524dd002603d8008837301d40dc469980b61a62484c05b1b011f3e06c92de8f9b01848e9413f878a04fa39bc21b0e6d1f2e02e92a48f93038c8f047c787824dea3e1c4b918851f0610e93808f7b089c61b47bb80ba4c8a3d9c3c725951eae03a87cc88f705ac23d47a182d64d8a34ec16b0d3919fe03a867e8f3f02848dd479d809a06ba3ccc623239501be02b806e80d7015c035406d80ae01b2038c05700e1148e2f285228397016c0e5408b80ea022a0f6c07903d9050e03b8142867f017419f408780ea021a1bcc07b06f10cf602e833c868b01741a2434380ba0d0a0e9c05b03a5073602d81cc83a3016c0e8412d80b204b2095c0590255049e02c812686ef01ec1bb408980ea))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc2bc4c0f80fa00ac00d807f181e056a8ddc4170929469e154807d00fe05828d2c2a900fa02041095193807601aa8c8c6650cb114e629c85e0a31b16040f582a30aea462e3c8870ca307006c01681b4a30318e48bec07d010208428bcc8310b0221da8b6c5f504ce18448a5c6870f7122562c0889488ff12f423f5147810601fc89dc41d092944ae03e807f0962058288fc2a705d534ee2078d3b0f4536366c6842aa217178c30950f7845a067c0ec4985809602724bec989130a0c444be50ed8b02162c91750db8b0207ac3df93030539426e3178629034f06940d385e0a12301e410c9338a113065c0ec5081855636421bec3c505e60d14994837c97d30be45f4507d87920bcc830c5330689417e1c493b709523472828c07b078e1de281fc0db01ca375281ac0e101c6432a80dc5f70c8d231e91c87ac889746843084305883e112c18285e09163143428f48a9916222a418988c691630c5418788b0a02f0e5c1c98ed0a01b178c9a4841a995b32b419e500387c219527fec21b043e3e227fbc03b072e02227eec04d02413f3e97880889f9b1ddc3e24fc781c60ef479c4faba1e6445407083c91e713e46040822f01a53d7607880f91d813cee08492269e7301649364f2b80a214ac0da4dcd8a2e182c2f04da587b236926e4cf5908863d4a6e3c16b1b8b4ad40954dc182fa08bc1634d2d893e34b42784dbd889e115c1974db9856e48726dac4b7013605926d8c50b0a4136b6334863a9b5312b431d4d938bd2364a6d2c3010695365e3bf8794866f026c10a432d865a008419b4d938cce18ea6c8c0eb0139363e02583a905f60cba6c6c7570f89362e3d7920a9a0715f46814d878ea21df428f85bd0855360620b843c9aef0acc1504d75864a10f26b4c60d089935963d487910af13586192852c9abb132c2484d598cd618ea6a9c60d04f1353e25c84909a97053c31d4d458ee613c26a0c4bd090134fe67d87749a7b1d5c3db86109a771d4c21645c18b820a8a69cc5810af134de11782cc9a6b1ebc3084d318cda18ea696c7730eea1d443d8842d0b721842694c11f0879349628a8513006d34861f384f09a3b10742484d198802141a679c49b19e5343e2d185a101a610242834d0b8b46034a683c94505b11ad638686b5040534160cc81f09a0701ec03c8cf699ff1d7467dc7b10c2133de286857899e7103c2414ceb845e4c1232ec6050cb91cae02d872b25aa494c96c800d0399339e03d83c90ef1338e00e81ae99bf12dc8f982a92725336e31c83b299af12a424a4cd58a6e1e342e14cd387164edc17d91c0999b01340da4ccb999a05c46654ccd999a3f1c0bc905e999b05dc0b9817b1f9d332e0ba817320351b169788724867f0cfc362806e8f6701643d991d70259330e020805901b2021c23d92930d2d33062f581b48117036c1cd8043011532f606d839b008606e265bc4b102c932d601f8351067e32b6362806c994f3d042998f3a9933326472280d71e11326606f80d91bc9325620e848e9923181432b42e9810e0ba40c64c8582ee097c0934c778a560db41984c67883a1294265848e98af00ec0444c4f989e0f041e5918a989f46441df918c9897181c32a4c49860a0c0c2f0414b8296454a610c2ff065d305e1e9834a981f0484601c4b502c12ffe2d0865497f7103c23e4bf788760cca5f4c36106952f561e0877897a717ac0d8490d8c0a198c2688658905300ec1aa839d00da1bb637180888dd308840ca807900b64b6498e8c668da712643d146c381a2102a354c6650cad1a8e259863a8d3f187c23741ff830207fa30ec2ef0679063e1558212811b02340c7913288ef063404482e9a5e21b320c7c08d031e44920ffc237238d07f692b811283a3497c0e8418f97d2065410d818f03f602340ff8e90831f023482b808d1e5e31dc5f4808d05d23a440c781352019063e806818f008e078407290d303fa02f405d80eb22da11dc0358071007e0d4c8ae91650a5610ec610447781ca086c48641fd83c2063c02380e503fa20a40fc809d075a1aa460b915c83fb07840b480e500f2086c02d916d105207e404e83910d5211dc038916f06a6110c8b2418f9aee07f47d2408d831e02348288f2b21123a1430e8f991806400a30ec03b0d4603cc5fb92930f42400a0ffc03b01ae2f4a046c18f05d22fa410d861d01ca02348248ef9032a07ec0f686e926223f3471781e1007604d4035408d811a1a7c79181ff026a3ff20ffc03b1a7e07840b480e50d8601ac346869125e21b440438089031a07fc25086270e223ff48ca869c8d3f086c0ca869f00761b4a34fc1e101ca3bb407c8f130d3e00fc79c852b036207e4414469f826a2f84035408d9cf22f5470d8bff007204bc0ca816900ee039410d805b0262379470081fb008607b475292e50dda10ec9b5869f02420234015803307220cbc1b480ed17f63ad25ffc19504362ffa5eace1b043606545ea4bff8da637925eac0f91bca07ec64a81ec8da703940fd8bd28c3b40d463b9080831f1b9c0c790f720a2447c74290890d4618748a590c917aa1b4c8014bd5809200fc89f83ad0a560dac1988995806a06d2369c16901f21a8c5ff8f99132a2fda351c1352005187606f8169200608840ca80f92192012430e9225007e44fc29581b103f21a8a30ecd5b069a0d541a9913f228e14ac30f85631842) (ReplayFast.packedGroup 6 0x1fe4237812f0052006419985eb065e4b94030805f1b8a3a547368e1f1c9212dc31d92f71d3e1f7c306827f0bbe113297bc0c9018e4bd616e82cc9b8b1fe40148019066617ac19792e50196032406384e7095218ec6e282a905993716237812f25ea017c02a8e611c2a4b8474592db02ee097c6e252f58196031c273843f08de00a400c832f0272335c2458d8f02b5335e2548cd702a60ed2979c0c9018e4bca961c7b70eee4b0a90dd2e524354bce16e82ce8fbf015412f82270fbe371a976c2a9023a0a32972c0cb018e188431184e70de9486e21b92e524361fe4975c45505254ba612f92b0a5cb0d3c1a98e8d08764b92973c66d23e14b961f483ed256a017c73092db1c2a37e407892df02d638f2970c07500f61f846ef83a91d214b7e79c84550fb54b6e10d8e7ca5af4b0474752c3893e13ca19fc015000a0cfa3fcc61f08a61fe4012801908c2048295cc5850a491fe69618461257209f422e8061005200643fc835306aa1574199915aa587117495c92c325a304ec3fc52c3a57200a400c84610ffa157419992c310094b2e09092b4a58f018496392c986a60d547d652c780c24b166ff834f1bf94b0e1898e8c824b0494091867ca5830d4c1aa915aa57f1a2c93b833c8d8b1b1404452bd893e10aa65ac2ef19694aee030805f216142ce02f90b284fb09f495cc12f08a6187c95bd2af256b4ad495b8df90262385295bce3d256b4ad409a81371e9d4ad67b181331fad25d64ba81d2a56738740988e02a55f009400c8120902f12a463847eb9c3e39240988e048ee3387c12f8e9e84fb117495786190c3e205c02f8029003211842298801101a1fe43fe85f7093e13c43b891970c920ab413e87f50aba1fac402833303860c4c87d52af88c2155c4034db5855636d2955c0f11e714a9609a81371ead205e30f8816a54312ac31d481788ba114c40b51af80c2402c7478135211d205e2308019004e15740da90d50032009c2fe855d036a155c32f85e90b5a47e432a843f235e0af440b9299251a394a94cc05f215946be06580b90816009c3108025251e095c8d785e0a51f032406382c6902f205c3f5528d83c24302413c015068920960f087ea902f00a400c833300c2017c4108819103a209441388170626062485290790a664272945c06121a14a160308e8f2263078489852818032009c0da4485819600a41d28485070d001e348872906a60cf4003806ca4f7086c395526d84361a623e5c7cb039949ae2ed85df03514996084810502bd498e2558164a4c308a40e6525fa3a20d2a92ec3e1069549362a3908897ff19845ff4ca9817e02f465452498752491e17d8386a47f181c32b523d843e036c96c44898912489a39ec3790b2a1db439e523b80b205e499c5239883e0c1c2f0523789161402917c177025948960b880f90262326a8e3d1c70b2948760c491ef9a0e185a8f6c2ab02c232dc8f2c103244d47861ee83070711476e3d487910ae5474e09e829ea383017c0ec802d01a5469e3d7877d0a3d46462cd91258c06195285fc4151a7718342f048cb8b06232a601c66f23b5241618988b09203183422f88d691f312c428348e58c0e0af48c848d7883a123c6d2844c91970c4428f48c98ae6493c32248b98626361a44bc7450f05223e3d487430741223624c84bd08f920f6155809b042108162c2823f040920b68b18e9706a245aa143ce6121f60d4487e4163a1d243fc2b79104818b477c011d12b00460a1c46480830102223442680c5230223940b188cb180624120b1c4b310790316011888d018a058c143808300fa216c1fe882c8e0b180c3824887893e179c12782b721b520b642680c3005a24140f581d7010220b444385511202070c87448879172235c017801b010200b447c8333110d0316011888d050e03142af888e912b1dfc385488f9196235c017801b005a23e419a81b3062a433a062c8cb11ae23c406280b7005e006c44a88b8911b0aa4143866905d5222e041807f111312ac249416380460a1c44b912b02c622342559146910f06cc18990ba82c7114c0b148339f9a13ca0b1c83311160aa444780c5016e00bc00d845d110e058c25b8889112b102c19783eb061e457a0b1c5e70932225403e807f02c6043c69d4cdf895e4702601c1eb06e64492418c7570855008e41888c90046219625a883d855220f242dc4b70769008e06280c30182008c03e807f055205840ad8cdf092e12ac087885a90bf161c432484180fa01fc601483b894a469a143c287217e217c8ef883a907b17b4698483b906617d4154912b23a6210441d849f0c221ebc3a8807d00fe05840ad84ab021e10b441e484b8afe212a109c07d0036020401681b50425477e153917ca3a701f403f84b502c60474147512b855244aa8e5c3c90d55471e3b6933890bf0a1c42f90bea333178c15b9198a383020c03e8401076946ee2868520a34f020c03f84cd0925232606180c10106188416880b490cb1604464485f8552031406180c1004601f403f828f02b6058466f810f023a125c255885b8bc6216c42f88650b0e34ea143c2870552303a8d2c3730ae510b6207842c8aef07ac2bb5181810601fc25391baa17f42fc8d391a5230221328d2c07d005a01fc0fc879d02b542fe8d2884d234e12dc25588cb217e23928dfc10f02b542fe0418081120a07ac1b990bea37b)) (q (ReplayFast.packedGroup 6 0x212602f8f891f0a032401381f11ef607ec2b788489c6301547188f5b1f3a3dbc7e08edb01c2078410d813502d601ec1e28e3380764a7a718c055079a38cc64c8f691eaa3e6476a813502d6078403a803b1c6138ce2998229079a032402a802700f60bcc39e856f03e23d2c7648f8b1ebe00ec06b81e1026a05ac718c06b262248f2277c3e9069a032c06480b900c2017c01384ef1f4e3e8c7bf840b06a20e447d083a30b5a3e947d483c505e608a4299873d0ade07dc7c644ef869a1fe4277812f235e0d44237843b1c5b402409a908c89df13bc3f84e258722018402f805506a200fc87e900b211e08a406f816b00d61a2c3468ce725e245941d380891e5937268b3889d86a2457a277c3e9069a115444e84ee9aeb301c86a489d86a20d3402f889d1a96301c87d81e1225d301e0148019180d352e9469298913b0fa43fc882b1a5a207240bd27b001e0d12277d2e5019602e403091672016423c20580df09de415407c87a123aa1a44402806b007600fc79683ad22b52016030805f250a43f2277c14f0fd2032c05c840b00c235cc40b43e9869a0184014801909de0fa474792c1100a3e8c21d83330a564342402c3e9021e04ec277806107d23a3c8058133021e20123d3c52b250106fe03a803b01121a6c34b931125221de403581bf024d0fa61f4835509de0d343fc80610f4e227439d8bfba03a04d484e48a38bd618ea44ec7a707d213bc40a8137026a372240ac0611fb604cc7b347a787d20d54277834d00c2017c01480190f4e201422a88150666227240ac81506aa018402f889da58e407488680f1213a1e848ea86910d4e44f240ac52b102a4aea423c4a90fd1205629580611fd6018440a884700c21a2c949930b01e23dca423cf730d4e431a40ac06102d641c2402c35507d60d343fc880b0ff6185c3d787ad0efa465c40a880508de10542598d74902b211c40388150b12166c40688938be21912423c50b0a452056030805f0c12153c284851f0afa20223fbc625092e127c3fe8415087a0c94402851f0a1a20223d3c1390fe10fb612f82271b8d0fa627780611d6220541f483ed0f4e04bc09c8dff1c86018470c816b01e2017c73387f71e712056030807b00ee3ab4716848b0fd11e9e03084ef1c8613bc0308e1902d61fe41a6846f00be399c1f483eb07da0f9c3d38dff01e204c496f87f784363a0a3d3c06118124b9421d84390f4e1fec0c492e711391e9e0308e1902d64b943fc83b900be01847338e191812055c0a6863b1c5a19b42d5807701f20a34759825904524ab23b8c09b07711a0634083448e7704e421d846e89df0fb41f583e906a61e9c33685ab069a18c43308bfb0e761dc427788148ee311c402f80551cda383c7378e5f0916087c734807b05e60ddc09486ad02d638da277c41d08e21dc424584ef1c421fdc70d47718192031c0308ebd089a14cc3068609059e1dc444944ef88e20f9c3fc8029003213bc22a832f06660ed42a888a302d6352c299809b108d352e02a8e891d72086c03d82f3277e0dda451c8a30a66392a451c8ff11aa4b0c30b44ef88e21fe4237843b09de392c72287f785e641f4994837689df13bc45187f71016203447ec6170f5a465c452c2b32429228e0c48131114622945ee8e071c0217c4114853305e61cf42b28612902b0d3c1a983e907d60fb41f387f91d1a3aa440a848b08aa0ecc3fd889d0312390239dc34d07da0fa41a9834f0f4e18c431986610b562fec23892e50ff2032c063805f1a3a15ac39d8e651c2e3aac71582291c611cee238805511fa10ec6a58e25045238cc7058ded1c1203cc03b81690e7538ce7188e231bde05ac078813125bd38c602a807701f205c439d4e259c4238cc70392251c95352e02f8e0f1c4a37d49128e3691fb017c0148019066611bc6c785510a5604bc10a884711fa383c7128e6f1cbe01dc0b8821f24dd23f670685331d1237ac719821b00ea1f92423c8fd11aa23fc42385e7093e185c2c0934897f7032c063805f00aa00a42738e6d1c3e3af411487e91c6201dc0b886ad26de4edc83e8eb68f4f0d3c1a983e907d60fb43fc80cb018e00943d38e8d1d5220546a584e717f618f470b805f1cca015403b81710f7a3a643298eab04524e626a5cc051d52385c02f8e6525ca03240638417094e10f426d8d4b1c561ef474c92f50c75352e6028d4a902b0d3c1a98e17069a11bc09781391c824b1c0b580f126161adc6d0881508e24894715848b1d4a37161798376902b385c0b5805f1cca032c063802509ce20545fdd2271c55238e2998598902b01dc3de926f1d3208a43298eaa8f4f0d4c1f483eb07da0f9c1a687f900be486c237812f1b8a1e9c7308e951c2a4b8496d84db0fd238a43f2c17124dd1e9e90d834d0ff20f9c1f683eb07d20d4c6e2860508de04bc0148019066614ac2a885270bd64b9402f81391cba10fc26d85e1049a1fa440a87e51bea37b46f787a702d61ef49378dfb0452194c703481580be38dc7058e230f4e05c43de926f1c7e08a43298e4a8fcb00a400c834d066614ac2a8835307d20fb427787e51c191fa60638025244d1f9602f80f102d64c2c35f936f0fd23934078824d0f4e1f9479c47e991aa23fc1a2861705e61eb43ac8bfb11c51f9611381c9038220541348e548f4f01ec03b87e90fc61f9467985310a6a179c20787a69b8b) (q (ReplayFast.packedGroup 6 0x12f44064bdd80c2032c05c840b1bf60eb4769861f00c237fc03a8f5300be3e0c02a846f025e38c47cb4821829e31c240ec34d1e9e20746038e52903b3d8c1a6802900323d3c199830b180e3de42ae8d4b103a20ac4108617093e2f727bcc45b255d3d8e1a68f4f180e3dc27a7c1bf00c210ec7d18f4f079605e47b1805f1efe3d3c6fc8055026a04ec3ed8e311f253dce2ef8f6f8ba61132718c0e103c2086c3bc8f390d16000c035425d84ba48d2714cdaf06aa36526f7c1950d312d365a6806a918f088497148bd83c24aea399c8c724151a26257832e89ff0064840863a89f34c740e644ef8192009c0fc81f11bae07ec7274263805200642f685eb066506fe2778263037e13e427e85031d2a1bd460a92e70c3e1cca27cc1bf04c637bc27c8ebb1d2a0d3c09c8e311d5113e613184ef037e37bc02f84f909fe22f41a78689025e04e423382951cc238545fe8e3d0c76053c71480f925b60d3c746834d00520064197839125c2039c70a816b077e3ce2344c6891c623a32344c02500321a2446986dd0c7639d630f8eaa91a7009400c88d29c57032401392af08760aac0f88e749857088403c8025003204842f6843b0c76385c0a792ed1c56096461548d38bda048245ec1bf04c613bc6ba8e92915322a445e831111a537be0df84ef1bde098a7afc49b085937be0308e8f1aeb04e479841bf89de098c0df844f06a20d5418580611aea13f46f791689aeb018401280190f7a37220dfc4ef04c60d3403081bf09fa3d7c09c84671ede35d41a6806106a6301c8684f6fa582457a7afc26309de3cc622792ae9d3f424c1a9908e9c0b42741a990a0837f06fc8518e051c6310ec9574e05827242526fdc43b1bdd06fe0308025003206fc8c3916917f710ec3dec139024106fe3de834d06a62fec2818505089e06fc8b08def82724aba0dfc0df0142017c02a802900320ccc19785eb07220e8c1d692af0c7604e40a79059220640448b78f3101f205c40df4bfba31210ec60390e68f7b009400c812f0d1201843de835317f51ef63de901f026a42823dec4fd204204d485144ef89de219a17bc5510665098e17b826300c237fc3de8fb906aa4b1c1a68def08ce37ce6038f729bdf01846ff8f531f763d9c09a8fa30c3e202c22787fd09a2132c40687ff2416126c5eec7af0ea210c2475c3310ff314ac7b947bd80c2098c7dd84fd05ef13bc13180611bfe017c7c187f91f2d098e1318351069a0bdc3de88490d1e1cf23fcc1e110411ef61a883531d3d0bde1a6826306a20d4c17b41bf878a06fa17bc44f05ee3ecc6038f7885ef113c27e8e3084c7098c22c87f884c713bc702826308b623bc3f3812f00be37d46f68bdd0192031c02a82f505ee380c1df8df102d6039c1f68dc704ba37ec12c8e070a73194c16842f7825e3da46f8426380be37d46f68bdf1bf21a3c21f844504c6134426584f909fa13fc6f88e0302d6039c1df82f50fd218ec6f7807701f21ef49568dfb04b24bca131c34d11de3d7c70192c7077e0bdc29c82630a5e158c2958df284c71f9c13188ea8a73039c6f842f79bda05ac6f8426385ea017c6fa8ded17ba2f7c347805504ba098c703824d0a710bd602f8df5043637da131d2d925aa0d1400982f705ea4ab413188d484bb14cc11492d925aa0d1400982f705ea4ab4131825d11ab184433c87ac89df13a41f484ef0ff223547018f5f1be204bc7018f699bda05ac02f8df500c237fc02a85ad1bee381c7fe80e5079a14cc3948345001e004c79c47298e524b548ea92d900164c2a7afc34d019602e4205805f1bea37b40308dff00aa11bc2598415087a37c41d183ad02d638046e7807b078a03642d68df71c0e3ff496748d589d24b943fc84ef069a018446a8c091d1e04e42378f5b88724b9c1494d319d5618ea46acf5b11aa0fa4277834d25ca1fe401280271ebe304472d8fdd087234c27afd2e50ff2032c05c840b255e17b42598eb29eb723543fc83e909de0d349728019004e2ff47498e5308de10e463882ab035d23563fc83e909de017c09781391d26398472985ad1d2e14cc46a855125013d56286857d0a413d2e30b880a8e6704e414945358c2e0d6c298c7330f6d049610d805526d64ce4936867524a614d429880fb01fa072c33c81250f5a18444054f2d80ee1f3a759cc711d570aa414944ef9d560d343fc84ef027211bc21c85ed07d24b940138eb306a234c43fc813908de10e42f692e500c2017c7f590e1216231c48638f2d20e13ace755834d0ff213bc09c846f08721cec1f48eb31e9641ba759ceab069a1fe4277813908de10e42f68eb29e9717b497287f900be3fa486e90af18e24314796c69d04b24bb2759d2e50ff2009c698c79d05260a9c6984d2d8a16147a47fc2272755235647f88071a5a047446a4eab9d563aca75bc3a71da53ace02f80611f063e5c0f088109d570fa41a692e506a2212439e8e9f9f623a7c9408f769d3f14ac7bb4e319f62301c7bb4849805200642f685eb0666316239ec0cb0172102c2d6884900be3e047da853304520f341c880c9004e38c47d782f30e7a15bc0fb8f8e9c63017c7c08f9503c203847da82290722032401383a5074e31c476882ab03e23e3c0fd92e324d219fa424c39107460eb41d58c7110920aac7184e6d9d8639760b58ebe9093017c7be8ec70556212272ac16b205d) (ReplayFast.packedGroup 6 0x8341468435069a1ef406580b9081612e430f881d1be23da4097846f09df12cc21cc415087910d6146825d024a06fc030805f00aa0a545fe8df91d1e398470a8e8d079605e417785ad105a39f4299834526de2fec3818dde851b09740928061051a3a3c746834f1d250a36092825d108a13bc09c861f069a10e40df84b900c208342378435089a17341464d3180c2317e7208e47069e390a615c34f1cd51f7e6f3834f1bc10d5e740834f1d0d083612e81bf041a0d5c6f887bd09de1f7a5fdc0750436036c3564357841a097471e420d86ae097409281bf00c205bc106829517fa37e47478e8d07960d3c1778e930a062fec6158ddf02ae2f72615c05500ea036496d86ac97f7018474783cb26de0d1429985ad1d2d083612e806109de08346ff80610dca1f7a5eec5050c750836258820c85eb086c17a4b4d9c2e22a61a78e1c841b06fc092825d09de1ef41ab820d0c7614146ba884490930d344544845a58e380a3dec4b900c24b4a277c025003217b43de8bde85eb0884738420d841a37b409c8e74841b0f2c0b784ef041a18e431b862d00aa0064013861f0fbe373c17a81af00ea0364601838f05260a2c8ea812f04b204aa106c019004e08340d744ef897218e4319850707960064277883988024202277c61f1ca218e4316863301ca13bc41c8dfd027230ac715483985563d3c227852d10720c4c422435784ba017c7308d751be90976030805f014209741ab90fd1f06017c0308d1f0fbd0d5e1ab803f04ba02840df8061169a2f74281850517f605bc4248d730c76006401382ab035e4a2a424c0df0a0a140c274806118be3d4c7cb81e11091317e30f80a10272234c6984bfb814201847b3908f19a21f7a5eec25d014206fc25c834d17ba2fec030881d1ecd2fee12e8061211d2f760658b4d01720d342058357007e09740df806117ba20148d785ad1c4a45aa5eec16f01be032c05c840b00c201545ee8f53026a3dec2d68fbd1f2e0f3c0f0806b0d1641443bc8fb700ea3ada5eec0a10972207609c881c969b0d5c1aa825d0142049403091671f7238a43ef48eb84be1a72424c135169910e621c8817896211ba3efc61f0272009400c8f5b02411046304844c86af097409281bf00c2456c7d683570fbe4274030915b230a0f047d68139203a04d420847df80c2461409c901d1c0a13b409a880086af049412e8061203a427409a83e722b63eb409c83570c3e1cf6398880b0f6a185a12ec25d06a2049439e8f51026a3d9239ec73d04ba04bc798473d84ba04bc1a98351014204940df84b9069a38b440e873c84bb09741a98351037e0f2c092834d00c2017c02a87df02f221246e490fb0b5a20b4897853301c2078440b8e3090930d34092835106a6212409c845b0e7921260df834d024a0d441a9825d097221242008f311f61212639e80a1103b234c030861f08de10d421c844d051b4b9c306828c8e7b0284424873d1f6110460bc84e908b2113c40587fd0c2e1ebc3a8842f0822103c98587f9898a1c4c35f47df8142402480f8f510272187c641840108de10e4759425d86a60d4409281bf069a032c05c80610fbe097409c845b081637223efc3cb0142017c02a88491f623d447c0873d0b5e05e428184ff1eca3e54768813500ea38c212ec1bf09720d4c1a883cb024a0d34030805f0ff2457c80f8d9d2222187c0bc8f3108de10d4226860d0c0a428402a80df026a1f6c40587df04ba20323fcc0cb01723cc42054125869a00a400c8125065e115400c834d0052049440e861f065e10cc0df84b900c21134306828e824b2074012801917f604921f9c16f02f2382a0e3c05f1cd6039c71b41b98e360b5a092c3f3038e04942008e02824b207430f81bf0ff20fcc0e381b902f20f2c02f88eb17ba0eb41d48f8718be04925eec05f00aa3b5c7638ecb07463b54761807b026a38c2475c3cb072206e40bc84011bf506e61c883cb1eae0eb475f8f4502de3d346f680d70076017c7a480550032009c10d81b917ba3d1a0e3c3f30d1e06fc3fc83cb103a0d34131830b00be23ac30f873d1eae3e1c62f81791c023b5c1d481259f7e0bcc7cd807b0436078407080551c624b64097806525aa04941a28011038e4ab2700c68f069a098c185873d072237ee7cd80d70076017c7c380550032009c10d81b91eee2f760fc852b036523ae1e58e031bda23ac1d183ad02f238046e7805f1bea01542d68e071bee41f496a923c91d701d403d8dcf075238021f9c7f906a606fc1c883cb11d60bd46f68179019601546f880e707e61d1c3b290510ef21314700807508e249246e748eb8ff20d4c0df84ed1be11fe60df806117ba37ec7dc87f909da3d9a3fcc0611bfe3dec7a981790782038c1a68055005200644758f790d5a1d343fc83311be70e441f948eb80c20d34014801911d6018425c839109523e1476983a9091e105c6f94f8580c23d4c6ff8f7b02f20f04071805500ea3df6356874d07e53dee02f80611f06086c7cb4f798196018403a807b1da649247db4dfb9bf620727b1c1eb23291a1634286169e9f0184755c5db0b9e11325eec81d069a2f7428180610dca098c282863b00520064200832f08ce11947554bdd869a018440e81bf0972032c05c840b07560e8c6fd8f531f6e05e41e38bdd0866123c22a80611ea637fc25c8f67089a04d430287ff1002)))) (q (q (ReplayFast.packedGroup 6 0xd440928127025e03c4842861f0d4e078410d868b25261cd44158847190a1ccc8519099105e194c85283cd11c51aee06f880501ea0d44092803d014204bc1a68bf10f7a31d435d834d019602e420583a704ba05ac09280f101ea015489f85ad00f60f148a2822919391aee3de8351117a3c9c35d90c4917b0d3406580b908160e443de803d117a1adc978828d0f4e3c3263ac0df025e00a400c84e909fa119c6318401065d318e0b580f124e2211c8a1425d84c609725f8c80501ea0d44092812f069a116c0b580df007a318c63a80cb0172102c1d1839102d600f4078805f0b5a37246a58bf11e29352e02f8d9d1aea352a6e4c3cd078a44626cec07500f63c726bac0c900be009c10f821903ee43ba6a5c0df007a017c02a936b25e20a343d38f0a98eb032c05c840b0722017c02a8f190b5a01d4146911521e61a5c1e6821f0ef1318e06580b9081605ac078805f075a0e9c88785ad00f64454879821f1f55201607a835306a20494097805f17da201488887a7216520161a987bd21960d441a980f10f4e20148a046bb81be00f400c8027117a1adc97886bb010d2fb61a8835300c238143d3907497671d4421541fd83fa1ada3e0c21b09f7039479c427d8cc218ea093c125021e4ad413e81271d26049470a80f11c7a05ac07383e9176638540b586cf0319049e13e812709f61afc9b780f51d1a0bbc02f8e6100c216b441683cd20c113ee13e81251c2a03c471e816b2615049e092827d1c2a017c7308bfd052a03d41a6805504ba377c27d839107463a441e282f31c7a005e020807501e205ac14680d90d361a5c94880170ef2071409346eb82d62edc14644fb869a032c05c8029003213ea12ec0cb017200641d6840b210219ac12e863a84fb09f406f80e121050ec6014801907621f0213ec12504fa03d41a8805f0dd643ec353912e8dd7049401e827d00d61e9c6a5427d84fa1baa5f0d17722de15bc893427d84fa0494345929301ea0d4c849900f102b05ac3fbc0f1261509f6092810f02760d3434692f101ea0d4c1a8803d019602e45f0840b10020e441d68bed102a12e413e8f4b0f5e1edc3be87770fee13c25f6cfd7051a3b9a5f0c6910da213a427e88151fae40440b7818c902b0494345929301e2205484a884782f24c2a40ac84702491bae07a835100be43ec1a9915f0d261bf434592890192018401385ad105a44bc299821f03c2091c97181f903e2448a359c03d1f9d13ee9da840a861b12d421c40f580c203d4843812501ea1bac0308fdb01e2043c40a805f20f61a9c346925725e2038401e834d00aa044c21384fb214e1acc84e830f061a02243448f0720fe4db483846b380c200a400c832f07220eb40448f0689f701841a683e706aa3814603907081eb0494375803d069a018402f80df026e13ec35980af016205ac0b6900b1fea4094800835507d21a9c0f0901d0d161a3434a861f2512495c3a68be1084e044c00880f5039645b4477846710152f8601480191be60cba359c6eb024a04dc030805f0d66445c81291490f7b03c440246b38dd6049409b80df007a0d34030805f06aa0fa40c686cf26221acc03587bd17da1a9c7fa8be122192fb6030913d20022f8660380f1084e044a1f4c4e907d1211e0788be0900b2f8435347c1886e0cba27fc6a70436490227dc6eb024a0d3406580c9018e02e4030805f09fe05ac0b4816d02de402c7fa8fcb202a409c27d87e905ba0b34266815308160e443e044fb89fe05ac030816f204e05a47e58c870dca13ec0308c870dca0d3406580b908161b364238c7089ff1bac092834d019602e427f840b0d9a20146318c75096e2fb2661c28d0dc61a9a63ac10f0c6a0592631c0cb01720d34205813700c201541d383af17da321c6d5807b0b5a355c6db83c91c612fb603086e518e1201606580b9069a102c37580610dca049402f8d1f100a3c6c40ec3af18e12016030805f1fea03c406580b908160e4401e8bf08d9b0d3406580b909fe102c1c886eb024a04dc06f803d0192031c030805f00aa207436687c11fea3c6c87a828d03161a6c16982d525224424631847a8f8301843e0880503c21ef4794900118ea4a040fc82a70aba320466147c1826e037c01e80c9018e018402a806b0d161a34349929325e21bf41468eeb1e5211ec3e0821b049609645f68f3497e30a345f8869a98eb018442290c6917b03c43d0481d8dd6204431c86370c660184372820d0f7b22f403090c689ff1ef436680610dca207420084b10cd613fa5eec50317b920760308019004e330467c46cd8dd6049409b80df007a1b3c988806b0d9a4bc4030881d010e07e442288bd218d211600c8c74903b018402f8f1b0d4e3ca23dec4e90dd6049409b80df03191bae03086e5024a00646048e1901e2390c098816b26164a4436786eb0f7a3abc281881d01b2378c41c8bdc903b13a40308e1902d604c40c647bd89d2018470c816b01e204c498592910d9e039c0c646eb80c238640928e4302d603c4098930b25221b3c35b834d0dd63abc073818d07d313b41f446eb819602e4205839125e2018470c8e4301e2017c733810f019201540138db5086a378c1d683a71d463ab402282f10d1207c473b468980f2065433a443580820a3606c808884bb00a400c84ad0d11083600c80270dd606ba0dfc5db087904960df812504ba) (q (ReplayFast.packedGroup 6 0x202c40385f30c221ebc3da87b70ea21cc43bb835b007a07f42278dbd17da1ff41d18c670ffe0fb624d840f085507f6078880108de13d421381fd108d071e360861f069a098c078810f019602e40998e4704ba375471d903f06ea11bc0e3840a86eb017c71b821b00ea1b0402a84e917ba13f43f5817907962fec956871304b2097c2638e3f0c7a4bca146c7af041b126c2078bb2828b48443224113824a044c09883e901ce05ac402411381ea044c1a98145038f0c949408e34828b0d3401480f500320cc41a9852b1c69044e1a98144802f03d409281270d66005c106811307ce017c14681c71c6e0fa402f8e3702d604bc402428d88b603d409281270d66005c1068113077e04bc078805508aa11840a2816b01ce0fa498587e711de4a441f68f390d9e086c0c881c5a426185a0a2c34d180e38d2089c12f01e20d3402f8055005200640a2807500820a3475a8e6b1c8e0f14179816b01b20dd41c8832f084e044c95586af252619c40e2847a851b05141a6812f105e0e4414644859f9a13da146c04101e2017c2428e37051a328c34d4485808202141ba8e3b1c8a40fc7e7872520fa2f9a1bac04101e21baa0a2c145025e03c41a6805f06ea09746f28dd51bb201ec1e287c11bb90dd67238e871d6a0f1403d805f1cd604bc366420d802e0d340148019041a0d5e22a832e841b005c1d4834d041a1acc1ab80751bce37541f487e708ce301c6eb4357802e1acc1ab87a71c690d5e00b83a907220d3410686b3025e049407880f500be0d5c6f38dd91bba0efc3e0435782d604bc09280f10fc108361d1882e802f1acc093812f024a03c407a834d019602e41ab8485041a0dd40b5867508160e441d380171bc21f865db8434802f0d3406580b908160e9c1c8816b01e20bbc0228017079a20ac978828d0b5a37aa00bc0cb0172102c1d3816b00be005c6ec8ddd043603949554017819602e4205839102d6017c02a80d9002e4aac72f821f10911dae2e485c5089919d6097848506ea03c427484fd0ed60bbc022867502d60e441d387e1014a0f2c23b8de88fc3017c02a87e11cbe005c6ee47e182d603c402f80e508ee37643f08de88ed705ac02f8e651d023aa410d80e507963ce233ac0cb00520e22137c26f04d217821bac37501e20d3402f801917d638dc71d821b0cea1dac27e8e4902f20f2c79c903f074e42023b5cbeb0cea0b7431980cb0192031c05c840b0b5a0e9c72583cd0fc61fa4947848b059a09bc32a46758052032c9dc80b917ba102c1d28c7086eb03c41ba82ef0ed602c405283cd181619d44718c3917cf16b472548e38b5a3a22424c5ad1cdd19d62d68ea086eb03c47208e811d3205ac07282d506e9083607a86b306ae1214097812501e2017c02a820d0cea0f14179876b1cca39047408e99043605ac07292e88ed703c402f8055008a1dac71b8e3b1c7e086c0bb8c8504be4ac435b903f0d1238e49b68e348ed70114078805f00aa05ac3b58e7f1cbe321412f82270d6e4ac434480d91ce237749b68e508ed703c402f86cd1cc6087427d46cd81e21f0233ac05f00aa39147348e851d3605ac072821b04be4ac41e685ad1d71083607a86b3025e049407880c900be0154013820d1c8a39a47528e8502d60bbc02280e510564bc43448e791cb207c40fc8209010e3792106c127028a03d43598357090a04bc09280f10192031c02a83c505e61b3431986370c720b74424815311c601141638259041a19d435b847b0ed6388a33ac05f00aa19d45f38e4f032a39325f3c0c9004e082e10581f091c70f14078805f11c51f060b587c0909318e4242812f01e20d3406580b900be0edc20584fd08ce2124471ce651d02086c72084fb82d613ea424c639076e00640138849237e1fa424785db05561f7e0d7852c8d9b03d409381450d660d5c242812f024a0d3406580b90d9a1f7c20588bd896e0eda3f1c05f1c6e38ec711903f043605c495547df828a140c28284670c7617ac60283b710911b361e280f100be1f7c36684fd17ba30545f58bf317f21f860bc87c08d9b0d3406580b908160ebc3f1816b117a1f840728bf90d9922f602f8c7117e6086c5fc47e397d61b323f0c3c51e711f7e087834d019602e43ef840b075e057a3efc05f09fa2f7460a8beb17e62fe45f3817901ca086c93741458192031c0a280b4890b032c014807b090a4ee43734485890a1aec03d87df075e0e9c6068c708fbf1aec1a680cb0172102c3f0846717ba1f8c1878c04890b1aec03b807b00ea2f642888dd31bca121463846bb80ea01e406480270d76376c15581f08d7701dc03d801902a642041d38e2e86af03d43598d31025e04941ab8ea7008a0bbc0b586bb01e2015441592f124ae1a2473d8e5b02260c3c146936d0fbd20ae35b930a86af03d435983571a6203940b5812f024a0fa4402c18d02d603c4605473584b2370235dc05f18563992359c12f01ea04941a680a106a2201435d86b304ba421402f80a104ba41e466780f1019602e402a80e10d4e086c3459293108e428c27e840b0b5a0ebc1d38c71214a427c0a98ce702e240ca359c6bb01ea0d4402f86b320f21e9c83446b38d76201409287350d66035c0708f048d670d344178391025e1acc415482f819602e401480190816119c197482b8f4e41aa359c6b30f4e3c02359c6a70d661a3239ac6bb01ea) (ReplayFast.packedGroup 6 0x143c2c5857a976f06642964bb3819200da5a6c7910faa191a4bdcd070835251e3d8920a920b178c2f38a8091e701646e34855802e2152477c52b042922b600b88ac91c717f432c484ba6b6191a424c5f10c2521169a48616907317c42fa8a3e905f1f2c973482b896247b2414c5f91b7120960288c7685d30364174400781c6001a40ec07524792006074824a8f6705e43d9413f81c604fa39bc0e10e6d14162be85048d13016c34447e98afa24123f3c5ed217d1f8e24c8d408fc3037441447c781ce1f1a3ddc2250f751eae01d87aa87630ef41d8420b82fe082a3b8c4b70ee11f6e336911e8f9f15f4458467f81ae19fa3ccc0a10f311cf603b862300f632cc8f18caf00f2328499e8c9f273a32e42ea85cd0e791f2e01380c903ee0094063922925461ac413080f900c21b94014862301964edc37383c50c7e017c36a821b0c4205c405a92fb261a0b42392c6650e4912260bf84888f83161c42547bd8cc246423d3c65f23f10cfe299833e8e7f0f8c11880d28e7b14cc2a7886c8e5b065c0eb4725857a48fa37fc5851b611bae018801d03691b3637f8001001e32b2354c6050d511aee0cb81da8d67003c19e469f8bbe09ea33ad25900d90cfe19f87ca8ce30f8c0c0865309cd193e26d8d1c8a6b198c32c4505862a22c2281c315062625ea244c10b091113fe29584f5833206ca277c94700d226b223dc41709210fce28c8036828b17c40a243e98cda16c21d8c2f107260dda1d7c53f24b90c360cf873e85ef042c246922684c70b3462582c684170f6c24584e6838f12c41558d58824f19941724125a5aa0cf2089c5830a3d03d62f9850b234e184202ac53324c1005e00b80f5038e082c02a8e0b069a032c05c83530226102c7ef4113869a0d4413186b1096e31c41a98fde80ab082c0e3801701ea0494087812705ee097417b834d00aa0ec41d7811280ab0d341a882630d6231c41c8834d06a2098c09b80df06a61ac406580c700be01540898ff9075218ec814900500f60f14179821b0d4e1a2c38e877906ee05b40b78471203240ac32784e685ef0d341a980cb017200a400c840b02260cc42958fec824f082c0e3801701ea0494087834d019602e40148019024e0bdc2058113065e10dc0b242f7824a049c105810f04bb12dc0b24127802e017c7078be30416071c358812701ea0d3412e81131c3a0ec41df83e90c3e23bc709821b05ee0d340148019066214ac70642f7872218ec3f380e700aa19847be88f307e605b4399425d97c61ac41a680cb01722074205420b838e005c07a8125069a032c06380b900be015412e830b06a201145a68e0f1c16082c20585ad0722384c71080e504360f3429982f702a60e9c7048e1b01e605a40048479239611c470f863d09cd0bde02f8e0f1c26086c70580e50722082c31c80551ba20edc3e7830d1c120fcc3f4848b1c3d09760e3801701ea049412e8e17002e0bda12ec35304ba044c3d38fec88ef07e4043425d88ee13bc1a686b104ba032c05c840b07221e9c09b803d00be3b7c7f18cc31fc911de064805f1fb23fcc09b85ad1ffe408c0f0821b0d4e14cc345928925c63fec3968fe8838f005c07a8125069a071c23d835108ee098c28185050d6218ea131c263190511de1a884fd08ee13d40b790210f4e3fba23bc35108ee13d67ec84ef8f4e3f4223bc35109fa0d3402f805501be04dc23b84ef09ea40847f98ee90796054c7ff8fc904361a9c03b924089eb1ac402f805504ba0e8c7708eef1dda0f2c03d84ff1dc913be0148019210236f47744477826e037c01e84e900be11dc0c682e907221b3c0fc931100d6211427781e11fc513be1a88029003236f47ff447b838e13f400b86b101ea04941a68be31c3e0fcc5ee84ef0d7611ec6e844ef87961ac400c825d2102054c70b8391074e38241778e1b01e611e41bb9273028511ee00b81c701ea13f470f83f30796382c092804101b20c3602f8e0f00aa384c10d936b25e2021c70681f91089082e064802700f201d4708820b1ba1071e00b81c701ea044c17bc7a71c19071e1a680f5002e044c092810f06a63f7c95281c708ce301c7f641c7802e03d41a99005002e03d41a9805f104a3fe2089cb4d06a20d4c80f401781ea018408981c706a2005c70280f5038e0d441a98113002e017c888812502661ef48a04017802e04940898127021e0d3406580b905ee102c277869e85ef005c09281c702661f6c07a83510226017c27484fd05ee05ac06f830d22261ef4631430d89d204940e3813301ea0d4400b80f10796211c22786bf08b21ff4389880b098a0a3430b42f780be0154851907902f20f2c7189084838f044c00b812501e2049c07a810f0032071c09886c105ee11ec282850317d638ec31d883917d60c3223dc1250226071c0988d3086eb0d3c75d430d9baa40fc1ba42f7821e0d3430f830d08dd07f625a843c838f005c3f84113802e049c092830b0226187c0e38131101614d4093861f002e04940e3813102d603c41a6803d03fa11bc2138c8c83fb13a40e380df024a049c30f8017026205ac078930b25221b3c0c882d30525071e1a68029003211ec17b81270c3e005c09280f50226071c18581fd0e7a0d6a0fec125007a113c09280f5024e005c08981c70c3e0d340fe91e91e9511ee093861f02260c2c00b80f5024a0d340148019038e))) (q (ReplayFast.packedGroup 6 0x6e27ddc49d0c253ece18a8fb29f6f13443de4305860a0c227dacfb5093612745b44fb59722128c5b84fb386262ce27d7c31125713eb618a83131665343e33184b11a1e19527d5c50f0ae93ea633682e69f4f3d249284edf8cda0baa28bc49d1dbd0fce28b83f29f4317947d04fa588aa29fa7d1c0e702813e862c288489f3b0ad40c4897a9f1715f47c54f9b87fa0ee27ccc6ef0e2d3e5e2c2857d14493e562f288449f27198432c4f8f8cc2195a7c6c661247d37566ea8f7a9f133e2430b4f8b8c223e268d091ba97eb2fd43bd4e2b9c562e627c3c08324e92e4e24f849917253e163bf87749f07127c72f4f8189da45525a6cb4d1ef53df62c589da9ef714342ba4f79893e126453b4f7786260fb27b4c1c30a6d3d9e22a892a9ecb0dcc1cf4dfd862629524f9cdfd13e537862f28de09e8b007c0188f449eb7057c0b0804702413d5e067840a9ea7162425c8e1a9ea308c43544f4f8b120ab43d34f4b8bc621227a4c3db071538e671c8cb89e8f0dc418583b2906706244194f458242057a79ac30f07d648041f64f318eba1d4c1f6448587d61212794c4ab1b253c9e1878d8c9dcf090411d838e9a8b12dc6c94b898942127c5334b6d87b60e224f6c9ed10912d7e5b68b5e8e87103c18783eb0e860fb41b987511e023512563c40f06e61d0e18783eb08560e7c3a18754939712e43de49c99392161c2bf89ca93932b1c2c089c896cf34f41f649ffa3d618424f5c9eb0b0e15fc4ff49eb96ce16044f54b7d96fa3b9c4e04b77881e46725b7c01f006a0cba5afcb6f094212645af4b6f96c212745c4420d841a27b2509c5b91b1927b65b7857f0b0227b223fc40f08fd27be509857f0b0227ba509cb770b0e284a78dc4bd13a93c6695a801725a110be342842e975f127c24d8bae9e2b17cc5524f0d847e0b5a785c49b1621387654a8a99152e38740a243e58126363c1d683e501a51d3e24d874e9e0f100c1da4f058be217d42f98ae48fbf00d401085130fbd3c0655484bd15153bbe1c58eeb87b60f7470d4ee9818e139c7a74ee78b0e29c26edcddb076d3b9624e89ee9dc30c2401b4edf8f7e1d648ce4ebb8bd609f275cc325170b0bec1c44a27944e15fc2c089f6944f289c2c38b84927f115449f4eb79d6e15fc2c089f49d6f28942c38b829d6b04740b24b6f9416161c5b74e39a41621243d6919708e638e2759c19d035d386e32f8e1a9d5f17cc8854ead8b061f12753c58322153a968c4918f06a23aea751cea3093a12645bc4ea3975e12845b84ea195aa2c4c15a8bbc9d37182c28c85e09d3329ac24e8a849d1312f45244e858bc6211273fc66d11f12dce73f849909422dca73fcb7b093a2ec273dc3eb09e139e673c8af9093a2c4273cc49909422bda4ecc57d13b136e615a841b1b721eb42759197240939de5e184a1170139d6028804d087939c611f91b496cb2e3424e8b649cdf162c6ff924f203539a65c9849d16d5398e2bf857d16c52ede5db81f097e30e2c1e88bf09cbf27e424c89fa9cb717cc3094e4f8afe393a458c57d089622c2727cdff249e38e2726c5850f2d38461898e10906320c43c14e4b8806392625b92189c8b47344584e438936128c5344bb78a2a2eda720c49b09462dca38cc77f0e3138fe0288332997332e46ff4e398b1617dc3224e37881e363271ac3151b0d38467088755085538b624d849f15092db624d84a3093e2db2715c49b093e2ec24ecc58113b1381e2518e069c53142c2f991a29c4b15f42c089bc947317cc51c4485831212126c6c5e71b193886555858b154537d66fa8a52937f26fc4e24e1d9532162c5494e1b8bfa195270ac58923b5383e1838e0e9c231e044584e0f9bda0e22706c3e70b1216c2703c57f0bce1e8c3bf85049c031ea43c88dfe9bfb15f46fe4307806a00841834dff8a1e162c2b94b7d8b0215fc4da49f396fa16142c189f296fb286c2c38b7c9bfb16042bf89f09bf717442484307860e0bec3ef4df98a5a157c1974df58b1629326f9c57f0afa2dfa6f8cd871b1537b61e883dd0b6137ae1e8838881eb160c07a4c9d8afe32726f4c30107b20e226f3c96512d6259c2c5901a9bcb2aac5518ca114c5378e56b841b1779235620788d49bc314342be8521a39a14826efc50d0afa476a6eec2d50c86229a6ecc6211bb1376e9db83f7077134fe69f84f29bb318142f04d2980664eda193c4b3064e34a24a3c9470e15375e1538be69bab1e543bf88b09ba3178c2f28a9c9b930abc4bd4dc78cbe238a45dc017117522de00b88b69b7b005c44d4db9856a25ea45ac017116921e62f188789b5b00c401981f701a24eda661c0cd019e330a6bac17d059935960198021024134c604d82ab11de34c26a5c3230ee133de2be8cf68bf317e415a86469a8316dc3084d318bd6026c15584b71855341e332865491ab143c2f988d499ff47dc6794cfb8eae1e0a673c3dd0462330e0fb8035276d32e62f88cfb0f2932ce3d78616995f48e49db4ca38c3e38f2650c58b1059327e89a908309da44da64ec50f1ac92236207888c991b291c5228a4914a2294c63bc40f111a17c467f4c75884217823a7c40f19e61d3c2154c63884235a2625cd870f5d30e6210810c97732ee45e34c2b98e20ee25dcc4bd1771302e01081b4980f19ac2834bfb8b8a18ea5f8c3dd07d12fb601380c903ed2f9e2f48dac97bb) (q (ReplayFast.packedGroup 6 0x3f1a512d12d1d16454407480571f91288e08b84211ede0432510c15f15c6043c20689c3085e26da50ac07d088a10fc2f08a15029a042409d803704a60a2a50ac4b7101e28842b580d1059a28540ec8fbe944306049328037142b487c7df42ff84c6052c2958527009617ac6c885b10c5218c450a8321142a261405e80bb059a02fc025843b0866057c5108ffb244e00c40ec82fe944320d403e84e7088a11540a485e1052600dc0d08fbe942b261405e80bb059a012c19791e7006a0bf40ec8a151ff6489c0af873b1f7d285625c87d794461f5c46488fd144a162c51048c99efa27723ebc145144a27d45108e7b142a3adc28785f70fae2322511ca171452288c5138b6b1d5d098e0a5883520f214ac293804b00fa17ac2d585ad20fe027425b8d61063e420c60383e303fe16a411a845b04c5420e92e804b20fe027425b8589210a034406783e3059a02d431d815302ae124c8419086a13703c461f50838616420c0ee860d243e10344e29099938617c40a28611246a1ebc3a890950566275a84acf83097a10ac4fc5087a4ba40048415085a4ba012c83f809d096e16a40668235046e02d431d815302ae15ac841c835009601f4841803724d63dbc0d4508398c60a2c840c13b08dd41fe05e80bf0b5141e629585270296012c0f980bd046202741d68d610b6218cc335852b0bd607cc05e822f01a203340fa830d0096027425b803120f241ec913846f101e3efa83dc41d1ff541e605a84e7083a11140d35075942a12f4506414b8a56052a838c32f05f235a282cc255006d41561ea840aa057005c40c5001846a07627f5d223016939f682d91290532456273dc6450c9617dc1598b269c63016c71847d78fae1ddc8cb84a109e20fac1ca8b450bce1efa58cc30b09721a1454c4b0396063fac597468594ea2dac4478a830d0a1dd456ec5b90855223e5e88b5d111e2ea23bac6110f6e29943bb8e7a82970aac0a58d8f1d72034406782cd041e43dc17fc45504c5052e15585eb05fe052c6ac875385260a52277c1890942378a0a5c2ab041e43dc58c82ff0096026c81585eb0a4e052c117826385263efa0a5c2ab096a024404d814b0b5e31c420580b5019e0f54131414b8556083c2d8814b0c5207dc0d287e7082a0b2414884ef21351cbe15b8ab889df111486b872f21b1052e0fb830b0c52069487b81e701361f9c20a909b0bde0a44164844516063fec5b9814b09de1c2c3ba9055200241646f18e7d07d60b548aa414b95ba1d4c0a54de387d613da58cc2ff0096026c15585eb065e00d4107846f03ee356411780b485ff0aac17f820e86af2c6c2c58b1885ff012c04d82ff01a207dc01a835697632e8c0a28a5096072cbc5818b1f165a2b5e2f184a10afe184a558c2b30c924d6c15042ff88aa0bfa3a9cbc916f60dcc5d842ff83ce012c04d902b01220aac18585eb065e479c01a82f905fa07dc066822f016a356420585b10c622b5c55884951ff604f425c844505fe09343a98de2a0d7051439982b71beb2adc2c58ab49bc729449058de30f5d2e8e6fa8a4e8ea7079c152c24d1c3a2e2447e82b3054a1c2c38887530fb219242dc85f708562e8a6f1c70905452ac691384e71bc635a4145872f156141a68ba864322a9378e40790d695af026c0f38ad71ff612e46f1488f8afe179c1f5888ea0c31ebc3db87090eee13c482a83eb20b346545655055a32a2b026f1cde315312dae24f84a116d5413e30b8aaa9bc72aac30b87b70eee29d425084f107d6299256bc4e7162a35a45af8ad70f5e3ef46f18bd116ba2ea45c38bcb158f15fc5635011a022440c89b8e9522ae23ac84a472f8c864332277c7b10e5e3ef45ae8b8709de0fac1ad503fa32a28fa819c2b3243940ae155820f0bd608c412d81f7019e0f7401a8d37016a40ac197502f8c1a108412a85e0a05712d40ae5001a00225e2564cb5f15922c72814c67112653fce54b8a8d097a3fca811c64b20362ed425e8bc4a043212c2fb8aa2a03f2d741878ba8a03b183413d501994ea2a0c1878a64851b185c547828d15052b8e0c18d6905912b4604d885a95632b44558484b8566212c1504ad196262b8c3e88709203246545684ae38bf23fd42fb8ae2a0331c243a883ed232a2b527fac2b30c8d2c4e159923495af1c243a88ad707da46545694ad7a32a2b5a564cb131fe92ac65648b13155f2abc90587af0ea20fb48cc8ab0962b2cbc5948b0f162a0a3490b501585660a7273ed0f1251a39f2802c25705fd1b3602e86cca00346544b84fff809e0482557d199155d2c4e58984bd16392b265af8ffe957f2b545648ad1157e3cd456d4fff828a3fd458e4ffd820a041c2f04ffb8956123a7fcc41f06113fd65808b13161a3cd45784ff39fe63fd40a28a63150229cc79a8a8c9feb29945478a751e6a2a0a7f9ca97028a2a627f7d15720b20a648934fed949229045238a43148a12f479a4feb8be62ca26acc4b11ab13f9606382cd04e93f8e04881609fb710942484fd9a23a44b414c904e9faf0ad491a4fd1855639a604882109c833904734437fa38a334c1bf91c8922f115448b4fcf8626391270bd01f1c2e0d4c80e4fcd8a1a232a7ddca8b1f7629c27e5ca75093a2a3a41ac01710693f261a986cc9f8342dc86c856f21a515ce28685729f7f394c7f390ad21824334475906c9f7b3c1430841b9847e) (ReplayFast.packedGroup 6 0x48a413f80cd211100a634285130172024404d82ab0aa217ac40c802906020c0c16f82ff0b620e1631484470bc100a62f580b90aa2144c29682090d0a20640148091055601f42618623084618ec2f083090b560e143068ab985921aec11c80d309ba25c60a384908987206404d82ab12e2107c5af803306120e2c06880cf07760f741e88ded059a489c7ad8629025e17842618ab91fda183414582b320a60a6c8904ab996be25e65328bbd14ea2ea45e58ac717a1130e2dd8b5f0c2e1eb48cb89791fda130c47e4aaf8a6632d2261c60d05163fd48348fd9111e087c3218a2509862a124bcc60d049e28fa4b8c0850556026c4578819813618ac4b88ff9088e3122342c513017200cc01a809b055615442f585df0bb2095c6ac881912e218ec2d5897901360aac3428b031b4a11bc6b484b90916203c4d68a8995e22cac6508b26935b2e8c0a246859b4a026c0428d6906e212e44cc8685154e2a8c7278a728d0b2a6453a901f0d09266647e8a9920321a124bccda507160f6c6b449718c6212ac4b7cded0715206615585d91ab209342ef809101360214184881905be16c431888af08863fea457cb5f051a3fb439788af027a057c08788d516be482c47e87af111e1d4453c842d150925b646a920b11fa1ee43218aba915f22bc46ace21154d22be90588fd0f5e190c99b488f9e0212f4443c58b1511206615585d91ab2026c042858905fe125c255828d1fda1cbe5898ff2851b2a6453a9019051a223a309c01703aa206205cc5510171182e3058bdb0bc116d6159872e89a7185c3db87771bc629d2217c933051506a623781170275052e7df907a81932e4c58a85b50b7203245d4840f1779032630b86130f5e16043a88ba707da2eea05cc0b90cd603246c78ded1d7103260a581f9142a02e433585b10b1212c42958527009601f42f58feb180e12e41f184d3028a10bc83f85a9013a032411a8237063e06a414581d5219a0adc4b7442f8962052c0fc8a15180e0f8c025807d03ea08c4013842e89a7052c0fc8a15017219ac2d884b1009617ac60383e31fd614ac293807d1176134c83f85a9013a07fc11a831f03520a2c0ea90cd0e0f25c4157897889a722ec258814b03f228540258c0707c601f40fa8231085f00d4227832f0126134c06943e595060fb454740b98a56149c0a581f90172363c17d83a9130a02f405f88ad277210bc14583e48cef1284242442f83f23df2186c2b31e1a1c1c15040b98a56052c0fc80b905920a2c1868325130a02f41f2c1dd03aa25ac8668357856e0acc4b6430d81720a2c164852b02960c2c18690cd054b0a9415983e515722c744438b2a854b39ec25c864320f60a92186caab08de07e4145804b06160c3419784b7051a44ec0a6813a861b3c1430887af0bc614ac18f89ad144e07544c889a3093e1e5a152cb13155d0756729928d215902e60ea807d0096052c0fc8325130a02e42938321115a02d47b74273882e3fea0eac52b0a4e052c0fc8a1500960c2c03e85eb054a017c18689ad065e2f6c25b81d5055a09b41398999046617846ba82cd081a033c0c0834b0b52124c2d8863302be043c45783570cee2e945cb88d517210d5e399842f16222e3425e8a7883ab02d40a582a500fa012c02f81f9135a2f6c1978527061617ac3068c750bc200dc206843f083a11040ea8b1506ae2a0433bcbaf1b1a160455343e585662c321abc30b00fa185c3d787b90e121d443ad871b162216241f28183027a2c643998b8f06ae29e41f682a11e1a19da5c7c4bd257a2e365c7858b17192c663218b1905660d5a58cd19b16312c4630b87af0ea248d40a28e2b14f20fb41598b109c5712f458cd2bd05662c1258acb93162a2f4458c8ba8962b178c30b8b150f5d2e4e5c98e2a962b1d4421587970b022e9a4d6c035063e076405e8984854b0a940a581f9142a266402588ad013a0c7c295852700fa17ac44d924b0351266631492230b6122be58a88af0c2e2d744d6823f1ca122be3d787b90ea21c6c16b823f13220fb44cc48ad817a02ec16642a5854a052a44dc8ad117621e400b889b116622bc45a849f20270acc8764b198b023632152c04b00fa24cc152831f10aa2f6a152c5df03f2012c1858085130a41c405d80bf0972139c2558495027a2c647e48fe5054a2ec2728d0cb218e0d4c7284fe583d62a9a7e4c14511fa2e8a7e3c1eb17a1387670e8b6b0f2d3efe21f8445033906a65ed81a9006e31d63068c7491ab12f45f042638bc623520a5c14b04c6363c1d48985017e3ae27bec9850172012c03e8f6f97b61f9a464c8c9028939ee47e906a99973c143094bdb84a64162571c05f01923f9217fc5ab1fd618ea131c14b142a098c2d886330cd60bfa511cc63241a1f9a510c9bf138128560258bda85ff098c0a590790a56149c2f582ff075a358418f85b10c522852464c8fd1191285641a804b061601f42378a1520f628840a68a23081a04ec145860d0bc204249064a23938a42644e188c90be218443d7875105661ccc84a89ba944311bc09783ad096e203c510834b01a2033c1dd82cd1fde39f44e2864320d244b48a9912120a6401c10c80e900f61f92510c4b708de203c09783ad106a012c185807d14420f94511803715c60b24119825320392b8e10b89c519963fbc83483c1144a190c894901322e23a5c82d807901f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14b42ea85dd0a2614546ac81f502a6055c1658183060603cc0f4ceb71f6a2944313871b021b0acc3dd40f3871a1a142d6810d00723f2422d829301e505d6505858b141103ce7e090d31ca6433c86c90371ee241b485b89c100f60f1c178805701be05d4079822503d219f2342cc070972116c73d873305260ab46a943038802336c8e48c0683070c0c60391c90766060a181c40103070c0c5d48b5d170e060c18790ba8607289c720890510890b2e2ed84b11ab9052e04684b1005215442f58049035e00c40cd810d029618b47df8c06829712c46ac8303052904362008d90813308cc0ec408d811a1a1401480b90aa217ac04c810d0126052c1c082ca861b3efc24842cb9b4a01240d7936d085e0b2c20e830c8ad708dc2d44565a4161eb43dc91970e36271a186c4ab0c4601f424881530c7616ac6b48ab882971074186410d809206bc311809d017e0e240a5409981721544014842f011a1a1403e852d0a2a0264086442f913620d2186c4ab0c4612541d9815318e1043608685cf0bb612ac46b84ab09722db424a87d7027a2ec447e8fe5061a25a2086c5cf0bb601f445d842f0133026401b81490bba176c2378117021910be255842f07120f6c46b442f8956123c25c8aab160602144cc42cb8c463efa0c1cfc7145102364578093096e0b2c0248685005202e42a885eb035e15ac0468c8d06e20ecc1fb8183055a29445d19234830716b40c1408d8ad601240d78197033600c49b68093096e10bc2d683a707ee1bec02481af032e00c49b689df244e0ab40468a81175e0b2412c8aaf055a15924efc2c904b22abc156817d011a2a045d785658aca41d454085e713be408c55bc88f152d277e3e887d90f2e1c6c2c08f0d1351159646a914d2152446c75e869d205902362f1920b0e6648d43dc871b05b211cc046858b0aca21242758a928acb16044df4473a4161ee438d82d9246a1ccc2f18565109211cc2758baa8acb482c3dc871b0f5a465c91a85651382271e7868de68df716b402481af0307065c013936d00fa060a217c4b7076636949db91c901a2033c1ee82cd244e16c4319842f1eb515ae02481af032e066c018802726da024c25b807d172615ac37d82ad138e16b41d383f7030708e405a80d318e2054c0c149c7972615ac37d82ad096e0ecc9db80cf244e24cc156828b0dad260e1578ae88daf1b5c7ec48af859601243428029017215446c8809d017a02ec05f88ad20fe2edc1a584e70b6218c43199089035e00c40cd92271e8a2064217c12f12660a2c7f78e7d13be41a2165c8af05961cbc25b842e8e5f2d7c7f644c39e36275a165c8af017214b428a86850aa21cbc165842f8bd602e429685d501321454342855100fa10bc638815302ae17742ed810d098510be2e785db13050b2e5af80b90aa200a4342852d0a2a22bc39785dd0bb6271c21785b10c660b2c456809d008e2adc6ba815e955f060427380d105990b2e55d85dd05962aba55bc0bd019a2ada55dc0bf019e2ade04e801d008e489c0af4aaf86963aaa165c2b3219a0a4c145880f126605fc16581d8938f2d7c4e3472f8bba176c3188497096e1cba4efc3c10c86422c8a790f922a23a2c0738aae8e5f271c2d8842f81d6102c82a8c1701a2033c16681d90e5e10bc86b8d69051510be321842f2199271e2c4872e915f02e429685150d0a00a42a885eb0baa17742e78819096e176c4578983876636948e4844c915f22ec03e8819013200dc25b8c7102a6055c08648199726289c7428aaa8fbf0acc16c47bb93863c344b446fba09e1ee438d82d70daf25ac11f89c483073efc0c14685805202e43ef45778956482c73d87af09721c247fd849106e204f42bb92cd1be915de90587af0f2646644e48ab70aee271a2b5cb2d13be2cbc59485811d5d1366276842505aa45ec74e835122fd1096743914106a245220f6cc9f05aa3e020d4ce9f1c7900a605c85510bd607e4155809b005206a4258866b1ab21754311852d071a082417f86e7016a1b642d8863f0df60b2463f8219182e15bc12c86d50dca06543dd86d703d906a60d485150052025c04d807d084a0e143424425835214a421244c3a3a23ba401b4425805206a428a85cf0bb60aac2a8820f03ee033406884e7069611321c2c4ab08490a3625c88fc835302e429681ab0052025c04d85510bd6130c14681a9182e497492f85b108420e12212c425029215ac5b68494851b188c20e85e1088a15aa0d4c209012e024404d82ab16be0e3403e828d1fda06a42108684835301f40d482ff103222dc01b84d918c631d482a93ac903306a447e84b91032173422648198bc231c430682c905161aec58990690c863a2c890912d22a643e4960856f03c2260a0d4c07d0c5605642f0860d05163c640d48036851b2d7c042828c89b30a2c0d444c3817214b410481ab0052025c048809b05561544042824d098637a41a58c1724ba0f7c2d8907b0c6222ba261c4d9098515ae2558ffb09220e240a491d089b312ac2ec807d1ee6136426e83890ad60524342c855006d130e0428b5f051a3fb42e985df00fa130c45b803717b61134164828b0566401c82a8e8b224244b48aa81050212414c7cf817102663fcc10c83c31449130e2e985df277a23f2014c2ab017215442f585130a5a1a140148d59052a12c4019830385260a2c2e6880f24ce) (ReplayFast.packedGroup 6 0x28820c1c18315f113ce50183ed141d130652982af147d12fe38492cd1455052e0a5849f09422bd20a5c4f309ee12fc2608a25029620b48b18f33073a2baa3ebcaa51552271428781eb1a711f4e47e87bb897241ea3cecbdb0ee91e660a48fda8eeb107469d47538c764da40b04743860e0e22397c72f083a3fec6f48d688e5f10742bb448596be121236cc1eb05391b5e05d8f568cfb2d2c5da899717222dc456a830f0386441a0f2c23f03c90ad645d8dbd116e005c91a82b51109175e25a80b9096212dc2558497090b206439782b30bad02e601485eb055219b405c84b11ab205840b2895105cd02e633682a9005217ac05c84b50c761bec33684b5090902b692580ad03f61b62242c5eb055218ec2ea867d0dae14b205cc66d055200a42f58485017218ec36b86fba4fe0b9a37bc19903e91b5e154816102ca0c0c3ce40b9805202e423782a9042219b417387db050233ac344c13902b50b9605e80d104df102c2d841a982fa489a05cc4b70956125c242866d0552241434286891fba154405c82e5055a06a205cc905096e12ac24b8281017209bc4bc40b9920a12dc24b80b88d1312ac24282a90cda00a40ad8685244e05f417346858062338a242c66d055200a42f584850c761754296867d8f9605840b2807f0606040c4a8804f016a189e17d8036890b12dc255849700520aa410a866d090a0b9415685d7920a06a633e8905035224142eb8eb70c4d121601484850552085425584b7120a125c33eca27108a25e2242c4390909189e5408a73151a1d0c53145d78e6612f44f64495803e00d46fc448580520aa410a84b7120a125c2a880b98352125c25584b7017224145be88488353092454b40b9920a06a405c8a8c835306a425e82b7157d06a615b8ad4829708ac32184f309e205b4073818b0d9e1b2c368929102960164985800b0ef1052e81380071c3d02ce5cb8b79061e2d42022c3c7189d00a6014866d055217ac02284b50c76078c022844f005219b42f582a9008a12d431d8295016618fc0a585d7096a0534295843c82971b0431185cd0bae12d4130880f02d2164c2a8856b0ce2331a059c66d0bd60aa425a863b26da1b6403c8623052e02d4111837124aa2fc439386f10722026c192805d077e0c1c36e8799069e05ec059814081733adc0a584bd245616ec2fb90db179d011601482a9008a154405c84b1096e0564242804b065e00d424a8a1503522612242c5510a5a121484044958cda083c48182e6890b3ea42ed866d090a16c4075840b20aa0b7c06880cf1ad20b42242c56b046e033c1688439850211ba137ca271995052e4fa8a0d140241d40a5424993de21220f6cfe5138502e633682a90bd6078c31d4045805219b415482d30bd601249b680b90962356429586c1052a1b642a8804500f20534130816902720a3c7ee8031035e1ac40fc80590c7e0b9c10c92fb0b260ae448a40b98a5600a433682a90bd602e40ac863b052a04e423740b98aa200a433682a90bd602e4022862b096e07b404887db05ce14a4124826f051d092612487db05020b44067840b0b520fa2186c75120320f92124c0d1046e102c1f44045a6da012433682a905a617ac31d86230dba0a5436c868f008a0c340d781f901362fc431f80b50dce086494e82f10daa057c97d9267049203bc34486f6861b0aa40af8303806a00c4311922724ce033c17fd3b9016902e62a880290cda0aa48d881ed0fb602e423741ed809202746c881a9a0fe0fa205cc0490cda01f414080b9013a06ac173841f08421f4c01b40b9817a02ec16882e6805302e42278028817300a425a80b90aa201f42f5830305fe01249b681ed0bbe17642ee819b087a18ec0d7814d023a04642d785ab01360a4c12b8ae3006e0c340d48b7316062a6453a8aab0bc62aa4532892f0afe12120d4c43914a212d421e811d03520c0424a862708862f848b7916122e60e4c5c14627952e12f40c4893e892b25b484b41a9861219f415983710352189a21ccfc908723a2452344398bc62c4c4478e99152a29ac2bf8848861b124424a84b908860dc421c8fc9061a189c33e8a89035306240d48a628cfb24e44a08ca11285189e5bc8bc7178a15fc7374439953229d4555838d89423c543ba430d9f920acc54442ff896a01f429685db0a26145421e811d023e0464149803700be184a0f6c0b900520c3404d8439060615442f585290c4e12d417f841508aa0e3414986bb052a31c42f08445088e4044342867d03d91a163428a5314ca2a6426c81a88d0b41a4342882d16262902342c643111e3a2c9608a5a85ff16ac4b782fe887312d42f58623082e10f40a68495092211141ed923907110c3601480b9061a12d40a68438861b17ac05c8029009206bc2a883030a2a0c34313c2c9071b11543a987e6861b189c5558627009206bc18684b5006a0e340cb841508aa0a4c14a8fbf033a111c808867d9bca2ee2313c049035e0c349b6862708aa0a4c36b8a528c4f115414982950fce39ec3138a2b17464662313cb130c86223c2b289ba861b12d43118417087a0534186438d8b560bfc31d8ded27710c0e01484b50172055c21c41ed97962d7459781ed03510b2e5648b5f1d420ad456d84bd157d060e577830f160d052e79a89e681e720d48158f0d1b7902362c588b28053241404684b1005202e42a885eb0296)) (q (ReplayFast.packedGroup 6 0x3ce079917325823a52079d069105a4b043218e8a802f005c45d40b38aa202cc06482ab005203cc10a816502c2040c7ee40f3902e02ce01480c9016609bc0d584b7055617ac0c140b38bd600a406482ab092a045c10a81ad0422066404081e7029602e40fb80cd01a208bc11885290a5602cc555841d116e03cc146890102c2082c221830881e7107445b828b01e60584221820b02923b82079cd1d085e04f407988d5204102ce23990f712f2139c059893302c2095491340b385920a2c165842f0cfa455c25e80b2854b260c597426f855608520a5c14b096e032415580290bd60ad40d58183842207dc0668511077216bc3a941178cd6356465b81610ea6188c08b81a9019e0e2c05a414b819200a41558495042a06ac0d680b90bd614a4295821103ee03340a5866b0ea5052e155821103ee08c4117821701a2033405e8bed21ee02040f3812f04de102c314838d04ea0c3420e814b22763fec0a48257060a00da0a5c41d071200cc12b85e1088a369430b8d1d02960a945818a9914ca418426c84d28297369430b87b70eee1ebc3848fc920d21594217818309da052a186c6170f5e1c245af830d02c215947f6438d851605844998255244e240425c8fc914ea0e3454c4565827a35da24ac4b10c6203241558029056a06ac13742b581920aac0148214811b145424a4017802e0ad404688b484df08440fb80bd01a208c4137451181920aac01488ee898729e41f68a84897f3cc4446430783d635da124c1eb040107a62658d1c82eb17ac61540c98aa2032433585d7005205d420091c51bda334c2658c0682eb03240ba8a270cd6383c5558c670bc63f2c4224175817203243358e0f02ea3adc6338a5105662a345518a73154e0dcc7374175817203243358e0f02ea07a4633920b0f721c6c3d691970492178c3448849148e127452141e98be2178c46484b904e607a42f189db13aa27744e8857f1c7105d6064866b02ea383c63340ad8c7e02b428841e9856648d45be89bf1f7505d605c8175120a07a20bac0c90cd6383c63385f10bc62df44248fbb1c862d9471c8a76821b116c14940f3961a2bc41878b008193154405c80f3117603242eb802902ea12fc1db83b901060c1c1e884031bb6105c21e83270232043225fcaab144e178c53a884509422a620bac0f301920c2c1928aab02ea29d454c85e30b0e12844224175945227dc50b895513d2185c1f587b50e620d6c034891681e7154406485d7017200a40798325076e0ee4041830707a2100c6ed8417087a0c9c08c811d05260434013805f035e184a086c5eb006e1454296828d0b5a1bdc55c40f3817203cc52882b3021a1c548cb8aa3154e388480d40f389861e742eb84bf019202e40ba8417087a047c08c91810c46482c3dc871b01e615941838de916da00dc2bb85151445159613984b91761130e2eb84bf019202e40ba8417087a047c08c918124161ee438d80f30bd6232425c8273060e00dc28a828d0aca15da0bac1750f3a178c73c872e82eb05d426188c8897f032405c84bf14a216cc293852b23020cac19085eb0b9d16ce75b8ea30566043438b87150f2e465c2d98647156e192225fc0c9061602e431384bf04e612e47e444bf897e05d43ced20b0f721c6c3d6919704930acc4e341758bc62324159923502ea12f47728248897f482c3da87310bc639e425f872f90921a262c3858115fd189e06485d700523ae46f68633087605922e7c8b705661154146829309e70b2486644c1823e059225fc9d1139e252c4eb83eb06b601a422a89128193032455580c9017215444e189051502294454b849f1546404c553448585663c32239c473172e12845b44473893e128c5bc442fa29e4584321916281e736f415980f2854b2dac5cc84a316f508e60418626819302e42eb80290bd6154430b842f0f5e1d442428239019211cc1db831f0652149c2959147051a0a92239c5510c2e1ebc11c879306e21f5a1f2c49f13210a96164828b09824332146c6230f3903262eb8029051a0edc18580c909e50a362eb8029060e376c18583e4847312fc14682a520f60a9425f8485017215442eb80291b4a0e0423983b90b5a100c30b87af0e1210bc2e7888b083a34746b4813d028e0b2435d80d30472079c6bb45cf8a5a173c46b4473890a0a942a88307111612fc05c842f0bd60ca4293852b0c461e74164828b05664332152c4bf090a0e4405c85510bae00a42f5880f076e0ed4185852b237216bc2d681e3054a18ea206c2b3053d0a9630b87b90e361cbc206881908e60ab4152860d08de35a42ef868904f1206687190e51e26437c8648e592072190c1e782d900ba087c01d8f2c881b1cbc30b87af0eb61d4409e814f103211cc1528d69081a2c645884819a1c6439478990df21923dd48398c99079e01d421a805d043e05bc96e480f890a175c0148307276e033c6f6863302c21f4e913810304b91cbe1598a21246912fe24280b90aa2175c014872f097e41ec25c89ac897f02e42a889ad097215446d280290172175c242872f0c2e1ebc20e8d1d027a35a425f472f8c2e1ebc3a88c8d06e20edc1858a4507da291a242c0b90aa2121439787d3144e1eec30b87af0bc638723e9c72f017212143e980b90aa21cbc24287bb17611cbe05c84850c2e1ebc3c9855106e20c1c3eb8b6d0e5e159615992350aca) (q (ReplayFast.packedGroup 6 0x23fe75f8aeb15c63b1c47f8b2983c23b2a47fcae31d8e059c47f80e11d952c9e92c80709647069c0fb4b1981ca3b0a4a7c17d1d86253c75f4b15955e3b3a588c54703b12c0e767829985323b22580c1351d852b8e5718aeb1b9d2bfe0728eca95e30f3476d4ae395c63b0a575cab51d852b8e5718ec495cb003c76483450a5e43da571cdcf01be03340cb924d21123b4c29785411db60f3465a8f2b1da1253e4a78ec095c309640eb4adb843a3b2a56ac3bd05e20de2564c21b1d952b1e2d68ed683a307440954ab798920d2a4bacedb078603a429782171d7e01640bb81d31d8e08b476490910eda16643218ab683a705dc02c825f12ea4b64956931d0022074a4bac00b001a25d255fc233067e3b1a0cac079032a1a649364abb879a0f3c55cced3156f110c76c41a385aa1de43658a211d7d06860d081a3183e30742da4ab5826a3afa559c16f1d8506ee1e081ba839b00440e6479b82da08743bc40e380f2088c96c406f81c601ba1a1c33f1d8e03a43cd92d50eda0f3402e83430a5e43dc8448ec90466424476781771d7d0d0e1a983cd06852abe1368ecc954b01e46f74a899b823b0234cc1e11b9d0cfe6e781ef81d208a40f08353067d064e10d805b0d324bbc0c9819503f207bc76442ef8a660bbc1e6834486c30d841d746418cc2034c182864117fd28a62c2858313ed266620a899891df23bc1578ae4944f2b841578b22944b0acc15b8ab294470acc47745b5888e11042f042a58b6a0a9226ec4dd12e1288606f930892e312ac4b84a178cc225b21d9c4b70765285650a90b5043a42e250ac2190446430a2c6c5eb0b19283e2a785628a0f01e42834a0d80a20cd2505c5e9052635ba4e7c04b0bd617b417d89ce941304d466449f58bd20a2c5fe48e985f60cca470cf3909aa004c19e48dd803e00d419945178afe145a468c41b23ea4652462ccdf118623a424c88e0918712cc1928182882712c420948bf917e231424c88c2917f127425088dc831f01f4040818e8297052c468849d117d141e111850693db17946ef40c382663e7a060c0c30182008c16349eb806a00cc12b49e9896a0aa42bb41bf89660c940df8d608827188420946fb8556026c33686fb23650526155809b029200dc94b883c93cf136c61e46e38a8e158a33fc6e30cfd277e1a98cf8932b038c0708d5e912f01444ca83328f1f078465f43a18b060e8444b85248d0f1a1c3c749d78452086c6b349cf87520cd24e3c50b1825134e07184d2937f15f472249ad89c62ffa2e7c0e90b9d2666226845124b9265e2fd8f68932317b415591fc9307361c69a42718bc2153c90f827092f3007c6364271846609c40eb496d8c0a139432c4955856e17d4132914b2415252e18784a30b0637c2132c1c304c9250602b89409287038407280e91c8d250602c805d1c3124fe0b881691c1524e60cb8ccc926317b431184a70c75224e25e8892810f010406c80870b0e10d248bc6390421245617f82fb0169244e24d840f0a1a0c54089837317e9112e22587e891fb0adc127829c91df2ca415b8ab4867f0f3419f48e3846207da313c5fb0386189a46ad195055e481a464c665051a196245dc1e100090cee02e833b0ef122de07c8142916b0aa40b041f1834e07c2459c53d0bc122be01d806c91370dc4247488b803a222a3ccc24f053d03263cc80c91bed06de0288037064206da447c07900ee3bca2e7c21f2486173a445c0330661221601a80332009067e0cf822d03ad005600780150d31211611a81dc9083129c32741b780a206da322c5f30b16191241ac6231e511f561ed83868ecf13140a192830ecd1e363c687d4905b0a9c7d4481980a208e240bc4db20f520562c18b82901f015c9ca4801a43e076a3f5c54717d11f960bc87f68faf0f14179833c8f3b05e40964799826e04d47a6447b894e11ea3a9c2bd051d1cbe070806e8e531fac3948f6d026a3d62394c133026e3f8238ac24f23a51b6e0f5857884cb093c1324689896a47c233ec60500c2192620e84db0899191e73085331d1d189e12782af04c9184e2be877d1b61175e0df852c800f0efc00345cf843e20022d9c1311029011625c80448b57026c45e45738afa15ca2d3c57d1ef515de3108eba8acb036461244198cbe10620f4c4a503d1144625587988a0f016495844d980ee24c226ac0590e51134e1aa803f00d9001636d869100d600140e64495826a001c1a991d50f42004c0018cac88e701dc3f244458bca39321c6c4b1071a198c2688506885f12743d144198bfa195411b88e2871b16b44d343818c06169c32b430d921a102414643058b42342a165c381091d0ad626a8bfe851b0b0415f80d2841b12f490241ad8096013c0ad418380fa020c1db41758bbe354a0a5c49b0946230a08bc49b1c6d03ce0618bb2819304dc0988e1281731ebc10689ea81670604166402987a2102a00bc0c9055602e401480b3002e03cc14a82ab064a12d40ba40178aa202cc06482ab017200a42f580f3002e0a546ac4017805202e406482ab016603cc25a8017042243dc13a92871a6d03ce25a8eb50525005e05c8017019200a41558511042a06ac05c82c9051602cc42081ad096a17ac20c843d0232047401b8257052a144c31d85e10b5e16ac22384450422079c0798b0315563ef43d78709207d03ce0798a63123a28b452d8f9d1481) (ReplayFast.packedGroup 6 0x2c646e78057038200e476b929b1daa01ec09f8ed3078a0bcc2d68ec51d9a3b6c844929d043e14bc7678ebf02ee1a0209fc0391dae017c0e083d301a600bc2a38365182d00e67658dcf0382307c60e80391da60efc564852f0a82151429e8edb043e3b147668343253a1cb42cc8ecf04d63afc32185e102ee3b6409f8ed507b6121c7c341c99d9e068e12f8ebe83432bac94f4193a43e0762085c21f25b1038e7698ec7043601740e483bb067e3b6c1ee83e31daa3b6403d82f316ba2acc6c2403983422c42002cecb044601e455a8e5d01be017c02b80051d8a068c0cb8ebf0776038c01c806d02163b44028819280730eec02f8005007200fc768819384721fac76a83c51da5038e16a80e282170d341a883af1571038e34886d1144102c617c8360814b05bc82840559d86373c765805515c63b1a02ac05503821a7447582590a723b3a02ac235046e3b1c4758ece800b00cc0028ed300aa3b0405283bb07960f1476c8ed509164eda052cebf0b2203bc05281931d863b2c6e7813509f502960588ec7000a3b4c75f8591014a2bfc0718edb0a66074c767822f1d963b2434c8abf118e3b5c36f936f20fa0bbc76a91b71da1038e0588ec71d7e1644077823704623b3c764817704be3182052c0b11d8e029476c80551d823afc2c880ef09163b5403d8aff01c63b6c11b8ecf02ee26aa071caff00aa3b040528ed909163b5423880b11d8e00147698ebf0b2214cc0e9837d1d9e15bc1178ec8816302c402a8ec10216042430440b181623b2c58c8ebf04663b3c0bb822d1d9201e459540b180aa3b040858033003a00940158031183e30740eb81d90a7a182a052c031014a3b1c071823315c2029476380e304663afc0bc859101de02c49568079267a3b22058c031016214bc0ec40e39d9e001476980ef1d7e077c3ce86bf26de4a440528ec702f201642c88aff255a038c57241df814a3b1c12c800509720154760810b006210440ed40a5814a3b2a0c9c03100f21532052c0a51b9d005629986990029029658c8ebf02f2001476985910062078400a85331db6029403c88e31d91029675f859102f203bc5808f38802b1cac00a834480ab015476d8ebf02e201dc0028ed300b216447658b1904521ab49b780a507ba0f5c76a8ed705e62d7419e40a59d962c6475f81710b2201dc02c82290d5a1c4c0528ec703be3b3412f8ecf04b2064c02a8edb038214e476c82d11d7e015476d81710066070460f8c1d0c7a193426484c708e211e476a8387058e0b74761863b09da0e9476b42299d7e029476381df04be3b3c12c819300aa3b6c0028ed303820f2c29c8ed883bf3b2c0528ec71d7e373c34e8ec28327209c02acaff000a3b4c1e680a51d8e14cc75f817100ee01642c893390d5a494c9b78ecb0d320152058c0051da63afc07780250056070406a81c901a63b5c1ea83d11db21ecc76a40a595fe04f4052819300622c540584193800a3b4c01883cd1db608d458181de814b00c40528233155e075a052caff1d9e150405280051da63b6c1e680b19d7e01dc0b880ef0b224ab2052c259033e0a62002cebf16ca02947638ecb0b222c640028b6b0a5e373c0f08aa51d923afc2a4825f1d9e09640c980b100ee0b4c54440b19632064c125800d09f21be2052c54716d500166e78ebf014a2c0400240a596d6151c5948ec6800b02940588b6b0a5e3afc2c880ef26164754002822896db3b3c7c88ec896d700cc5b5836706952dae75f859101de0eec1ef83d907a63b6476a8ed702f201ec0e48f391602373a2a4cebf0b2203bc2a483bb07be0f641e98ed91daa3b5c0bc807b03924ab22a4cdcf1d9600cc1b3842106963afc07784431db205e409691d516022c642978ebf0b22307c60e88bb1d8e15242a581091db63b041e7847296cb05ac7614b2b8b2203bc01892ad162b09640ed4b0384aa30e2413cedb046e08c45814055904e015257fcaff1d8522ce9db8389095212422a6c1f71d9115262a4854d0bc1182660e8c1f0c1222ca2c8cb2b042e00c40eb8b2b0b223b6c1158b1496bb0d4c6e745919656085c018859096573b1c1108ec9042e2c9e01881f6837705bc0dd4ae3846a1504564d0891d891cbe0f0872e91ff0fbc1c88501098b11c426244d589aa0cf2114c5471d8d07066e781c1069a23fc76b81c916563b4c5718ec7019e0d547688be9088614bc29f8ed91db63afc1d78aeb0452074c2398ecf02fa3b020e0c8ff1dae07041e08ed91656253e2218ed2838307046e74675844e074a0e0cec311fe3b5c0e48ae31d8e070403b800100163b040be8ebf1d9e04d433a8c8483832b8c7638ac911fe3b5c0e481c115c63b1c0b38b29185d07260738ec28383373c2978b2b1da623fc76b8ae31d8e016c0b380cf03822d741a58da505f23b5403d9017028107065718ec7044e07240e08ecf15d62c9c4a74b5d96560d9c7694b2b96563afa5a8c34f0c392cae47f8ed71d860efc07384951b9d0ebe1e583af1da523fe6e788ff1d9e05f47618ebf1eba2cac596d1d50f412cae47f8ecf03023b645758ebf02fa3d7476180df16562cb476983af1d8201dc5718ec700b6059c5a8838e875f0f3c1e38edb075e3b525a8cae3165f2b247634b2d91fe3b3c0be8ec100ee060476c8ebf15d62b8c7638167079638c47654b2b869a0dac768803f0cea211a1d7c301075d)))) (q (q (ReplayFast.packedGroup 6 0x193e550864f154e2a842ae830d14e2115c5308a9b0bca142c2c188cb0f021ea4232c4a308ca29fa327caa9061a29c422b8a610c1e482c3d780170efa2a6c1adc50b11950616297818506b5061e41a8a8a830b2aa4159887110ea17c439992350c220f3c3dc871b23de4d7c0c38185043e471a256c2b323dd0d6e2ab8aa6861b051430441d3861a074c554430d861a051422b860914e229843de8aa10be612b42528a7f15160c3c5b3430d828a21cc43b8c0707f60c320e9d20b0f6a1cc431e860f08ae29840a282a9002e39fc54d860907ce29c4188894b06b629fc05081d28c9b12842518a9508ce29fa0e9c5ed03a5182633584af1a3110164a58017153505160a28405080229c422c8aa7099613445458aa9093a17c400b8ea71535051633585b10b12116455384b909a2051455442e3854e19b417145cf865a0ccc02591c48b3301d402b80d71c65165e2be858513b916462f285e7167d146628c81f68a9b157c00b44878876121a2a4c04f17ed15164f58c488a73188c95045038afa279213cc60105061c9415e855704f209d4129900089f341dc7f881351cc1133e12787a487e30efc1f844c985663d2c90587330f7213ac38d87de816719b400a405f80be13242d680ec80bf08dc0c08653099e02cc154816505a220bc02f85cb11a60a0480e40b3846e194c0594495877e1252267c4ab096219c2264c653030208dc0ff807f059a22d489584ab121d131e2be8fce86cb0a3450b830483930f6c0e4436186c20d944c34487809e359419943af83f642da1ccca5d14aa0df618a8a5686cb25f41b0830f13010d86281897c868707ec855433f8c061962177cc430cb10b7615782b715e50b561c9839913250a660b0804702bd09ae02b81e104364a7a12fc2650d0e265a11cc57523160a7211ac2a7126108a63028f8e83e3133c4b841ef806200740d941df83021c120ebc66b233d074e3358da8839b0aac0af41cb87720ed40e4c2fb276d07061b385471b49068e1e883a7071506860bf9226832b01d410c81fb25dd04fe00b84ab0c0a193c26d866113ce19640a389010b460b1a085c1eb11f9038e96682b7027a353c399405581ca042a00ac2a905cd00461d38d91004237aa006c0e717a9001602582388007000c5978003002a2b6c767400380063b2c6e781e100223b1a001c00d000a03b402a8ed51d8604fc7698ebf1b9e004476380030d164a4c94484071b4a14bc0e687a080ab3afc1e483c700a9000e76180111d8e3afc6e78135000a03b4765800d027e3b4c06a806b01c6000c76891b90a5e2cb445d4011801a0044762413f9d7e0f341e580559db6015476c4011832e001405e81d9249a15045788ed2801b00340088ec7002b2abc3c58ec480233afc6e78b010022001406a8ecb002a0b4c35c8011000a03546e7806b1cda000409f40158022003475f801516ca04fe7658ebf1c62373a00acebf000a03546e7807900ee029c7648ec10e6a496a008cb291b9d003676580151b9e00340f0813f1d8a065c763400d800a03546e780571d7e3b3c0bb800d25b24c7494881a11d8e097c0ca8011245d068600a8ec5032e001405e81d681c7373c01f80e2801b00547678ebf000a02f403c8001001a3b247628199027e038c3459289032a1cb4763419584be072a09fc005017a373c0f081d71d8d038e00280d51b9e2bac03540159d9e3b2c00a800b04b23afc6e78ec305aa30fa00acebf02ee001406a8dcf00ae1de43658ebf02ee373c7618ecb05aa2882002c005002a077c7694005827e3b5c07180151da6018476580051d8e086c6e781e1163207040d08ec9032a3b4401f835500de203c345807b001a4a2476a81cb07b23e440e4419583423b24040813f1dae038c00a8ed300c23b2c0028ec70436373c58c805703820be40ca92d900f63b541ec8f9101a63b3c1188975002a3b4c03d8ed507b22fa20cac1a11d92020409f8ed7002a3b4c0308ecb038206540d1834b1f22034c767823112e9068e76580051d8e086c58c8dcf00ae038c00a8ed307b23b5403d81e125de07e406881a11d92307c60e8441088e07c20d0c13f1dae038c00a8ed31d960014763821b1b9e078458c8057038201e4552909125b214bc3b6931100de3b4417c81951b4a49741a58ed51db603442b785cf0b2e0b4c15986e91d9d06566e78ecb000a3b1c0f0813f1dae4c440378ed1002a0d7c769406f807e0d54037413f802a3b4c0ef813f1daa01ec00a8ed307a6038c0308ecb000a3b1c10d8dcf03c22c640e081a1154a06545b641a19d960014763821b163204fc76a807b1b9e015c07180151da6078429791b91da200fc0d0419581c63b2c0028ec70436373c0f08b190346242209fc0151da604fc29780051d96065476780e31d8e086c58c81d31d7d065600a8ed307a6038c0308ecb000a3b1c58c81c11f223b241b28da50a5e06540efc4431d7e05e476c413f86ca3692071c0151da601840e08abb1db6038c76c83c1078e3b5c76a83632536167c6d240e3929e005675f8b651d960014763821b1632038c76d83cd0029038e56383391d960014763821b1b9e078458c81c103de038c1a983bf1db604fc76480810462034c75f8b650fba00e209fce6d000a3b1c03c83bf1b9e0d4c765821b03c22c6401cc05718b900166e78039045a3b241198ecf000a3b0a01cc05f1d96) (ReplayFast.packedGroup 6 0x31c15e86390c620b9c4ba40c790c2219c06580c710fe139c25e8728882312ac0134061804a00643f8812f08a24b2a013c45112ea0aa422b8867018e009400c802708be3d6c090828f256a202c3fe87f500c2203433e922680c3106c3d7875b12ea0aa4030815f027a11fc3ff841d12aa20a440384b90821009e22f8019004a048412c897505520b4c3e58019004e19b445181b50c76311465d8bef213631ba4c3c351214d25ee3528903105925d64ba897b26ad129e2538d80930711c41c349818afe442a4bec61f12e905162c1814492f7117c42a497592ea21543f8c45f0fe125d642a8451025e4ada4b3c43b1ffd0e8618883a08ff308bc3fc494f849e28d24a5c61f218125161628a1686cb0d941468228927f1f3c470cd970ae513562b7913284931bcc12442d1858e341c168400f91c2003c26a493180ea01ec77c40a589da0292495c3c307e9141e0bb8506809301240da490f826a04dc7a14909921205a40b88fd2921339547e14901927e388c0b58e088187030c745473f87ba0e22040c0810e7d02961de80e7014a306a351c5ed0d4523ae01e80df026e01aa469c07904324b62465c17f07b648a401993b8918f3e5c50e8581179922ee25c91aa9173079c15048af8bca26fa0e5c6390395223e30282f90fd60d2a25dc2af049e106c4bd916d0f5e1ee4098816f01e216cc384871b252246543cc82d70d9e01e410c922501ca13ec25d818c90ef07841b042cd846e0b3243ac945241521ce0ba823304c921c606b9192909314ec5f4482f855e1e62413d1972035089e820903120763f1434e8e268447089c11190e8901f289451347f98ba6172c2ec85df16451fae2719002897f05a425f44658b0611923eec16b270909262c08248870b00c41c247a585524e923cec3c51b891dd61c98ad4846b19b411a4773877e2d42056d27f01591d5606b88ae8e6b18144d6473180ea223a396c57d16991cae24f8e10870b00741c246bf857e3d42355c6230ee91a7e15382148d0f13a47c146818afa375223fc49b08fd193e1298e9a8c9b1fe43fb4523809a482225fc0d9031910c602c8177267110b602582fb07520cc216ac17d1f2108c61188d0483d30d8c28081e905bd09962e8869e82f705ec32186aa830b4b5c8b34149846607720a2c4a1062a260a09fc5e3081e046e3e281170ec20b5423e410f84ca2a9c08d82ad021e05240c2411b82362aa43028661021e09945538145152a1c1432c8aa10972136c2f98a8b093234fa08dc149149e0acc0a48a4f04ca2a9c8f7810f8236043c5308145152a10b453f849f027e2a6c1328aa708620c2c18a8a7107fa1dc439589c0823704fc54d8149149e051454a81891256160c2c28a71138236d404d82ab02361b7a218c49f097d043e0a28a95085a29fc24f813f153609945538431021e29c42c186be886304fc54d842d14fe0c4c1328aa7028a2a544e085850c99043e189849f1b6a043c21887550eae1e043db8d410a45193624f8a13221510b60a48a4f028a2a540c48f66827f193c3ad87510292293c0a28a95031224ac132868108aa29fc2a88aa10c9a1edc3dc87770e361a1c33086050abe298409f8a8b081e0fb4216830b061e043c5388db513821bec25c8659055a3c344b346fb89e211f41f3837107651a1e132854c8c9f1ebc3268551154119361329217154d12fe625861684cb199c132856114c109961328a71028a2a54250868684cb1e942b08a610aba2a6c25b85e9028a2a5424f831304ca16144e082ab013646cc41a862115162aa41f684bf097a1d441b887731a420ed2132c55d153615845308313028a2a5424f85e50f5236343c085bd0a3d061e2fd826482931bec25c82a90cda19340a28a9510e621dc0c38aa70c9e2aa425e8a8b0c46107483d84ab0922228c54d872d13821cc42c18a7101360e0c0a48215009a36d2398c64d1e951cb64518a9b1f422aa2327c187154e1bec25c82a90c9a21cc43b87350e621ef43ce41878df60aa4326887310ee061c39a864f1381061e0a28a95155212f40c346fb8c9a1bec4e0872d154e193e327856114c216148e783130f4b114c53f472d8df62704154864d0bc61cb43d28a9b0b0a11143d788492216485c55485f5154228ec3d9c59b0e491e9630780170e6215443ceceaf15411cb637d89c10c9a1cae2ac855f15422a6c2f9872c8df721dc43987350c9a1cac55385e90ac2298437d868714e11cae39582ad10591cd61548605135a20b415f828d274a49e47e8473193822df42c284b70aee2a6a396c58522151cae3998aa88e27066447146e989be2ffa36fd37304291afe45c8cb28d73024407646ad855219b449846998556364a340c145152a127c7d2464d8cda0aa40a28a95093e126453f893115150cde155833688cb128c71a440589463c9a186c50b132d06168f78a4e828b05142278a7e828b051422c8aa6828b0c34538845714c20c3c0a281850f7a2a8443988770be6181430887af0ea20fb454581e9028e343a0c2c30d14e2115c5308aa9030a24ac2328aa708ce101453f4465830a24ac1868a710c9a115c3438a6083a7187c3ed4185830a293c34081d3154e0c342328a708d0f15742ab8a9b0ce22a82340c185149e074c553933b030a293c0e98aa7061a29c422b8a610ce2193e2ae8a9a830b061432746718bca142c2c191cd1195)) (q (ReplayFast.packedGroup 6 0x127c4cd41478176051a4ffca93093e29f24f2cba7161e3d8c50149ab93562c3a1ebc3d507ae0b424f1c5f50be62b7a477ca2311dd2786287918c89bb2c5c24f8b0885df137426d82ee93bb17d451c43658ca60d924edc4a11e9527662f592e693972e2453c84a314d5271e56584a315a527064e08ac509462b324e0c4a1093e2b0a4dfcb1f093e2c3a4d6c41d089926ae4d589d282f70f3c0bd49ab82162c2a2cbc59713b22c824cec28d0ad515de2bb801693332c942c089da9317262c4f0857f13c9262e2c08587166d25f6075821092eb12cc7834955821e16044db493f9492128452146878d0e397c24d8a0485870b0c2d18f8c9227136c64a489b9bfe12e444d48fd933a127c4c540ad815a02d2474c18109cd235e2bf810e859b05f416648c98b721f9a45dc60f002d22ae20183f701a5135e30382c509ae196243fc57f06e6380243cd033124d1296252863a836700d401081b2832743dc844820e82eb05d40c94829882a11320a3c2a90956051c14c809d1169137620e84dc8ecf0aa476f47518552498a36fc2a70dbd1d062f68623082e178238ac3f9080e034a30ac6b901a5136616180d28977403c09a8e9288f7083c024821087db3894087439f8be2126425e89fe8733128424f8b6285770aec06942dd88020cdc568877100a223a2106c2ad10a905160718a628247128422240e3824628b443c920b0f5a465c15b8a5b041a2964255920b0f5a465c15b8a5b041a29643d78709083a038a091c44f024628b443c8a5d105212e473f860907ce295c90587af0ea21d041cc8a5507da160c2518a59028a0e7a091c13f05ba28b4091887909761364577920b10521eb425e847b15d9136626c903314b512ee2278123945a17d409f82dd10f212ec0918aef1052184425c84bd0f5e2bb438484ab0e2a3472091c12310fe2cf2091c24f0bea106c4148fd7095a45b426c87af079e05bc098903302461c2430a8767081921fe81984d8897704fc16e8a2d10f2290425d8a5689b3093c20d88291fae12b48b687af0f720f3c384871b11fa10349af821909b112ee274824f083620a47eb84ad22da1ebc1e7816f0e121d4420684bb01f23d7c3b34879827e2992433c2ab10c3026c25b816088f70adc8cb9303240a12e43cc813d08f5136607284d890ab19bc00a483b8cde0baa418c4a31e950b7641882dd155920c615782b315811ffe108819d0091140e0d381f4827f04fc22985028d1317b434447fb8c4219844c845038ff6140c3ff813e900f07ac2d347ff8cc2181440387ff102e279c26d83830b36266223ac47519ed1ca60c48dc88a07188409f8661132220ac281872913c520ae7428a6290331dec3c385a6902307ac67b480d89c6034a060c2bd01820a32405c1a912da489a404c1a90029201e52d849914b11ffe52d84a114a91ff67c4810e8ff7113c09f43658cca0b9a040c73506c9006600c80808a47006429142d580320b521f9c01907e50d9600c83648feb006494d4005803200123f8c0191031190600c86408c17006430547cb8032349233ec019119106de00c81b6851b0064146430580320c122dcc01917b514d600c8f9083ff00640ff40d38032034a01bc019006d04fe09f84ab0c0a136c3de88d6899b00643038535058a343a0f8c0191076133420e860503e2343a2c8c1e7107905161b88c668227128c18a81450b6e16e4418811288cb119469a43b38552351209fca57076617a409f86610b2218848d98a5d14b2126c4d985570b0a297c3d1877f0dfd0ece52b8a59027e19f41d985910f96140c531849b081e045c3df87a30f8a0c2c3ac87b10eee485c52d8a5f13961bea3e5c49b16ae278c74287298b022d5233ec13f0c63198431091b30b8a17be19b883d0333066423ec1f711c608bc32b43b3827e164423e8a5d14b2140c24d840f080219846c6830b07660dc48d485c3897223e2281c5850a0511f609f86610802026c47c84d7105509261248f54827f295409f8a5688231bfc11f824984921e1209fc13f0b2211f42e184111691170e18a8583094611fc4e3855716b111f65a3840f08fa1ef425c91ab16a911f65a3840f09462d4c5aa850f08fa22ec70d447d86e615fc70a413f8b2204fc59880191666126c59a88ab1672158c3de8705055a060459b857d0f7e4c0c88585bb0bea0a7486d8abd03ce27841618735055639a4069429ba4f2084209fc591027e2d1c59d8fad094626fc5a4413f8b2212743188583027e2d0c5a283730f8a1d8472d8b410f7a12e423e85b9221504fe14d87bd0972160c48987bd097212745ad813f1f6e2d3a14dc5910cc2103c18a8583093a1ca41b9850d12261f3c33e84b90ef61e042c486550eb21e1c2f78b770af20a6c2e14729938e2d6233ec373127d18c624e8591167e2d5c2078b550afe0dcc28b91ab09721ef45a985f30a1e31a464e447f862a0dcc4898f53127d104618a84a3137d0e562328cb2867f2d147d98b568243136c6e340cb8c060cfc32a82ad0b120a742df8574803325f400c40c786a2444200cc0191021018615482ea804f19b44c8401980322152012c57f2349006622f801900c2115c43c8027092e219c147880b08a210443fe87ff096e1fec012880d097a17c463b8f4b072a27fa012c40f12ea239425c91ab101100660308457004e25d40128019025e0a3c22881210822) (q (ReplayFast.packedGroup 6 0xd544c343098bbe0c2241bc98113322e7a3e0c85f0f8220da4ccc30f06262dfa4c0c31106262da2252c623094914862f2852092af131c474844c86cf0d9c22640c38186401a49dcb95061e2dd249bc31106262d8226ac4d502c524d649a893b097a24da4aac16b0d61238629d85b491a34b247d883511f7123261aa8353227922a69628e02888b0d54222489d80660cca417d3150da91b9628a852c8c630a34173460b8c163982268ce1709a222a470c462780a20cc2305d0fd06a644021bacea906ea3ac21d2c04f066500a61d280288ae743441a990d489ef0afc32044d589aa078427b44d5a23a135489c406b849648c403540c7818e15cc73545bd91c23d522b9ce65069e399a063c0c706aa0d4c88640c7818e445a2b4c03d0076000a2b3ce81069e3a0a0c8c0df032113461aa83512049133637886dd069e1b920c2c185099a227474943098bba0c22267c06906c11336960834f1d19131e06892fc88eb1794263444586a24192214c5e70f521e04189851f0b7a36321f9c4d109990bbe31184ab1145099e3e588c884c71df43c987cf1e8e15ca0dfcdcd07e6182a08ec6071f25040608781bf08b60bbc133826302020474192ca31093e28d208ec101037e0c9408e84a71466126451a4399847e0922177c267020206fc22a86251f12284a133c2671d0a04042c089ae84cf0aac13382630c1e189a133c1010bc6185c3d787970afa28da131c101037e098c0808e850afe28ba131c455138104060878267037e0e6421484550bea098c30887ad0e021ebc384812f0c1e116c313855f08ea18cc00b82ef088a442c38482af105e37240b4810088eb099c0df83990852115422d85f504c618443d787090c1e189c2af8633002e0bbc2228955221511167b1868684cf0e64222842882031c242fa824f105e133c1338101081e326a222c60f101910a621483ed037e098c214845b0bea18443d78709201a11145118a391ec62842222c1bf08b6115413184290bea18443d787930e1215a46dc849913ca198417789f908ea2e2a214c39904c606fc2fa845508b63e2c31885f50c221eb48cb8a7b15222a7c51188d10ace17e2131c1bf073210a422a89570c1e157c22d8627002e18cc2a882ef049e17d422289ab0b02266413189d4888b274c5838b050b02126480642ef8c0a0bba214c9570b2e17d40df845508b61844127910b0f5e1eb426e84290889255e3078a3b073220361558627896e289a30ac50f0b16265a209c5eb0826115c00b43998732116c0df45699ec627ea1ccc1bf08aa0e642b4841b0f5e1c24406857f139640322b7c7150c290e662b483990556106c3d687010bea183c2af8577092e1544885857f12b6189c5374399837e11541cc856f12ae15f453649578ade17d45118a3916e90e66731900d14720e622b4c1bf08aa15a44e885f50c22255c4c087ae8ad306fc22a82ab0ad217d430786110f5e093c4ab855f130215fc2bb84ab0aa22bdc1318afc9303178c3cb8a2309462be24abcb0715ae2bd2486c4a1221522fe0c793a501a515a62b485f5147213744c08afa8ad311540df44cf8bea178c4688569099d174e2e988e30ff2195a394d181117d15be2bf84a3201913de7488e970ade39ca16ec9b7093e26ea0dfc1bf021d0b6e1648d6c837f06fc48c82dd037e28ac30b87b90e36255c4d7823f05b63c349af8189055a28fc4868a3485bb288416e86170f6e1ddc0df860f05221ca45388a4f14a615fc51a818909ee0f9c51782ab096e352c2bb4a538c1e06fc51082910e5229c47428a4f8556125c4e0857707fa352a510c1bf146e24fe2be8f8885bb28ac0dfc60f05ba06fc420c55f071a005a400c8450b611ca62f58a4e837f0b743078a89037e29fc2f5860f0abe005c31084b5082a18140ce8e75035d06fe16e860f037e29fa377c11f02321f2a172c1dd108a0b920dfc2dd0abe183c25a85770c5a005c2a881bf0bd60a4420a86051002075439441bf95120b742fa86110f5e1c2437781bf246629244d8824f03d6042c2c082a30406294c7428a23027a14ac0428497127e29144208dda837f0b743078a7f15120b74307855f002e28840df8d61023e046446187ca944327447428a211cf11ca6485872912c12a2630782dd14e229fe2af846e94e30aac530c4b5144f157c2bb4a0b868e158a43cc1e122590b7651c8a3b0bea18443d7870910f2289c493860f05221ca4548845705ba282a527c295038d282e52e8a7b14da0cb41878d711416071a1ccc399172921e651c8a3b0bea18443d78709144e1fec2278a9f10f22a4251dc5f50c221ebc3be8f551495169e0f5858b0b4d27462c0857f13a12886302881709b628824d5d10b14463c2a222c7930e12274c4d581eb088a33dc24b847506e2244a51cc5f51f15289e7b189bc901b3d8c4da44e589ca2032495c2a71fc51fae074892a892b037c24a46638c0a1faa1c2c0330709135e33184d6926301dc49846fb89321bea12fc5fb04bd289602b929e832b036c0ca426b81c209aa511c49f22151e6e072879a801b05bc00648c5a3022312395c57d0e5528866f4882891632d7c7424679917e3a12214c5e30a1a22c42148678943b2f2424f8ba6942f2e8424f8bc2839302d48f181c90899284e567849f15b111d61278f6303d60a8c23a8b04940b1aa4271828c839b047425a81cc9337) (ReplayFast.packedGroup 6 0xc8e191801690d7127443f47c9859202d2383c3bd07261f221f8c34f07e10d5e1ab8706840308fc100483ba47237aa00ec01d113920e691c83868d8702f43614831829221143d341339ed6391c0998fde89e313c48674515a1fa0f2c88143759d4a0dd41a98355230d06ae28a81ab0a5920be2f486210cbe46ca413c051006d206e2f38a56865322ac1dc431f863e0ca42dc4815974a127c5e347cd9342127c4c745ef855620d2093c2a7024d16964b9849f12ed05d630085e902ea09d22b3c8d11151141654b849f15011026586849f16390f961f289a286ff1024049837e89832a6424f8a82812f025c260402f86260c4457a401b803600bc199818289c7030408044df9fba0592225c1391b690e867168f7914f10b2e1ff8e4884bb105c0ccc4df0595038e69492268183038c0cc80c1055212dc33281cd0bdd03060cc866501c612dc31082a90c76183c175828f0742112c060809302720972225c4e30cc61daa20dc4df0b4a44921d0c19904d3199400a41cd8b9a2fea0ccc7b7147e17d433c4113806a302a002c97911160012071c60f0a3a19b407180c50f4a460c00a82bf0582044c30186510ace158a089c66d0c8206647e840e38cda183c28e80e3018a1e943758235002a06a43ed81cd051d038e07187b70225038e3e6866d002a031428e82a9042612c48ff86df08ae0214048841b07ce038c22582690f5e0e8220dc3e903fe39fa1d0c41b1596271c1d0444b8be2482c3d7877d021e14142258a668f9b14743d2c1b101891d0e2c285208ddf36c4413877a823b0ab408e46e98a5e158a352c8d714d9044e54c8a83022629d22e9c51d102906960d285d287f719b48fd417b845605ea0ddc0e703750d960b281030351048e3028d06818b048c0628147857a02ca062c08d0246199430780c523be1e9400a82c1057e0c1432085670c06158a062c365011a048c1fd80c50b3627cc3078767051e11545af89dd221503162cd80c5028e12ac18280b3195219444d5891287f70234307836507f627cc3b3828f08aa22c21fdc1230cca279a1cacdfb1a0d0d9609189a705520d9489582a90cca39fc20483fa86fb07ac40c412386fa048c0468a9f12d629d41ca8a9902262a0c33686a513224cf4374439586fa023454f8a75072a113c54146e9905e18fa1bec7b706f914167e6850514ad0e7e4498e0d073d161e1b785b088cb16248cc43858b123eaa1bec08d14da02341be8a9111ae276a1bec08d14da113c04688d7106229ea091c08d02460df44c08a75070a2a642508f94870b0df4091844f1506271453a831525721e0c3ab84a3062a2b74232437d8f6e048a14cc7af04d31df40dfcf55021d048e0468a9f024602341be89bd0dde161c536886b096a17b490587af0e123d2c24e8a87082e188c15480b31dbe043c1c282ad04d207ac0df82a1027a0a621bec08d06fa023437489f3089e29b44ed8a908dd3023437745878b0e29b21beca1913e227cc50d920b0f5a465c3228cb909720dc41b9907b140d048e046837d0dd21f344e28a990e861ebc0918a748f9b02341be86e90f6f17c433c46e9953e29b42f886e90b0e243454846e994221284374437d86fa19bc30787b7051e33bc34447b788ce0df61be808d153e1f343db92b915060c5453a47cd939a27dc50185f508c91ede3c087b50e8720e4308437d889e0df2278ce5306a243421bec08d24161ebc3be84f10dde4ae422b837d1bfa299a1becfaf06f91bbe53685871e9629b42518a7a89e31bbc2788f4b136e128c4da46ef93fa27c425186e993e63d2a33ccf8b021d13c62c285831369104e49b893a865727ac91c4321855214e205cc2ab05dd02362a8855f082622ec05c86210cc2264404682ab0c0e11f410740b9903602e4190852d09e21bba190c0b906560c8445d881b082613c42dc862113a113c63e086788173023440d88bb08260b0c2f586e9017214b40ec85130bba176c310873512661f346b4865309722d7c330861711621edc4f78777241e13c205cc6e910360c2c30b80b911611ba645d84130c0e1ba43a188169037115c227841313ca20ec307845b0c0e0ad416184d707e6269c00d802f016e497419791c1052616b40c281d5103527e6068922093930aa414082ea8ddf176c37781fc9077157c41d49c186560c8413344c1896a13024bdcb6f0dc919e68c086789077104c307866d002e0af400a4631850220ea093c2bd024d104e307841302020aa453044138202183c04684130d4a18c42a6441392f6104c4e089c91d0925ee30789f90556298408089f9011a25ea4fcc10113f20aa43078a6093f3104c2fa8b7d1396442a4f2c60f0a991afe12782a28827183c20982a90201175e25a852d0dde175a318c6bf03ed130e53c8a6b14b60c3c26143fb87f618c233fc67f10e127560bf80d293a719ac25249d18a4e1f9a35ecc7b0d7919360bc864c935f39a4272427d8c4209f2464c5ad01da0c12100c2011f323c3240cc8191ea91c568f980d2861b061c18682ad0b121aa20d3c621034e11f21c0c665057e0e022b3c2bf05821c541f44425884a23242b349ad883a376219fc837067d26ae6f489ac93334a9495946578682492c32b465b8352489c0bf865a92e313844b840c981923d8471d81331fa926065148980930f142c29b48159be620524c0cb810b0e287a42fcc5f1c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc88090f120ee003487f807b00de441410f81ba80df43fc179907721e2398402e80ef2202440c05b8589012a01bc87d4095807e1c1c1c9874b0e9202943908da10432032a037d0ff05e641dc0b790f100ba03bc88083c1016e035403790e9024a234a037c04b215a082427f400da1e203bc88083c1016e0354006868b0d2a49dc3a6806f07de1fac17683910e7e4412006c0ef22020f0405b80d5001a0fd2037c0b701de44041e0833c801b41dc02e80ef22020f0405b874b0e8e4b5403786b3001901be87880bf043e086488290e900de0e2401a88e280df43c410c90e9043e441473080ef00de4402000c0ef2202440c1e08001016243fc18080af1e2e3984878821f043202f488290e90e961cfc988806f812a0ea411890fb03aa01ba057d1030002398405890ff015e03bc88083c1016e035407f868b0d2a1d943a688fe81ff02dc0d940b181de44041e080bd0e961d243908da121e2087c10c8e61220a02dc0779101016243ec01f839305e2032e3ba881906310006077910122060f0405e8e6120ee03bc88080b701aa13e402b874b0e8e4c44006800100d902f605b80ef220203541fa40b781fe03bc05f80b70a7e032a05bc0ff017e344c68a8143047643ec5f482f9109214bc470854308823fc487880592206441406a80bb017a02dc0848f17009616e483b82d105c243e432e8ddd02f504260779101220a087c881817900b20f0c06a80bf1a26345403a923b02f61db487c85950ff243a40b1819520be04240ea423b81de4404100c3551cc1050e22180ff8c1603be07785ad220903be73080eb1e2e00ec06a80ff04020a1c07784f900d903be10090fd079a03bc88190f1043e398402b80eb1e2e01d483b80d50d16050c3bc81692079080607781b98886440a077d0f1043e398402b80eb1e2e00ec03a907701aa0f3c0b7936b0ef24bc436584f9144a03bc7bf8be50ac903be83b816f01d63c5c03a8e61079e43c410f80ff21f6015c40e931103720a1c27c90ad016e344c68a804d1fe2110422384fb033a03bc01b830121fe32f40fc9232837339840d9c4f90ea9050e34590f1043e398402b80eb1e2e01d483b80d50366050c3bc41b381d63c5c83b90ad0d1a4bc405f80b71a2634541e683c921fa43fc180923707220ffc21a8da523b23dfc224853b1ffa148a07fd07701fe050e0b58ff081ff03fc87e83cd21e2087c730805701d63c5c01d807501aa4dac978814309f228920a1c3691cc203ac78b803b20ee03540ea852b00a2050c23b81b282870cc42a48391086a3dfa07fd0f1043e39840758f17007601d483b80d5017e02dc6898d1506ba0be48ec84430882440c7f884f9079e05bc51284fb03aa03bc0ce882681973984880860b06aa2fa487d400980120a8c16e810f03d6235411f80cb0aba03fa065c00904b2032c08087cc81ff002416e810f1ec61c2c3bf862523761a1a004c32500120e8411d854d01fe050c06582dd143a20540dc920b093e1ee41008b0a8373032c16e8a1d102a21d458d414381960b740a189bf0732285a0a1c0cb05ba050c0dc85f124163e2c3dc84dd04031c6c24241b981960acc204414385ba06e40f581428373032c16e85f124163e2c3dc81b909b9050e06582dd0c4a080420440ff85ba11c406583e50f9a1694159920b095a1ccc91a87af0f7213ac1e7816f0e121c6c411881f26be267c77381eb060e1b1c80a80ff028508ee2ab855d047622e447e83e50196169415988bb0e5908ee065896d09820b7424289ff0d0e1c6437f4009847600242ae850480131a1c0878f550ef61e143c380088477043c30b87af0f721e4c004c7110e36272c16e83a103d611c415183910c4a0e0415682d705b20a74150823b02d216fc12885750af20f24120800887030b740f586250e0a3e341c289fe854725b4065c9cb12ee183c1d082a905ba07e432280cb130219b429c81b119da156421c40cb8cda25dc06080cb07420b7431182a9049e284c50b87fd128e042a127c5eb2359032e32283a105ba07e44bb862511a2051c01180c114261ff42fa824f03d634d4332841b07021c243c980cb0546138409e87148c8b2604322898d028e13024c6c97705ba030450989e3049e184405987af0ffa0ab438486d88c8b19b48d883a112ee482c3d787ad0f26465c087864513fd26061d08623092e27624bbc50513960e8431183b29173266c4c447fd9782127c5ce472d933e127c4c646879522127c53d42dd93961a1c28282dd0e5a18943fe48618556482c15987af0e1222e4430472d901a1cb454848b9827a22e441e472d893e1cb24b9c2c301a515562aa80168e5b203453d42398a1a189439685bb04711c4e19b871310791a1e2f4866712e61a1c24b86990c460e82343c5390d0d25ce15582dc9137188c6c94645892e189444d864490eb21d4242496d948a127c52442c1858225b249dc9550d8120362ae880c926f330c914472b881e1caa36fc2b304011a7e25882a90d3e47fc36f491381be3222486c55d027d235e2fd85f715d11f5624587d4886710cc199405f83fe01f402f48d1855217ac3108665235922ee2c5857d0ddd22c62f28a5c915315742a6489d85662902084c5e1033a04243f846a180ba01ec1e292d887e31a841f8489380a2222e025821490ff153c99e847a85330a6430b459d8b3a153a04bc2ab012d) (ReplayFast.packedGroup 6 0x17cc46b4001800241da002c3e30ca615aa000c00102de00ac7bf84f91fe216cc94891d50d9e1a4400280a30316398400388ea800b00047f8802b1efe03c400290ff078e05bc03d84f91e72037c7304007847a43c2000d1030886001c30580072206110c143910307aa003c27e800108160e4400290ff088643f417983c500563dfc1d583ad1e2e10d434b871d06f200146898d150b5a31c4856816300a214ac10384f4800f440c22190fd000a43fc01580071efd003e22190fd000a43fc0158f7f069a001e3eb806f1fe100160028007037100160028f1720ee00b4044804e800f41dc0b780051e2e00ac7bf802d07a2036427c800106c6004c7f886b7100a4bc427480470815001602083a7220241dc002910309da0f040738391000e15c2002c0b720ee003c81e816900ee01b40218041074e44041c8800521f6020c0008771012a085c069818121f208ac1118341220902561a783bf00ba3e8a007c06d008601041d39101000a43ec1a783bf20ee039c04184f9000205fc06982171fe205ac007406d80820e9c880800521f60d3c1df907701ce0e4488184ed0161010e02083a7220241dc07384f907b6010a020c041220241dc00290fb00563dfc036844321fa3fc41df834f0c3a01be8eb85b280db41dc020910101ce13e4021d10302de13b40c680070d95010683b80011a26013c1b181e90a020b7c0a989d2800f001487d927725261dcc02090fc800b00140038f168083110c0099102805b44040158f7f008213e473087e121f6010c0168397000e43fa021d10109f239843f090fb01ba182c037844321fe440c7fb869b2522004e0158f7f09f2010a002c00107522614155836d1b1e001422984370aed001e0158f7f09f2001c037844322063fc40bc87f723aa1a443aa8e60800f001c88083a3009e41da003ce6101ba025487e83bf00563dfc02082fb09f201b4345869524ee1d3419e80131fe213e400391d5077e30dc423903d2206366c3ea409587ce182a037c44322060d341ec8da500020254280847100de44042058551089e0cb2037c02b1efe13e41e08ff100de193204ac39107523c5c7f8802b1efe13e40bc87f70d6e4bc421a90768113011c34d929100563dfc2d98ff0809f398406f804f0d221b441e8800101120dbc205408989f213a427e818d02de440a027c0df00563dfc01e84f911d601b414382fb104a0752023c02b1efe0e441d384351e2d010e3f28ff080573454689802b00863c5c0008047009e010c78b802b02ae344c68a81d6809f071c04e40438056010c87d804f207a040c22d8966809f41dc7308085005612c427484f9027a12fc0b086cf0c664c449488755009e00ac27c84fd22063fc407c8846809f23e4221860a808700ac7f8804309d213e483b816b05d2032c878402d8eaa035c376402b80560d3427c802d1e2e398487880cb0f5500b60168d131a2a1c0a016d1011cc213e401690fb09a61a44368907701ce1f8478b814d207a05a40c684ed014a440a016d0771fe200ac1af90fd092a3982015d0771cc200b401590fb09f2013c88080890fc23c5a044cd150111013e0168d151cc2037c027808982ae05646c9404f805643ec730803f005a13e40008f17009e022434d93110eaa0a1c2ab82df1b4a22f2027c00107220e6c36b86c30fea43fa016c02b21f613e483b8e611fe2037c01f802d009e01b434592930fba09640a2404fa0ee3fc473080df005643ec27c80011a26345410082872202110c2d682df2206441487883cf043e11cc81e84b7104100b67f88e6120ee00ac87d851d005a08041439101088e110c2d685af0caa005a016c03f01be13e4000806d0d161a3434a927725261c7c3a687a100260c641c8802d22020b7c82a90fd0a2a1872016c0a50f8e440a015c02b21fa03bc0008e61009e0cb4016846120ee3fc424a910108161cd400b402d81de00b47ff404f805a00ac87e80ef1cc2013c88081051fe241dc73084f9075a3c5c1d190ff01fe0f1417980d71b3a0e4468880af068a14bc04a887102d61a2c19d92930e3a1e84095837901f603f42fd850f0b1e3352082c4611ffd025604a8562815f398406b803b07221b12027c02b015e43f2016cff1020640f427c8c370d6e4bc407791e7072200ac87e90771cc2037c24a9101075a315c78b402b81de013c17c8bd7020a00b4015855124bd041608480ef009e2f5c2938107020a013c5eb82f9065e344c68a8ffd1bb217fc191410981de013c5eb82f9006e1f2c6898d15215a066c2da40ef88a203bc8808455087643ec27c8e6106aa2472077c4f9000203bc21d810908a20b7c2059055220609cc14384550e6a24d2084c0ef00020f44228840a81df12cc1c88427087643ec73084f91a26345483b80df01de0a1c63885ad220a43c410f844322060f3c0a7903d08e63fc207fc2f3078a4afc3aa40ef81be00fc27c806d0d161a34949871f062e004c3d08ff0819707e40fd90e90dee42b205ec4530ac502de22190fc814b110c05290fc81630fbc3a592d50ee500060779101000243f473080afa0ee029624a8ff0812b14ac0ea4001888600040779101220601be2769076801b0db43134001a206000478b90771cc205bc0779101078202dc06a80bf001a1d2c3b483ef07220e5c1ce90ff21f61314923400d816e4c440d94001800243f402e9103016e)) (q (ReplayFast.packedGroup 6 0x154407f8053034a14b408185db1ad2194c2d841038a5a17741618551126603fe0ec90890dc9014e02985ad1f19014e08381bf034a06bc30385eb0c42056c41d83e70586014c0e5902f0842318c08184b90aba03fc0fe8529001224140468eb713262a5a0e5c8170351014e08381bf034a181c0ad82bd04f616b42ae8053052604e45814053820e05c407586610c0e157432a8293039614a402987ca8397069408381bf02b617ac21f8dd882b705c407586610c0e18842f585df0bba095429685ad13ce196c4b783090a46056a0d7c2c30cc22edc30381ab08f9069608381710aa21cd4330855f0c0e18842f5888f069600d40108513189214b40d782ab039606944be41cb8cc2041c2a8855f0e6a0d2c01a8021111e144c29681af0556188445181710b62238c0488916837f041c0b88093037d065612c8185084a217c06383750526086c022812f09a223cc239807b032906fe08382c3128a22ac0b887350cc218842f5824f1c92149c18f86ab0395041e08381bf118600243108e851a6245e20dfc55d10f9041e0df855d0aa2041c43e41bf8f820aac8be4107820e442c2f9886e837718842f5902f0b7200dc0cb893283734d3c17541b398a2314c31d4049832e01220cfc47d0421066e445833283331bac7ee41959c5e419c1a99062831b0c142d8418b8cc62ada0c3c5470d75060e285874282e31cd44a2897282d30a0c14a40b18b0202c20b1c623126d051617e843281cf1274073414385563f8a044c0cf011104ae0b888b6824f12a412e412589520662083c729001103fe15589ae81df0aac45f40e78afe3d92044c0d107ad020e04d869e80db01b407380ef152e03fc0978961004a28d4060828f1522154454981c3020d00960778a970112020c2af80891526039c01285890e4a2a64084c58b021d00960778a9701122a4c2f986110f5e1e4c084806d0c4620340878a85004a29aa084c0ef01fe04bc237806d004e039a012c50f004902262a880ef152e039c3d9808881ff24940778a9701ce042409280c101fd04260778a970212157c041c08315210426492810901de2a5c54985f3024a039c0608a9101de2a5c073866d00da0a9c2bb84b5017234f4261412581ce19b44e4410982122a44406806c821303bc0418a96820f0b8c0a4800081fb0a0c09340e781ce2a4c07e80ff8aa22a4207ec0fd05322a5a07ec0e70aae2a4a073c0ef01ce2a5c54c8a4901fa043a077c5610aba2a44087845314b6002423a8a7881cf01b4077882f01de15740878a6b01de2a440738a7908fe2a142f7806c81df2a5c2f185f301ce002430887af01de29ac087857f0f2d03d62bf91bc81df2a5c2f986110f5e1df4036880d037e2a42073c7fb00d9028e2b98e5280db01b454980a30aae2a5a036c0a3152e15740878a91137607ac28780a3152e258437f841110321dec52485890b161c043b78a9900da1c9451a40a39376028c2c0810e8147028c54980ef01ea125c073862101462a4c2f989bb021e143c30887af0f7207ac3c9871b0aea16244ec8a4902023e341568f0d12c103d60518eaf1525039e4dd860f01ce028c549854d01df38a454840e78b0a153454840a38aa20a64548409d847e0924087408995221edc54c408381ce2a4a036c9971e9e061a015c04f0106247c0368927009e028c496802b124a12842b08107123901b648f80cb124a12842ae892d0c2e1ec42f1810f0afe1e8a027c09d01de022402780a3125a01b405184591259029667d835a813b114c49680a5011324b400b80a3124d01b62b0810f124a1574493806d014624b448e8089124a2484395809d1136248a036c92701de01b448e40ef8ac224b4052c0a30abe249a036c91f0942147407f80a5124d00ae015806c8147183c051406d81de01b448e856100da247448f892d01ea0c54231892080db188448f835b0f021ed408485e900da071c4884109a42e24b2083c311020b22bc087402b8a3a020c015891e80db032c087891b00da249a07fc671125103f62c58b1281cf17cc33c402b81ce00aa07dc807021d00ae4938583123a0c44292877b0ede1c04015890b04f2246418680ef8aae24a2073c02b1216249c2c182790ab624644948db10ef61c043b7830c8057249c1c8892d0182031401581b081bb067c3c5820e81b3162c30a878d0bf1032e2ae8840816f043c2c58aaa816307ac36f40af90f23a2a029c13900a50226041892f0112162c49480a58aae028e14c892c811318dc31686332366028a041c7f30c42020c087802d0b1202242b0891d0aba249c04e8d930556028e1be8910813b12cc25484af1242248c3958924812b0b0c04a408981061fcc016859b1252162449685f3011102564a288aa811324b404186110f5e181c3f982c3021e1cd44a288ab0c8212dc0498e4904c60ed449382fb0bd60c7c29389ad276d020e041892d09c6249c2a8808912522464485828f038600040a482e08113020c080892c810724643f98557125217ec2b0891d0aba242c41889270386142c0008289010616242d68537021e1e243be82630fd212cc490408387d21e9c1fd83f7051901be0e1800080db0e64485404f8aba249a023ce9703c244e2021c6471d2d0106391820e805b0b0c3308f8d058a22ac2d8402b857a20b2009c665236225c425b8183055207340598e4b09ed003e5028122800f) (q (ReplayFast.packedGroup 6 0x96403b8079208609b4113403380e6000c0058029006601dc03c8453206201e403b87311dd60484924904508c2389c03c80770e62027c05580a7015200448f191c9208e11146b2890f0d9901ce001800b005200cc3988eeb0bfa18842f480730302136c7778caf2392024c26c89ea8067197c2fe86568007197c2fe800b0cae00a40198eeb0006122c0bf80e280073bac32f85e900ea01e46e3841902fa0b1c0ad8ee301c614e40a780031e0604c401540298016197c2fe807700f601e40148657209100a600580290067197c31085e902a6055431d40298cbe17f403d807500f2195c791400b80f601d403c81190bde00a40958f231262002c6e38419164e06a2005c0cf023204ac498807500f601e4791800b1e6e22b416a400b80f604ac03a811900663d0409985ef1dda00a479f8c31001602ac05380a900ee190c22988a711ce233446c82af081e04b428b86bc806704cc06785ef023204ac498802900f601d479f82cd1e6e17fc2298033089a117421092270dae3c2479e84ed028623d2019c07b00ea24c47768f3f18660aac0ae8d930ac205441a580031e1200cc09892270dae118479e84ed1005057604f80ab00f601d4297854b0cea3c72099c07b025601d408c8c3302b9033e2f78119025624c403d807500f23c8c06880cf056104ae099812a82bb0aac6a2412b80ea046403c80290e62309c2f782ab1a8a04aa099c0290bde339c70d81331a6e04a40148e1b023201dc03a8efd1dfe3bd43218880826717bc66140298bde0464155807700ea04cc05d817f1262219c0b08ef11dba140477b845d0052374c24a8efa826717bc08c815d1e9217fc2f4807b00ea01e46198f231262489c79d84890062178409984e70cbe11f2099c07500f601e479180d107c60f7c28c813310d9057641784e707b60f5442d415b80ea01e41428f1e8267329c0ec8f1c8233046439e813309561a62099c1330cbe046439e809b02b62644004885d10c601dc03d8cf30bca1d84756885882b71574434413391020aac41a81190e7a199c4c880090136050c099815b1182233c2f387bf0b06157446f415b90a601dc03d87e30ec61c4403c8d76828701dc03d80791142236c53c8cff1aed04ce03b8079260604cc44f8d7711cd04ce981875900ee01ec03c85c1090504ae28085e90bfe3dcc2268839019e0bda08cc15502321a62094ccc31b5a489a08cc07b00ea01e4311873d0252309c08c8c3282531cf418186230136047c48181f7016a03441c5411f8e7a01ec03c8d430f86232c6a341199b5a058a07cc0f910f6218c08c807700f601e4679875f0f220aa408f8859096e2f9c08786211a0622044348bdd0aa621b208fc07b00ee1d3c187845d10ad03e607c887a8233114c42e40f9855219a42f48538812f0aa433282ee80cb0ae415d406389de3e141ad403780ca018c4ac4027806e12d4155815f012e1fec04780f9004e0b2207cc097004e10ec2278451096a115401b8415012e114c3fd808f0bda0a4408082a5229e3a2c531835506a245548a8814305be0f4c22384430a8a22cc2d5409788a600dc22a84b50ff611440478415089e10ec04b829102020a9416d40978c461734495809712ae02d44338fa6812f1b7413086230672110c8f187270d621e7c2d5812b05be1b243788129076100de04b814d0556085408f811900fe02b401b82110266023c6e080f90cce114425a8577022503e64c881630169025e07c8097006604ce11a866d1011041e4cc813281f3023c07c4097820e36d404b40f988a6115414880d5a56a00aa04bc41503fa114404b8330817b1ffc10740ada6e20852047c451020e02f425a808f0bda183406a8415033a041c73a81b4811f0354083860d082a175431580ad011e167407c89390879023e06a84150c56041c14a808f127209b448a843c811f02b404786230baa18342a7844f205220a207cc6230baa183414a859d04da0722056c0a10c56188c31080d504b2105419c83470692478c17f815b089e10f447489510e7a4a9c3588727052a1bd4130826d078e03e405686d504120bd431f92fb2559056e20a80d50c5639d4083833105fe188c8f183390142188422a8259089e23a424386b10e4e1a3c14a86f501e201ec1368179078e02b436a8209075a0bd431f92952559035622a845103c60aac107815b011e1f9c29e84150bda193c22989030c1a035413b415b817a041e22884b50556114c2bb408f811e040e22780ff811a22a2047c45308a2023c2f685d90c1a0aac25a82530bba03fa047c2ab08aa303c1298255082a023c0fe811f141600da06ac82d0525023e229808f04a6095406a807d006e17644e0831b05f2177430682ab0bda12d407fc56302ba21fa06ac2ab042a14ac12982ab042a06d4047c2ab112502360df873500a62e1440b8053128a0b0c39a852b01de014c0df852b011a06fc029855d020e18842f58527205e27044828eb71d460c2c0d286610abe181c4058a9714c606b461085df1ad212e4540811713260fac5b840538aba188408381a50c0e192439a81bf0586154407f805302060e2c0ad8171033e1a140d780090cc2202c06a855f0b6214a40d5808f03760af40028195131620aa0d5c6610586041c2a880ff00a616c44a288c8833f198415581ab0122067a0d7c41503fa047c133415b8a263fe2081c6610586) (ReplayFast.packedGroup 6 0x48e63e8a0917f904261e48598811b17ac2f4856280830104046855714bd036630f829480830494084813f008204942fb8123011a15744588a5d021e15f40a187db01b1050e046855d11620a0c06cc89d24590106516810f008204944ac80d914810106297813f055601044ac8125011a17a43348321021e28b452c81c30daa1a248d9881b10d6295209fc13f14ba26cc0918182827f1574046412382460496046890d14c9048e0928123092e02344d98a2d027e05a46eb413f811a157452e889d021218943774125811a157452e850b056e2564084825e824702342ae8a5d0dfe1dec3c3808d0aba29742d3810e811b048c52e808d14c6297403a801682470a64531411982da0452077c44f01110236008801680df01bc044861f173d01be0448b9f011a155c567898901122e7c0378b9a811b02245cf846101122e7c04682791489023649e8a79031226240448b9f011a04fc071c069194502360448561173d022603a80e301120232071c0e30556084c059c2c3055602ca071c5e30112002430b87af0f2e031600883ec816705c439a894501220a6c077408980ea185c3d780890586135c30282b5019612c415580ef0426034c8ff809126e502260f885e307e6337c0a587c10f2d01d60058100802701d4787400b80160204009400b8026234400980cb001501e607881288017199431086890012002a009c665058202243d28013011202cc0a3807881670aa48f980930fa5025e8f586168113181404b826901c603140598147057e022493c8fd10519038e009886723ca36d204bc82d0166025c05f830507d102e61548365116902ce1548212812f1ae414640239c7e066a009c4db0026008c25491dd0b8a1c4c683402391ca030404b8a370bea07c40368a6d09421a94885401383e2025c47280c1002627cc20e8ffb0046038c09e87bd13c6048c2c491e107ba02cc05c83890ca2288c4f58741159e0024806401391ca025c20e8ffb0706049428884ab0552008c33286210d12073433e80930ea2004c1d2845f1ffd038e255866509220e5424985d108460f7432c838923e60a3205ccbbf14222f044a789e080a705e408c402991520204071852b019600a40298100805322a4330880d0aba157c0a880b914c6043c5398a81151a15fc01440ff947a070c4b440e381c6032c07f40e38aba0204145826f0abe1574155857702b2038a040c8a923be188433681430ff602042af8d31002a054c7e8415b843603da0a9c90324f225ea0a8c7fb029f27a4065808d0202157443e814f0aba054421d85d682a3032c04689e90516038a0a7c4150c0a18842f5819d0d0a053c0db81fc829f01343108eb282870afc2d186a88007000c4894141800605ea09dc003086104ce001826a8263000c3cd40558006015201cc003007104b60018a248257000c2b64129800613ea090c0031c61047e00188f28233000c79c411580060502088c003071d0416001877881f3000c96c40f780064aa2079c0032489038e95a813b0055033e0658562815703cc0ec40418d760102054c65f0bfa18842f4818a814f08fc4a5409f83be1ef2043c61f0ecd01ee31e845308b229dc03b83130012041203bca8f00ee01ec09f8561151901ee2af890d169501e6011808080ef296414c855f150d01be418806e80eb0ebc86040738d2e1abc21a8087022203dc202811480670f544ea4029881e1012005cb7d1d09000e0058003021e340c3ca87b10c2d002e0058029115223da005c0290006002c3ca87b12416184447d85f300ed002e001802900e621b403a88fb1b1600cc00540758006183c2aa407380f601e42878bdd0af223ec2c0857f109e2034466402990d2000c00582d302020046065808c8017000c00880730016027c03a400b8006004442980c10016482c0148906813f000c008920b00e6214c47d80298f6600a2039c01100e6000a03bc55110d901d644885f50c22000a039c5510053485c436401190a600443d7879310d2340c08740118f5e00442f5879300f601e406580290e4a1ecc2c4810f10da143c2bd40298f5e0094336875b00ee01ec44087e30642218a008c70900ee01e435f885080173d546cb8d02800721ec07c845910a600a40088003001601dc03c8073050a22046bb82b30e121c5c16b87df00ea08fc41f81890fdd01d641192030fd901ce03b807b00ea35ec797807320ad00a6001801100520b243e4807700f601d404f8899055e1e6482e8f370e1a054c0aa87910cce228c47d8d03120d027e001801100520b243e4807700f601d4159905d1e6e01ce0a981551b2500a603b807b114e228444182b7259a1c3c38887610fb21f8c90287bb113d0046429809f002212e403b8079005100ce03b80790e1235da014c0731561004603c80290066004403a8f2502aa351c05440338066004405381550052047c054c1531b25029e0088029013e17dc297800300ea01e40538f21059205f417b8d6908ba3692053c64300ee01e44258852813f000c44040298022002c2f492f9025212342ff85028023002c00881f303ea034401a905e802301dc03c904d00f201dc001800b00ea004445088f5107e23b46bb85810d69004603b80790e62002c0088029209501ce2fb80338aae21b2014c4ed2061000e00585e90c4217f432f80291dd6000c0198dc70cae01cc195905e80e7)))) (q (q (ReplayFast.packedGroup 6 0xd342e285cb0bd2078410d872f0d261bf412582d312d209fc080406b80660124026855900060164002834d1abe355c6aa8d511a66356c68683bf04420e4c08a817718f100fe2d68058807700f401f803b18b205346164059806618bc2c340558bd617a415284e3101d0136019836f009200cc1a685eb0c5e17b42d885590cf6400440090f7003e00d45f78d0119d233e481a8ce519da015c1df821904da31bc678817711a6045496a8391066a1dcc67a404b851635aa019c03317fa00cc00185ed0bd201246048041009630141a78c1109fa2f8c2d68c19079a2fe410f846f025e04e45f5807917bd012e2f685eb0066225c5f740498886000a019c0030886010400184b90bd617a42f6803300920d541a888371b5e13f400480970825012602085eb0bda0cb400185e902d235546ca84fd0b5a333c2378da7025e087c1e68c83025235bc078813918b100ce02080030bd217b4024803306aa0d446d784fd08de33e41a885eb0362112c6b94033808217b42f586350036000c2f481691aaa365427e840301c216b42378da7025e087c1e68c8308e632ac019804b03c233d468d822d027d012e67a85ad025e000c0258c2d01362f4a025c3910c6a17ac31780850cfe0edc0fc820b091607bc32d40498092012c09b8cf88097355c2f685eb0c6a18bc2f485b11b5e0134237812f190e01541da8dab00960ef419980350ce6347c090816b19a101562f680410bd60152026c5ed0bd601040268dab00ab0bec71f814a809b000c66884e91b5e18bc2d88d5701c217ac2f6863500360e4402b8371077a470c2e787490e8e0bb46d0813106ee3624238837f03fd01262f585ed00820d4c0248401009a173c68085eb022501362f585ed00a901262f685eb00820d4c2f4846f0092323c0268dbb00ab0bec71f8d00809b01041a98d5f0c5e16c409785eb0bda18d400d8371078a0ed40468541009a349c0b38120809b000c1f1859f0126034a024c403000617a42f685eb0c6a006c2e385c50b5a012411484e50466283a024c5ad075a035c1d1800307aa17a42f6846f025e17ac00e804909ce23a40d080cd02ce013402a8637026e08540f98a1480ab0bcc1e285eb0bd205c4350404d9ab6370c6458cb1043e0f34239404987460e442388049026e33f2024c5eb0bd20f14179879d02e21ce2001c123009a058c31a85eb0c6e17a42f68003065a0eb4200873b02c9000e0b1804d024601ac02c8055009210040018041198a0d4466885eb0bd217b42b183610a8e1e3a001c04106a217ac2f485ed080220dc06785ad099e05bc02084e906a2015c0398db7043e0f3c00140738bd617b401f8073079e0f1c6e181c110ee34ba039c16f026603ac10f82191a5e01cc6a440eb82de037c27480570bd20412067c16f01be13a402b85e91aae16b46b38c79079e04d407581110da2057c06781c50a5e0502075cd6713ae08946868d3300e7151c87b4049824601640b1804d00d618d42e286370bd217b42e4844d08de04bc09c8073009225fc16f407380ae33146358c4101c216b40bc87f719ba4a4410f83cf01f1012602681230bd217b42378139025e17242e2844d00b2058c03580df02de012461d8c4d0b5a319410f83cf023e04846228259030e311a024c06b02de048c2f485ed08de04bc02c816300ae0124475868b26224a4c3fb8c790b5a05ec64b4049824617242e285e9089a01642f5804918f207842b1854718e501261c881230bd217b4237812f0b92171422680590c6a03c42d986b725224bc421a804918520edc0f081c11845012602c80df00d6048c0b185eb0bd20e9c0248d5b0b5a158c1e3854700a6275c686404980d605bc02c80df0246015c2f585e903c201243718152809317ac9b680491a12348c1e388d280ab17ac2f485ed1aaa333c02a8391080211bc0978139190631642d986b723aa4bc434884350d4e30b467a80491a35015666780410b8a17a42f685c900aa113423782df025e04e464180eb18b230b42b485b3252601ca02ac05502120f1c6f48d988213333c08485ad1b4d0426641813509d205bc6aa80e100ae17a410f8105820a1b2c0af82d302190156667816f1aaa015c6ca85ad0796369c02a92911906050c09a81390fee3162035c123009a01640b18c931ac617ac2f4806b03c2158c69585470ed501ae66c813502d6358c2d68dcb043e038402085e90212368c01f8351025a01ac6d983c905a636fc6d281c10a5e34ac64081d08213358c10f85eb0bda0cb41d183ad1b7e042461a412386de058a035c0e100d501360b180591afe31f46a681790b5a360c10f83cf0246015c6a680e10222475431a86370c5e1fdc0908ced036601340004059982a058c1f385eb0bd217b43b5833906c6010402c8401065a301419f86170a620d6202cc36317c617a42f6846f17fa04bc0bc805917f204e45f58bdf0fee4a442d68c1902f70f3c02a4171a5aa1ba41a2403983c200e20b6cd1703c235420b4cd951b3e0d4c60241638c5e16c42f585c50bd217241b3876b0a7e158a0b0c99501d22fe20afc16f0321057604d8a0c82a733a45f781e119c104fe2f58637032e04fa0a5c9df1a01050e2f485ed08de13f43b540d781c2035c614413f88f606c209bc0510bd618dc2f681b10226330419a83ad01590136026858c824b04bc2f585ed026e04d461d819918dd) (q (ReplayFast.packedGroup 6 0x101c4ce882c8017002c54e40e5801603fa05bc00b016d036e0058aa281b3002c0f640d780160cfa069c00b0ba5033e0058836819b002c15240c1801623c205ec00b16d102e60058a72816b002c52840ad80162a0204dc00b1401024e005884c8123002c55540898016270a03cc00b12a501de005896880e30aa425b807080eb002c00888c6804b11442b1400b80ea22a4005802500961e94012800b00ea182425c809b041a1cca012c07501220a6403b8025015a2a7a012c299004a1a9414c80050c2e1ec42f1842f14d901de14c86170f721c6c54f8077090a26f2012c299012201d4005862300b200941548a9f08e2185c3dc871b0f5a465c274829900ee4d7c58987df114a121411e8243079e05bc421812a80ef0a64525402580ee002e00580250016185c3d7809300ea01e4044809b015b0a644308a4a8113178c05687970532189404440ad85321a9204dc299153d01e630b87ad232e0a643368079004a00141cf8a9e8127024c00483ed1d09024e2f186170f6201b404986ad000a0fb4369409380da0fb414c807514960a642648a9e8113128473b84c915f501d603a80ef00d901d604487fb01360fb404480ad00ea0b0c30b87af0f62181c14c85e30da61e5c00288c5082e25c4093805d064e034c18e85b9012625d43a083710a1226f430b87af0f261b6c08740ad8c2e1ebc14c85e313e61e5c2508a6c8137053c04440918c1e024404d81510a99026e14c896281230a644b1808913c9020e247800480bb12d40388417094e25c40ab832880b7012c15486290c42188c002805d066e083c02d89c905ce131c67588e907161e7a02dc05d0552083c99e862903f20b4c31f86d500b6086c98a893b05ce4bec2c9837b01e50176314805d025e18ac311862100960aa416989c905ce131c3c580b911d2026c104838b0d8224ec31f86d50dea1b9c97d894d00b641440de405d852a188c15482d30102020c14b80b523c601740208091034610b42664091855218ac0568ccd02c901761b8872700ba188c0fc863f043a4c04048838b1e920eec0e780f6812318ac3118451013620f46d684de810718ac311862903f20b4c05c929d1276024404d82090c7e09144a6859325f6017c37a896f01ee0f1c373404b81021164258808305521a7c05e8091225619bc0fc82d3051e21540dc80650776012c36089550c7e1b5412280e502b502f625882950095020e154846d08ce11ac0408083017a0cfc318800a817b0204235846701060cb436e8058812f19b401c408b8cda022a046c40f093e046a045c2ab00d501fe7aa88950db1000e00180bc80f7000c2a2407980060c8203bc00313a501ce00181a680e3000c13e406b800614e202cc003038d015e001827080ab000c4424051800646ca027c0031ff901360018dd88097000c601403d8006487a01dc003033900e6001863a8043007c010851a801704040608a370072002c54f920b0f5e1c2401d89bd0216043a01dc0030cda002c0608a9f24161ec451b82a7094a001401d8465265500ee2f18a6d0d4a10ba01cc00b153e482c3d6919700da002c54f8003055219b41cf8539000b001452380390aba2a1c01d803908a600f41c8855d065a0104188804b0362187c867404b83a600e2024c185008100f6534803901b20eca002c039007a001201fc009085500f6001803900f62a3c169895f007a11b42b0804f008201a4159803f1372071c08782970aae488c4438682807f07943708484807b257c01c807b151e043c01e80b1137100f608780390ac2009c0208a77001211d201dc56100732a3401c8a8f0112054401d8a86807300e4546403b821e24fc5464039853218f42a68a8680670c4c020401989720472002c55d150d000e019862f0b0e000c00c80330ab2001200cc019009a172c2f480391266012a01cc0191aa2013468b821b180203840b68033069a17ac2f682d304961be4988872f00e200f4678812f0332315200cc6370c5e0b9c01f800309b608a42d6803b006600640268049069a172c2f4893313ea0a2c4ca8d7d1a9a32940008d731af20ef410e8173007100fe02685cb126618dc31782e700a900ee1b880030c5e16c41f18589009a17ac2f485ed01124edc0898153134a16f44d440198076000c00c848b0346006401d89cf0006122c0bf807f006618bc22b820b031a0b2c7a4403b8006006424583db006618d42f586370076085405681130dd60e1c3f88f9a8077000c00c80330bd217b422b820b0112270c2f6803308ae002400c8371000612e409e848b069a082c31e807709021d743bf85e90112156455185eb0dfe2a7200cc03f003200cc22f802b024a32ea00cc0330076000c0bf836f26da000c31785b101da006201fc03b009a079c0198559000618d42f5862f0bda00fc185836b0b6216241f1825b011201440a9811326da0ed450640518bd617a44d48681134900fe6068c0517de00cc0248c0917f217ac9b681b117b207e406d808b07360fc41b78c108077000c0198049009a15641a68059000a00ec5fc8c0917e63034600805d04360f145f785ad007e30446028161072604645f5403b80760db4019403f8c6e17ac2f68051022606c40ae93728077015c0198049009a15640018059000a0d3401d803f132a01ac0398d1f1a36349c68b8d23077e08741c9811502ee31ca039c04d0066) (ReplayFast.packedGroup 6 0x1415480170046025a003c0cb000a001c0d882a909620132002c0b5000a000c00780890122241400e80090f2e1c5c0094005815a02d40058905009602e42008011093600143044013890a01da008c00301220acc33580cb0b860102005c0b5015a000c1858905003a024400782b30112002c00884a31ce201da008c045017200441fe83b9010a000c007808901220acc03b8f0d1f320812005c0330026002a00cc02700a206c400c4053a29e00e48a8401988a6006422a800303c6219414880cd09e5014622884530025006608184b508a6023c0288003021e022405a801901210146154808f036201360f180968097032c0058e07021d0106005801d0f521e0491585b70a3d00460088040808b00440054041896e002c06984b7004602e40208373021d010625880030016179424b87bf0eb212d40568091111a01b201fc3d1130500e61a88040805f0d4c020402d86aa0102014c067008100960348040800b132c002402389560012010c41d0009005e31180048023000c2a6400f801e043c05b80db002200744548dd10f521e04454800b004e02b42ac87e90081004600b862300220012007c007016a22a46e8800b0122007400780050566043c010849d0472164405c402185661e5c3df922d13da1f4498185bb0c9611e4206400f821e188c00380b5115237440058091003a0acc00b87970f7e27b491687d126060dc4007401783f2016400b8008801f192c2dd84b9001e0a7a008c49b0021007608785810afe15f404480b9101a002a00dc003115100660588076802f009c04440138006005a008c0270159000e0108003018a000c1c6806d003a00442b0855d0036004c1c686610c42006402887fb00de1184020802b14ce018c53e4019802200741c6855d0032114c03740198032006c00e80110ac2010401189b708d200ac0c480e28047027400d40198bca006c00e82c300221584020801312ba25244b2881308d200ac0c4867712b602540118005093220cc00c8ae6804718840088d45082e017466b830b021e0dc46968d97102100760088561008219841c6855d0c42007402882ab106a00142078427001210a42028a6c803b00442b08041071a006c2ae8427001210a40d8801d014e26f2008c013071a036c00180110016142c011842700121484001802100e9008e00180210022002c00980230b0a009404d40238026036c0018011071a002c2858521004a0022010c0290556084c05980028037006c05a81470005006e00d802101fa000a010c01b0ff6188433080510ac20104010802f055601ac0028a45081e004c1c68a4d1486029401f40218aba292a00dc5610aba004c00182c304f2008401182ad036207cc2cb8a4b1b621dec3c287870de626c408781eb00fe201c12490b7040609341368085068602a4299801a8047000c13c855d1496000c13c855d0b2e198491f8589004236c43bd878701f626c2010c0131499007603b855d12c5005630f908e800700542fe80130cc218842b08735003a000c21f86550042157430f85ad0071008600a85fd005a198402586210026158439a801d000610fc32a841f008201142ae82ab051216b40118184803b01ec1a54003802a17f42ae86610c42007415580730005007600a801d0ac201042ae861f036213c200ec0150ac201142fe855d0026188402a801d0666007c12b80210099012e2308014808b114c00a40398362028c020402d802a198430f8060802b004c3308015108a05246484015802a004c06d80e5000201c414540158172004c1c68661002a157c17280150052157c0208661029e181432b801301b602b418780e501b243ac29590aa802b002c2c1801301b6142c1c6806d09421482009c6610b36004c2a880150aae002c4f3810f000a14347aa877b0f0e02e406c80f4802b00542ab8006802b154400a8557005a0e34330862113220022016c00b1bc2043a00dd0bd1e2207ec8634015802a155c0d887050f7a166c301862100ee075429e8547087e015a00ac0130362155c2ac828b04b21c1413692eb00820cb40678fe9218a42bc72b869d20dd004e1c686610c42155c2a8800b021e15f428680130d46002429040138cc2166c2ab85510016027c2d8810f0a1a15641c68639002622ac060801b230646040c78005012612643a140138cc2166c2ab82c30e0a0afc1458233013e16c41fb84030a6a154400a82ab0362004c0ea8078802b1c1404f859b0cc201f42ab802d0b6222ac1d382bf046608bc145810f09aa01da007c13d1111001e025805b0cda0144003800f07ce009c04080d701160014020800b021e1f3c3c187450eae039c7bb80bc801f19b4007911f054e001c4e4801501ba0204013805b00a20cb4045812f008216c435c805f0ac604e429f856709a225bc21280c706ea03c44a1821b008a014a007c02708de001e087855901b600e41f483f9080e019400780070102002c05d86130f1203b2007d1df001d02ee05b80da80cb477c032882c8073156415380810cda0b4c0fc858901d620b411b911f032602ec01587530b520eec1f0828f04b249f44a0805b007205640aa8107019203a405f821901ee240439b8908817f206400540bb905a08dc8ef80ef017602fc2b740ef8ab220b4336911f05020204005858901b6184c3c491df133a168400380ed81ca261a075d1df07f2))) (q (ReplayFast.packedGroup 4 0x4006801906c2433a004c00b0011003600d8003065a010421d802b009e016c06140018062005c00f801b0022000402282950362044c0fc899100b200341b0802320123a34001912f0436038412386fd007a1b0c36b8c17007e0134023915b22ba0f1409d403d808a010a018c017003e006c00880450062044c006803d0087012492e85b0807b000c00b86c30dae305c2d6804d008500c600b801f00360754008c1dd03b60344361803512f2004200fc4b7052a000c022801b00b206c400f880100a5007e00d81b1052a015c0ed801f006200d4028803d182e051400940578006006c0d88053809e075402d90cc808f014c7454043800202bc02b8001008e010c2999130804300844fc405b80420d5a002c1750009016634c800480af008447740558c020012028c5ff0009013e01082c8809b0084167404b8c3e0012022c61b000901062348004807b00f40554027800a1184013802a8067259c24380050c32149c02740278976424a00ac0050c3e00546518039211900860438004803b155c002401788b20012009d0d1219e00e4729401186960122007c4610009002e25e8020801300142ff84b9097a11340118da50105001e2b080058032000c0038009120a007404880ad00da1f143b08777000a103c25e8117011a0c2c37d80b8800b) (q (ReplayFast.packedGroup 3 0x3dc487b80f1216e089486883cd0a0e047c866801511ba0262005c0010b5a006c0078007003209642218da5182e00d46b2811300223dc486c81d51fce42dc04c80f1219a141c1e783c922dd002600780070032002c0048c171aca0352004c00b000e009c016801f088645844b5800900d9007e00780210055002e0078007001600dc015400b800e007c01c800b004604d480480218142003c0038020804702840078007002a008601992b4803f000412c900b211e037c3ee8135175900460008055267a09ec3fc8274800b0004068802100090036000887321120992000c01d0001002e007802a8003001c00f801b0062) (ReplayFast.packedGroup 2 0x96000c00b801d0036001414a8000800b394c003801901420024013802f005a006c0028049112e4342002c007000a316c1a58113219d002600485ad0036001c01480250142003c00c800b0002005424380128003000402a800d036200ec155801108f5005601480250002096486c81d51fce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37158 : (runProg 6 (evenMask 217) (s37158,get4 s37158 0) p37158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h18 h26 h28 h29 h30 h64 h68 h75 h78 h80 h84 h88 h90 h93 h107 h108 h116 h117 h118 h120
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s37158 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4022,(R (R Z7241 u75 75) u88 88),(R u1 Z4 1)⟩,⟨(R (R Z1098 u18 18) u30 30),Z5275,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R u120 Z2070 120),(R Z5994 u68 68),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3048 121),(R Z6742 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4311 u26 26) u90 90),(R Z7428 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1426,(R (R Z5380 u26 26) u90 90),Z1426,Z1426⟩,⟨(R Z2319 u61 61),(R Z6200 u75 75),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3328,(R (R Z6831 u68 68) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z405 1),Z4704,(R Z7592 u28 28),(R u1 Z405 1)⟩,⟨(R u65 Z1698 65),Z5606,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2488,(R Z6382 u18 18),Z2488,Z2488⟩,⟨Z3572,(R (R Z6932 u18 18) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z751 71),(R Z5132 u84 84),Z7782,(R u71 Z751 71)⟩,⟨Z1899,Z5742,Z1899,Z1899⟩,⟨(R u62 Z2781 62),(R Z6560 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3780,Z7099,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4162 u84 84),(R Z7269 u75 75),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),Z5305,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6044 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6763 u68 68) u75 75),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4443,(R Z7463 u80 80),(R u7 Z304 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R Z5408 u26 26) u90 90) u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u62 Z2362 62),Z6248,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,(R Z6855 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4789 u26 26) u90 90),(R Z7643 u28 28),(R Z490 u90 90)⟩,⟨Z1746,(R Z5639 u117 117),Z1746,Z1746⟩,⟨(R (R Z2582 u18 18) u52 52),Z6424,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3635,Z6973,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R Z5176 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1950,Z5778,Z1950,Z1950⟩,⟨(R u120 Z2859 120),Z6612,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3830,(R Z7129 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4228,(R Z7332 u88 88),(R u1 Z40 1)⟩,⟨Z1196,(R (R Z5340 u26 26) u90 90),Z1196,Z1196⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6110 u80 80),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3230,(R (R Z6785 u68 68) u80 80),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z324 71),Z4523,(R (R (R Z7512 u18 18) u28 28) u88 88),(R u71 Z324 71)⟩,⟨Z1589,Z5453,Z1589,Z1589⟩,⟨Z2411,(R Z6300 u80 80),Z2411,Z2411⟩,⟨Z3441,Z6885,Z3441,Z3441⟩⟩,⟨⟨(R u29 Z618 29),Z4896,(R Z7707 u88 88),(R u29 Z618 29)⟩,⟨(R Z1789 u43 43),Z5667,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2646 116),Z6470,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3672,Z7026,Z3672,Z3672⟩⟩,⟨⟨Z924,(R (R (R Z5204 u26 26) u90 90) u117 117),Z924,Z924⟩,⟨(R u7 Z1986 7),(R Z5839 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6664,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3874,Z7162,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4282 u26 26) u90 90),Z7371,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1360,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1360,Z1360⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6152,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z6808 u28 28) u68 68),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4628,(R Z7547 u18 18),(R u7 Z340 7)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5498,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2443,(R Z6350 u18 18),Z2443,Z2443⟩,⟨Z3510,(R Z6904 u75 75),Z3510,Z3510⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z7745 u28 28),(R (R u78 Z702 78) u80 80)⟩,⟨(R u116 Z1847 116),Z5710,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6516 u88 88),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3739,(R (R Z7071 u80 80) u88 88),Z3739,Z3739⟩⟩,⟨⟨Z976,Z5247,Z976,Z976⟩,⟨(R u71 Z2022 71),(R Z5960 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2964 121),(R Z6723 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3931,(R (R Z7199 u75 75) u80 80),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4034 u117 117),(R (R Z7249 u28 28) u75 75),(R u1 Z11 1)⟩,⟨Z1108,Z5287,Z1108,Z1108⟩,⟨(R u120 Z2076 120),(R Z6002 u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6748 u68 68) u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4328,(R (R Z7438 u80 80) u88 88),(R Z269 u14 14)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5392 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2334,(R Z6208 u75 75),Z2334,Z2334⟩,⟨Z3341,(R (R Z6838 u68 68) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),(R Z4751 u84 84),Z7598,(R u65 Z430 65)⟩,⟨Z1706,Z5611,Z1706,Z1706⟩,⟨Z2507,Z6402,Z2507,Z2507⟩,⟨Z3591,(R Z6940 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z777,(R Z5151 u84 84),Z7809,Z777⟩,⟨(R Z1920 u117 117),Z5761,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,Z6574,Z2825,Z2825⟩,⟨Z3786,Z7106,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4171 u84 84),(R Z7278 u75 75),(R u65 Z27 65)⟩,⟨(R u7 Z1148 7),Z5312,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2141,(R Z6058 u88 88),Z2141,Z2141⟩,⟨(R u126 Z3195 126),(R (R Z6769 u28 28) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4470,(R Z7487 u80 80),(R u7 Z309 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 Z2382 126),Z6260,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,(R Z6860 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4794 u26 26) u90 90),(R Z7651 u28 28),(R Z515 u43 43)⟩,⟨Z1757,Z5646,Z1757,Z1757⟩,⟨(R u116 Z2590 116),Z6432,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3647,(R Z6985 u88 88),Z3647,Z3647⟩⟩,⟨⟨Z859,(R (R Z5188 u84 84) u117 117),Z859,Z859⟩,⟨Z1957,Z5788,Z1957,Z1957⟩,⟨(R Z2877 u117 117),Z6628,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3839,(R Z7136 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4238 u117 117),Z7337,(R u65 Z67 65)⟩,⟨(R Z1206 u56 56),(R (R Z5345 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2226 107),Z6120,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6790 u68 68) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4540 u117 117),(R (R Z7516 u18 18) u88 88),(R u71 Z328 71)⟩,⟨(R Z1601 u93 93),Z5462,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2427 u43 43),(R (R Z6310 u28 28) u80 80),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3449,Z6889,Z3449,Z3449⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z7713 u88 88),(R u78 Z632 78)⟩,⟨(R u107 Z1808 107),(R Z5683 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2655,Z6490,Z2655,Z2655⟩,⟨Z3690,(R Z7040 u75 75),Z3690,Z3690⟩⟩,⟨⟨Z935,Z5211,Z935,Z935⟩,⟨(R u7 Z1993 7),(R Z5849 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z6688,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3878,(R Z7180 u75 75),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4291 u26 26) u90 90),(R (R Z7398 u18 18) u80 80),Z161⟩,⟨Z1368,(R (R Z5365 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u108 Z2284 108),(R Z6172 u75 75),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3303 126),(R Z6812 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4652,(R Z7568 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5508,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2454,(R (R Z6358 u18 18) u88 88),Z2454,Z2454⟩,⟨Z3521,(R Z6909 u75 75),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z7751 u28 28),(R u7 Z707 7)⟩,⟨(R u108 Z1855 108),Z5715,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2726,(R Z6532 u88 88),Z2726,Z2726⟩,⟨Z3753,(R Z7076 u80 80),Z3753,Z3753⟩⟩,⟨⟨(R u29 Z1028 29),Z5257,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z2035,(R Z5968 u68 68),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6728 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z3955,(R (R Z7207 u18 18) u75 75),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z7254 u28 28) u75 75),(R u1 Z15 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5292,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u57 Z2093 57),(R Z6010 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z6752 u68 68) u75 75),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z287 78),Z4347,(R (R Z7447 u28 28) u80 80),(R u78 Z287 78)⟩,⟨(R Z1445 u84 84),(R (R Z5397 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2344,(R Z6216 u75 75),Z2344,Z2344⟩,⟨Z3355,(R (R Z6842 u28 28) u68 68),Z3355,Z3355⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4768 u26 26) u90 90),Z7607,(R (R Z461 u14 14) u26 26)⟩,⟨Z1724,Z5625,Z1724,Z1724⟩,⟨(R u57 Z2521 57),(R Z6409 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3596,(R Z6952 u18 18),Z3596,Z3596⟩⟩,⟨⟨Z783,(R Z5156 u84 84),Z7834,Z783⟩,⟨Z1924,Z5766,Z1924,Z1924⟩,⟨Z2839,Z6592,Z2839,Z2839⟩,⟨Z3801,Z7112,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4192 u26 26) u90 90),(R Z7295 u80 80),(R u65 Z31 65)⟩,⟨(R u71 Z1171 71),(R (R Z5317 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u44 44),Z6077,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3202 126),(R Z6776 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4490,(R Z7494 u18 18),(R u7 Z315 7)⟩,⟨(R u29 Z1555 29),Z5435,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6270,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3413,(R Z6866 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z547,Z4801,(R (R Z7690 u28 28) u88 88),Z547⟩,⟨Z1761,Z5653,Z1761,Z1761⟩,⟨Z2629,Z6448,Z2629,Z2629⟩,⟨Z3656,(R Z6998 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5195 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1968,Z5822,Z1968,Z1968⟩,⟨(R u120 (R (R Z2928 u88 88) u118 118) 120),Z6636,(R u120 (R (R Z2928 u88 88) u118 118) 120),(R u120 (R (R Z2928 u88 88) u118 118) 120)⟩,⟨Z3860,Z7147,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4255 u26 26) u90 90),(R Z7347 u88 88),(R u65 Z71 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5350 u26 26) u90 90),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6130 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3255,(R (R (R Z6795 u18 18) u68 68) u88 88),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z332 71),Z4560,(R (R Z7524 u18 18) u28 28),(R u71 Z332 71)⟩,⟨(R Z1605 u93 93),Z5471,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2433 107),(R Z6322 u80 80),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3472,Z6893,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5069 u84 84) u117 117),(R Z7734 u28 28),(R u78 Z685 78)⟩,⟨Z1822,Z5691,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6498 u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3708,(R Z7045 u75 75),Z3708,Z3708⟩⟩,⟨⟨Z942,Z5236,Z942,Z942⟩,⟨(R u71 Z2007 71),(R Z5871 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),(R (R Z6714 u68 68) u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3882,(R (R (R Z7188 u18 18) u75 75) u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z166,(R (R (R Z4297 u26 26) u90 90) u117 117),(R (R Z7404 u18 18) u80 80),Z166⟩,⟨Z1378,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1378,Z1378⟩,⟨Z2295,(R (R Z6180 u18 18) u75 75),Z2295,Z2295⟩,⟨Z3317,(R (R Z6818 u68 68) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),Z4668,(R (R Z7578 u28 28) u88 88),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),Z5596,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6366 u18 18),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3531,(R Z6917 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),(R Z5101 u84 84),(R Z7758 u28 28),(R u7 Z716 7)⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨Z2738,(R Z6540 u28 28),Z2738,Z2738⟩,⟨Z3758,(R (R Z7085 u18 18) u28 28),Z3758,Z3758⟩⟩,⟨⟨(R Z1072 u117 117),Z5262,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2053 u56 56),(R (R Z5976 u18 18) u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3019 57),(R (R Z6733 u68 68) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z3986 u26 26) u90 90),(R (R Z7217 u28 28) u75 75),(R (R Z3986 u26 26) u90 90),(R (R Z3986 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4142 u84 84),(R Z7260 u75 75),(R u65 Z19 65)⟩,⟨(R u7 Z1132 7),Z5298,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z6026 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z6757 u68 68) u75 75),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u78 Z291 78),Z4367,(R Z7453 u80 80),(R u78 Z291 78)⟩,⟨(R u29 Z1461 29),(R (R Z5402 u26 26) u90 90),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2351 62),(R Z6232 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,(R Z6848 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4784 u26 26) u90 90),Z7622,(R u78 Z473 78)⟩,⟨Z1735,Z5633,Z1735,Z1735⟩,⟨(R u121 Z2548 121),Z6416,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z6963,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R Z5171 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1930,Z5773,Z1930,Z1930⟩,⟨(R Z2850 u56 56),Z6606,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3818,(R Z7122 u88 88),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z35,Z4214,(R Z7314 u18 18),Z35⟩,⟨(R Z1177 u88 88),(R (R Z5322 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2175 108),Z6100,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3209 126),(R (R Z6781 u68 68) u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4508,(R Z7503 u18 18),(R u71 Z319 71)⟩,⟨Z1584,Z5441,Z1584,Z1584⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨Z3425,(R Z6873 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u108 Z588 108),Z4847,(R (R Z7696 u28 28) u88 88),(R u108 Z588 108)⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨(R u116 Z2640 116),Z6460,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3665,Z7010,Z3665,Z3665⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5200 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1976 u118 118),(R Z5833 u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2940 57),Z6652,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3864,Z7153,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4271 u26 26) u90 90),(R Z7359 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1341,(R (R Z5355 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6138,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3260,(R (R Z6800 u18 18) u68 68),Z3260,Z3260⟩⟩,⟨⟨(R u7 Z336 7),Z4587,(R (R Z7530 u18 18) u28 28),(R u7 Z336 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5488,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),(R Z6338 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3501,Z6898,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z7740 u28 28),(R u78 Z696 78)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5698 u117 117),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6508 u88 88),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3733,(R Z7050 u75 75),Z3733,Z3733⟩⟩,⟨⟨(R Z966 u84 84),Z5241,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5954 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2960 121),(R Z6718 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3886,(R (R Z7194 u75 75) u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4306 u26 26) u90 90),(R Z7415 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1390 u75 75),(R (R Z5375 u26 26) u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2310,(R (R Z6190 u75 75) u88 88),Z2310,Z2310⟩,⟨Z3321,(R Z6823 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),Z4688,(R Z7588 u28 28),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),Z5601,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2481 108),(R Z6374 u18 18),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3547,Z6926,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),(R Z5126 u84 84),Z7770,(R u7 Z723 7)⟩,⟨Z1894,Z5736,Z1894,Z1894⟩,⟨(R Z2744 u61 61),(R Z6546 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3763,(R Z7092 u18 18),Z3763,Z3763⟩⟩,⟨⟨Z1076,Z5269,Z1076,Z1076⟩,⟨(R u120 Z2062 120),(R (R Z5986 u68 68) u88 88),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3031 57),(R (R Z6738 u28 28) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4002,(R Z7222 u75 75),Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R (R Z7242 u75 75) u88 88),(R u1 Z5 1)⟩,⟨(R (R Z1101 u18 18) u30 30),Z5276,(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u120 Z2072 120),(R Z5996 u68 68),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3055 121),(R Z6743 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4319,(R (R (R Z7434 u28 28) u80 80) u88 88),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1427,(R (R Z5381 u26 26) u90 90),Z1427,Z1427⟩,⟨(R Z2320 u61 61),(R Z6202 u75 75),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3333,(R (R Z6832 u68 68) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),Z4707,(R Z7594 u28 28),(R u65 Z418 65)⟩,⟨(R u65 Z1700 65),Z5607,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2491 108),(R Z6384 u18 18),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3575,(R Z6934 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z5134 u84 84) u117 117),Z7784,(R (R Z754 u75 75) u80 80)⟩,⟨Z1902,(R Z5748 u117 117),Z1902,Z1902⟩,⟨(R u62 Z2789 62),(R Z6566 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3782,Z7100,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4163 u84 84),(R Z7271 u75 75),(R u65 Z24 65)⟩,⟨(R u7 Z1143 7),Z5306,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6050,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6764 u68 68) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4462,(R Z7465 u80 80),(R u7 Z305 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R Z5410 u26 26) u90 90),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u62 Z2365 62),(R Z6252 u88 88),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,(R Z6856 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z496,(R (R Z4791 u26 26) u90 90),(R Z7644 u28 28),Z496⟩,⟨Z1750,Z5642,Z1750,Z1750⟩,⟨(R (R Z2584 u18 18) u52 52),Z6426,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3642,Z6976,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R Z5177 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,Z5781,Z1951,Z1951⟩,⟨(R u120 Z2860 120),Z6618,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3833,(R Z7130 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4229,(R Z7333 u28 28),(R u1 Z42 1)⟩,⟨Z1199,(R (R Z5341 u26 26) u90 90),Z1199,Z1199⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6112 u80 80),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3231,(R (R Z6786 u68 68) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z325 71),Z4524,(R (R Z7513 u18 18) u88 88),(R u71 Z325 71)⟩,⟨Z1597,Z5454,Z1597,Z1597⟩,⟨Z2417,(R Z6304 u80 80),Z2417,Z2417⟩,⟨Z3443,(R Z6886 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z621 u14 14),(R Z4899 u117 117),(R Z7709 u88 88),(R Z621 u14 14)⟩,⟨(R Z1790 u43 43),(R Z5668 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2647 116),Z6472,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3675,(R Z7037 u75 75),Z3675,Z3675⟩⟩,⟨⟨Z926,(R (R Z5206 u26 26) u90 90),Z926,Z926⟩,⟨(R u7 Z1987 7),Z5842,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6670,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3875,(R Z7175 u75 75),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4283 u26 26) u90 90),Z7377,Z155⟩,⟨Z1361,(R (R Z5361 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u108 Z2279 108),Z6160,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3293 126),(R Z6809 u68 68),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4630,(R Z7554 u18 18),(R u7 Z341 7)⟩,⟨(R Z1654 u88 88),Z5501,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u107 Z2444 107),(R Z6352 u18 18),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3512,(R Z6905 u75 75),Z3512,Z3512⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z7747 u28 28),(R u78 Z703 78)⟩,⟨(R u108 Z1849 108),Z5711,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6522 u88 88),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3741,(R (R Z7072 u28 28) u80 80),Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5252,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2023 71),(R (R Z5962 u68 68) u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6724 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3935,(R (R Z7202 u18 18) u75 75),Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4042,(R (R Z7250 u28 28) u75 75),(R u1 Z12 1)⟩,⟨Z1110,(R Z5288 u117 117),Z1110,Z1110⟩,⟨Z2078,(R Z6004 u68 68),Z2078,Z2078⟩,⟨(R u121 Z3059 121),(R (R (R Z6749 u68 68) u75 75) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z270,Z4332,(R (R Z7444 u28 28) u80 80),Z270⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5393 u26 26) u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,(R Z6210 u75 75),Z2336,Z2336⟩,⟨Z3351,(R (R Z6839 u28 28) u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4752 u26 26) u84 84) u90 90),Z7599,(R u65 Z431 65)⟩,⟨Z1712,(R Z5613 u117 117),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6404,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R Z6946 u18 18),Z3593,Z3593⟩⟩,⟨⟨(R Z779 u14 14),(R Z5152 u84 84),Z7818,(R Z779 u14 14)⟩,⟨(R Z1921 u117 117),Z5762,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2836,Z6576,Z2836,Z2836⟩,⟨Z3787,(R Z7107 u88 88),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4182 u84 84),(R Z7284 u75 75),(R u65 Z28 65)⟩,⟨(R u7 Z1149 7),(R (R Z5314 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u44 44),Z6068,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3198 126),(R Z6771 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4472,(R Z7489 u18 18),(R u7 Z310 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5417 u26 26) u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6262,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3388,(R Z6862 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4795 u26 26) u90 90) u117 117),Z7654,(R Z518 u43 43)⟩,⟨Z1758,(R Z5648 u117 117),Z1758,Z1758⟩,⟨(R u116 Z2602 116),Z6438,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3649,(R Z6986 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z897,(R (R Z5189 u84 84) u117 117),Z897,Z897⟩,⟨Z1961,Z5818,Z1961,Z1961⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6630,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3854,Z7139,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4240 u117 117),Z7338,(R u65 Z68 65)⟩,⟨(R Z1207 u56 56),(R (R Z5346 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2232 107),Z6124,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6792 u68 68) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4548,(R (R Z7517 u18 18) u88 88),(R u71 Z329 71)⟩,⟨(R Z1602 u93 93),Z5463,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u107 Z2428 107),(R (R Z6312 u28 28) u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3469,(R Z6890 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R Z651 u93 93),(R Z5060 u84 84),(R Z7718 u88 88),(R Z651 u93 93)⟩,⟨Z1814,Z5685,Z1814,Z1814⟩,⟨Z2658,Z6492,Z2658,Z2658⟩,⟨Z3691,(R Z7041 u75 75),Z3691,Z3691⟩⟩,⟨⟨Z938,(R Z5218 u117 117),Z938,Z938⟩,⟨(R u7 Z1995 7),Z5852,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),Z6706,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3879,(R Z7181 u75 75),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4292 u26 26) u90 90),(R (R (R Z7400 u18 18) u80 80) u88 88),Z162⟩,⟨Z1369,(R (R Z5366 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u108 Z2286 108),(R (R Z6174 u75 75) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6813 u68 68),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4654,Z7570,(R u71 Z364 71)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5587,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2458,(R (R Z6360 u18 18) u88 88),Z2458,Z2458⟩,⟨Z3522,(R Z6910 u75 75),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z7753 u28 28),(R u7 Z710 7)⟩,⟨(R u116 Z1856 116),Z5716,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2729,(R Z6534 u28 28),Z2729,Z2729⟩,⟨Z3754,(R Z7077 u80 80),Z3754,Z3754⟩⟩,⟨⟨(R u29 Z1032 29),Z5258,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2041,(R (R Z5970 u68 68) u80 80),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6730 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z3978 u84 84),(R (R Z7208 u18 18) u75 75),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z7256 u28 28) u75 75),(R u1 Z16 1)⟩,⟨(R Z1127 u118 118),(R Z5294 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2100 57),(R Z6012 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z6753 u68 68) u75 75) u88 88),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z288 78),Z4350,(R (R Z7448 u28 28) u80 80),(R u78 Z288 78)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5398 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2345,(R Z6222 u75 75),Z2345,Z2345⟩,⟨Z3357,(R (R Z6843 u28 28) u68 68),Z3357,Z3357⟩⟩,⟨⟨(R Z462 u14 14),Z4771,Z7609,(R Z462 u14 14)⟩,⟨Z1726,Z5630,Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R Z6410 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z6953 u18 18),Z3613,Z3613⟩⟩,⟨⟨Z811,(R Z5167 u84 84),Z811,Z811⟩,⟨Z1925,Z5767,Z1925,Z1925⟩,⟨Z2842,Z6600,Z2842,Z2842⟩,⟨Z3803,(R (R Z7118 u28 28) u88 88),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4196,(R Z7299 u80 80),(R u65 Z32 65)⟩,⟨(R u71 Z1172 71),(R (R Z5319 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2164 108),Z6080,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3203 126),(R Z6778 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4494,(R Z7496 u18 18),(R u7 Z316 7)⟩,⟨(R u29 Z1557 29),Z5437,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 Z2391 126),Z6272,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3415,(R Z6868 u68 68),Z3415,Z3415⟩⟩,⟨⟨Z548,(R Z4834 u117 117),(R (R Z7691 u28 28) u88 88),Z548⟩,⟨Z1762,Z5655,Z1762,Z1762⟩,⟨Z2632,(R Z6450 u88 88),Z2632,Z2632⟩,⟨Z3658,(R Z7000 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5196 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1971 u118 118),(R Z5828 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2933 57),Z6642,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3861,Z7149,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4263 u26 26) u90 90),(R Z7353 u28 28),(R Z87 u68 68)⟩,⟨(R u121 Z1276 121),(R (R Z5351 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6132 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3257,(R (R (R Z6796 u18 18) u28 28) u68 68),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z333 71),Z4566,(R (R Z7525 u18 18) u28 28),(R u71 Z333 71)⟩,⟨Z1606,Z5472,Z1606,Z1606⟩,⟨(R u107 Z2434 107),(R Z6324 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3473,Z6894,Z3473,Z3473⟩⟩,⟨⟨(R u78 Z686 78),(R Z5071 u84 84),(R Z7735 u28 28),(R u78 Z686 78)⟩,⟨Z1825,Z5693,Z1825,Z1825⟩,⟨(R u116 Z2694 116),(R Z6500 u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3710,(R Z7046 u75 75),Z3710,Z3710⟩⟩,⟨⟨Z943,Z5237,Z943,Z943⟩,⟨(R u71 Z2010 71),(R Z5874 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),(R Z6715 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3883,(R (R Z7189 u75 75) u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4298 u26 26) u90 90) u117 117),(R (R Z7405 u18 18) u80 80),Z194⟩,⟨Z1385,(R (R Z5371 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2297,(R Z6182 u75 75),Z2297,Z2297⟩,⟨Z3318,(R (R Z6819 u28 28) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),Z4670,(R Z7580 u88 88),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),Z5597,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6368 u18 18),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3534,Z6920,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),(R Z5117 u84 84),(R Z7760 u28 28),(R u7 Z719 7)⟩,⟨Z1879,Z5731,Z1879,Z1879⟩,⟨(R Z2740 u61 61),(R Z6542 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3759,(R Z7088 u18 18),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5264 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2054 u56 56),(R Z5978 u68 68),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3020 57),(R (R Z6734 u18 18) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z3988 u26 26) u90 90),(R Z7219 u75 75),(R (R Z3988 u26 26) u90 90),(R (R Z3988 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4144 u84 84),(R Z7262 u75 75),(R u65 Z20 65)⟩,⟨(R u7 Z1135 7),(R Z5299 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z6028 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R (R Z6758 u68 68) u75 75),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u78 Z293 78),Z4422,(R Z7455 u80 80),(R u78 Z293 78)⟩,⟨(R u29 Z1464 29),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u62 Z2354 62),(R Z6236 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,(R Z6850 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4786 u26 26) u90 90),Z7631,(R u78 Z477 78)⟩,⟨Z1740,(R Z5634 u117 117),Z1740,Z1740⟩,⟨(R Z2556 u117 117),Z6418,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,Z6964,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),(R Z5172 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z5774,Z1931,Z1931⟩,⟨(R u120 Z2856 120),Z6608,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3821,(R Z7123 u88 88),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4216,Z7320,(R u1 Z36 1)⟩,⟨Z1184,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1184,Z1184⟩,⟨(R u108 Z2177 108),(R Z6102 u75 75),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R (R Z6782 u68 68) u80 80) u88 88),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4510,(R Z7504 u18 18),(R u71 Z320 71)⟩,⟨Z1585,Z5442,Z1585,Z1585⟩,⟨Z2403,(R (R Z6294 u18 18) u80 80),Z2403,Z2403⟩,⟨Z3427,(R Z6875 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),Z4848,(R Z7699 u88 88),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨Z1771,Z5664,Z1771,Z1771⟩,⟨(R u116 Z2642 116),Z6464,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3666,Z7016,Z3666,Z3666⟩⟩,⟨⟨Z917,(R (R Z5201 u26 26) u90 90),Z917,Z917⟩,⟨Z1977,(R Z5834 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6654,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3866,Z7155,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4272 u26 26) u90 90),(R Z7361 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1353,(R (R Z5356 u26 26) u90 90),Z1353,Z1353⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6144,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3261,(R (R Z6801 u18 18) u68 68),Z3261,Z3261⟩⟩,⟨⟨(R u7 Z337 7),Z4623,(R Z7533 u18 18),(R u7 Z337 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),(R Z6340 u80 80),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3503,Z6900,Z3503,Z3503⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z7741 u28 28),(R (R u78 Z699 78) u80 80)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5703 u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2700 116),(R Z6510 u88 88),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3735,(R Z7052 u75 75),Z3735,Z3735⟩⟩,⟨⟨(R Z967 u84 84),Z5242,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5956 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z6719 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3895,(R (R Z7195 u75 75) u80 80),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4307 u26 26) u90 90),(R Z7416 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1391 u75 75),(R (R Z5376 u26 26) u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2313,(R (R Z6192 u75 75) u88 88),Z2313,Z2313⟩,⟨Z3322,(R Z6824 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z401 1),Z4691,(R Z7589 u28 28),(R u1 Z401 1)⟩,⟨(R u65 Z1692 65),Z5602,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,(R Z6376 u18 18),Z2482,Z2482⟩,⟨Z3548,Z6927,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),(R Z5127 u84 84),Z7771,(R u7 Z725 7)⟩,⟨Z1895,Z5737,Z1895,Z1895⟩,⟨(R Z2745 u61 61),(R Z6548 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3775,Z7095,Z3775,Z3775⟩⟩,⟨⟨Z1079,Z5270,Z1079,Z1079⟩,⟨(R u120 Z2064 120),(R (R Z5988 u68 68) u88 88),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3033 57),(R Z6739 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4006,(R Z7230 u75 75),Z4006,Z4006⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4026,(R (R Z7243 u75 75) u88 88),(R u1 Z6 1)⟩,⟨(R (R Z1102 u18 18) u30 30),Z5285,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R u120 Z2073 120),(R Z5998 u68 68),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6745 u68 68),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z247,Z4322,(R (R Z7436 u80 80) u88 88),Z247⟩,⟨Z1430,(R (R Z5390 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2330,(R Z6204 u75 75),Z2330,Z2330⟩,⟨Z3337,(R (R Z6833 u68 68) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),(R Z4716 u117 117),(R Z7596 u28 28),(R u65 Z421 65)⟩,⟨(R u65 Z1701 65),Z5609,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2497 108),(R Z6392 u18 18),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3579,(R (R Z6935 u80 80) u88 88),Z3579,Z3579⟩⟩,⟨⟨Z764,(R Z5138 u84 84),Z7798,Z764⟩,⟨Z1908,(R Z5749 u117 117),Z1908,Z1908⟩,⟨(R u62 Z2790 62),(R Z6568 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3783,Z7101,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4166 u84 84),(R Z7273 u75 75),(R u65 Z25 65)⟩,⟨(R u7 Z1145 7),(R Z5308 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6052,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),(R Z6766 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4466,(R Z7467 u80 80),(R u7 Z306 7)⟩,⟨(R (R u29 Z1473 29) u61 61),(R (R Z5411 u26 26) u90 90),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u126 Z2377 126),(R Z6254 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,(R Z6857 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z499,(R (R Z4792 u26 26) u90 90),(R Z7646 u28 28),Z499⟩,⟨Z1755,(R Z5643 u117 117),Z1755,Z1755⟩,⟨(R (R Z2586 u18 18) u52 52),Z6428,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3644,Z6979,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R Z5181 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1952,(R Z5784 u117 117),Z1952,Z1952⟩,⟨Z2868,Z6620,Z2868,Z2868⟩,⟨Z3835,(R Z7131 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4230,Z7335,(R u1 Z44 1)⟩,⟨Z1203,(R (R Z5342 u26 26) u90 90),Z1203,Z1203⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6114 u18 18),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6787 u68 68) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4528,(R (R Z7514 u18 18) u88 88),(R u71 Z326 71)⟩,⟨Z1598,Z5457,Z1598,Z1598⟩,⟨(R Z2423 u43 43),(R (R Z6306 u80 80) u88 88),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3445,(R Z6887 u18 18),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z626 78),(R Z4900 u117 117),(R Z7711 u88 88),(R u78 Z626 78)⟩,⟨(R Z1791 u43 43),Z5670,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2648 116),Z6476,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3677,(R (R Z7038 u75 75) u80 80),Z3677,Z3677⟩⟩,⟨⟨Z928,(R (R Z5207 u26 26) u90 90),Z928,Z928⟩,⟨(R u7 Z1990 7),Z5845,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6672,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3876,(R Z7176 u75 75),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4284 u26 26) u90 90),Z7378,Z156⟩,⟨(R Z1363 u28 28),(R (R Z5362 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2280 108),Z6166,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3294 126),(R Z6810 u68 68),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4644,(R Z7556 u18 18),(R u7 Z342 7)⟩,⟨(R Z1655 u80 80),Z5502,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2446 107),(R Z6354 u18 18),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3517,(R (R Z6906 u75 75) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z7748 u28 28),(R (R u78 Z704 78) u80 80)⟩,⟨(R u116 Z1850 116),Z5712,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2722,(R Z6524 u88 88),Z2722,Z2722⟩,⟨Z3750,(R Z7074 u80 80),Z3750,Z3750⟩⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5254 u117 117),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2024,(R (R Z5964 u68 68) u75 75),Z2024,Z2024⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6725 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z3943,(R (R (R Z7204 u18 18) u75 75) u88 88),Z3943,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4046,(R (R Z7251 u28 28) u75 75),(R u1 Z13 1)⟩,⟨Z1119,Z5290,Z1119,Z1119⟩,⟨Z2083,(R Z6006 u68 68),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R (R Z6750 u18 18) u68 68) u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z271 u14 14),Z4340,(R (R Z7445 u28 28) u80 80),(R Z271 u14 14)⟩,⟨(R Z1443 u90 90),(R (R Z5395 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2339,(R Z6212 u75 75),Z2339,Z2339⟩,⟨Z3352,(R (R Z6840 u28 28) u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4764 u84 84) u117 117),Z7605,(R Z436 u75 75)⟩,⟨Z1714,Z5615,Z1714,Z1714⟩,⟨(R u57 Z2512 57),(R Z6406 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R (R Z6948 u18 18) u88 88),Z3594,Z3594⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5153 u84 84) u117 117),Z7820,(R Z780 u14 14)⟩,⟨(R Z1922 u117 117),Z5763,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2837,Z6580,Z2837,Z2837⟩,⟨Z3789,(R Z7108 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4184 u84 84),(R Z7291 u75 75),(R u65 Z29 65)⟩,⟨(R u71 Z1167 71),(R (R Z5315 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u44 44),Z6070,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3199 126),(R Z6772 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z311 7),Z4474,(R (R Z7491 u18 18) u28 28),(R u7 Z311 7)⟩,⟨Z1553,Z5431,Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z6264,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,(R Z6863 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4797 u26 26) u90 90),(R (R Z7688 u28 28) u88 88),(R Z519 u43 43)⟩,⟨Z1759,(R Z5649 u117 117),Z1759,Z1759⟩,⟨(R Z2611 u118 118),Z6440,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3651,(R Z6994 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z909,(R Z5192 u84 84),Z909,Z909⟩,⟨Z1963,(R Z5819 u117 117),Z1963,Z1963⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6632,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3858,Z7145,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,Z7340,(R u65 Z69 65)⟩,⟨Z1235,(R (R Z5347 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6126 u88 88),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3246,(R (R Z6793 u18 18) u68 68),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z330 71),Z4551,(R (R Z7522 u18 18) u28 28),(R u71 Z330 71)⟩,⟨(R Z1603 u93 93),Z5466,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2430,(R Z6316 u80 80),Z2430,Z2430⟩,⟨Z3470,(R Z6891 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z683 78),(R Z5065 u84 84),(R Z7731 u88 88),(R u78 Z683 78)⟩,⟨Z1818,Z5686,Z1818,Z1818⟩,⟨Z2659,(R (R Z6494 u28 28) u88 88),Z2659,Z2659⟩,⟨Z3696,(R (R Z7042 u75 75) u88 88),Z3696,Z3696⟩⟩,⟨⟨Z940,Z5221,Z940,Z940⟩,⟨(R u7 Z1996 7),(R Z5858 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),Z6708,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3880,(R Z7182 u75 75),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4295 u26 26) u90 90),(R (R (R Z7401 u18 18) u28 28) u80 80),Z163⟩,⟨Z1372,(R (R Z5367 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u108 Z2287 108),(R (R Z6176 u75 75) u80 80),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6815 u68 68),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R Z4659 u117 117),Z7572,(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨Z1659,Z5590,Z1659,Z1659⟩,⟨Z2463,(R (R Z6362 u18 18) u28 28),Z2463,Z2463⟩,⟨Z3524,(R Z6911 u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R Z5089 u84 84),(R Z7754 u28 28),(R u7 Z713 7)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5725,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2731,(R Z6536 u28 28),Z2731,Z2731⟩,⟨Z3756,(R Z7079 u80 80),Z3756,Z3756⟩⟩,⟨⟨Z1046,Z5260,Z1046,Z1046⟩,⟨Z2048,(R (R Z5972 u68 68) u80 80),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6731 u68 68) u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z3979 u84 84),(R (R Z7210 u18 18) u75 75),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4130 u84 84),(R Z7258 u75 75),(R u1 Z17 1)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5296,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6018 u68 68),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z6754 u28 28) u68 68) u75 75),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z289,(R Z4356 u117 117),(R (R Z7450 u28 28) u80 80),Z289⟩,⟨(R u29 Z1458 29),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2346,(R Z6224 u75 75),Z2346,Z2346⟩,⟨Z3359,(R (R Z6845 u28 28) u68 68),Z3359,Z3359⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z4782,Z7611,(R (R Z466 u14 14) u26 26)⟩,⟨Z1729,Z5631,Z1729,Z1729⟩,⟨(R u121 Z2542 121),(R Z6412 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,(R Z6960 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5168 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1927,Z5768,Z1927,Z1927⟩,⟨(R Z2848 u56 56),Z6602,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3805,(R Z7120 u88 88),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4206,(R Z7301 u80 80),(R u65 Z33 65)⟩,⟨(R u71 Z1174 71),(R (R Z5320 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2166 108),Z6090,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3205 126),(R (R (R Z6779 u18 18) u68 68) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4498 u117 117),(R (R Z7501 u18 18) u88 88),(R u7 Z317 7)⟩,⟨Z1560,Z5438,Z1560,Z1560⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6276,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3422,(R Z6869 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z551,Z4841,(R (R Z7692 u28 28) u88 88),Z551⟩,⟨Z1763,Z5657,Z1763,Z1763⟩,⟨Z2633,(R Z6452 u88 88),Z2633,Z2633⟩,⟨Z3661,Z7002,Z3661,Z3661⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5197 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1974 u118 118),Z5830,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2936 57),Z6644,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3862,Z7151,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4266 u26 26) u90 90),(R Z7355 u28 28),Z88⟩,⟨(R u121 Z1277 121),(R (R Z5352 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6134,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3258,(R (R Z6797 u18 18) u68 68),Z3258,Z3258⟩⟩,⟨⟨Z334,Z4570,(R (R Z7526 u18 18) u28 28),Z334⟩,⟨Z1614,Z5486,Z1614,Z1614⟩,⟨Z2435,(R Z6326 u80 80),Z2435,Z2435⟩,⟨Z3498,Z6895,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z687 78),(R Z5072 u84 84),(R Z7736 u28 28),(R u78 Z687 78)⟩,⟨Z1831,(R Z5694 u117 117),Z1831,Z1831⟩,⟨(R u116 Z2695 116),(R Z6502 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3712,(R Z7047 u75 75),Z3712,Z3712⟩⟩,⟨⟨Z954,Z5239,Z954,Z954⟩,⟨(R u71 Z2012 71),Z5902,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2958 121),(R (R Z6716 u68 68) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3884,(R (R (R Z7191 u75 75) u80 80) u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4299 u26 26) u90 90) u117 117),(R (R Z7406 u18 18) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1388 u75 75),(R (R Z5372 u26 26) u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2304,(R Z6184 u75 75),Z2304,Z2304⟩,⟨Z3319,(R Z6821 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z395 1),Z4671,(R Z7581 u88 88),(R u1 Z395 1)⟩,⟨(R u1 Z1674 1),Z5598,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6370 u18 18),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3545,Z6923,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R Z5119 u84 84),(R Z7762 u28 28),(R u7 Z720 7)⟩,⟨Z1885,Z5732,Z1885,Z1885⟩,⟨(R Z2741 u61 61),(R Z6544 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3760,(R Z7089 u18 18),Z3760,Z3760⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5266,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2055 u56 56),(R Z5980 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3022 57),(R Z6735 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z3990,(R Z7220 u75 75),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4150 u84 84),(R Z7265 u75 75),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),Z5301,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6030,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 Z3115 116),(R (R Z6759 u68 68) u75 75),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z296,Z4426,(R Z7461 u80 80),Z296⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z5406 u26 26) u90 90),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u62 Z2356 62),(R Z6240 u18 18),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,(R Z6851 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4787 u26 26) u90 90),(R (R Z7633 u28 28) u88 88),(R u78 Z479 78)⟩,⟨Z1743,Z5636,Z1743,Z1743⟩,⟨Z2560,Z6420,Z2560,Z2560⟩,⟨Z3620,Z6965,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R Z5173 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,(R Z5775 u117 117),Z1937,Z1937⟩,⟨(R u120 Z2857 120),Z6609,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3823,(R Z7127 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4224,(R Z7322 u28 28),(R u1 Z37 1)⟩,⟨Z1187,(R (R Z5325 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2187,(R Z6104 u75 75),Z2187,Z2187⟩,⟨Z3211,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z321 71),Z4514,(R Z7505 u18 18),(R u71 Z321 71)⟩,⟨Z1586,Z5443,Z1586,Z1586⟩,⟨Z2404,(R (R Z6296 u18 18) u80 80),Z2404,Z2404⟩,⟨Z3428,(R Z6882 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z599,Z4862,(R Z7705 u88 88),Z599⟩,⟨(R Z1787 u43 43),Z5665,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2643 116),Z6468,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3668,Z7022,Z3668,Z3668⟩⟩,⟨⟨Z919,(R (R Z5202 u26 26) u90 90),Z919,Z919⟩,⟨(R u7 Z1981 7),Z5837,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6656,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3868,Z7157,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4275 u26 26) u90 90),Z7364,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1355,(R (R Z5357 u26 26) u90 90),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6148,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3263,(R (R Z6803 u18 18) u68 68),Z3263,Z3263⟩⟩,⟨⟨(R u7 Z338 7),Z4624,(R Z7541 u18 18),(R u7 Z338 7)⟩,⟨Z1633,Z5493,Z1633,Z1633⟩,⟨(R u107 Z2440 107),(R Z6346 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3505,(R Z6901 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z7742 u28 28),(R (R u78 Z700 78) u80 80)⟩,⟨Z1845,Z5707,Z1845,Z1845⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6512 u88 88),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3737,Z7062,Z3737,Z3737⟩⟩,⟨⟨(R Z968 u84 84),(R Z5243 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5957 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R (R Z6720 u68 68) u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z3903 u84 84),(R (R Z7196 u75 75) u80 80),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4308 u26 26) u90 90),(R Z7417 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1392 u75 75),(R (R Z5377 u26 26) u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2316 u61 61),(R (R Z6194 u28 28) u75 75),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3324,(R (R (R Z6829 u28 28) u68 68) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z402 1),(R Z4694 u117 117),(R Z7590 u28 28),(R u1 Z402 1)⟩,⟨(R u65 Z1694 65),Z5603,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2485 108),(R Z6378 u18 18),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3550,Z6929,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R Z5128 u84 84),Z7776,(R u71 Z745 71)⟩,⟨Z1897,(R Z5739 u117 117),Z1897,Z1897⟩,⟨(R u62 Z2777 62),(R Z6550 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3776,(R Z7096 u88 88),Z3776,Z3776⟩⟩,⟨⟨Z1080,Z5271,Z1080,Z1080⟩,⟨(R u120 Z2068 120),(R (R Z5990 u28 28) u68 68),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z3045 121),(R Z6740 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4010,(R Z7232 u75 75),Z4010,Z4010⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4030,(R (R Z7248 u28 28) u75 75),(R u1 Z7 1)⟩,⟨Z1107,Z5286,Z1107,Z1107⟩,⟨(R u120 Z2075 120),(R Z6000 u68 68),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3057 121),(R Z6747 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4324,(R (R Z7437 u80 80) u88 88),(R Z268 u14 14)⟩,⟨Z1439,(R (R Z5391 u26 26) u90 90),Z1439,Z1439⟩,⟨Z2332,(R Z6206 u75 75),Z2332,Z2332⟩,⟨Z3339,(R (R Z6834 u68 68) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z422 65),(R Z4719 u117 117),Z7597,(R u65 Z422 65)⟩,⟨(R u65 Z1704 65),Z5610,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2504 u80 80),(R Z6400 u18 18),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3589,(R Z6939 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z775,(R Z5142 u84 84),Z7800,Z775⟩,⟨Z1919,Z5752,Z1919,Z1919⟩,⟨(R u62 Z2792 62),Z6572,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3784,Z7102,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4170 u84 84),(R Z7275 u75 75),(R u65 Z26 65)⟩,⟨(R u7 Z1146 7),(R Z5309 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z6056,Z2136,Z2136⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6767 u68 68),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4467,(R Z7469 u80 80),(R u7 Z308 7)⟩,⟨(R u126 Z1541 126),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),(R Z6256 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,(R Z6858 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z514,(R (R Z4793 u26 26) u90 90),(R Z7649 u28 28),Z514⟩,⟨Z1756,Z5645,Z1756,Z1756⟩,⟨(R u116 Z2589 116),Z6430,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3645,(R Z6984 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5183 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R Z5785 u117 117),Z1954,Z1954⟩,⟨Z2869,Z6626,Z2869,Z2869⟩,⟨Z3837,(R Z7132 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4234,Z7336,(R u65 Z66 65)⟩,⟨(R Z1205 u56 56),(R (R Z5344 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6118,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6788 u68 68) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4530,(R (R Z7515 u18 18) u88 88),(R u71 Z327 71)⟩,⟨(R Z1600 u93 93),(R Z5460 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2426 u43 43),(R (R Z6308 u80 80) u88 88),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,Z6888,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z629 78),Z4903,(R Z7712 u88 88),(R u78 Z629 78)⟩,⟨(R u107 Z1805 107),Z5681,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2649 116),Z6484,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3689,(R (R Z7039 u18 18) u75 75),Z3689,Z3689⟩⟩,⟨⟨Z932,Z5209,Z932,Z932⟩,⟨(R u7 Z1992 7),(R Z5848 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z6680,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3877,(R Z7179 u75 75),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4286 u26 26) u90 90),Z7383,Z160⟩,⟨(R Z1364 u28 28),(R (R Z5363 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2281 108),Z6168,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6811 u68 68),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4647,(R Z7558 u18 18),(R u7 Z343 7)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5505 u117 117),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2451,(R Z6356 u18 18),Z2451,Z2451⟩,⟨Z3519,(R (R Z6907 u28 28) u75 75),Z3519,Z3519⟩⟩,⟨⟨Z705,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z7749 u28 28),Z705⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5713 u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2723,(R Z6530 u88 88),Z2723,Z2723⟩,⟨Z3752,(R Z7075 u80 80),Z3752,Z3752⟩⟩,⟨⟨Z1023,Z5256,Z1023,Z1023⟩,⟨Z2030,(R Z5966 u68 68),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6726 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z3947,(R (R (R Z7205 u18 18) u28 28) u75 75),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4123 u84 84),(R (R Z7252 u28 28) u75 75),(R u1 Z14 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5291,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u57 Z2089 57),(R Z6008 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R (R Z6751 u68 68) u75 75),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z284 78),Z4344,(R (R Z7446 u28 28) u80 80),(R u78 Z284 78)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5396 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2342,(R Z6214 u75 75),Z2342,Z2342⟩,⟨Z3353,(R (R Z6841 u28 28) u68 68),Z3353,Z3353⟩⟩,⟨⟨Z440,(R Z4767 u84 84),Z7606,Z440⟩,⟨Z1723,Z5616,Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R Z6408 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R (R Z6949 u18 18) u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z782 u14 14),(R Z5155 u84 84),Z7824,(R Z782 u14 14)⟩,⟨(R Z1923 u117 117),(R Z5764 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2838,Z6584,Z2838,Z2838⟩,⟨Z3792,Z7110,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4186 u84 84),(R Z7294 u80 80),(R u65 Z30 65)⟩,⟨(R u71 Z1169 71),(R (R Z5316 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2160 u44 44),Z6076,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3200 126),(R Z6773 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4486,(R Z7493 u18 18),(R u7 Z314 7)⟩,⟨(R u29 Z1554 29),Z5433,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 Z2388 126),Z6268,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3412,(R Z6864 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z546,(R (R Z4798 u26 26) u90 90),(R (R Z7689 u28 28) u88 88),Z546⟩,⟨Z1760,Z5652,Z1760,Z1760⟩,⟨Z2613,Z6446,Z2613,Z2613⟩,⟨Z3654,(R Z6995 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5193 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1965,Z5821,Z1965,Z1965⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6634,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨Z3859,Z7146,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4251,(R (R Z7343 u28 28) u88 88),(R u65 Z70 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6128 u88 88),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3247,(R (R Z6794 u18 18) u68 68),Z3247,Z3247⟩⟩,⟨⟨(R u71 Z331 71),Z4559,(R (R Z7523 u18 18) u28 28),(R u71 Z331 71)⟩,⟨Z1604,Z5467,Z1604,Z1604⟩,⟨Z2431,(R Z6318 u80 80),Z2431,Z2431⟩,⟨Z3471,Z6892,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z684 78),(R Z5068 u84 84),(R Z7733 u28 28),(R u78 Z684 78)⟩,⟨Z1819,(R Z5689 u117 117),Z1819,Z1819⟩,⟨Z2665,(R (R Z6496 u28 28) u88 88),Z2665,Z2665⟩,⟨Z3707,(R (R Z7043 u28 28) u75 75),Z3707,Z3707⟩⟩,⟨⟨Z941,Z5235,Z941,Z941⟩,⟨(R u7 Z1997 7),(R Z5864 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z6713 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3881,(R Z7185 u75 75),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4296 u26 26) u90 90),(R (R Z7403 u18 18) u80 80),Z164⟩,⟨Z1374,(R (R Z5368 u26 26) u90 90),Z1374,Z1374⟩,⟨(R u108 Z2294 108),(R (R Z6178 u18 18) u75 75),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 Z3306 126),(R Z6817 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,Z4666,Z7577,Z387⟩,⟨(R u1 Z1663 1),Z5591,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2469,(R (R Z6364 u18 18) u28 28),Z2469,Z2469⟩,⟨Z3528,(R Z6914 u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z714 7),(R Z5100 u84 84),(R Z7756 u28 28),(R u7 Z714 7)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5728 u117 117),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2735,(R Z6538 u28 28),Z2735,Z2735⟩,⟨Z3757,(R Z7081 u80 80),Z3757,Z3757⟩⟩,⟨⟨(R Z1070 u93 93),Z5261,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2052,(R (R Z5974 u18 18) u68 68),Z2052,Z2052⟩,⟨Z3018,(R Z6732 u68 68),Z3018,Z3018⟩,⟨Z3983,(R (R Z7212 u18 18) u75 75),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4138 u84 84),(R Z7259 u75 75),(R u1 Z18 1)⟩,⟨Z1129,Z5297,Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z6020 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z6756 u68 68) u75 75),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),Z4364,(R (R Z7452 u28 28) u80 80),(R u78 Z290 78)⟩,⟨(R u29 Z1459 29),(R (R Z5401 u26 26) u90 90),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2348,(R Z6230 u75 75),Z2348,Z2348⟩,⟨Z3372,(R (R Z6847 u28 28) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z467 78),Z4783,Z7613,(R u78 Z467 78)⟩,⟨Z1734,Z5632,Z1734,Z1734⟩,⟨(R u121 Z2547 121),Z6414,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R Z6961 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),(R Z5170 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z5772,Z1928,Z1928⟩,⟨(R Z2849 u56 56),Z6604,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3806,(R Z7121 u88 88),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4212,(R (R Z7310 u18 18) u28 28),(R u65 Z34 65)⟩,⟨(R u71 Z1175 71),(R (R Z5321 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2173 108),Z6092,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3206 126),(R (R Z6780 u68 68) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4506,(R (R Z7502 u18 18) u28 28),(R u71 Z318 71)⟩,⟨(R u29 Z1566 29),(R Z5439 u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6284,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3424,(R Z6871 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z557,Z4842,(R (R Z7694 u28 28) u88 88),Z557⟩,⟨Z1764,(R Z5659 u117 117),Z1764,Z1764⟩,⟨(R Z2635 u52 52),(R Z6456 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3663,Z7003,Z3663,Z3663⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5198 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1975 u118 118),Z5831,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2939 57),Z6650,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3863,Z7152,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4267 u26 26) u90 90),(R Z7356 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5353 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6136,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3259,(R (R Z6798 u18 18) u68 68),Z3259,Z3259⟩⟩,⟨⟨(R u7 Z335 7),Z4584,(R (R Z7528 u18 18) u28 28),(R u7 Z335 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5487,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2437,(R Z6328 u80 80),Z2437,Z2437⟩,⟨Z3500,Z6896,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z7738 u28 28),(R u78 Z695 78)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5696,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6506 u88 88),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3713,(R Z7048 u75 75),Z3713,Z3713⟩⟩,⟨⟨(R Z964 u84 84),Z5240,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2013 71),(R Z5910 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2959 121),(R (R Z6717 u18 18) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3885,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R Z7413 u28 28) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1389,(R (R Z5374 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2306,(R Z6188 u75 75),Z2306,Z2306⟩,⟨Z3320,(R Z6822 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z396 1),(R Z4679 u117 117),(R Z7582 u88 88),(R u1 Z396 1)⟩,⟨(R u1 Z1675 1),Z5600,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6372 u18 18),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3546,Z6925,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R Z5120 u84 84),(R Z7767 u28 28),(R u7 Z722 7)⟩,⟨Z1893,(R Z5734 u117 117),Z1893,Z1893⟩,⟨(R Z2743 u61 61),(R Z6545 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3762,(R Z7090 u18 18),Z3762,Z3762⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5267,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 Z2059 120),(R Z5984 u68 68),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3029 57),(R (R Z6737 u68 68) u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z3998,(R Z7221 u75 75),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4161 u84 84),(R Z7267 u75 75),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),Z5302,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6032,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R (R Z6761 u68 68) u75 75),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4439,(R Z7462 u80 80),(R u7 Z302 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z5407 u26 26) u90 90),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u62 Z2360 62),Z6244,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3378,(R Z6853 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4788 u26 26) u90 90),(R Z7637 u88 88),(R u78 Z484 78)⟩,⟨Z1744,Z5637,Z1744,Z1744⟩,⟨(R Z2581 u52 52),Z6422,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3633,(R Z6972 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5174 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1945,Z5777,Z1945,Z1945⟩,⟨(R u120 Z2858 120),Z6610,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3824,(R Z7128 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4227,Z7326,(R u1 Z39 1)⟩,⟨Z1193,(R (R Z5326 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6108,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3229,(R (R Z6784 u68 68) u80 80),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z322 71),Z4516,(R Z7506 u18 18),(R u71 Z322 71)⟩,⟨Z1588,Z5452,Z1588,Z1588⟩,⟨Z2409,(R Z6298 u80 80),Z2409,Z2409⟩,⟨Z3430,(R Z6884 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R u29 Z615 29),Z4881,(R Z7706 u88 88),(R u29 Z615 29)⟩,⟨Z1788,Z5666,Z1788,Z1788⟩,⟨(R u116 Z2645 116),Z6469,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3670,Z7024,Z3670,Z3670⟩⟩,⟨⟨Z922,(R (R Z5203 u26 26) u90 90),Z922,Z922⟩,⟨(R u7 Z1984 7),Z5838,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6662,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3873,Z7158,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4276 u26 26) u90 90),Z7367,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1358,(R (R Z5358 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6149,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3291 126),(R (R Z6807 u68 68) u88 88),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4627,(R Z7546 u18 18),(R u7 Z339 7)⟩,⟨Z1639,Z5494,Z1639,Z1639⟩,⟨Z2441,(R Z6348 u80 80),Z2441,Z2441⟩,⟨Z3506,(R (R Z6903 u18 18) u75 75),Z3506,Z3506⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z7743 u28 28),(R (R u78 Z701 78) u80 80)⟩,⟨(R u108 Z1846 108),Z5709,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6514 u88 88),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3738,(R Z7070 u80 80),Z3738,Z3738⟩⟩,⟨⟨Z969,Z5246,Z969,Z969⟩,⟨(R u71 Z2021 71),(R Z5958 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3915,(R (R Z7197 u75 75) u80 80),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4310 u26 26) u90 90),(R Z7427 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1393 u75 75),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2318 u61 61),(R (R Z6196 u28 28) u75 75),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3326,(R (R Z6830 u68 68) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z404 1),Z4702,(R Z7591 u28 28),(R u1 Z404 1)⟩,⟨(R u65 Z1695 65),(R Z5604 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2486 108),(R Z6380 u18 18),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3551,Z6931,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z746 71),(R Z5130 u84 84),Z7777,(R u71 Z746 71)⟩,⟨Z1898,Z5741,Z1898,Z1898⟩,⟨(R u62 Z2780 62),(R Z6558 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3778,(R Z7097 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z1092,(R Z5273 u117 117),Z1092,Z1092⟩,⟨Z2069,(R (R Z5992 u28 28) u68 68),Z2069,Z2069⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6741 u68 68),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨Z4018,(R (R Z7240 u75 75) u88 88),Z4018,Z4018⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37158 ok37158)
