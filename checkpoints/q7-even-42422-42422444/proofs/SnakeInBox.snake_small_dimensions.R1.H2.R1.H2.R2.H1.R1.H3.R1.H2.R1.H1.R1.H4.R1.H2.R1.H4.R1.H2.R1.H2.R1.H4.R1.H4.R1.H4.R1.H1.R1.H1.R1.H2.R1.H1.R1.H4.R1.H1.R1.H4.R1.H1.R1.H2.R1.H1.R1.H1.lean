import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s41853 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244363) (lf 6051198665889813790732) (lf 90117)) (node (lf 2617548835) (lf 9329000524) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 9150404810258172526636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135255904018658) (lf 1117019159478976588) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1155211) (lf 3219847) (lf 6125057707475405668378) (lf 1155211)) (node (lf 94569476931722) (lf 1117018059967332363) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698586323) (lf 8486367065097252634678) (lf 14698586323) (lf 14698586323)) (node (lf 131957436235982) (lf 138000118751274) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10182981046450943836164) (lf 131950724382760) (lf 972888582535184458) (lf 10182981046450943836164)) (node (lf 3959840803) (lf 1035913683047907356) (lf 3959840803) (lf 3959840803)) (node (lf 15101272277) (lf 119860189937722) (lf 15101272277) (lf 15101272277)) (node (lf 136905708208312) (lf 1130525562327777302) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10404368996933625331722) (lf 125353654517818) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4362477601) (lf 1008911876090232872) (lf 4362477601) (lf 4362477601)) (node (lf 1008928926708973774) (lf 8855419045659984740416) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326231) (lf 138003608961118) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138823) (lf 3359063) (lf 6125012663782550487052) (lf 1138823)) (node (lf 55528357437477) (lf 1080980466318344203) (lf 55528357437477) (lf 55528357437477)) (node (lf 100344827939109294114947084) (lf 9150449846254446313516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621357445350457384) (lf 8486529211176512684116) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 385035) (lf 774704907143184412) (lf 828759098794573850) (lf 385035)) (node (lf 97318390292621) (lf 85765799608348) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330785941) (lf 1026920777310109750) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507057660081) (lf 1130514566271811592) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 1008900883859898412) (lf 1237015) (lf 1237015)) (node (lf 3691405351) (lf 8486511165991677591580) (lf 3691405351) (lf 3691405351)) (node (lf 12765570287955625000986) (lf 1008923970718318650) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 909407) (lf 1130534358689366042) (lf 909407) (lf 909407))) (node (node (lf 18143888187405) (lf 954868683447631936) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 116553870311464) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 136352864600140) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227941) (lf 1071978764957499486) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 6494019602851450667020) (lf 1409392645)) (node (lf 10847144912192706764834) (lf 1117010363385823243) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14966972619) (lf 1116987273641558060) (lf 14966972619) (lf 14966972619)) (node (lf 7584194667) (lf 9150621006130030886998) (lf 7584194667) (lf 7584194667))) (node (node (lf 11879456909) (lf 85771235967004) (lf 6494001601647080685604) (lf 11879456909)) (node (lf 401455) (lf 8855211860285916020764) (lf 401455) (lf 401455)) (node (lf 6376054807) (lf 8265123229802647207990) (lf 6376054807) (lf 6376054807)) (node (lf 2056439) (lf 1130500272888872972) (lf 2056439) (lf 2056439))) (node (node (lf 10805764245) (lf 100064886882358) (lf 10805764245) (lf 10805764245)) (node (lf 12953526455) (lf 1026915279751708712) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 1080990361923141690) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 1130514568150859812) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084556) (lf 105562445267008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907571875973) (lf 1026938369496236072) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746396616225063072) (lf 1026943873765376096) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3178801) (lf 7453178234893030866952) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3539307) (lf 7969687075554907602964) (lf 1237127)) (node (lf 3288670245) (lf 1035951068658057312) (lf 3288670245) (lf 3288670245)) (node (lf 132505178546321) (lf 954863182198292534) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856929871) (lf 1117015860944126048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5570256915) (lf 9328754728) (lf 909828290939273254) (lf 5570256915)) (node (lf 62126769446953) (lf 1116978477548388380) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769429) (lf 1080963973644107830) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 936830094205911060) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458889) (lf 1116992771199516683) (lf 12416458889) (lf 12416458889)) (node (lf 4362575917) (lf 105557411708968) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1008911876090331200) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 1130511270018580522) (lf 3211535) (lf 3211535))) (node (node (lf 10805829789) (lf 126457259802635) (lf 10805829789) (lf 10805829789)) (node (lf 119310502109321) (lf 1080989262411497512) (lf 119310502109321) (lf 119310502109321)) (node (lf 129757741858980) (lf 116555346772044) (lf 129757741858980) (lf 129757741858980)) (node (lf 3506497) (lf 828755799051681800) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3457357) (lf 828743704692031500) (lf 155659)) (node (lf 6644129827) (lf 963886877550231636) (lf 6644129827) (lf 6644129827)) (node (lf 113263322349706) (lf 981879282807029804) (lf 113263322349706) (lf 113263322349706)) (node (lf 135255904018598) (lf 8043744303011894837332) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 1155085) (lf 3441021) (lf 7231871359099246788634) (lf 1155085)) (node (lf 33538393350187) (lf 1080990361923141643) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430134467) (lf 954873084379824182) (lf 14430134467) (lf 14430134467)) (node (lf 62129856946257) (lf 138003608412254) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408787) (lf 819749699509993516) (lf 8781650089261079969866) (lf 14295408787)) (node (lf 1466515) (lf 8265096193911231774748) (lf 1466515) (lf 1466515)) (node (lf 136904298930377) (lf 131954818023482) (lf 136904298930377) (lf 136904298930377)) (node (lf 892989) (lf 1130494776270176282) (lf 892989) (lf 892989))) (node (node (lf 120407194837147) (lf 9329000506) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197630113) (lf 1080969471201902632) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008928926440472734) (lf 8855464081656258527296) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277083) (lf 1130534361507938372) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3277145) (lf 7231817308207136849932) (lf 1204363)) (node (lf 125905692565667) (lf 1117009265149542484) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 1035937877001551916) (lf 5436465227) (lf 5436465227)) (node (lf 61030211084363) (lf 1117009263874359380) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1187979) (lf 864776894657298443) (lf 999900282681540634) (lf 1187979)) (node (lf 130303739125901) (lf 981870486713860124) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330671253) (lf 1116992771199696950) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919390896) (lf 1130525561388253192) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1252047979033059346) (lf 94567328989228) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 135802102669479) (lf 9150611967044938924060) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350227) (lf 1035947767908483130) (lf 122610379350227) (lf 122610379350227)) (node (lf 17249018049) (lf 792721503199559712) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 981890277923356683) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235375299) (lf 126450682921000) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 1026937276695609428) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 6272523563778688778248) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 7969759128750899150860) (lf 4630814725)) (node (lf 100066766635142) (lf 1026940571136852058) (lf 100066766635142) (lf 100066766635142)) (node (lf 1712209) (lf 8855419034664868462636) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 8486529214475047567450) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940553) (lf 1116978478823964700) (lf 6494019616045590200356) (lf 14026940553)) (node (lf 7449468971) (lf 819740899189112860) (lf 7449468971) (lf 7449468971)) (node (lf 135804653084887) (lf 8855419040162426601526) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 1130517865075179532) (lf 2056419) (lf 2056419))) (node (node (lf 10805764233) (lf 963870385144250422) (lf 10805764233) (lf 10805764233)) (node (lf 16711688377) (lf 864791188308672552) (lf 16711688377) (lf 16711688377)) (node (lf 6241869901) (lf 1117024657037197370) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 1130496976098770982) (lf 3211529) (lf 3211529))) (node (node (lf 10805829783) (lf 1116998268757737483) (lf 10805829783) (lf 10805829783)) (node (lf 1026930679425286276) (lf 1008926169741606952) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504023779) (lf 1035953272043389028) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 6493992579054663139336) (lf 3326257) (lf 3326257)))) (node (node (node (lf 17716813828) (lf 3408241) (lf 7453232284685629177876) (lf 17716813828)) (node (lf 32438747504683) (lf 1080987064931844192) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080978823360086160) (lf 1026920777309962294) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7584211023) (lf 1117018059967381604) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 117657073008680) (lf 1071957877524906022) (lf 12013707411)) (node (lf 11216124835161333678120) (lf 9150449837458353291292) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 123709622509781) (lf 105558217064506) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798679) (lf 1130534358286712852) (lf 7986798679) (lf 7986798679))) (node (node (lf 828750302433935496) (lf 105562444922938) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362559535) (lf 119852807700520) (lf 4362559535) (lf 4362559535)) (node (lf 53332690034775) (lf 8412670166292385923136) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 1130525563669954602) (lf 3326223) (lf 3326223))) (node (node (lf 15100813471) (lf 136352864755832) (lf 15100813471) (lf 15100813471)) (node (lf 114362699776136) (lf 1117019159478976552) (lf 114362699776136) (lf 114362699776136)) (node (lf 1892455) (lf 1026940568519524428) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 828759097586614280) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 7969660049559096819724) (lf 548883)) (node (lf 15235063971) (lf 1008922873824018516) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1116987273641410604) (lf 44535388921925) (lf 44535388921925)) (node (lf 6913040425) (lf 9150548947436481200212) (lf 6913040425) (lf 6913040425))) (node (node (lf 9887797112474035109892) (lf 3359103) (lf 6494019610548032061466) (lf 9887797112474035109892)) (node (lf 26941055082509) (lf 131948912394251) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 1035937877672640566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584194641) (lf 1130485978969063432) (lf 7584194641) (lf 7584194641))) (node (node (lf 1286293) (lf 864785695783780396) (lf 1286293) (lf 1286293)) (node (lf 12013838485) (lf 8265105201110486532124) (lf 12013838485) (lf 12013838485)) (node (lf 9150593986187843240136) (lf 123151745384506) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2056429) (lf 138001058578458) (lf 2056429) (lf 2056429))) (node (node (lf 981871590655615114) (lf 136347495383051) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 140750441808032) (lf 117661166649384) (lf 140750441808032) (lf 140750441808032)) (node (lf 53332690018337) (lf 9150620994035402981440) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490077) (lf 999910175803162698) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3440987) (lf 8191048000041778364428) (lf 1597587)) (node (lf 125905692565637) (lf 1008923973604081750) (lf 125905692565637) (lf 125905692565637)) (node (lf 647243) (lf 954857684640301100) (lf 647243) (lf 647243)) (node (lf 61030076604459) (lf 8412724221582542372950) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 954848891969896476) (lf 7969903251635556663322) (lf 1302667)) (node (lf 130303739076749) (lf 85769020833820) (lf 130303739076749) (lf 130303739076749)) (node (lf 990909030104334484) (lf 8855392018564662329398) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958563) (lf 1130485979237498892) (lf 958563) (lf 958563))) (node (node (lf 14429642899) (lf 100064618299446) (lf 14429642899) (lf 14429642899)) (node (lf 1107986675685277862) (lf 9150666010240467468316) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610245066955) (lf 1026943867054456890) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 1130517866417356832) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 1008911878976176192) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953868503918561476612) (lf 963886874261880872) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709890896033) (lf 981902379933450326) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244331) (lf 8191020976244990836744) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 972878683977744396) (lf 13221568645)) (node (lf 1035927981061849222) (lf 119853881704459) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513271052884099148) (lf 1035922479409578028) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 7315693613) (lf 8855473103149164445786) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252833928) (lf 100064886702120) (lf 1071957877390688292) (lf 7674638256168252833928)) (node (lf 1450033) (lf 9150404801462079504412) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 8855446061760190873654) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859763) (lf 1130485979774369812) (lf 1859763) (lf 1859763))) (node (node (lf 14563860617) (lf 1008906381418037302) (lf 14563860617) (lf 14563860617)) (node (lf 4094124059) (lf 963870381587218472) (lf 4094124059) (lf 4094124059)) (node (lf 6510321693) (lf 981894682815184960) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 1130514568285077542) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 116561655423060) (lf 14966579351) (lf 14966579351)) (node (lf 6912925763) (lf 1117012562409111592) (lf 6912925763) (lf 6912925763)) (node (lf 15504007331) (lf 1080990367828803686) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 8781388844198808289288) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490004101) (lf 3506547) (lf 828753600967917590) (lf 13490004101)) (node (lf 58827831894059) (lf 1117015860944044043) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 1116992771199549494) (lf 1728595) (lf 1728595)) (node (lf 7449960527) (lf 9150666050922397696102) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161207443) (lf 123154631229480) (lf 828759099868315690) (lf 14161207443)) (node (lf 105564995944592) (lf 1008916278163537948) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709622509769) (lf 1008911876090232890) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781975) (lf 1130494776001740822) (lf 16577781975) (lf 16577781975))) (node (node (lf 972878685320429704) (lf 5100748811) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 3959873583) (lf 7114014760) (lf 3959873583) (lf 3959873583)) (node (lf 12913153249393756520526) (lf 8043744292016778559552) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227925) (lf 1130517867491098672) (lf 3227925) (lf 3227925))) (node (node (lf 15100813469) (lf 119856096297036) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 819749694074175532) (lf 1663051) (lf 1663051)) (node (lf 843815) (lf 123152416637004) (lf 843815) (lf 843815)) (node (lf 3162439) (lf 936849886690279432) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 6272568601973985820684) (lf 1138821)) (node (lf 12013887651) (lf 1035944471588290644) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 8265006130714777223212) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121098341) (lf 8412724220483030745172) (lf 8121098341) (lf 8121098341))) (node (node (lf 702640716170477700) (lf 3506559) (lf 7674611231267590848538) (lf 702640716170477700)) (node (lf 90673421238059478307651596) (lf 1117024657037197323) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632852) (lf 954863182198439990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 1130494775062216712) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1745045) (lf 954857688062918700) (lf 1745045) (lf 1745045)) (node (lf 101167016476820) (lf 8486484144393913319452) (lf 101167016476820) (lf 101167016476820)) (node (lf 52232909905995) (lf 1008922871206674490) (lf 52232909905995) (lf 52232909905995)) (node (lf 1941725) (lf 1130517866014703642) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236565) (lf 109964048818240) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 126457259802664) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517664) (lf 116561655005260) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244321) (lf 1130525566220091472) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3162463) (lf 7453223273088327909388) (lf 872488965)) (node (lf 30239321546787) (lf 117657073172566) (lf 30239321546787) (lf 30239321546787)) (node (lf 909391) (lf 1026915279751970860) (lf 909391) (lf 909391)) (node (lf 13355938164705535279146) (lf 8486529212276024311894) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1695903) (lf 1008892087766876188) (lf 828753601639006240) (lf 1695903)) (node (lf 1062944631225090188) (lf 7084324429206577840156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376071255) (lf 8486466144289054965814) (lf 6376071255) (lf 6376071255)) (node (lf 974931) (lf 1130493675819008012) (lf 974931) (lf 974931))) (node (node (lf 118208171532435) (lf 864791188308672523) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107986125593821334) (lf 109962705862696) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675210) (lf 1035953265466703930) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 1130494776941264932) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682637) (lf 1035933476472012864) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907571876035) (lf 1080980466318344232) (lf 125907571876035) (lf 125907571876035)) (node (lf 8302034753247350751392) (lf 1080981571735781462) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440941) (lf 8191029983444245594120) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 8781559983183671934988) (lf 11074183301)) (node (lf 26940786663433) (lf 1117012562409111563) (lf 26940786663433) (lf 26940786663433)) (node (lf 132505178595529) (lf 9150666019036560490540) (lf 132505178595529) (lf 132505178595529)) (node (lf 15906676909) (lf 8486529217773582450784) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 105562444922920) (lf 7969786164642314584102) (lf 1812127763)) (node (lf 62126769446959) (lf 981870486714007580) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777753) (lf 9150611981338590085174) (lf 1777753) (lf 1777753)) (node (lf 958565) (lf 1130494775867523092) (lf 958565) (lf 958565))) (node (node (lf 14563942549) (lf 100062672109579) (lf 14563942549) (lf 14563942549)) (node (lf 11584825526706189451290) (lf 1035927976698888232) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305051) (lf 1080973874617516096) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 1130534359494672422) (lf 3260685) (lf 3260685))) (node (node (lf 158333969637404) (lf 123158725189728) (lf 158333969637404) (lf 158333969637404)) (node (lf 179227241136206) (lf 1080987063388209192) (lf 179227241136206) (lf 179227241136206)) (node (lf 107598678076771388835266596) (lf 1117024662405972080) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 7453232278088559411208) (lf 3309887) (lf 3309887)))) (node (node (node (lf 106507) (lf 3424633) (lf 6272613645666841002010) (lf 106507)) (node (lf 90068884532267570048622602) (lf 125351439925259) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 7896071254737473241142) (lf 6107619411) (lf 6107619411)) (node (lf 131957436235982) (lf 137999045009434) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1220629) (lf 126453166161960) (lf 7969903260431649685546) (lf 1220629)) (node (lf 131954281685136) (lf 954848888547278876) (lf 131954281685136) (lf 131954281685136)) (node (lf 14564384969) (lf 1080969471201902650) (lf 14564384969) (lf 14564384969)) (node (lf 1693419988264583256) (lf 1130514567211335702) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50029725442067) (lf 117657073008698) (lf 50029725442067) (lf 50029725442067)) (node (lf 1432179869768663086) (lf 105558217064488) (lf 1432179869768663086) (lf 1432179869768663086)) (node (lf 123710025162959) (lf 8265123235300205346880) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211543) (lf 1130534360165761072) (lf 3211543) (lf 3211543))) (node (node (lf 15101075617) (lf 125353654517836) (lf 15101075617) (lf 15101075617)) (node (lf 58829979623499) (lf 8043600165833586163756) (lf 58829979623499) (lf 58829979623499)) (node (lf 65428391780391) (lf 1080989262411497548) (lf 65428391780391) (lf 65428391780391)) (node (lf 3293511) (lf 8191264170624869285896) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 6124985642184786214924) (lf 155653)) (node (lf 2885984291) (lf 131950724382796) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 864785690750566444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720846502) (lf 131948912394316) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1269899) (lf 3375485) (lf 6272640667264605274138) (lf 1269899)) (node (lf 11476942986) (lf 1117018061242564708) (lf 11476942986) (lf 11476942986)) (node (lf 14295916739) (lf 864791191127326774) (lf 14295916739) (lf 14295916739)) (node (lf 16040902862) (lf 138000521404464) (lf 16040902862) (lf 16040902862))) (node (node (lf 1243039678052057092) (lf 136348502523944) (lf 999917876880851032) (lf 1243039678052057092)) (node (lf 3959840787) (lf 1080949679992700956) (lf 3959840787) (lf 3959840787)) (node (lf 136903762026697) (lf 123158724870202) (lf 136903762026697) (lf 136903762026697)) (node (lf 140754200232120) (lf 1130534358420930582) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10404369013426366930954) (lf 126450682773515) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 35738221944865) (lf 1026926274868150312) (lf 35738221944865) (lf 35738221944865)) (node (lf 8265145767599913156766) (lf 9150566950839874437184) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162395) (lf 138004682702958) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3490135) (lf 6272586616372495335436) (lf 1204359)) (node (lf 10773096719422698307588) (lf 1080980468130512980) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100344827939107644646129676) (lf 109962706124844) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621361843396968488) (lf 8855464092651374805076) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 647179) (lf 819740903416971292) (lf 7674638252865355120666) (lf 647179)) (node (lf 130304007577771) (lf 109961632088092) (lf 130304007577771) (lf 130304007577771)) (node (lf 117112149942421) (lf 1035927976699068470) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419117745) (lf 1130517864806744072) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 47832446984211) (lf 1026915282369413164) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691307031) (lf 8855446047466539712540) (lf 3691307031) (lf 3691307031)) (node (lf 12765570287955624935450) (lf 1117010363385823290) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 210014640652382) (lf 1130493677161185312) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 33537319477261) (lf 963875882433953856) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161584323) (lf 119852807847976) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 963886881912307796) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162407) (lf 1130534363252768862) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 828755799320117260) (lf 2483134469)) (node (lf 10847144912193109426215) (lf 1117010364661170262) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 16040714443) (lf 954857686116761644) (lf 16040714443) (lf 16040714443)) (node (lf 7315742821) (lf 1117010363385987158) (lf 7315742821) (lf 7315742821))) (node (node (lf 14026940557) (lf 1080949679992307723) (lf 828753601907441700) (lf 14026940557)) (node (lf 7449485359) (lf 9150359765465805717532) (lf 7449485359) (lf 7449485359)) (node (lf 7986667543) (lf 8412697182392592056374) (lf 7986667543) (lf 7986667543)) (node (lf 2023651) (lf 101164465954828) (lf 2023651) (lf 2023651))) (node (node (lf 10134659209) (lf 954863185621057590) (lf 10134659209) (lf 10134659209)) (node (lf 136902151184567) (lf 94565113888808) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 1117019159478976570) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 1130517866685792292) (lf 3482023) (lf 3482023))) (node (node (lf 990878240020267148) (lf 1080969471201902603) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 1035945568885194792) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 1035951073020133472) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 8191047997842755108872) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3211631) (lf 8781343814799604269076) (lf 1368199)) (node (lf 2751766537) (lf 1035951066443415563) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353681) (lf 963870381587251254) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856929839) (lf 8855473108646722584676) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 82814444134824463330082835) (lf 116557292929064) (lf 936849888703545382) (lf 82814444134824463330082835)) (node (lf 11215908654132681343016) (lf 8043645193033766928412) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1549291054346977364) (lf 1116992771199942710) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8121147447) (lf 1130517865612050452) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942537) (lf 1116992772475125814) (lf 14563942537) (lf 14563942537)) (node (lf 4362575901) (lf 13422247976) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 105560230428736) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 1130514568553513002) (lf 3244303) (lf 3244303))) (node (node (lf 106113677910173) (lf 126457260105830) (lf 106113677910173) (lf 106113677910173)) (node (lf 119311039013001) (lf 1117018059967332392) (lf 119311039013001) (lf 119311039013001)) (node (lf 125909249589412) (lf 1080980466318344268) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522881) (lf 7231889363602151653384) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3490125) (lf 7231790286609372577804) (lf 286731)) (node (lf 11208532131) (lf 963886877818667092) (lf 11208532131) (lf 11208532131)) (node (lf 119860593516682) (lf 1026915279751823404) (lf 119860593516682) (lf 119860593516682)) (node (lf 1108016365720846502) (lf 8265105231896812109908) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42333143932933) (lf 3473789) (lf 7453232287984164061210) (lf 42333143932933)) (node (lf 26941055131661) (lf 1080990363735162982) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 963880283634581558) (lf 14430134419) (lf 14430134419)) (node (lf 7584211025) (lf 138004682154094) (lf 7584211025) (lf 7584211025))) (node (node (lf 10537312403) (lf 94561892663307) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 8412670146501176623132) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 136352864600122) (lf 15101272265) (lf 15101272265)) (node (lf 761917) (lf 1130496975293464602) (lf 761917) (lf 761917))) (node (node (lf 120407060603027) (lf 131948912001035) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115221553312) (lf 1116998268757737512) (lf 106115221553312) (lf 106115221553312)) (node (lf 1004422578034032798) (lf 9150611986836148224064) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326235) (lf 936859781019861066) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335435) (lf 3342681) (lf 7453178237092054122508) (lf 1335435)) (node (lf 15369281699) (lf 981902375571374166) (lf 15369281699) (lf 15369281699)) (node (lf 663631) (lf 109962706370604) (lf 663631) (lf 663631)) (node (lf 61030211084331) (lf 9150666041026793046100) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187975) (lf 864776899690758172) (lf 1071957876719599642) (lf 1187975)) (node (lf 97318390243469) (lf 1008892084880736284) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573217476) (lf 8265096208204882935862) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445818464107209818288) (lf 1130534357481406472) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 152837888065559) (lf 1080958477897957420) (lf 152837888065559) (lf 152837888065559)) (node (lf 100617327796375) (lf 8855473069064303984668) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350219) (lf 119853881704506) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248952545) (lf 1130500274231050272) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663780156267462668) (lf 981890281211904064) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1017928978064244931) (lf 7114162216) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025113761) (lf 1035944475950366804) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 7453115184498247565320) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 8191120057635816423436) (lf 9463472261)) (node (lf 126455045701766) (lf 1035947770123173978) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192783) (lf 9150566939844758159404) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194637) (lf 8855464095949909688410) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 94567060045864) (lf 828755800930730020) (lf 11879587985)) (node (lf 385063) (lf 8043600157037493141532) (lf 385063) (lf 385063)) (node (lf 122610110881943) (lf 9150566945342316298294) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 999876090942701580) (lf 2056403) (lf 2056403))) (node (node (lf 12416458903) (lf 981884783653765174) (lf 12416458903) (lf 12416458903)) (node (lf 2039993) (lf 109963377033256) (lf 2039993) (lf 2039993)) (node (lf 6241869853) (lf 109964048302144) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 1130500274633703462) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 1116998270033264704) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 1026940568519524392) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 1080989268317175908) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 828752500516749320) (lf 3359035) (lf 3359035)))) (node (node (node (lf 145138219294724) (lf 3457393) (lf 6494019607249497178132) (lf 145138219294724)) (node (lf 58827026571307) (lf 1080987063388209163) (lf 58827026571307) (lf 58827026571307)) (node (lf 1080987069898670224) (lf 1035927976698921014) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584210991) (lf 9150666049822886068324) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 119856096297000) (lf 7969903258232626429990) (lf 14161191059)) (node (lf 132504104607917) (lf 109961632383004) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441764553) (lf 954868679756480570) (lf 119311441764553) (lf 119311441764553)) (node (lf 16712130791) (lf 1130488178931875862) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490509791368) (lf 13422878778) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 532539) (lf 123151745237032) (lf 532539) (lf 532539)) (node (lf 6510338139) (lf 8486457142587358347328) (lf 6510338139) (lf 6510338139)) (node (lf 3424531) (lf 1130534359763107882) (lf 3424531) (lf 3424531))) (node (node (lf 123708011454623) (lf 116557292929100) (lf 123708011454623) (lf 123708011454623)) (node (lf 118760746287240) (lf 131948912394280) (lf 118760746287240) (lf 118760746287240)) (node (lf 843875) (lf 1080983764853276748) (lf 843875) (lf 843875)) (node (lf 3227973) (lf 7674638242969750470664) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3260753) (lf 8191020978444014092300) (lf 548899)) (node (lf 11476983971) (lf 1008922874092453972) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 900825490133614636) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121098343) (lf 8265123246295321624660) (lf 8121098343) (lf 8121098343))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 828755800259641370) (lf 9887797121270128132100)) (node (lf 59926672416805) (lf 131950724382826) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 109963377459254) (lf 1744981) (lf 1744981)) (node (lf 7583965233) (lf 1130488177992351752) (lf 7583965233) (lf 7583965233))) (node (node (lf 14295474325) (lf 109962705862667) (lf 14295474325) (lf 14295474325)) (node (lf 12416491669) (lf 9150548916650155622428) (lf 12416491669) (lf 12416491669)) (node (lf 1794139) (lf 126450682921018) (lf 1794139) (lf 1794139)) (node (lf 2056413) (lf 1130511268944838682) (lf 2056413) (lf 2056413))) (node (node (lf 981870491076804746) (lf 136348770959418) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1153027619828400288) (lf 119860189937704) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332689952801) (lf 1080969471202246720) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522845) (lf 1130525565817438282) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3473755) (lf 8781343810401557757964) (lf 1597603)) (node (lf 15369281669) (lf 1035945571099918422) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 963864884029259820) (lf 6375989323) (lf 6375989323)) (node (lf 58830516477995) (lf 8486511197877514797142) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695883) (lf 954848892238331932) (lf 7969930273233320935450) (lf 1695883)) (node (lf 792728653582860428) (lf 1080949679992406044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990910679573102740) (lf 9150539923744552026166) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 958547) (lf 1130488178260787212) (lf 958547) (lf 958547))) (node (node (lf 12282224791) (lf 100059450884107) (lf 12282224791) (lf 12282224791)) (node (lf 1107986675685277846) (lf 819749693805658152) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122610245066907) (lf 1035951066443415610) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 1130522264463933472) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 1026926277217255488) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940561512599404548) (lf 1008922871206674472) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345441489) (lf 1008923977697722454) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260715) (lf 6272568599774962565128) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 7674755338759085572108) (lf 10000375941)) (node (lf 26940786663461) (lf 119856096428122) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716473473078771788) (lf 9150620983040286703660) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7315497005) (lf 1080983764853407834) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 9060171816) (lf 828755801064947750) (lf 1204243)) (node (lf 26941189365801) (lf 864776894657544220) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108004270019068054) (lf 9150593966940080570422) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1728691) (lf 1130488178797658132) (lf 1728691) (lf 1728691))) (node (node (lf 14564139159) (lf 1026920779927552054) (lf 14564139159) (lf 14564139159)) (node (lf 3959840811) (lf 981884780365135912) (lf 3959840811) (lf 3959840811)) (node (lf 6241820749) (lf 1008916280579457088) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 1130517866820010022) (lf 3178765) (lf 3178765))) (node (node (lf 999887088878043286) (lf 116561655005195) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 179226167328834) (lf 1026943867054456872) (lf 179226167328834) (lf 179226167328834)) (node (lf 1876069) (lf 1117019164847833190) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 6272640657369000624136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13490069641) (lf 3252619) (lf 6494019608349008805910) (lf 13490069641)) (node (lf 58827831861283) (lf 1117015862219309152) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839167571) (lf 900825490804703286) (lf 5839167571) (lf 5839167571)) (node (lf 7449927759) (lf 1117024657037197418) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 125353386082344) (lf 7453277332776530870314) (lf 12013756563)) (node (lf 131954281685164) (lf 1035937875927810076) (lf 131954281685164) (lf 131954281685164)) (node (lf 136904298930391) (lf 1026926274868150330) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781943) (lf 1130496975025029142) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878685320413320) (lf 9328754746) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 483383) (lf 131948912001064) (lf 483383) (lf 483383)) (node (lf 123710025195735) (lf 8265105220901695832128) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277077) (lf 1130522265537675312) (lf 3277077) (lf 3277077))) (node (node (lf 123705863938193) (lf 123154362794060) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829174317131) (lf 7084369473998944649260) (lf 58829174317131) (lf 58829174317131)) (node (lf 61029808365607) (lf 1080987063388209228) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211591) (lf 972878683709308936) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 828744804203675660) (lf 1204357)) (node (lf 15235113123) (lf 1035944469373550603) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162573) (lf 8412580083304722071596) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584129065) (lf 8486511196778003169364) (lf 7584129065) (lf 7584129065))) (node (node (lf 774698310208405636) (lf 13422878731) (lf 7969759136447480545306) (lf 774698310208405636)) (node (lf 90673421238057828838834188) (lf 1117024658312331376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726246480931749908) (lf 963870381587398710) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363537) (lf 1130496974085505032) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10537312389) (lf 954857688331354156) (lf 10537312389) (lf 10537312389)) (node (lf 11946721428) (lf 8855419025868775440412) (lf 11946721428) (lf 11946721428)) (node (lf 52232909840411) (lf 1080980466318344250) (lf 52232909840411) (lf 52232909840411)) (node (lf 140754267504860) (lf 1130522264061280282) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 18143888236557) (lf 105558217064459) (lf 18143888236557) (lf 18143888236557)) (node (lf 614467) (lf 13422641192) (lf 614467) (lf 614467)) (node (lf 12986944728738600452128) (lf 123158724870220) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277089) (lf 1071971068376105040) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3211615) (lf 6272640659568023879692) (lf 1409359877)) (node (lf 56628540153895) (lf 1080981567373705302) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448523) (lf 1035922479140929580) (lf 14027448523) (lf 14027448523)) (node (lf 13355929156955920744490) (lf 8855464093750886432854) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 927828394321723526) (lf 1026906486276390940) (lf 6494019613846566944800) (lf 927828394321723526)) (node (lf 1062946280693858444) (lf 8043555121041219354652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775720983) (lf 963870382929657910) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 1130494775330652172) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 864791193341919286) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 94563100622888) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 1080989262411497530) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 1130496975964553252) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 1035933474257109003) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182403) (lf 1117009263874179112) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397716005191840) (lf 1117010368754810966) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457325) (lf 6125012661583527231496) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 6272586620770541846548) (lf 13221666949)) (node (lf 3288670247) (lf 1117012563684425818) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353743) (lf 864791188308705334) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 8855464099248444571744) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 13422878760) (lf 8191147093527231856678) (lf 3422740499)) (node (lf 35737416605737) (lf 1026906483658801180) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 1035927976967716918) (lf 53332287348821) (lf 53332287348821)) (node (lf 958549) (lf 1130496974890811412) (lf 958549) (lf 958549))) (node (node (lf 12416360585) (lf 100064887128118) (lf 12416360585) (lf 12416360585)) (node (lf 4362575931) (lf 100062672109608) (lf 4362575931) (lf 4362575931)) (node (lf 14832853205) (lf 1117002671636545600) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 1130500274902138922) (lf 3293453) (lf 3293453))) (node (node (lf 158336117121052) (lf 123158724870155) (lf 158336117121052) (lf 158336117121052)) (node (lf 1468229559387799618) (lf 1117015860944044072) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 125909316706469) (lf 981901273039798348) (lf 125909316706469) (lf 125909316706469)) (node (lf 3350935) (lf 8191102041038283653128) (lf 3350935) (lf 3350935)))) (node (node (node (lf 221195) (lf 3449251) (lf 828750302701420570) (lf 221195)) (node (lf 90068884532267569981440010) (lf 125353654567012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151171) (lf 8043645207327418089526) (lf 5839151171) (lf 5839151171)) (node (lf 16108085478) (lf 137999447662624) (lf 16108085478) (lf 16108085478))) (node (node (lf 46731190509587) (lf 9329000488) (lf 972878686393663536) (lf 46731190509587)) (node (lf 1466419) (lf 981870486714155036) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 1116998268757737530) (lf 16711885015) (lf 16711885015)) (node (lf 140754200477912) (lf 936831193717538838) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 50031738724379) (lf 119852807700491) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 954868679756480552) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 8412697187890150195264) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227927) (lf 138002266783818) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454609) (lf 126450682920971) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979639883) (lf 8264961094718503436332) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927719) (lf 1117018059967332428) (lf 7449927719) (lf 7449927719)) (node (lf 3342663) (lf 5534689831825006821388) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3375437) (lf 6272559594774731063308) (lf 286725)) (node (lf 2886000675) (lf 136347495530507) (lf 2886000675) (lf 2886000675)) (node (lf 120410416439491) (lf 109962705977388) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857387704486) (lf 136347495776332) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1400971) (lf 3391869) (lf 6494001596149522546714) (lf 1400971)) (node (lf 1417261) (lf 126450951569419) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 8855301946572114755638) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 138002266234954) (lf 1974385) (lf 1974385))) (node (node (lf 10537312403) (lf 136347495235595) (lf 1071975470918910040) (lf 10537312403)) (node (lf 1499315) (lf 1116978477548535836) (lf 1499315) (lf 1499315)) (node (lf 14564368585) (lf 125357748158522) (lf 14564368585) (lf 14564368585)) (node (lf 2056411) (lf 1130491477735243802) (lf 2056411) (lf 2056411))) (node (node (lf 10404369013426299748362) (lf 126453166161978) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1441187618913386528) (lf 1035933474257109032) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1008928926708973726) (lf 9150593972437638709312) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195163) (lf 1130514570298343492) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3178841) (lf 6493947545257412608012) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1117009264881107028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114897932) (lf 954873083708735532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621361844068073512) (lf 9150611997831264501844) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 647215) (lf 85765799510027) (lf 909828290133966874) (lf 647215)) (node (lf 95119232770189) (lf 85767007567900) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237829) (lf 100062672289846) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153054011731837136) (lf 1130522262853320712) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 152835740327954) (lf 1035922479140667403) (lf 152835740327954) (lf 152835740327954)) (node (lf 101717107957927) (lf 9150593952646429409308) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765561280206010400794) (lf 1008926169741606970) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249018097) (lf 1130494776672829472) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129505521677) (lf 963875879145439243) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235326147) (lf 123151745384488) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179345) (lf 981901280421822548) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211559) (lf 5460866824533992112136) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 7231889365801174908940) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 1008926172627337306) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16040845519) (lf 9150539918246993887276) (lf 16040845519) (lf 16040845519)) (node (lf 7315742797) (lf 8412724223781565628506) (lf 7315742797) (lf 7315742797))) (node (node (lf 10805715081) (lf 1080949681804935196) (lf 7453232293481722200100) (lf 10805715081)) (node (lf 3154468903) (lf 819740897981153308) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 8486484158687564480566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 1130514566540247052) (lf 2023635) (lf 2023635))) (node (node (lf 12416376981) (lf 954863185889493046) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 1116987273641295912) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 131948912394298) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 1130525563267301412) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489035404) (lf 1080969473014235200) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1026937276696404162) (lf 1080981565829988392) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7181475939) (lf 1080987069293920352) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 828750301493461000) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3285391) (lf 6272640663966070390804) (lf 1122313)) (node (lf 3288670217) (lf 1035951068926492768) (lf 3288670217) (lf 3288670217)) (node (lf 1080987069898670280) (lf 981884780365168694) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584211047) (lf 9150621013826612281444) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 116557561364520) (lf 972878685722574886) (lf 10134659219)) (node (lf 11216124826914795126824) (lf 864776897476165660) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1549304248486510676) (lf 9150666024534118629430) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 974951) (lf 1130522263658627092) (lf 974951) (lf 974951))) (node (node (lf 14564139169) (lf 105562176487482) (lf 14564139169) (lf 14564139169)) (node (lf 4094009373) (lf 116553870164008) (lf 4094009373) (lf 4094009373)) (node (lf 1008927827197329564) (lf 1116998268757835840) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260687) (lf 1130517867088445482) (lf 3260687) (lf 3260687))) (node (node (lf 123705863954589) (lf 131954818244720) (lf 123705863954589) (lf 123705863954589)) (node (lf 118761216090308) (lf 126450951569448) (lf 118761216090308) (lf 118761216090308)) (node (lf 1062975421309026468) (lf 1117009263874179148) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3547567) (lf 7453250292487068925960) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 7453151215494289850380) (lf 548875)) (node (lf 11476967587) (lf 981901273039798283) (lf 11476967587) (lf 11476967587)) (node (lf 119860392116362) (lf 94565114003500) (lf 119860392116362) (lf 119860392116362)) (node (lf 7584145509) (lf 8412679184486756958292) (lf 7584145509) (lf 7584145509))) (node (node (lf 42334217805837) (lf 3506557) (lf 7674593216869081333786) (lf 42334217805837)) (node (lf 24741897609229) (lf 1117019159478976523) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 1008916279908368438) (lf 14698569923) (lf 14698569923)) (node (lf 7584210993) (lf 1130480481410842632) (lf 7584210993) (lf 7584210993))) (node (node (lf 117108525670547) (lf 94567328596012) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 8855392004271011168284) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 116553870311482) (lf 16711950553) (lf 16711950553)) (node (lf 1711431637323710524) (lf 1130500273828397082) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 711654513434574986) (lf 131950724382778) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140750441873584) (lf 13422395432) (lf 140750441873584) (lf 140750441873584)) (node (lf 1843297) (lf 1035933474525855808) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 1130517869235929162) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3359067) (lf 7674539165976971395084) (lf 1597579)) (node (lf 11611185285) (lf 1008923973335646294) (lf 11611185285) (lf 11611185285)) (node (lf 6376005711) (lf 1080973873275338796) (lf 6376005711) (lf 6376005711)) (node (lf 59930564976683) (lf 8265123247394833252438) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302673) (lf 109961632866332) (lf 7453367395972985421850) (lf 1302673)) (node (lf 130304007577765) (lf 1026906483658653724) (lf 130304007577765) (lf 130304007577765)) (node (lf 990910679573217428) (lf 8412670160794827784246) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153054011731607728) (lf 666609718516678668) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1252047979033059346) (lf 1116987273641295883) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 135801968320663) (lf 9150620974244193681436) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350171) (lf 1080983764853276730) (lf 122610379350171) (lf 122610379350171)) (node (lf 17248952513) (lf 138001058627616) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736230924) (lf 1008911878707740736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 131948912148520) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 1080980472224153684) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326247) (lf 8190984947447971807240) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 7453277316283856453644) (lf 10000343173)) (node (lf 1035927981061849222) (lf 1035947767908483083) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192781) (lf 1008900881645305900) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194605) (lf 9150612001129799385178) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027071633) (lf 94567328481320) (lf 828759099465662500) (lf 14027071633)) (node (lf 7449468967) (lf 8412535038512355262492) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568621101266) (lf 8412724203990356328502) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056371) (lf 1130525561656688652) (lf 2056371) (lf 2056371))) (node (node (lf 14563942551) (lf 1008906381149601846) (lf 14563942551) (lf 14563942551)) (node (lf 16711688377) (lf 100060658843688) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 954873085050912832) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 101166210785318) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 13422395403) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 1035947767908483112) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789603) (lf 1117018065336205412) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 7453223270889304653832) (lf 3391803) (lf 3391803)))) (node (node (node (lf 145138219294724) (lf 3482023) (lf 7969759133148945661972) (lf 145138219294724)) (node (lf 32438613270563) (lf 1080987065200279648) (lf 32438613270563) (lf 32438613270563)) (node (lf 8855446076609906933904) (lf 100062672142390) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7449960551) (lf 1080990361923174502) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403111059) (lf 123154362794024) (lf 8781559997477323096102) (lf 10403111059)) (node (lf 132503030833297) (lf 954873082634993692) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762043093) (lf 963875879145439290) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130775) (lf 1130491477466808342) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878685320429716) (lf 13422247947) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362526767) (lf 125351036928040) (lf 4362526767) (lf 4362526767)) (node (lf 6510338135) (lf 8855392024062220468288) (lf 6510338135) (lf 6510338135)) (node (lf 3178773) (lf 138001058758704) (lf 3178773) (lf 3178773))) (node (node (lf 10805813393) (lf 116557561364556) (lf 10805813393) (lf 10805813393)) (node (lf 118761216090248) (lf 136347495776296) (lf 118761216090248) (lf 118761216090248)) (node (lf 909415) (lf 1117012562409111628) (lf 909415) (lf 909415)) (node (lf 3260741) (lf 8191147077034557440008) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 9518817198302440800260) (lf 3293521) (lf 8781316788803793485836) (lf 9518817198302440800260)) (node (lf 12013854883) (lf 1026937272333533268) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 864785691555921964) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584145449) (lf 8855419056655101018196) (lf 7584145449) (lf 7584145449))) (node (node (lf 95118293082253) (lf 3408255) (lf 7231889373497756303386) (lf 95118293082253)) (node (lf 90671650296583557193433100) (lf 136347495776267) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933972254741) (lf 1080973873946427446) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510795824) (lf 1130491476527284232) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220741) (lf 94567060308012) (lf 1220741) (lf 1220741)) (node (lf 12349489316) (lf 8265123215508996046876) (lf 12349489316) (lf 12349489316)) (node (lf 52233044189259) (lf 7114162234) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105581) (lf 1130514567479771162) (lf 2105581) (lf 2105581))) (node (node (lf 981871590588432522) (lf 109964048785472) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1597507) (lf 123158724870184) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 1116998268758081600) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 1130534361910591562) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 6272613637970259607564) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1035945568885194763) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 981879282807177260) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164705535475786) (lf 1008923971389489238) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1302663) (lf 963856091493089308) (lf 8781587012478017601562) (lf 1302663)) (node (lf 1062946280693907620) (lf 1116978477548240924) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 8043744286519220420662) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 720652914045222924) (lf 958515) (lf 958515))) (node (node (lf 14429708439) (lf 100064886734902) (lf 14429708439) (lf 14429708439)) (node (lf 9076626847213796245654) (lf 94561892663336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1080987063388209210) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 1130525562998865952) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 1026926274868150283) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940565910645915652) (lf 1026937269984591912) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123709622460577) (lf 1026938376207237206) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309867) (lf 828744803935240200) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 7969903243938975268876) (lf 11074117765)) (node (lf 22542605918217) (lf 1080983764853276683) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513271053890756686) (lf 1080958476085968940) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175177957) (lf 1117012562409242714) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 9328607272) (lf 8781415882289246978086) (lf 1543675923)) (node (lf 35737416622121) (lf 109961632235548) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568621101206) (lf 1026920777712959542) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1126035161941164210) (lf 1130491477332590612) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805747849) (lf 1035927976698888203) (lf 10805747849) (lf 10805747849)) (node (lf 3959840795) (lf 1008906378532012072) (lf 3959840795) (lf 3959840795)) (node (lf 6241820701) (lf 1026930679088971840) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 1130522264866586662) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 117661167050838) (lf 1318945) (lf 1318945)) (node (lf 179227241070658) (lf 1035951066443415592) (lf 179227241070658) (lf 179227241070658)) (node (lf 7315693637) (lf 131954818023530) (lf 7315693637) (lf 7315693637)) (node (lf 3244351) (lf 6494001586253917896712) (lf 3244351) (lf 3244351)))) (node (node (node (lf 900799099506311300) (lf 3375481) (lf 909828289865531414) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 1035953265466703883) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 864791189114060854) (lf 6107603027) (lf 6107603027)) (node (lf 110620845065368920025317422) (lf 137997837049864) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 125353654517800) (lf 909828291207708714) (lf 14161240211)) (node (lf 131953275011216) (lf 1080973872201596956) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101272279) (lf 1035933474257109050) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 1130500273559961622) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 116557561364538) (lf 1269787) (lf 1269787)) (node (lf 483375) (lf 136347495383080) (lf 483375) (lf 483375)) (node (lf 123710025195727) (lf 8855401031261475225664) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326229) (lf 999895882152001584) (lf 3326229) (lf 3326229))) (node (node (lf 123708011454621) (lf 123154631229516) (lf 123708011454621) (lf 123708011454621)) (node (lf 50032947060803) (lf 900819992575393836) (lf 50032947060803) (lf 50032947060803)) (node (lf 6913024039) (lf 1117015860944044108) (lf 6913024039) (lf 6913024039)) (node (lf 3227975) (lf 999900281473581064) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 7453160222693544607756) (lf 1335429)) (node (lf 8338730055520019054755) (lf 116555346771979) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928551661581) (lf 864785693569187884) (lf 59928551661581) (lf 59928551661581)) (node (lf 8120999977) (lf 8855446078252865290324) (lf 8120999977) (lf 8120999977))) (node (node (lf 774704907479523466) (lf 85770966990876) (lf 8191120065332397817882) (lf 774704907479523466)) (node (lf 90673421238059478307602444) (lf 774704900767809564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400518164) (lf 981884780365316150) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419363505) (lf 1130500272620437512) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295474325) (lf 963864887586111532) (lf 14295474325) (lf 14295474325)) (node (lf 12349374612) (lf 9150566931048665137180) (lf 12349374612) (lf 12349374612)) (node (lf 50033349713947) (lf 1117009263874179130) (lf 50033349713947) (lf 50033349713947)) (node (lf 974959) (lf 999883787524096026) (lf 974959) (lf 974959))) (node (node (lf 15944730714125) (lf 105562445021248) (lf 15944730714125) (lf 15944730714125)) (node (lf 680003) (lf 131954818023464) (lf 680003) (lf 680003)) (node (lf 12986944727638820388896) (lf 126457259802700) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326241) (lf 1130534362313244752) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483101701) (lf 3244383) (lf 828753600296828940) (lf 2483101701)) (node (lf 10846928735012546469922) (lf 1080981567642140758) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14966989007) (lf 94565114150956) (lf 14966989007) (lf 14966989007)) (node (lf 13355938164155175485482) (lf 9150611998930776129622) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 9731940489) (lf 1035913683047514123) (lf 972878685319921696) (lf 9731940489)) (node (lf 3288719403) (lf 8412490002516081475612) (lf 3288719403) (lf 3288719403)) (node (lf 5973401623) (lf 8855401025763917086774) (lf 5973401623) (lf 5973401623)) (node (lf 679987) (lf 1130496974353940492) (lf 679987) (lf 679987))) (node (node (lf 118209782210711) (lf 109963377696822) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515703) (lf 954857684640038952) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029609626) (lf 1117018059967332410) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 1130500274499485732) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 1035933476740448320) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377215173) (lf 981902372551442472) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005126304) (lf 1008926176720978010) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506477) (lf 6272586614173472079880) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 828747003763834900) (lf 13221798021)) (node (lf 2751782921) (lf 1026943869403299936) (lf 2751782921) (lf 2751782921)) (node (lf 132506252353737) (lf 109963377066038) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856929895) (lf 9150612004428334268512) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5570224147) (lf 13422911528) (lf 8781442903887011250214) (lf 5570224147)) (node (lf 62125695672361) (lf 85769020981276) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882133) (lf 8855473083357955145782) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 1130500273425743892) (lf 2023543) (lf 2023543))) (node (node (lf 14563844233) (lf 1080963975456096310) (lf 14563844233) (lf 14563844233)) (node (lf 4094124077) (lf 1080963973643681832) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 954868679756578880) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 101166479220778) (lf 3326221) (lf 3326221))) (node (node (lf 1297089473536073756) (lf 125357748158475) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 119311039013061) (lf 1035953265466703912) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307497435301) (lf 1008922871206674508) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408193) (lf 8781397851398063046664) (lf 3408193) (lf 3408193)))) (node (node (node (lf 352267) (lf 3506553) (lf 7969714100451206758426) (lf 352267)) (node (lf 94569476931722) (lf 1080989262411497483) (lf 94569476931722) (lf 94569476931722)) (node (lf 5839151123) (lf 8265006136212335362102) (lf 5839151123) (lf 5839151123)) (node (lf 131957436235982) (lf 137999716098084) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 46731190509573) (lf 131950455947304) (lf 7969903263730184568880) (lf 46731190509573)) (node (lf 3959873587) (lf 1008892084881031196) (lf 3959873587) (lf 3959873587)) (node (lf 123709622493385) (lf 116561655005242) (lf 123709622493385) (lf 123709622493385)) (node (lf 140754200477880) (lf 1130517865746268182) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 50031738707987) (lf 119856096297018) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362575921) (lf 963875879145439272) (lf 4362575921) (lf 4362575921)) (node (lf 122610245099727) (lf 8486484164185122619456) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277079) (lf 138002669437008) (lf 3277079) (lf 3277079))) (node (node (lf 8265006124671624773776) (lf 126453166161996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979607107) (lf 8412535047308448284716) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407143526567) (lf 126450951569484) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162443) (lf 5682263784414951669772) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 6493920523659648335884) (lf 548869)) (node (lf 3422904355) (lf 136348770959436) (lf 3422904355) (lf 3422904355)) (node (lf 981897982089117834) (lf 94563100737580) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 135255434215590) (lf 1117024657037197388) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1663115) (lf 3416479) (lf 828753601236353050) (lf 1663115)) (node (lf 26941055131685) (lf 126453166194790) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 9150449851752004452406) (lf 14698602707) (lf 14698602707)) (node (lf 7584211053) (lf 138002668888144) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220755) (lf 136348770959400) (lf 1071978769453793374) (lf 1220755)) (node (lf 1466531) (lf 7896161312436369653788) (lf 1466531) (lf 1466531)) (node (lf 16711885013) (lf 126457259802682) (lf 16711885013) (lf 16711885013)) (node (lf 893021) (lf 1130493676758532122) (lf 893021) (lf 893021))) (node (node (lf 87421711769747) (lf 7114014731) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115288670369) (lf 105560230330408) (lf 106115288670369) (lf 106115288670369)) (node (lf 1008928926708908190) (lf 8486529200181396406336) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 1130525565414785092) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3227993) (lf 828747003226963980) (lf 1597575)) (node (lf 11611185315) (lf 1117009263874179083) (lf 11611185315) (lf 11611185315)) (node (lf 1695823) (lf 1008916279237279788) (lf 1695823) (lf 1695823)) (node (lf 1621361844068057128) (lf 8855473099850629562452) (lf 1621361844068057128) (lf 1621361844068057128))) (node (node (lf 148439304617994) (lf 85771235573788) (lf 972878684917268506) (lf 148439304617994)) (node (lf 130303739125925) (lf 954848888546983964) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307415701) (lf 1080963973643862070) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837104) (lf 999873891919446024) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 152837887811602) (lf 1035922481624170540) (lf 152837887811602) (lf 152837887811602)) (node (lf 101717107859607) (lf 8855464061865049227292) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287405265141786) (lf 1026940568519524410) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018081) (lf 1130496975696117792) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280084) (lf 963875882702389312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161633475) (lf 125351037075496) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 1008922878186094676) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227943) (lf 5682227753418909384712) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 7453250294686092181516) (lf 4630683653)) (node (lf 127005875298467) (lf 1026940568519524363) (lf 127005875298467) (lf 127005875298467)) (node (lf 1071978771065200842) (lf 8043744281021662281772) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7315742765) (lf 9150593986731289870426) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456905) (lf 1116978477548142603) (lf 8781397866791225835556) (lf 11879456905)) (node (lf 385067) (lf 900819991501651996) (lf 385067) (lf 385067)) (node (lf 122610110882003) (lf 981884781439172662) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 936825696159399948) (lf 2023603) (lf 2023603))) (node (node (lf 14563860629) (lf 963870384875814966) (lf 14563860629) (lf 14563860629)) (node (lf 1581241) (lf 100059450884136) (lf 1581241) (lf 1581241)) (node (lf 6241869909) (lf 136347495776314) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 1130534359360454692) (lf 3178761) (lf 3178761))) (node (node (lf 10805829787) (lf 1116998269764829248) (lf 10805829787) (lf 10805829787)) (node (lf 954873085387358340) (lf 1117010363385823272) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7181492323) (lf 1117015866312949856) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 6125057697579801018376) (lf 3309873) (lf 3309873)))) (node (node (node (lf 145138219294724) (lf 3309935) (lf 828753600833699860) (lf 145138219294724)) (node (lf 1400875) (lf 123154631311456) (lf 1400875) (lf 1400875)) (node (lf 1008921229322158224) (lf 1008906378532044854) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 62129856897071) (lf 1080989262411546724) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403094675) (lf 117656804573224) (lf 999900283486847014) (lf 10403094675)) (node (lf 11216124835161333678124) (lf 8855301932278463594524) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1549304248956297302) (lf 109964048203834) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 974935) (lf 1130525562193559572) (lf 974935) (lf 974935))) (node (node (lf 14564139145) (lf 105557411708939) (lf 14564139145) (lf 14564139145)) (node (lf 4362559543) (lf 117653516009512) (lf 4362559543) (lf 4362559543)) (node (lf 1826911) (lf 8265096213702441074752) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1130522265135022122) (lf 3293455) (lf 3293455))) (node (node (lf 12953329823) (lf 136352864723064) (lf 12953329823) (lf 12953329823)) (node (lf 972891882211803272) (lf 1080990361923141672) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 129757741613220) (lf 1008926169741606988) (lf 129757741613220) (lf 129757741613220)) (node (lf 3178821) (lf 8191120055436793167880) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 7674512144379207122956) (lf 286739)) (node (lf 12013838499) (lf 981901276328181844) (lf 12013838499) (lf 12013838499)) (node (lf 981897982089117834) (lf 1080958476085575724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121016421) (lf 8855401042256591503444) (lf 8121016421) (lf 8121016421))) (node (node (lf 9887652997285959254020) (lf 3539325) (lf 8781397861293667696666) (lf 9887652997285959254020)) (node (lf 59926403964941) (lf 1117019160754192486) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569875) (lf 1026930678417883190) (lf 14698569875) (lf 14698569875)) (node (lf 62129856716849) (lf 1130484879457419272) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295408787) (lf 864785690750451723) (lf 14295408787) (lf 14295408787)) (node (lf 12416606373) (lf 9150539909450900865052) (lf 12416606373) (lf 12416606373)) (node (lf 16711885001) (lf 119852807847994) (lf 16711885001) (lf 16711885001)) (node (lf 2105595) (lf 101165405478938) (lf 2105595) (lf 2105595))) (node (node (lf 8043492070650799079562) (lf 136348502523962) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140750441873568) (lf 116561655005224) (lf 140750441873568) (lf 140750441873568)) (node (lf 53332690018385) (lf 8855473088855513284672) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473693) (lf 1130522267282505802) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3391835) (lf 7969687071156861091852) (lf 1335443)) (node (lf 15369347237) (lf 1008923970718318603) (lf 15369347237) (lf 15369347237)) (node (lf 7449747535) (lf 1117002670294368300) (lf 7449747535) (lf 7449747535)) (node (lf 61030076801099) (lf 9150566962934502342742) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695889) (lf 85771235721244) (lf 7674755346455666966554) (lf 1695889)) (node (lf 130304007577741) (lf 1035913683047612444) (lf 130304007577741) (lf 130304007577741)) (node (lf 972894631594852500) (lf 954863183674900534) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153054011597390000) (lf 1130484879725854732) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12282159251) (lf 1116987274916986924) (lf 12282159251) (lf 12282159251)) (node (lf 828762948696850582) (lf 1116978477548781596) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733373595) (lf 1117012562409111610) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248821441) (lf 1130514567882424352) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397525) (lf 1008911876090232843) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 136347495530536) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961569) (lf 1117009269243183188) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195179) (lf 7453151213295266594824) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 909828289194442764) (lf 11074084997)) (node (lf 126456052375686) (lf 1035947770391609434) (lf 126456052375686) (lf 126456052375686)) (node (lf 1513262256791076940) (lf 1026915280154820652) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 7315693645) (lf 1035947768177016922) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 100059182333963) (lf 8781442902787499622436) (lf 14027202705)) (node (lf 909359) (lf 8486322014807327686684) (lf 909359) (lf 909359)) (node (lf 999917878962176150) (lf 1008906379203444790) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1859795) (lf 1130534357749841932) (lf 1859795) (lf 1859795))) (node (node (lf 12416376969) (lf 1008906378532012043) (lf 12416376969) (lf 12416376969)) (node (lf 4094124075) (lf 954863182198259752) (lf 4094124075) (lf 4094124075)) (node (lf 6510321741) (lf 963880284305670208) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 138001058676774) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 13422911564) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276696404100) (lf 1080983764853276712) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15504007363) (lf 126457259835494) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 8191093033839028895752) (lf 3473723) (lf 3473723)))) (node (node (node (lf 17717067785) (lf 3359091) (lf 972878684514615316) (lf 17717067785)) (node (lf 58827831877675) (lf 1117015861950873696) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898621072) (lf 1080963973643714614) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 61030076833839) (lf 1117019159479009382) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013723795) (lf 123151745089547) (lf 8191327237512327004198) (lf 12013723795)) (node (lf 132504104607889) (lf 981894680399265820) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564384981) (lf 981890277923356730) (lf 14564384981) (lf 14564384981)) (node (lf 16712130743) (lf 1130493676490096662) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878684649324680) (lf 13422911546) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 532535) (lf 126450682773544) (lf 532535) (lf 532535)) (node (lf 6376087639) (lf 9150539929242110165056) (lf 6376087639) (lf 6376087639)) (node (lf 3195157) (lf 1130514568956166192) (lf 3195157) (lf 3195157))) (node (node (lf 12953329821) (lf 119852807847947) (lf 12953329821) (lf 12953329821)) (node (lf 972891882211803272) (lf 1117024657037197352) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7449927719) (lf 1026943867054456908) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 8781442887394336833544) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 5682272791614206427148) (lf 1106053)) (node (lf 15235080355) (lf 1026937269984591883) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162629) (lf 8043645201829859950636) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121016361) (lf 9150566961834990714964) (lf 8121016361) (lf 8121016361))) (node (node (lf 6346382602072256233604) (lf 3473791) (lf 7453250302382673575962) (lf 6346382602072256233604)) (node (lf 90673421238059478307651620) (lf 136348770959466) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632900) (lf 1117002670965456950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 1130493675550572552) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295408773) (lf 94567328743468) (lf 14295408773) (lf 14295408773)) (node (lf 12349489300) (lf 8412697168098940895260) (lf 12349489300) (lf 12349489300)) (node (lf 51133398212635) (lf 136347495530554) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105565) (lf 936833392740794394) (lf 2105565) (lf 2105565))) (node (node (lf 1286173) (lf 109964048203787) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 125357748158504) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 9150666030031676768320) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211553) (lf 999913474338046032) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3539291) (lf 7453205258689818394636) (lf 1089541)) (node (lf 1368103) (lf 117654858416139) (lf 1368103) (lf 1368103)) (node (lf 778319) (lf 1008900880974053420) (lf 778319) (lf 778319)) (node (lf 13355938164705535475754) (lf 8855446079352376918102) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695879) (lf 981870490002604060) (lf 8781623041275036631066) (lf 1695879)) (node (lf 1062946280693907596) (lf 774704901707366428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5973401683) (lf 8265105215404137693238) (lf 5973401683) (lf 5973401683)) (node (lf 974947) (lf 1130491476795719692) (lf 974947) (lf 974947))) (node (node (lf 14429905047) (lf 864791193073483830) (lf 14429905047) (lf 14429905047)) (node (lf 1107986675685179542) (lf 864785690750451752) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 1117015860944044090) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 1130534359092019232) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 1026926277485690944) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111478853827) (lf 1035944469373550632) (lf 117111478853827) (lf 117111478853827)) (node (lf 9445746397716005191888) (lf 1035945575461994582) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375405) (lf 7453160220494521352200) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 8191264172823892541452) (lf 13221601413)) (node (lf 2751782949) (lf 1080983766665396314) (lf 2751782949) (lf 2751782949)) (node (lf 123709085573321) (lf 1116987273641803820) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177901) (lf 9150666044325327929434) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812111379) (lf 105562176487464) (lf 828759099599880230) (lf 1812111379)) (node (lf 62125695688745) (lf 85767007715356) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951382) (lf 8855464076158700388406) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991349) (lf 1130493676355878932) (lf 991349) (lf 991349))) (node (node (lf 12416458901) (lf 1035927979182309430) (lf 12416458901) (lf 12416458901)) (node (lf 3959775259) (lf 1026920777309929512) (lf 3959775259) (lf 3959775259)) (node (lf 6241755165) (lf 1035937878343729216) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 1130525563401519142) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 119860190339162) (lf 53330676293661) (lf 53330676293661)) (node (lf 179227241136194) (lf 123152416636968) (lf 179227241136194) (lf 179227241136194)) (node (lf 6778560549) (lf 136352864600170) (lf 6778560549) (lf 6778560549)) (node (lf 3277119) (lf 828753600028393480) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138699) (lf 3408249) (lf 999900282413105174) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1035953267949748324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933443) (lf 7822284278442500816950) (lf 5704933443) (lf 5704933443)) (node (lf 132507192058063) (lf 137998105485324) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7748434236364146507923) (lf 126450682626059) (lf 972878685991010346) (lf 7748434236364146507923)) (node (lf 1080969475564863632) (lf 1117002669220626460) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136903762043081) (lf 105560230330426) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 138001058545686) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397651) (lf 117653516009483) (lf 32437539397651) (lf 32437539397651)) (node (lf 450607) (lf 109964048203816) (lf 450607) (lf 450607)) (node (lf 123710025195679) (lf 9150548936441364922432) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 1130525564072607792) (lf 3162391) (lf 3162391))) (node (node (lf 12953329809) (lf 125351037075467) (lf 12953329809) (lf 12953329809)) (node (lf 58829040083011) (lf 819749695282135084) (lf 58829040083011) (lf 58829040083011)) (node (lf 7986864231) (lf 125351439925324) (lf 7986864231) (lf 7986864231)) (node (lf 3260743) (lf 7969903241739952013320) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 6051225687487578062860) (lf 1597573)) (node (lf 1351717) (lf 116557561544788) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 8855301941074556616748) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121098281) (lf 9150593983432754987092) (lf 8121098281) (lf 8121098281))) (node (node (lf 774704907278172292) (lf 85771235426332) (lf 8781415875692177211418) (lf 774704907278172292)) (node (lf 97318390292645) (lf 819740897712603164) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 1008906378532192310) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507191877809) (lf 138001058430984) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 981879286095626284) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 8412724189696705167388) (lf 1499191) (lf 1499191)) (node (lf 12765570287955625001034) (lf 981902372551442490) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 974943) (lf 1130525562596212762) (lf 974943) (lf 974943))) (node (node (lf 51129237069837) (lf 954868679756480523) (lf 51129237069837) (lf 51129237069837)) (node (lf 811075) (lf 136352864600104) (lf 811075) (lf 811075)) (node (lf 123710025212121) (lf 13422641228) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178789) (lf 1130525566756962392) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3277151) (lf 7453232280287582666764) (lf 4630585349)) (node (lf 10847144907794660253730) (lf 1117010364392734806) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 16040730831) (lf 1080958476085723180) (lf 16040730831) (lf 16040730831)) (node (lf 1941613) (lf 8855473100950141190230) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 1035913685531148316) (lf 6272640672762163413028) (lf 10805715085)) (node (lf 3288719399) (lf 8486276978811053899804) (lf 3288719399) (lf 3288719399)) (node (lf 5839151127) (lf 9150548930943806783542) (lf 5839151127) (lf 5839151127)) (node (lf 13651122103079349665842) (lf 792710508083281932) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7896026205551422750854) (lf 109963377729590) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 981879282806915112) (lf 16711622839) (lf 16711622839)) (node (lf 9224362949183415074970) (lf 126450951569466) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3318163) (lf 138001058660388) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084564) (lf 105560230330379) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111478853765) (lf 1008923970718318632) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397715736690848) (lf 1117012567778066522) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522861) (lf 7231817306008113594376) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3506539) (lf 7453178241490100633620) (lf 1122439)) (node (lf 26940786647049) (lf 1026943869671735392) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085524113) (lf 100060658876470) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584211051) (lf 8855473106447699329120) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422773267) (lf 9060319272) (lf 882806693175001126) (lf 3422773267)) (node (lf 62126769446957) (lf 1080949679992553500) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769431) (lf 9150620988537844842550) (lf 66526963769431) (lf 66526963769431)) (node (lf 991351) (lf 1130514567077117972) (lf 991351) (lf 991351))) (node (node (lf 14564139157) (lf 1116992772206690358) (lf 14564139157) (lf 14564139157)) (node (lf 4094124061) (lf 1116992771199516712) (lf 4094124061) (lf 4094124061)) (node (lf 15101305045) (lf 981890277923455040) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 138001058709546) (lf 3162383) (lf 3162383))) (node (node (lf 158336117375009) (lf 126457260073062) (lf 158336117375009) (lf 158336117375009)) (node (lf 114912455598217) (lf 125351439925288) (lf 114912455598217) (lf 114912455598217)) (node (lf 129757741859012) (lf 1026937269984591948) (lf 129757741859012) (lf 129757741859012)) (node (lf 3473729) (lf 6494019600652427411464) (lf 3473729) (lf 3473729)))) (node (node (node (lf 614411) (lf 3187075) (lf 8781370839695903424538) (lf 614411)) (node (lf 11544125578) (lf 1080989264223535204) (lf 11544125578) (lf 11544125578)) (node (lf 14430150867) (lf 8412580088802280210486) (lf 14430150867) (lf 14430150867)) (node (lf 16108085454) (lf 137999850315814) (lf 16108085454) (lf 16108085454))) (node (node (lf 1243008891726479364) (lf 131948911853579) (lf 8781650074967428808752) (lf 1243008891726479364)) (node (lf 3691405347) (lf 1026906483658948636) (lf 3691405347) (lf 3691405347)) (node (lf 136904298930389) (lf 117661166649402) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058410315055288) (lf 1130522263792844822) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10404224881745549475850) (lf 123154631229498) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4362575905) (lf 981890277923356712) (lf 4362575905) (lf 4362575905)) (node (lf 122610245099679) (lf 981890278997311552) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293463) (lf 138003206307928) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 7114162187) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 8855256905078282829868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941351) (lf 1080990361923141708) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 5903624713299868942348) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p41853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x320c945870f071e1b043658113069a057c26883730e0a331c6578ce3197615bc26e8f9ea557320c94583471e214aa6387815502b60e3a953c145254b05041c752a38d3e19fa94cc98919064a2c1a387050e1e3c4494c838e8e8b1d1440f52a188de166294fc713015a071c94f82f09c6b164425d856709a216ec71a529f8556071294ec34706294a6e44a882f910e20ba94cc1c703de064243cc87b10f14a5e3b380a6a52b208c42488989037221c40d529382220c5a948c4f50b754a261a3838e99070dec6419288a51f1a3c6a2528d981a0dac60e528b99ee320e1b9836b19054a261b78c6ca50f1a1433d5285810609fa941c1c723d546d60e691b4a503020c38280e70366064a8fbc0bf23ed1dbe3b788810e9149fe78586311e2916162c28e92a4fb1c143878711225a111493dc6af0cfd49e621f80baa4ef0af415f8f48a4eb11142c3527387360052938c06f1d3546a605680b1235149be93792711d5e066475952718342066c769526f9daa3c140ce8eb6a4db0c4c747473d8cf61a0c342842723fd19ce39e8672a4d7049406c80d51da519ce3b287a9014e19cc122525f814e47743d7524da4be493475e5269840a17ec12252678bf6090a932c8730f4d498e0928ef2a4c3094c12c8e96a4bf0a441458f3aa4bb1e6492dc8730e95492e12c924aa4b318c47a85257814e4824096525582c23a62929c705096a13042c58f568f97224c3e552518e0a493e043840aa49b0a1c75c524b8076019a924c5fb1ea1491e4408754a36346c417252458bf63c22891c6bf0e1a448c43748918e1a448c44852438186490602a8096a46748cc91b523f91021eba903d2070f4d48f60cd80a7012248ee3af887f0ea548e602b809aa46f02040258096a46b197c69f52338e2605240a181bea4631c4c025804d03851cce01c873f00d608fc3a380130e661fc41ea521d887648723a0c7fb014e1d043b4473f8f461eac399873f0e8e1fe48fe522f8ec6029a916c2c323f23a6c21c8739814e1d7c3b187330e721d1c3fa91fda3fa01aa915c0a724530f543b1922790e61fd2912c2a504fd488e3d588410ff148860ff8282a43f081411f521d8102486e382840aa4330e6c26083daa42f00bc14151b5810646d290ac77b0249484e06c9204a423019c0018124a40310bc90051ffa3fe029a901d203085e3a8a907c087087602ea902d205014d4836439877aa417364c3368d8e970f2e1c32f8b88a4131dec903c8730ec5481639e8764a4070b0c7519201814e1a3c8ffc76705ce1f1e39f87c6a3fb001c1ea51fb8c02092a8fcc07b00fa3c2a8fbc081036e46a28fac87f0eed47ce01e806723e3029c8d7d1af0e8d1e264328788a3df0dec0ec51eda3c21e5239ec73d0efa04928e4d1c90f4547ae0d891d2a3d321fc3d151e791021e128f2c2bb23c7083414151e190fe1fc28efc78523bb22043b051db8f2a076a8ecc1d923af029c8ead1af0f29474e38291d1810606428d5d1ab0336020476751cf815a0bc28e6c12500ce472e3bb91c990fe1d1a8e3c797238b22043b75151810e45428e1c73f0f5547060b08eaaa37f221c42c51bd8f56029c39f8766a36b1c148da51bb8eae1ce43b880fea373020c8da51b7840a08f28dac0ed032946ce17191b1814e1f048d7c87f0ebd46b617187c10e661d7c21580a6a357065c0cc819b1dd23b3c8d4c053012d469e7a391a584160922435c33f0df91d0e3a1886aa347014489751a18e261b2c1de84aaa33f1c148cec0830329466e27686fea333085410b86d48e8b1d1443e5197826e0cd28cac17b034d464e0ea8392a3230c1418b517f8e1a166c8bf8884a31f1bbc19f86fea31b1bbc39483430dfd462e39286faa31304dc2695187842200d28c2c5990db611cc422881d0931460e1068055046946061a58316a2ff221c421517d88fe13bc2b18113095945ee1a38119062d1be636b86f8a2f31bb427d91778e5245d61a486fe903b21ec40e5173819a0e4a416c893105945c606582f0a2df118c2e04821912620828b6c2ef017545ae27f87270df545a62cb846f90f221ec422446588ca02bc23751678bbe1c642555165803600c41e34ddf9742379430e8ddea2c71c9c38151618f4621fc3e0515f800e000c21584bd07a64576093915b8fee4566432877ca2af072c2c35155816602dc01a51538e1a212c43d88888423083c10886d4a2a31104207514f8dda16028a6c6a52297111405d514981d612428a3c43d228b072c2c151438e521c0a8a0c6eb0e0144fe1d183a506221b5289ec513225a161241cc87f107144ee2848702a27310f4236513780be031c03a51358fe244ce43f880ca263041c113803489ab135436284ce8b5316a42d0871a8b0b3a8428d8ea8880f021c1d084068b03161405c8580a25f017c06483df00e944b60e585ab225710f42c344078876101a894c233045600d2893c54907f21914892c51f0e1a20b4891c893110509f6109827ca24319141fc8638a23f0a5c88ec70d0f7621b4445511b8a920fe429251198a8a148222fc45708be02ea88bc875222b224c4484e378e4e0d1428686fe9c1f383c70e84dd1c6d383e26f84e11c1d444e36b86e30df144461b18365183d2b9e57383611581198e2418485006919863308663014d443e1098250a21b15142b484790a3d107e325854f083d442e16f864d052d) (ReplayFast.packedGroup 6 0x9440918ccf038e029c3af8763260621fc43991fd0f2a1dec145812b26663caa135c19704a209ac99093038246333c0e3875f0ec621fc43987950ef6049409580d526064cce2b681daa6630cf419953039d6e4a0476a426b832e4b8c0ba92c7038e1c4c3878089038a47f4142826b051a029c3af887f0f2a06449818313071d47f6047875511021d849904251a5c6048c66781c7039e02b405887051e6a3da403e82c704a2029c3af876310fe21cc3a987950ef64c1c092837b0702034c00180d51eee064c77382f1032e4a04142808f1d99094697181cf1ed201f405c80b10e0a10c47c9840f00620e84215843903263e1c7cc8fa3032e00fc90e867f1d9a1a7c96e828b1eed048e6678237039e02e405a80b10e0a0c7c8fe8f5725c63da403e82c726123d1401e8203266247cc033874710fe1fc439884311f26103c019839504a200542f4812307ad4cc68fe81cf063e08dc7ab930904c63d128fec237038e02e4058870523fa3c9421b932d265e3d249428283050a00bc019820d0326103c79c81971ea201fc99888810eaa023c75d92f11e960e04160825f23654cc63b08797014e0db40ec532f846e4cb421b807d058e46ba996c03900763aec9408ed8a65700fc0345329881e0e54991c4c107a547f621b9323007a47f43f8887f0e8e4c9e1318066a64b0b3c7b55323a3fa1fd44398763063e4c7403e9321858e029a98fc38105d14c7697193091e7547f68fe92e3063e071c05c80b501621c14124802f0066064c20781971e5e3d8c03e82c7014e1d7c43f879506de0762984c0b5234947f618f91fd199d469e18f80b5234d47f605a824f0bd24862667d1b5039e3c0421b82371de24b8c77982c700fa029c3b188730fea1d7c43f8747261247f466753198bd2092a8fec0b90d0617a48fe5309a36a4c241328ef4a61346d40e78f01086e08dc77892e31de60b1c0e38eed00fa029c3af887f101a02e43908f030cfe1a1434f8efd0473164c22a4237839e46d405c823926323c041658437046e4c24053876310e61e9c8f782551dde4b7c7798205048a17a43418ccea3df02c48db823d24423bca11bd1b526320b2c0e38eed04721b34360823706721c3c1c88ef504b20e0449c91eea39b484442087ab047a003c00291cca63308e40e780b104ba0b2c98c921110821eac8db823d24423da2908c74f0efe484298cc25d059608e498c88650eca1ea411e800b086e029a98cc23926324c4498e5207a40e090a98ec6c1046e071c05c86c90e423cdc98dc6070d054c6612e8239236a1b34360823706721c145a953178e0a4c561b58c64a627102c7c953118f361df40588705024a04ac069856903264c3e0cb81daa61b1c847b5530781621c1409281d901a64c1a11cc3230471475605391d503bd08e60e391b50e1e3bb4165823907224a7c12c838123de4a661b98966a3df46d40e38eed0702073c7808437014e1d7c43f87c105d21a1494c43f79dfa4a8c7814239a36a47bc7588039039e3c0421b82cb038e3bb498480a70ec2220439a875f10fe1e543a3875302ea4b1c05680b10e0a019c11c83f70326065c0ec808f26170dec14282f087ef46d40e38eed017202c4382803101a6039c20780151da23be41fb81a1012147be8da81cf1e0210dc1659309014e1d7c43f87950e8e4a04768803b00ce095477791ef25694c2603e80791de64bc47585307832e064a982c433014d4a7e1918ef4a3df065c0e391b51dde3bb48f7929ea60702b438882b91e4647bc178530181b201f41ab832302fe4b649068786a5ff320c67b51dd802a029c8ee8734a5fb21043da4f3d9e7a3d6c8f1c08523c54bde97b8f20a5bf083496f52fb881e3d0297cc7f507a54bde1ab8f6aa5eb103c7b747eb90e61faa979c7db0ff54bc604082a104fd48ee91d80a6a5df2204976c761014d477e1ab80a723be05fa899c0a708aa44cc3af52eb8076066403492e98ede03fa973c0d701aa3c248da8ef0a4d71c1493581250106034c0c952e586ae3d6a971c08525554b8606082f0a5bf021414f82809daf00e401d8ed71d5e4ad476e52dd811e01a496dd25b0ead4b6606c8124a5af0d5c13a52d58a8a11e42b48520a5a3032c96852d380c64692968c1c7233e008c01791b501061b343608339049602ec96682f8a59f01f413a4cbb9976029a966c6770d921b04300419181061c4c38282f1015a03040c8919f01ce0712965c36105b60e12964c33d062d4b1e4ac92b7067a46d436686c106651f3644387cca58b076409292c3a41a1e6222bc7130e0a1c3c2c0858b08ae170271ac7130d821c3c3658e34a583205c95fc7db0eb94af601c803d1d664aee78392b981820aac17852b792b20cf478852b5810203041559240a56707e42e052af843e0c6a955c21305054a668da80b9039e19fc769cf01199f1c847814cc78e1a21dc443888492b325641b99298995f135c0a684cc92b332bc94c8c8325161c144ac8cc712b60dd495592af03de079c0fc8191199e3b4c2b5803b1e3e161c21391af814e46bc03452afa55e4a641ba895b0e0a331c4ac8c8325163a4c8da81c7233e3a440c880d303ea333c2b58ea90b0e160421392b1896a495a957ccaf0d9a058418b52ad8036012c0e28192a557320c945870f251132be94c87052556020c8da80e70326467c0d781cf195d32ee4328764995f)) (q (ReplayFast.packedGroup 6 0x1c847ab8f1f0eb63da41ab84390eb63da410281231e3e01ec05c80b10e0a029c3b08763110221cc3d787f504f618c47c9840f072a17ec1ea475b82463c7c03d80b901621c14141803303fe08342078f451f26095421a933a8cc3146c7b7403787ee00dc09180b11dd63bc4780807b0cc210dc3ad8ef305060834777825524223c0c166933b8bde46f2908c03702463bac1fb8f01016202e43ad8ef305063bc41068eef04aa10dc330807b0d0617a416591bc8eb700dc1fb8f01086e3bc433081231dd601ec05c82c50eb63c0c34185e923df09748ded1bd047d1d6e01b83f70e423c021fbc03703a23bc412e803703a23bc436686c106720fdc64192bb0cc2048c775807b059602e43ad87ab10821d9c05383fb24a23be23adc2cb06de08f21fbc03703a23bc433082cb01720fdc11f85e90d0617ec7814661816207fc10282831de50fde01b81d102463bac77881cb07ee01ec16586cd0d820ce405c870f0f561e8c420887f0ece1f043ad929f07220ba494586850cc219fc781475b83a200dc0918eeb00f63bc416587ab10821d9c05387a710e61ec43ad80b90d921b048f78ef3040a0d5c13d867126363c0a8f7c12303a23bac03d81cb1dda02c413f92f1050a484475843f780f60b2c05c80b10e0a47bc3d587a30f4e210443f88730ece1f043ea80a706f20d5c779828304fe00cc142840f05c63be477a843508520fda01bc037199f0c8c6675339850a09fa8b0c2bf01721a0c33f85e90d0a08fc8b082e8a66f0dac5a3533590e61dec96c52419e3e072c7824037806e048409180b901621c1436686c10d963c2479281cb06723d5c92092bb0a363d4420784d7006613041418f4906ae4c5e1b78c62a5770dbc98b5241806e3c940e58f57086e048436686c10672048c784807b017202c438292bb1eb219fc34292411e920a0c13f8033050a103c7a8851b26660bac7a582c123fd4cce382932f98f64c461b98ceea48300dc79281cb1eae04840918f090e0a1b043658357248233bc2b784d719d9490601b8f25058e02e495d8f590cfe1a140e58f57086e078c9208f4b070e3d3a920c1231e1201ec05680b123fe0a1414582871d76490479c52bb806e3c940e587211ead49de12a91a9807a019a01bd2bb006e333e1658cce806f4aec0ea81210246074c01b8f0901b24b6493b92c50ef63aec0cb819910e63b643ea91a926223d24996c2c726430d5c1bc52bb83aa048409181d3006e0c8c784807b24ee3aec95d819703323b648d4828526223d24163835726424ad479c803d040609d43d888730e9601a2990ced91e9e1c4418982b4a6230a1497882a51e963ce4160930784be00f417180672607496c3e152bba4ee3aec0918f09006e02c40ec82410f360dc41ab88651e921f14141827f25e208341428f4b1e72097c171527782463c2403d80370162066c0ec82410f360d5c4328f490eb209fc1428039011d090606c807b048205fa3d9c0530131090638287870f0a21cc440877b0f2e049c0ed8237896a16342c0403786de0dec091823704823c2403d92d90eee1df443f88650ea61d1c3b287b3014e00dc79c921b807a4c9a01bc0ad0162486c033803700723aec95a80971e960a9493b521b82463c2403d837b015a0b547a592b505e23aec142921180724aea3d9c0b90d921b0421c931b1eb1090609193010f663c341208f0725be3c2c1628ccf84ba4732120c1230172095410091cd24220b344208f210f5609023d9d301199e01ec96c87770efa21fc43287470eca1ea43d98ec1243600e412a8066a603096415f91cc8f674b643be88650f521ddc43f874701721ecc12e91cd00ce0b34002803d23fa090612092e78bd21a0a95dc19b011d47f67b592df1e8d1ece96c877d10ca1ecc03d80ad040a0b14178828525ad333e66792d90eee1df443f88650e8e1ea412e91fca43702e479e8205058a029c12284390bd248563418f78846f0dec0ea81230e26070411b8ccf00f61c4c0ea81230382333c96c877710fe1d1c3be88650f5247f412a82590ef621cc3c380d9032e05fc90a8f3d04ce4b9290ad2f125724c0479d51fd8172473403382bf058a0b34002803d1e7a090497885e90d063daa667c123199e473415f82c51e1a4bc47854ccf8246096412a826ba5763c32128c0b90162486a11bc123032e048405c80b10e0a3c2403d80d925b21df43bd886510e61d943c3817f030208dc2058f50846f01ec36686c10672320c1b483fb014d048e05c80b10e0a1b3436091b5039e071c11b8ccf0246094419c8f571e4a4cb49978f49250a0a0c142802f0066064c20781971ea201fc1358381262e3d2c98892f110ca3aec3ac808e84d74cb40ec92c50f364b9c4328ed90eb24a040478eba84a3333c0e381cf236a4b8c1288a2f086e09aa517c7130d821c3c365807d00f201fc7938ebd1ec6487426084d70b7a3d942c98a2e84d709440918ccf038e073c8da826b2606029c3b191fd10e6000c90a5303a5c63c9c05c87130d821c3c36582cf05823dac7ad867f0d3e16f47b284d70b2613041ba8d20a3fb333c0e392e31e4e094409180ad01621c143af876310fe21cc3a987950ef6049498380d306f60e040c98f5b032e0bc49818285011d09ae0918ccf04d6000c8fe426b8246333c058870504d6064c06991fd824a1df44328765264109ae13582c7032e) (q (ReplayFast.packedGroup 6 0x4da621f86c90d820214955931aa6cf021c221840aa6cb0a0c7a8820d05963d049b1c0a704aa00f43b19361a4b601aa9afc4b5024d4d767d184c11e054d6e6bf8f94a6b33da475e8f650a3648747b153538982347a330c69f1d823ddc90e8660a6a33d6c34f8f64a68f0d5c0c1532986ae061298ec00700d14b1679b91ab06ae0a14769c185001e09d23b4c769014d35fe3908f928f67152c1ab86310a36147490a827904f61004744871d06ca4d4a3a5cf010a363be239bc8730e6d09468fc8251030a03647694251a5ee0d5c6bf42419afe3daa091cf2703323b6a01bc123006e4b8c8fc9329263a4c94053876310e61dec3af887f0f2a09449a8874b1ed64b1479393470f6609046bf47b3806e4b8c05680b1032e06643d98eda8e974c741289351024600dc97191f926524c94053876111021ebc1ab935904ea0a143a55359a63a00dc05a81ff23f71b2436091fa8e974c74128935106ae048c01b92e323f24ca499280a70eca21943eb874b015a02d436486c10c020de29abc5e906f3093c178831f06f60de2985c0a70eca21943eb876310e61fd43b088810f5e0e5c1ea85e90496093c0ff831f04ea4c2c1bc5355803a092a9a9c209040e194c8915351806e4b8c091934fa58e49fc790534d9d8a3b3c28d934b8c62100a9a4c35506a2448a120c123006e4b8c1208f0aa68f00dc9718f2702463c2c75e819b0e423da4120c1d11de64b64120934586ce0762992c2c726494d0e9958f12a67f0c7c1245329a63a00dc9718123087210dc21593031e423dac7d18f9d243a072c0e88ecf06ae3cdc781819b04814c763a580b901621c1433f869f263a10c4215840b1f194c7605c86830bd2048c01b92e301621c1498e9329267e0f641ea84c1072a0e6c2078ef903923cba99fd1f90fea1fdc43988650ec61df405382c71e4e3c2c0e48ef301b213041bb812ca65302c405c803725c6048c8fc86830bd24c4c3a5867f0d3e1a1499f81cb1ed24ca47cc533fa63a02c405c803725c6048c8fc86830bd24c4c3a5867f0d3e1a147938f3126530b1c22a80a70b1a1da4979933ea63b02c405c803725c6048c8fc86830bd24c4c33f86850e0a4c7499484550b1a4cfc3fa87f710e621943b1877d014e0b1c7858f6903a2160477984b526830364093533f8e0a0f641ea84b50736160499f5329a63a1d2c05c867f0d3e1a0c2f48123006e4b8c8fc8f991eca3c640e88357058e3bf439c826304823d0c0cb819b256a3b2298ec1d5016202e401b92e3024647e434185e926261d2c33f869f0d0a02d42b381d304723d94163873904c63d0c7be832723494c4e3828811102e21cc3ed87f50ed20f54053839507360b1c2078f62a61347e47858f19058e4bee2c99132a34f496c408474b8e9602e40588705234e10c42058f6ea5eb0d948915215858e0d5c0088013030a0ff413d51a7824600dc97191f90e963d6c16380a70ec621cc3fa80b901621c148d383d5072a0e6c97a51a7817217a42f6921496e31c847bb474b824600dc97191f901722dc434185e905821d2c0e591a72483099439c51a7817202c4382843708624c4a3a5c2c101722dc401b86830bd21d2c09192e323f202c438282650e7210c42058f2e96e32dc401b92e305821d2c09191f90e1e469c21c80a724821d8c7828f27072221cc1ab8cf70fea18c498e524183961d2c01b92e305822dc48d3812323f2029c3af876510fe21943e087d70e4249047b4835706f20c7c98492fb1e89469e091803725c647e479b8f6b25ee072c7d18437014e1d7c3b2887f10ca1f043eb8379234e4bee12f828705c52dc601b92e305821d2c09191f9017202c43828b711e423cdc97b81c903963c0c7d180d9086e029c3b08763110221cc3c287f5030a146c9948f9496e3048c01b874b25c60b048fc8b7125f618c421c80a70ec621cc3fa931d887202e405887050e4219b499f81cb263a3cba99fc0b901621c147c9931d881e0e541ea4b71a3f24adc5b892fb9e4e4b160e58d7f8e423da25b8c35716e21ebc4408761170f10e40534b7184f20b6c5b847d58982495a3a5c3810e9600dc05c867f0e1e07541c892c5170e4b8c16081230e2235fc7908f6b267a0ad4105803725c6048c97b8f21016a09247c1831f064e0de478193350fa935fe091803725c647e405c80b501621c1433491b304be35fc124931d251600cc105863125f535fe091803725c647e433480a70eca21943eb875f10fe1e54382831f06f2197c95b8d7f02f607625c3c2dd05be2d8416e82df017219fc091803725c62e1c97b52c58e1e075401b80b90e9619fc1c892e302461c1499f83811b0233e46c9826f1ed63c2c390817d02f60dcc7b481d1258a3bca99fc03725c602e43a5867f05821c3c0ea839102460e048fc91ff19f2364c33892f6a60710e42188f94a4e31d7c053474b84ca01bc93882bd0d0a1d2c43987c3263d49c601b868525c6019413282c1263e4c0c938533d87020d5c601533b840a46f201bc0b9006e484634186c90d82181a3adc3571a4900de01b83f7859e0b2c7ac4037806e07241fb812301621d6c7ac8f211e6e3e8c21b807b014e1d7c43f879f24223dac141827f03fe08341428f4704aa00f4111521182463c8403d8437014e1d8444087af0f0a02e405680b10e0a0d5c1028275050a46ac0c1851b08163e523adc3f70246) (ReplayFast.packedGroup 6 0x19fc46985870d0a3e349e0c58d08a91e7e0318179058e01ec053876310e61fd43b088810f5e1e143af887f101a0d5c0be80370e0a48543cf9387277a0f4c2f483f9082612d49aa898904f2162c14280af088a026c767531b82fa1b2436093c11f2a111498d53c182f20b1c03d80a70ec621cc3fa876111021ebc3c2875f10fe20341ab817d242a1e7c01b8705277a0f4c1fc84b504f6162c10284451eb11e7e01b87050f3e4efe21e84451f394ef638283d3046e113a0bcc17d0e0a05e4955c08725554eae043870525571104205417982fa4eac98192ab059e05f403d80a70ebe1d8c43f8873101a1fd40bc92e327733d8c1cd93b9277700dc382879ea7730e6c9718705087a3d949c383d3096a16042c6866508a905e695582cf02fa4ed40bc82cf00f6029c3b188730f4e1d7c43f8747276e3d449248f6f04b208fc0028066a76f01ec0538eb904463d2a3cfc58b096a0f4a111c0850ebe21fc3cf827f05060a140ff820d1e7200f412f82229d730e6c04280a70ec621cc3fa80370e0a17ec9c383db096a162c21e82831ee207fc9b84179810a4b7c978827f05060a140ff807b014e1d8444087350ebe21fc3a98eb9007a4e4c7a88ebb073605e29c9c5fb04aa46f275cc76111021cd43af887f0ea601ec7a093931d7105e60bc808ea76b0b3c03d80a70ec621cc3fa8f631e9200dc382839b0bf60f6c9c384b51eca4ece21e858aa55705f49d593031ed602149558f5907ee01ec053875f10fe1d1c9d88f79244b0964042806b007200f476792251e8d4ec63af887f0e8e3dac04292ab1eb249dc8fe53ab80f600dc38284450b0e16349ce92e30cfe4ebc34293ab0fe21fd443f8873101a1d8c22a80a705824d428e6c32323994ebe218842b1ec64da47c653ad85820b2c7a5536d8e1e1c4433f936d0d5d4eae3828037088a162c25a936527530e6c1e9539d888a48429c8c0d905270c8c92b417d82fa4e44149939d273701ec1ab939aa74f1c3c38884490d1e1aac3368d44a7373e8c21c82c9014e1d7c43f87470ec621cc3fa93a700c61d8444087af27360f542f4824b03fe19b413d539b810e1c149cd53a79f4610e47ab85fb274b4c741ea539d82fa4e447d18293087201ec7b4808726c51ece2f68d3e8bf31b2436085f38c160df62fd8d3e85274e447c9817d27223e8c21a807b059e029c3b088810f0a1ebc3ff829325c63da431883570f6609ec007817e852705f49c88fa3086a01ec16780a70ec222043d78f5705263da43188357040a09ea149d3911eae05f47d1843500f60b3c05385170a3a4e747bb82590d1a0a4a190c62f22450a4e04282cf014e1d8c43987a70ebe21fc3e08e8905d246c41be8285050207fc10691bd047a3d142fc85f306420a4c891539d810a1d8444087350ebe21fc3a9939100f64bc413f82831d9a0a140ff939380724e5404783f502f305e400a5391a7224e4c03d8437058e029c3b188730fea4e729d1c0af05f14e8621d840aa73f021c382843b019e4dd69ba840ea73b021c382856f07a64e6e1ca840ca733174c11a53979eb23de47c48259007e01aa9c9c17d27221c849c953958072024a9c9c0870e0a3dac141803308194e460be851b271f1c847ca536782963dea0bec70526ce05f29c6c44324a14dae2f891bc82fb05f421f936b1f2601ec01b867f0d3e3ddc9b68f69057a4e2e34193898bd23e1e218924082fb4dac7c98f99085205f47c38f6926d64e147c951ef840a47ba9c3c42907360f529c2c6830bd210a403d9239858e029c3b08763110221cc3c287af0fea48541ea4f878cfe1a149b5807b006e0214955827f05063d5c1428025041a02ec7a282ed04aa3ddc15f91b082fb4dac7c98f9926d60e6c05780b3085205f403d93631ed20b1c053875f0ec21d8c43f888110e620343d787f507aa17a433d868508a20fe4208841304f23e1c766828524714d8e95582831eae083416593631e894dfe21b85f124814dee4068450a6e309648de536b8a3605f401b936b089210fc33f86830d3e17a49b6937124a2234e01b843f0cfe1a7c9b68f6f270a09949bd88d301754dee7b78711270d4dc603d9351086e0b04920536d810a0a0c0129370a6d71c149b3936b058e4dec28d817d00f61d2c7c680d9085a029c3af87610ec621fc4408873101a1e143d787f502fe4dfc7c6842d016602dc057931926da09d29bdc51b02fa00dc388806126f610fc33f869f26e249447b18f6f270a02ec9c3c0811d8a0adc145890ca70b3dbc7b1870f0e2203340618f2f07224e0e76282b727030a2c99e53718e22021413f8283017608349b8537b82fa1c149b582c726ce146c03d8f8d085a029c3af876310fe21cc40687f526f64dfe33f86830d0a17a49bec42d08aa15a41ec537b80f6146c7c6842d014e1d8c43987f50ec222043d787850ebe21fc406874700c202cc057931904ea4db40bf9379800601a298cc1ff002608141ea93191ea14db60cb8285013a3e342168ec5011a15ac227417d82fa4db41ab93731ed24dde012802105054dd601380baa6e701ec01b871106ae3da404292ab04fe4dbc1418f571f2607fc10682cb1e8a00f49ba8f99087e4dca9bac42924e7029c3b088810e6a49ca9b9c67f01761a7c9b8c0c305754dbe042828300661c14221840ea6db0d5c9b5c4370a3601ec382936726cb3d8c04292ab26c9)))) (q (q (ReplayFast.packedGroup 6 0x164c9efc2c71ed14f4e38283751a494ef609180630ebe1d8c43f8873101a1dec9da85e90cf6093c342831f064e08e496c8f00a76b1d8c43987f50ec222043c293d307a9481e90380a6a443155c8914a4b90e61fd41ea41238246109c908819f8e0a109c92793028247048c03d819f149648441fb80a70ec621cc3fa8d018e0a00dc2c584b50ff5292e0bc87050d921b04059843d088a11049df8f531f1a182c2fd8e4f1a5218c41b5865f276a35f472885f585d609fa0cfd2212422340403d922124220fdc05383f7024605e401b87050d921b04305819f0bf6292c7278d2906ae1c8432f8f69257e39420cfc76111021ebc3c2817900f61c147d18e8b1f3a4ec40678357040a34ac0c1818504ea34a438f92c501ae038406f828506ca191c2fa91231dd2067c8fb8ecea443048c9de83f724414f767cc87211f39488636486c10c16340403d80a70ec621cc3d380b302f21c149ee85fb1a520d5c1b987211ed2488412253dd80f6029c3b088810ffe1ebc3c281790e0a3e8c7458f9d276210ec9c78357040a48546958183030a09d49edc3ff0c5a18cc38f855701c2037c97a53bd824601ec221843f1f1a3d4c1cd82cb014e1d8c43987f50be20f529bac7f31db322043ff41238856048c76c921107ee4dd29bcc08501754dd638280370b1612d4908807b014e1d8c43987f50ff53b66091817900f6111422083f7014e1d7c3b0876310fe2204439880d0ffe1fd49ba8f511eb20e6c76c93bca6eb1114220807b014e1d8444087850ebe21fc3a3817926e601ec053876310e61fd49d893b50bf64b7c39c938704aa3d029b9c35726cb4de40c2531d814e1d7c43f874700d600148de52bf810a09fc6a8c2ed017534067ab875b8e423d62091c12324220fdc215807b006e1c14053875b0196340404393749a031d8c43987f50ec222043ff842b02f201ec68083d51aa249242fd83ff1db34d2c2098ed79e924bc475d4d518ec621cc3fa842b1a020f542f88f589a030e6c9ad475ba4221d8c43987f50ec222043ff875f10fe20343a387050eb6493c215817900f64c741ea92490bf6100c7ab8f250cba08e23adc4490e1e1c4c2de81790e0a3e8c79b93b10b261d6a3fdc3d307b20e541cd93c924923e52091c42b05a201ec3fd83f7014e1d7c3b0876310fe220443987470f0a1fd468084b51aa2048c0a08069000e00ec1ea8ee90bf63b62091c0b702f205d401b87130d9a1b04091813f0662051403481bf007a3b5a6a8c07b014e1d844408785016605e40ba825126ba4d8c96f828309823bbc0ff93931de134063b188730fea1d7c43f874708564f323fdc42b00f635443fd8d01014e0b2c7ab84c109723bc40a68f549a031fec6a88443016e10ac224817900ca1c143af87610ec621fc44088730e8e20343c287f527a60f542f4867b0d0a11549eb814d00d20fb40018d010ada4dca3fdc443016610ac03d93d9014e0b1c16593651e920e6c978827f07a63aec14287fb08264afc9ca53d98ec21d8c44088730f0a1fd49e983d29aa3110c215844902f201ec38987050e1e16f46a880a7058e0b2c9b28f571e923c9497885931d76104c6f34d51888602dc215844902f200dc03287050d9a1b043b08763110221cc3c287f527a60f4c1ea84b527ae048c9ea813f07da0cc41a08d0106d635429ebc5f11eae130477853d5816e1b343608123027e054c1984123816601ec01780d301ca0a0c0c2818106ae048a9e9c17900f600441cd818506ae4d929e8c79503bd4f3e0539209024d4f36034800707a54f2e1ca839b27923e329e2c42b0cfe1a0c34285e927894eee21c8705006e162c25a93bb072a0e6c9e4924907b14f2638293c7810e103a9ddc43927754f161ec913508a94f0e34286651a814f065f3866d17d54ede6a086651a894e9e3b188730fea1d7c43f880d0e0a0e6c9c383d30bf612d47a585810d1e4f026a0d2351a814e469c8807b276e3dbc7a882590d1e46c29c8c2c3059a3d2a916c0651eb63d2412c85fb245934562098d150cda344a9abc0390736104c04887570eaa21cc44087f5101e4ef298cc63118d947be03180ba82fb3e347ce863102f939fe7b592f11d9d0a262f683d4840f1e143d787ff040d05f636486c10be63d4a0bcc17d0e0a4aac0bc8e77051139f61c08cf69cef0d5c218842b2606234c7c6479f80de17de92e81de873b01ec9c8428982f20b1c03d80a70ec621cc3fa876111021ffc3d7878506ae05f42b380370e0a1e7c1038e850512162c25a83d30f5e1e1403d801100260e740bf827b04ea152c1b2862b22490a260bc82c700f6029c3b088810f0a1ebc3ff879f040e3a142fb80630cb61d8c43987f50ebe21fc406835702fa159c21e8f8d263209ec13a82851cee3dbc9d382890d1e0f54228839d224d39de057806300f6029c3b288650fae1d8c43987f50ebe21fc3a3931d04134d5c1ea420786ae0b1c03d851d0a2e4854318840104f6262413c8653001e080c1048207050a1c740bf819706ca02348918e771cfa015404f45f78f3e05e4163807b014e1d8444087ff0f5e1e142fb8f51249247ba2fbc65b0d821b243058357058e01ec28e8517242a18c4200827b1a7e09e4329800f040a082410385f702fe39fc97a485990b2221c98dc8950e451e7e0bc82c700f6029c3af887f101a0d5c0be80370e0a4c6c3cf8f95088a) (q (ReplayFast.packedGroup 6 0x29c3b188730f4e1d7c43f87c10eb609645b89251010a1fec34291b105d20a1495d8281063e07fc11e47fb8d821b2430581790e0a34042fd87fb1d0d340603d80a70ec621cc3fa875b1a024dfc7d152518e0a3dac93385fb06e634a25b8c17901be0de46968e4f00f60fdc053876111021ffc3ad80b3087a2dc47b592438e424e6a727c6c10d92182c382870f0e223d4c3558f9d0bf61fec7284d2d9a5a393c163875b02f201ec38280a70ec222043c287af24a20d5c4be81850306003c0cb8275050a0a2c1438ebb24863ce2928c76310e61e9c12c92258be2487a727c75b06f205e43828e4f1ea534b6696843f242134b63ad83791ea63d94165808516e30a0c13f81ff050a34b23adc0df00f648947bc82cf014e1d8c43987f506f21d6c7bc8f7116e210f49dd475ba5c61d6a912c0df06f23dc49b4875b8eb63d6a1bcc42b06f13a2e1ab832318c9393e12c8e8a9a5b01ec053876310e61e9c0bc8259236608f418f92ba8ff7197c7274379a4a21fec971932500f6029c3b088810f5e1e143af887f101a1d1c0bc80df08921c3c38886ab244a0de401b8d2d0e0a3dac34784550e4216342c38f688ff7037c928837902f201ec1fb80a70d821b2430584490e1e1c4435580370e0a1d7c3b1887f10e61d1c3fa87fb096a162c5b8927b0d1e3a1a93dce531eb12dc65b88f78a4a3037c2248379245b1c3c388927a9ca70964037475b80f6037c16380a70ec222043c2875f10fe1d1c133817925ca4d921bcc17901be1d6c971837908921c3c38886ab244a4c9403d80a70ebe1d843b1887f110221cc3a387850f5e1fd47298d2d86ae05e403d8705030a34b4001800f00d60b7413a52258e0a4b947bc8d2b2443197c6964e5388921c3c38886ab0e0a3d6c7b5868f1ca61c843368f69270e11047b14f3d9eee130477a4379888611143ad80af016e02cc0bc807b06f20b1c053875f0ec24ed443f88810bd220343c2867b26aa1a1422a8451268e3e4c20983571d9a060c0cb809886f3110c222875b25c6037c03d8f691eb60b041bc4e878e0a394c3368e508eb7037c74383f71e7a099c03d80a70d821b2430584490e1e1c4435581790eb648849128f571eb211041ab93a724923502910c6c10d92182c3828f4b25ca3de42fd8d288eb7099c06f83f724421d6c912c07b014e1d8444087850ebe21fc3a3817902ea096498e806b0bf6000c97b8184a4431c847bc4f3d81be02cc0ba84491d0e488413f8283050a00cc03d80a70ebe21fc3a38f3d245a111c9c892251eb148b6382840ca44348b47b54f3d9e963cf47bc820127253e262f492869d0f111405980df02f201ec3828e871eae3ddc12c93631ed23a2e1ab8b689d0f110c06f807b275a0de6053875f276a21fc2f4880d0cf61a149a3845481bf00dc06f842b084e10c41bc939f25464c0a1bcd2511f19048e3828e8a81bf0de409192e300f6037c7439325014e4ca403d812325c60de406f8e87264a029c0318179006e1c149de8e8b86ae25f439080bb019e3e72743c2d10cfe1a0c95193510bd24f2c163922a81bf0de409192e300f6037c0709325014e1d8444087ff06f2038409192e302f201ec9dc939b087a11049df934b1f190386222843f1f31037e1bc812325c605e4743932500f6029c3b088810ffe1ebc3c280af06f2048c03181790e0a4ef41ab8d2b261606140c187210e3e3e24008800f01c2037c7458f9d080e09d49c783650c8e18cc91083fe9d0f01ec3828443087e3e347438f6507360b1c1ab80a71a561d8431686330e3e22043c287af0ffe061497a8182a6e7164c522437986f2048c971807b26e64e1499280a726531d8c43987f50ec222043ff878502464b8c0bc807b006e1c149cd858b096a49441e993b100224ca29cdc17900f63e8c7b4939b26963e4a9c2c12325c64e149e2c0370e0a162c2c384b50b1a4f129c2c1790e0a3da49c2835727ca3e4a9b9c12325c601ec9f1932526e54fa61ab85931e4d4f9e20989f0a7c7048c1bc86830bd219fc34292e300c605e403d80370e0a4f8c06580bb010e25f49da8375014d4f8e2b3844902f201ec38987050e1e16f49f193e11e4e029c1ab93b527cb25f420553e38e0a164c11c8a4526254f7e96181dea6970e6c9a553d98e0a34942b68d1e9c5b13040934bbd8d961b0426b84490e1e1c4c2de87051e4e3bcc2c984c11c590de609192e3177a4c9403d80a70eca21943eb876310e61fd43b088810f5e1e149ec80af00c605e49dc8357030a004400783d504ea17a41428378a7734b8c7b4844127631d8c43987f50ebe21fc40692e327724ec29eccbbd00f64dce053876111021e143af887f0e8e05e49b993bd8e424ec297ac3ff0aae003c07080df25ea09d25dec07b277a029c163812325c62ef47af53d388921c4c38781d50b2616f49e953bd977a110c222875f276a21fc2f4880d0cf61a1422a8f8108864d1e2b693d8977b110c22280af02464b8c031817900f61b0436593bd268e029c9f0838705f219dc127824b064e082c26b93df058e1c147798f3b0982098c5de53e1858e3c9a9a3d3bd02464b8c031817900f600dc3af87610ec64ed443f888110e617a440687850ef619ec1278685063e0c9c22a858d27c20e1c0fe819725b24d1c77953e19e6a3bb426093d8a77b112409192e302f201ec389870f03aa16f49de80a727a6) (ReplayFast.packedGroup 6 0xfdc36086cb0f5646d493fc4f509a51eae98180df1e423c2478a91fb0bf60e6c96f83db1e0e1fe4100825510821eac11f521781c20dd401b840b05d90a4e3828083006e065406991b51e064d741498f5888171c4c382840aa3f7037c9a7437586ea485c05b80e125c649fc38280b3006e065401791faa4ff037c96380371e323c849cf927ea42f0dd490b92638166037c96380370e0a10f49df84411e323e340ca8631005e0a0c7b2521781c20dd401b9217273e4f7290bc0e107ee02cc01b8705242e46d40ca802f01a639de1418e76a42f109c05980df258e3c847848f1524fe01fc96f82831e0e07fc9c94e77884e037c9638d1f00fa029c3b188730ef648243188f511cee3be2904cf031cee3d6268fc4270166485c7a48ef300fe0c8c053920924c50dd605b80b301c200dc3828375032a00bc0738283264a19cc12585e91a3e1104943c42701660de490b92679dbe01f492cc03b235d347e0708d1f06e919ce0598705006e0654017828301a646d468f84410ce534063188ef28ce74c9421380df258e19cc1fe807d014e1d8c439877b1a0217ec7818e7786460492339c42701660de47ca8f51242e19cc77c4d1f81661c1401b81950062112420684468e673cdc8f58ece8ce701f410283230ce50ff67b585fb1e910dd606f92c71e420dd497183fc86eb037c79082cf084e4b1c78485fb06ea0ff693f844104d50dd606f92df25e23c1c75982550e650bb606f8f2104d71c8478f40e1a442037c01b87130e0a038473b80e107fa037c176867f244210ac90893c504d50bb638280830102021c75993e71e2909ae06f92e300c61a1401b91ef22da032c17681911e3e4c2478240e187fa488406f80370e0a1b0436580b3084e110c222826b1e3203847c691b5032a01fc77e84d701a6130468f837524b109ae06f84450886109c05983fd006e1c1436086cb04d6485c78a8f9300fa0b1c8da81951df2135c06984c11a3e49661b9925684d749649718445084e02dc05980370e0a09ac8da8195005e034c12585e9270e0de43fb82c710ca3da4779877d1c5909ae03f925925c6037c21380af01660b4478582c70ff60de40538411082617a43af8f131d6619ec43f805701361d1c17592bd264e09aa92cc0df088a110c21380b3006e1c1492c8f51242e3c547c982cb00fa499a92cc445084e02cc01b870524b246d40ca802f05064a1c958c2c705963d22943c39b00fe0de4053876310e61fd49eb83d2a4b3037c2138f09059617c41bc43fda442037c01b87130e0a4a1c1fe8e779e32102e04191d3032a008c073925901750ff6943867f0d0a1a0c2f483fd058e01f406f870508564f140538e770ebe1d8c43f8873101a1fd49be8f1f1f26020c205528781be1114221842701660ff4163807d244200dc38280a70ec621cc3bd92b11e3203848da8195250e3bf2958c0df006e1c1473b8f151f2646d40ca8ef9250f034c716527b81be11142218427016600dc3828e771e2a3e4c7a89267a36a065477c80d31d0f0c8c3ea43fda442037c01b87130e0a3a1c9718f651e1610ac04191d3032a039c1fe91ef24b3030406581c487fb037c78591b51de61c140418037032a039c76d803b258e110c22292171ed20ff4260925180d2490e1e99241a3c21d1a910c43f25453a1e90880b308863a1c90b82cb00fe109c06f80a70ec621cc3fa8e771e3203842f891b524323bf2743c0df006e1c147848e871e91485e06f80370e0a3c547b18e87a42e065273bc0df258e0fe43fdc07f06f2029c2f4875f0cf621fc342937a86f301fc3a093868447052c19c419fa3ce1fca0bcc38119dd037e1bc87fb033e088c21b843101be05e41ab8e87275639da743c2670e0a1c447c9921d056e3b341458c0886f3088c1bc8431086e3e349d58f989c9f4aec99947fb8446037c21884371ede4eac7bb419f8ff6067a696c3812665067e0cf822291a710e47bc47fb8446037c01b875b086e4ebc9d58f688eb7109c9b64251810e4e82111c25111a60de403d875b01be088c97182c1014e1d8c43987f50ec222043ff87af0f0a05e401b870506ae34ac4be81850306004400780d7032e09d4142828b050e34b472787fb0e4219b49cd83db096a162a3fdcee91d9e3d1c02c87fa9c9f1c140bc835712fa01ec057843d08764e6c9a68721012e3ba402c8f469a5b1c14695870f0e221aac9108f9c84a3088c9718f5f1a5a088c97183791eca234c03d875b01be0b04053876111021e140bc8175006e1c143878e4f25764ccc1c8912d02960942727d2e300f61c1418f832704823bcc2c580d9256134b611192e306f23d944698f6b00f61d6c16080a70ec222043ff843d2485234e1bc807b0eb6088c16080a70ec222043d787851a5a0de406f817900f61c141ab897d030a060c00780d7032e09d4142828b050e393c21f938d0d064e244694e4f9dc63b247a1922d00b202bc04b4d2da5c63d9421f86830bd24902680d2591eb12dc604280a70ebe21fc3e09207237a0c7c0ff92bb05020a14171422386f201ec69683f7014e1d8444087af0f0a1d7c43f87470eb6037c0bc8e4f04460d5c36086c90c16037c0bc807b0e0a34ac4be8185030634a400780d7032e19b413a8ee9272e0a14145805b1d9e1fee0618096844734b403d83f7014e1d6c3fd82231e911fee0bc8d2d0d821b24305807b07ee))) (q (ReplayFast.packedGroup 6 0x1b2c36084d7084e1c4c38785bd1a7e1d2c68980d91ea23a1c7c94d3f8e0a31949ec8f5706463c02689c4270a361d2c7ab80d90f470c8c902440f8d9a1b0419c80370e0a3a6474885851d150a4e36686c106723d8c7a48ef306463bcc38286c10d964e7426b8f690982146c65a427b881e09ec9a782930f4517ce7d187130e1e17ca3d1c6c10d92182c030870506ae1e8c7a88f950bf61c846a089851f2645b42c58cf506de04dc63547a386ae1b04364860b0f461ece31887b28f471b04364860b0e0a3d642f88d291a7e0fe468945f38b7a17cc7ce429384f6103c14981490f451ffe31893b68f47103c13d82930f46053c7bd47a384f647e420782932562109c057870506ae1e8c6958631014e1d8444087850f5e4b140c147a386ae109c3398427015e3d6479b8205014e1d8444087850f5e09d414291ab02fe035c0a18ee88ce74bbc10345f38e0a0d5c3908d250b263cda149c0370d921b0474c8ea11d560d5c31885f284f74844149803704f60524749427b888a0a4c01b936704f60524754427b8526103c95891f904f622043f9851b088a109c91087130e0a1c3c1ab839b0ce634940a685b68ce715b41e9427b888a109c0a487ff0f5e1e1428d80371d3239d41028357242a09ec339818527b6060a149c29324211dce0a78f8085274ac4149445382a21332207c40f23f23d8c7b584352562029c7b584350ec621cc3fa839b07fa0f52207c0371d3605249108f65006e3a6c0638f0b1ec6018495887130e0a1c3c7938293273a02ec2de8f690a364dca149c445084e02bc91091f9014e1d7c43f880d0526103c3b9831f0f464adc78a8f191e0a3c7c727859307f2114c34282f89a033dec3d5c51b1f011dce21380a70ec621cc3d387a30ee63c223d1c427014e1d8444087af0f0a111405782f1050a0d5c3394773840a17c4122467384ea003c10281851ea2146c7ab440fa4421c3c38984450b7a00dc1c7840f006e19cc0a78ea88ce700dc36086cb06ae054c0a784cd0b0a4f62207c14f1d250a4e3b28865107e1d844408785084e3d8c7858f651ed23c9c28d85930ae212d425c93d51ecd0906222922c81c321943b940df814e1d8c439877b267e049201bc0e104820a4c9718d1f271a1c140438037081e037c0ca803108190bb6347845081bf037c01b87051dd647e47908439014e1d8c43987f505da4f241ca83d3096a13042c58f1e881f037c8da91f91e4210e4053875f10fe1d1c17693c907424d0a149c0e104824eb41498705010e00dc3d181950062103c339843b08824f723d1d3ad0526037c7908f0d1e12491421c873f84b21cce98e873f06eb002c11f42ed88820bb2149c0df006e110c9b793c900620e848cf8f131e1a3c24785803f04b201ac3a3887f0f464892120c37501c2037c963824125c609ac8fd8705010600dc0ca80e7264a4c0c149873324ce3d8a399c705010600dc0ca80d3236a4c9406f92c700fe1464053876310e61dec399935f0b151cce992807f014e1d7c43f87950e8e037c9638705010600dc0ca80e723a6065c93187ab26ae18c439987fb87020762149d1fb0e0a020c01b819501a646d498180df258e0a4c03f80a70ec621cc3bd85190ff618c49ae81268ff738b47b445199a023c0a149cf631df23e4c03e84c1279d09ae7b78f5b0c623de2120c0e106ea0fdc1358705010600dc0ca80d3005e1b048da86cb1cee1fec1ba83f701c209ac04191b50e0a00dc0ca802f01a639dc9818eb9014e1d8c439877b1e360dd407083f704d646d475c8705010600dc0ca80d32606090428c9285050a0a4a75cc6cb0d82135c364860b00fe3e5477c8f932492130451a429384b21b04364860b052646cc8d885fb246a0d9c90345199ede4a7c77a8f3d00fe495a120c26b010646d43828037032a00bc0698e7726063b6c12092091ede01f4102924926e109ae98180df1e4247ec78a8f0900fe037c75c826a8a2b1174357440b8a321454891437586ea038401b87130e0a102c04191d3032a008c073922d0176033406181c49db70e6c218807f275a1c140418037032a034c8da80a70ebe1d843b1887f110221cc3a387350ef61e9c76d8edd1e373bc492981269dbb1c140418037032a039c06991b5040a005401d8edd1da2096419191b69db71c140418037032a039c7ad8edb24963d223fdc58b24fe161a205c37501c2037c7868f15058201fc9c5437581c202cc382803706ea065401782831a3e039c21f80b70816092c2f487fa9a3f0b1c1608f5a8ff74a1c7b28f8d1ee201f47c347ab9db61cf601d8068881702cc382803701c20dd40ca802f0506039c06991b5087e109c9d68d1f00fa029c3af887f0e8e1cf42058f6f1ea2492c76f473d9ea63b8c9258f7088170e6c21380e1275a037c22280b30e0a00dc1ba8195005e0a0c8da80d301ce347c03e80a70ec621cc3fa86cd0d820ce436584d723a64b1c387928724f61fec1e985e92576393c2098f3d0e7a0e4413791eb03ea4f64766437581be111421f84271e1a3c5478c8f1f058201fc1bc839b014e17a43af87630cf621fc4398685101a1fd422a83d30b1e130478d8eeb02a63c42070c0e1006e1c141ba87ab25c6102c92791faa4131c140418037032a034c8da8f6b1f46482403e843719761df290bc765014d1eae1ba8705249e0dd43828037242e162c25a858701c2) (q (ReplayFast.packedGroup 6 0xe347274d158e0a104c6038d0f0516146c7bb4c9d8e0a1b343608ebd1ed23d9428d84131a1e0dcc0b0833119391c7e13d837d275a1c4c382870f07221c7c3a58cdb888a318e2c3858b09ea17023a5c0bd00f62b3c1ab8205196a1d8444087850f5e09d4142923718c6065c0c1817f01b21d2a65acca5260a3e62652c429014d318e05e9232959f1c3c38985bd0e0a3d6c7938f691eca1ece1c0851b0b2635e238fc70f04f60e4438987050d9a1b040e0871f088a19ce2c3858b0b82132c19c86728e3f1c4415b87130e0a1c3c2de87b306ae1c7c28d8ad91a1e34946778c09011a075c75b47b38e1e1c4c2de8f5b1d7a3c9c7b48f6508260e042c98d6086fb4eb403d80371d323a8c74d8e9d08520d5c10280a70ec21d9444088650f0a1ebc3eb8275050a0a2c1438e8d1d2e020402a837d23ee02fc747809701ae065c0bf437d86ae00dc38987050e1e3a542fa8381088a161c2c593210b820c8c2658e9084f709ec058837d1e2a3c2403f82cb0f664d3c79092df25e209fc14184351e0e3acc142801d008617e401b8e93082a104c789912f1e311ece78482cb1e2a01fc05c80b124421a0c78c85e908522b3c96f82831e0e07fc3d94acf9e2a488478c842901721a0c2f4807f1e123c2c10282cb006e3a4c05387631e2221cc3d3814f048a0c8c7754ac98c624bfa3eac6a505f117ce28d87210be51cde99b8b488ce71c4c0e0873706ae0fdc3ea83231ea63c943398eba8fab3bb477e86731d611cde7b28f271e923af4779841303360c8c564471f9d9a3cd47cc86738336104c56b45f58e1e1c4c2de80370e0a16147548ea31d2a0ff62c98d2487ef1c14339437d8d8209ec05c92110d92182c05886cd0bea09ec05c921107ee1b04364860b260601ec05887130d9a1c7c19c87d50396318c1be826725be4bc413f828303820a140ff83fd159e3bc47928ed71e720e6c06c819b0086005439b808e959f0c8c77785fb0f67095c8de43fd8bda1c146358cc502f62b3a1bec6c10d92182c1fe837d1e920d5c3d94c638d821b2430587130e0a3d6478183230be231ac66292f702f64bc40e08ace8fab1b34360871f067209ec05c921103a6318c14981e71c9d1c7e360827b01724844366870f03920744689814f06620e3c3d58e4e8beb3d447ca92490e3e0ce477c832318d6336c1ab836b0cbe3d8c64085f519b91c7e0e88d7e86fb0c8c1be83571de50ff61fe845386ae4c6213dc27b0faa3c847848f150d9a1b24360860b0bf6114c19c8eeb06463502229c27b006e3a4c0a78f1084f701ec3ea83f704f6021414180250e0a1b3436486c12606182c2298339196a159c73b871f1d0a3d4477c8f9524920c8c6628cdb18d6328c1a8839d08f2449a38fd2f1010a4b7c13f82850506009403d871f0d821b24305930303fe099c69f8ca51a2a3b5c7a98f390826010c7a7923d02c23c9268ac3231dfa3ac41b98d14994b099c6a085fb1dae32947a94d418e0a35046624ca5882619b46524d4199b60fe46514d3f80f63c0c7ce8e7f23fa03646a04cb58faa4d6c13d80850506009496f92f104fe0a143ea807b0e3e031c36080bb088e1b2c22984d70d9a0ce400e8c63052601d422f83731a7d318e36086c90c161c146318f591eae146c2f68cc498c71b2c36084d70e0a318c6628cb50bde4d72631c51b0a3a145c7d18e890bde336c635862f0c522c861aa83510e3a448a38fd303006e3a8438f8e771a25114e36087d50d92182c981827b010a0a0c017802504fe0a1497892df04ce1c4c36684531cee318c063814f01760cc409f814302a205242bc81c324de3e0c5908ed71eaa3d4c792859515fa104c7bd4b219e5a3df47bf85fb0b2a2c8273bc0cf087a02ea229c7d504f6021414184531a2700dc7558c9b8e423aa23eac27b010a0a0c97880370d9a1b0436592211a2611143ea8f1f1e2a3a4c7848f191d66114c20983391dd6135c19184c11935344e0428283004a4afc33f47d580f6488413d808504fe0a1414192f125be099c9ce93af18c6114c6898f511df23e4c165832301b21f52689d39d0d821b3419c807b25e24884042828303fe09fc14292df0d92344c06c8e770a36393c17586070cf539de7cc8f451d9a35061cd80430826024c00a87378e6e1d5a689c7050e963bf4758841318db343c1b98c9c98c700dc38f8ea088a700bc01286cd0d821b2c0a7833108a604fa38fc0371d323a8c74b8e8d0596010c20985f9a476024a149c51b0e960c8c7ab427b8d820a4c364860b0e3e4d3c366827b06720d5c2fc8f511df23e54924832318d517e638f8293269e1b34360827b06724ac48fc85f88ce7318c632437d86463c0c28c837c8bf30d5c38286731a56319431885f91eb119ce1ab930318c617e43398f588bf30c8c78185190bf1318e63683f918bd1c7e149934f0d9a1b0413d83391ec63d24779832307fb3dac74087050d921b0430583fd18d6331466d840b86aa0d4428e85170e3a0d4e317862922450a4e36686c104f60ce41498f151e163c247758323256e18cc3168e790e0a1b04365939d09ae3c7c2608c63196a0d3e38f834f06a6102a149c27b05261b343608339256247e49ce840f0d961b049ce84d7242248841ab8d131cee1d2c6a08f511f260c8c2608c629cef393c0fc8d3e9a831b2c36084d70e96146c7ab832318c612f40b18f9e9a27) (ReplayFast.packedGroup 6 0xd4c3cd88650eca10c405343538b1a077a1a8c085277e09fc14282a5235a094c7a3417d8e1e09ec1c882931a260d4c1a8817d1ead0d4e38783910d9a1b0468a8f3486a31c3c1c886cd0d821c7464e807b275a10d4053876310e61fd4387839102fa0e0428b851d1d1210d436486c10c160e6c2fd83db19ea3634373835506a20d4a38ec6cd0d823e8c28d8c9c8cf31c3c1c893ad00f600dc3828e9d1e96234c7bc817d1eee19e42c3858b09ea1b0436584d3006e3a740a78f6c8cf310f47b88ca5073617ec9144321810a1c448f2827e82fb1b343608d1482f31c3c13d839105264eb403d86c90d821c441be81790cf2017c1908081017a02ec213843d0d56182c38e835702fa32943b088810f0a1ebc3a5800f040a06141038f588e9702f4025808104ea0a1404d471d9ed63c9c7b283810ce71a3c905432184f60a4c387839106fa1c4c38882b703820c846a081790e1e09ec1c893ad0e0a19cc21e85870b161634562467384f60a4c387839106fa1c4c0e0832106ae1c4415b87b502f21c1436686c10ce608141ab93ad00f6109c38e88810ec232940be471d86ae01ec3d7820704ea0a2c76743218e220adc9d687051ed63a047938ebd0702066c3b98ae315722b4c57285450a3a191c1ae83550e3a0c8233cc0371d563a6c74a863106ae39f20bcc27b05261c3c1c886790ece1c7c0bc93ad0e9617cc7ab437da75a1c141358f4b1eb64b944698f791a5633dc1b7820711021e949344293806e0a4c743837d0eb732ec750437d8e2209ec1be808504fe0a0c10682bb052602fc01293ad00f61d6c05d84451afe1ecc0b087ab1a7d1ece0428283041a09fc14280371d3216149308b711f1246c2149c37d010a0a0c10681ff04fe0a1413d93ad00f60a4c7a88f6f1e823cbc1298381236645843ad429384f60df47438711010a09fc141820d057607fc0128285275a01ec01b875b0526111405d80bd1d6e3a72149c70f07224eb403d87130e0a3acc75b80bd017610fc2de82931ea63c943d98f56852701ec9d68cb50ec621cc3d3870f07221b343608eb90672393c28d82931e8a094c11e4eb980f64eb465a876310e61e9c3af887f0f823ae42f4867b0d0a3aec28d814f1a7d3aee79a8f4504a64c7a75cc23f04a6053c79f4eb7806e3a6474a9261070246ca759c0370e261c143878e9d1e563ddc05e851b017610fc2de8f710b2635e41b58d2486fb0df4743c0b92421350679293811d7519e6387827b07221d9c567437d84f600dc1be8ea10cf232ee0b08f7a8cf33d8c1ab80371d42017c7b787130e0a1c3c1c88f2f0702103c05e804b181a11142c3858b09ea170403a86c90d82117433c4c0d8e0a33bc389870f1f2615bc2b58ced252233c2207cf631ede1c449c1437d84f60df46068cbb081e3504382912d0a363a160b08f809cf31c3c0b0838c881f1c14896827b006e103c2c2814b1a7d35fe01b8e9d1afe3dda65dc705225a3da428d8d3f006e058474d4c0d86fa10fc13d93ad00f61c143878391181a3d247a58f2506ae0e0467b8cef07f6146c0538f570ebe161c43f858d27a13036387827b07220df421f93ad0e0a1d9c2c3858b0b1a12d456280c3181a0d5c7438eb3197639e4218820506ae01ec053839d0ec23a147764e79870239e2759c0370e0a3a5466dc38119ee336c6774e8784f60df43b393ad0e1e0e4421f87050b16161c2c68ac5181a030c25a84311d0d3a2e15a809a9d0f00dc74e820506ae01ec053839d0ec23bd4742c8810f5e09d473fc28524653036382843f0b0e16342c5870f07224eb47ad8f27070232ec6068e7999ee336e1fc8ce899771b343608e4f026e0ce2606c07b02f607743cd88650eca4ebc0534ac5896a01ec3898711056e07043b98357040a2b143da8cbb1d6e0a2c606827507f6497a65dccbb06ae1ed438981c107024cf467b8ad305160fec937839d02863ac265dc0371d2a4e047464ac586ae12d43828f2b1d82066c56e8ad915a60fec1b7839d158a04dc77a477380f61c147ad8ebd1e4e066c1c081dd15ca2b8c3cd83fb19751d9e387827b07224eb403d81790e3e336c1ab8d2d0ece146c79a838119ee0fec053876510ca1f5c990877305251d9e38783910d9a1b043b34d2d8d9a1b047bb8d158a361d9e69f87671c9d336e044870f0722112436686c11eb63c9c9ac8c9d9a5a34fc3b3c14f06711c7e3898711056e070438f83570ece1ed428d8f3527023b323dac70519de30241c0828b1d6d1d9e3828f2b1d823ddc0cd851b15b11c7e3828f5b1d7a3c9c7b4819b0702146c5714179806e1c1474d8e9d1d2a16141ab817886fb09ec1be871f0ece05847a747678e3e3d241ab827b1e961c4c382870f07223c941c08cef0a36336c7ab471f84f60df49d6807b0e0a1c7c64e84450b0e345473c8357040a39fc142827502c21ed44208767194a3df273fc0c503e248da33cc6070cf1345622287050b1612d49d68711056e39e41ab8d151ee23b24603c28b181a30241fc8c069a2b01ec68a4e79888a1c142c584b5275a01ec7b28d158852029c3b1887307364be264ed3ad193a34541ab82051afe3e6421480c500f6029c3b088810f0a1ebc13a8285246e47dc0cb8ee701ae05fa68acd7f1ed132763828711056e32741ab8e791a2a3dc47cc828b0a36302273ccecd1aff146c6a0c1611a7f1b34360870f0662))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1413cc5ed0ce908de6a2866507a900160bc8123088a1a0c2f4867f0d0a488497191f90e0a00147b18f8d058e10ac053875f0ec621fc439880d0fea115411b83d8800b05e409184450d0617a433f868524424b8c8fc8275018e0ff4178851d06ae0b1c14284310d0a029c3af876110fe220440687850f5e09e496b800f000a080c0c283f90bf211447a182ab1d91147621892e300c63c9c7b2839b07aa1fc443f880d08aa11442ca84111ece3d8402883e100e90ff6910817908624b8c8fc8123088a19fc34185e904ea1a14387838f247248849718f271eca4ebc1cd83d50fe221fc40684550b2a059c7b34275806e3a6c75182c7085208261cd922a824705e497181231f263d8c1ab938f006e3a847c98f2f0e261c14360870f0d9648842de8f8d0b2634942b78d21099a054426b412382f24b8c8fc8209264a344c063827505e20be414283fd0bea048c7d18f690c620d5c3388279063e0c9c3d893351e01048e2fa844900c61b04365851b1c9e0c9c0e9851d02460d5c22d84d727b117d67c087211f051476971930c87fb1c3c38886a484eb018c36486c10e1e09d41c7437f80c61b24360827586821804127420982f24b8c8fc922106fe031c218827504120bc417c82850d0a0ff47be80a70ec222043d787850ebe21fc4068f810a36147433943fd818e0be434282f1050a4b8c13a870f0e2616f4053875f0ec221fc440880d0f0a1ebc1fe8f991eca146c28ec3571da50ff697183fd1ed20d5c96b8279001e11441fc818487fb4b8c36086cb0a36393c19384d727b20d5c5de4209a5c6488413a8431041109d616393e11ed23d9428d93d284131c3c1c7851d018e488497191f90e0a1b2438880a70ec222043d785f50d0a0bac2f082091f323d947a1851b06ae080c6938b69044209d2104c6c90e221784053876510ca1f5c3b188730fea1d8444087af0f0a1d7c43f880d0e1e1c4c91085bd25c61c141fe82090a3619e45b493e91791082697180631ed20d5c90a82088e3b17a41ea46798e0a146c3398357040609d41108d268ce708e479343fd8e0a3cec7a28f2306ae146c1fe45f58e1e0e3c28e80c725c61c4c388867f05ea02cc15c804b255206fc04c451d80c60d048d2437f806e3a6c1ab85f484f70584788417984f605e41becf11006e0584749427b82f23c2478a807f04f64eb478692b71e0a0e041be934f1e42021421a80a70ebe21fc3e0825b23664c7c142865d050207fc8de437d9e1210c403f837d0d0a1a4c1908f1886fb029c3af887f0f82096c98f427f810a09fa190c43f0cfd05f602f817c8527161c111c58103a2134a0bec04f00e905e601b81790eb60a4c13d870f0e221c140bc8223225a1aac9d6807b0d9a1b041bf817d086a0c841be83311a7e14746418f7d07f21a3c652875f10fe4dea28ec51d0c5f33e41b98c848a3b1a3c7be437d82f200dc92a807b04f64eb414981790e0a088c896870f0e221aac0be843506fa0c8431781610e0a44b401b86cd0d823a8c347814b06723a44191836b18dd0c861908f6c87ef0dac1fb437d84f60a4c0bc822306fe05f436686c106fa14741988f5f0ce30d5c564451d8e0a44b438787110d5614740bec17d1f050dfe3878705225a4eb403d837b071a05f421a837f064218be0b08085006e3a6475180a70d1e480c3af828510fe0a043e0820d24c20ba21bfc70f071a05f43888705225a1aac1bf8705225a14760b08517806e3a6c75183570c624a3a1bfc70f0e221c1489686ab0d921b0413592e51a8a182c9e1422382f2088c01b875a84470dfc0bc827b006e088c7428ea884471b34360851b1a7e088c7274453806e326a1bfc70f04f60e340bc829302c2344a190c03702c23a720bec037238105e6149827b275a01ec36686c10e1e0e440bc80b102fa3d447b78f951e5e0e049c78f9303a20ce477c928b0646316c1ab86710cbe3d8c99c91fe82fb05e4058870f04f60e4414986cd0d8205f42b381d10672114c13f8321054a0dfc7928e7b1e563cdc7768f230646094c99b851686ff0a1436686c10672393c9d6807b06fe0e0494583fb0a3a197c8ff451d9eb23d1c12991b286ff1b3436083391c9e14747a58e831ef24a7c28b837f1906449c1b58c5e8a2f393c28b851d0ce64a2a229c6cd0d820ce43878391275a19e43178f251e4e3cdc776832308a518be72785170a3a01ec1c0928b07f61464053876510ca1f5c38e86310c5e18a47408f4906460e7462d86e726911c767ac8f6b06464c8233cc26b25ca4bfa0bec70f04f60e4401b817d1a5a3a721a8c70519de33dc28d86311f4505e613d8293275a01ec38281791ea23dbc7ca8f2f07020d449c78f93064219e42c383530f3621943b28b868cf3109c38e43519ede3cbc1c080371d42017c7ca870f07221c447b1840f06ae020405e8cf7181a02ec32f843d0d5633e20bcc70f04f60e4414993ad00f61c140bc867902fa0c841a88f251e6e3cb43a585870b1600dc74a84f50d821b2c0a784d28e9710e4042843d04fe3cc414282a50d1e3c8c12991b08ce718bc3148b2118b50d469d6807b0e0a0e041a88f59087219cc2c391d706a519ce7ac86c90d821c3c388843d0d563d4c305867286a30e0403d870506a210d4053875f10fe1e5438e83530b0d1c76042843d04fe0a1415292012366094c7a14351870201ec38283510b0e) (q (ReplayFast.packedGroup 6 0x1c1409181d3a5e20a0c0178193038a4aa40ad8e4f1ef605e61fc8ef7046e088a091d221000a46d436686c10672025c063805f0d921c3c38886cb2562048c03e8179043a078c1c782f105724a04025816d00ea0f841d5921122aa109c06981d3046e4812120c3f9044508de1918f4e84470fdc63a41e3812e1b340ad831a83a701f47788eef040a095c9b54179800a46d436686c10672025c06392212562048c03e817512b21c3c0bc838f05f20bc495c8685050a3dec72783fb07f23bdc05381d30ebe000c43f85f9101a11447644179812e013c91080c702ea25648da80830e261c14365815b02ce0d1c25682f905e2393c95c8685050a07140c9822f0062034c1e681791ea23be47c68edf1f1e3b147c28323092a106464c417987f60fe40bc81d3814e1d7c3b1887f10e620343bd8451024a0c8c7a941799d623b4402085f8824746d47b18f491de63d9403f83230852029c3b188730ef61e9c09280d3001e467c12280b925cd025e0ba8959236a020c01b8e991d423a441658323012e3aac3188e9b050600bc8cf81cf1935025e03f803724423a8c21480a70ec621cc3d385f1048a07fc10282831d3500160bc80051e2a10c41cd809706fa4b8c8fc8f051e160b1c78680a70ec621cc3fa83810e1e0e44031812304161c7412541239e1a4b8c78587111e0e0ad41438261166d025e0028f1502f24b8c9a7839b08623c2c16380371d2647e49108f19012e09ec7824097814e1d7c3b1887f10e620343fa83d50bd219ec3418685088a08e478f40058246074c00286cd0d82025c0f1816102920ccc11182931f05088e36686c10666393c93e8d0083c7001404b81d31cf1025e091835703a600140bc92e3006e1c143888e9d03c6025c1118b6919de0b6c6048e9f056a082c11b4223806e161489e8240812f05e4387838d046e007404b41e3806e3a7475087050e1e1c447558453225a1aac28b4097a5c6088c05f8081006e3a7403187050e2208dc1058e97056a0a1c04b8c0903c6452c2c24237806e018c38286c10d960924193927d1d22161475484d726a5088e01b8e9d1d421c1438882b7180e3a320e9c0050d9a1b040e98123044605240b083331f0608dc149c6711ef508de0bc800503a64b8c11182370e220a4c15c804b019602040f780988527032c17a829305e1088e01b87051d56114c89680cb0e1e1c4411187d4846f058411b4293870e032c03186cd0d82052419981e70492093c01592cd23dd074e00280370eb605e4002812303a60dfc025816105250dfe0b080cb25c6018c36686c10e2208dc15c82f50526007400c824904960ccc9668353839202ea149c6c90e2208dc2f092210196018c38986cd0d821b2c0a480750666058c0aa8249095a0f9401983cc846f018c36686c1234a052419941d386ae10c40e9839b006e0d5c16380cb25c647e438286c90e22088c17892b9050a3a5c2f0820325ae1ec443987f507aa17a434184450b0a2da43088d26844700dc1c38e9e83a700dc9108ea301961c14746841312e6343c2c281cb088a47ba091c179000a00dc9718e9b02c23d7a002c70f000a0e440bc92e3006e1c440918ea11ede3cbc7b1840f07020d5c67b8c0d03a63e5432f86a719f1074e0258063088a48b4149867e824705e4002870f0722048c0e98223046e0d5c1bf83530102048c1ab837f01924b8c36486c10e221b2c89783ab0c02177c74580630d9a1b2c1058351049a00d489883fd825e03da1a9d2e30e3e10f49718711056e0d5c03186c90d8244bc14986010bbe0d443ff8711056e3de479b924d26790d461058234846f1c3c1c892e31a3e3dac9718f5b1e4e0e043908f69087a10d406491f900c61c1436086cb014e1d7c43f8795046e012c1a985810b0e074426983e300e908de21a91f91eb63c9c053876310e61fd41cd83810e423da4389870503823af43b9819b0b1a2b942c0866d096a0f6a111c179000a1c3c1c8812325c6074c11b835706fe088c1a887130e0a1c3c05680af18c50d46971870f072208dc11180630e261c1436086cb00ea0d442e0858109a6053c09b86711f050d46382850b09f2160211bc70f0e221aac3828f5b1ed63a047938f6507021a3c6c98d81081633e2111cacf0be60d5c7bb8f3507020d420e9c179000a1c3c1c8812325c6347c8fc8063044610fc33f86830bd2074c11b835705260dfe382804d009648c49378ad915ba0fe456b429381921c1436086cb00ea0f8c22e8292846f4ebc10441d3887e19fc34280c90e1e0e449718d1f23f2018c38f8089010202ec0e981331c9e146c3308f3508620e0473f91fe844705e4002870f0722048c9718d1f23f2018c388922d016602bc222871f159e012c65a87610ec6220443987850f5e1fd490a82230496082c74542238bd2081e21883d482474b8c01b87051d363a7474a835719b50016002817925c6018c01b86c90d821c441038ea11ec63e541ab81230c02092c2f6801d041644bc7a085e11f0a175c69c41238246081c01b8ea1000a08da103c005024605e403187050d921b043658207018e08dc1bf86010496007401580751cee0f8c22e822286ff031c38782f906fe0e3a11bc70f0e221a9406387130e0a1b0438786cb05f20e3c0a781670b82134c2c04207a5c64c9401b87051d563a6c21a863106ae34ac10388810fe6218c21a839b046e) (ReplayFast.packedGroup 6 0x17ce444870c8b0b21c435f454190de1afa071c76b01c5005639d80148a7f1cd400a453d8e62005229dc6ed2335027e040809e8137020404d424980c60922204c08708111036043840c849b018c126424b80c6092a127c063049d0a0e042828284fb021413e4281810a0a0229cc7050a751476382853c8a331c1429f45178e0a14e209fc061027d02660408098813b020404e407580be01d20c7c083031d0636041818c8327020c0c944578e0a1502229c3f10009103e02791368817018c8874037806e3a921fdc0371d410fde01b8e9a86ff00dc746437d9f5e06747d5434f80f6035c0cc817e85c716543cf429390da1eea13dc4f70dda1bea13ac2c107020b8a135c5ab228d09061899068846f072c2c542238b0e1624243853e83c721043ec4195a1c20c8c83a41918ada311a053c7db1005025e43f8782800b029c7bd8005236a029c0f181c70d9a1b0419980970e0a020c0ca81238046064204bc00502ea1b3436091b5014e0ccc4ac870f012e0e3409141e3800a025c05381750d9a1b048da833312b21c3c1c6812303c64b8c68f41e3800a025c05381d3046e017c0ba86cd0d8246d419989590e1e0e3404187130e0a1c4472783fb02464b8c111919f032602b40e7824904160ad404d81c502ba078c13a8f2c8447017c0c8c02f0491029e04b8005006e06440b08ea100fe071c8e981af032e47ac01b87051d3a3a3474782c10082088c047875511021d8465280a71d4610cc8968ea8844700dc142828b250a3a6a0c8c19100c61c3c04b8391000a46d401b87130d821b2c1118ea11ede3cbc77c815b0702059c7c78241039e3e4c2dd84d1097616446b942419f1e46d477c8edf01aa00dc75082371e5e1c4c8e98197038a076405e879900ea21cc3bd8127096a12ec22b8f928447025c0c892e31a3e1c3c1c880050446056c0b381e304d6073c21882751daa3ccc79a80d50976090213ac6c1236a1b2c268870f0e2616ec13d838100fe020c38282750326065c8ec427b9ee63ddc25d85911ae60dac690427580fe018c01780d301bd09ae00280970e1e0e449718d1f0446078c11b806301061c4c38291d3032a071406980bd00ea09d4135827b0483049c3be88650eca090213dcf33096a12ec22b8f3484eb018c21380ba84d700148e98197012e1c3c1c892e31a3e088c0f1807f04d60e048ec426b80c6001411b871323a6071405e80750e0a020c0ca80d3005e01fc04b92e31a3e46d436086cb1ee609d41358e351eee134c22b427580c602ec1248445063e3cf492b41e380fe025c9718d1f000a10c40f1422380fe46d401b8e9d1d223a541c082231d1e035413a81cf1d5210cc053875f0ec621fc43987950ef6077c0928127063e15a47274275806e46d4748807f0e0a474c0cb81d90f321e6c43988650ef61d9409380a7096a109c219858b1d51088e01b8e9b1d3a39d438287112502039c74682b7233e0a2c9468c17039e300c3168633069e3aa20c8c005236a1b3436083390e1e025c1c880370e261b2c0c88ea11ea23dbc7978ef9046e056c19183811dbe05e40b38777095a3e3c43f8c770f2a12540ef8f850b2a44bc7c64191800a46d436686c106721c3c04b83911c9e4eb40ba895900fe0fec0c8816703c6088c05682748447001404b91b50d9a1b0419c870f0722393c0ba895907f606440ad816707f21c4c36487110446181c13d80b9039e1a0c2dd86a708d509ee0c881671c9e05d44ac83fb275a01fc0f1827584ea029a111d3ad00fe078c120875f0ec621fc439880d0ef609d40e7827b032e088c06a8ee31dca3b9c2c7844e84f7020c382819324d6034c19181271eaa12ec7ab427581061c148e98195032e034c111424180fe029a111c75f0ec621fc43987950ef604941918f4b0ff63c920f1d1b51dda3bd41c080a70ebe21fc3ca81df03b23bfc2c881971e02073c8e941919c9e05d44ac83fb00fe4eb48da80371d323a747488e9506460e040538b490ec64984439877b24da05e606a8124812f025c0318005236a020c38286cd0d8205e40e38195005e0924199838725a105e604b92e300c600148da81750d9a1b04387871103c60e3c199819112b24694124824f057205e400e802f0bd24a040608075233e05b417c80b9039e0f8c3428f7b02ea2564727808300fe0fec7968f7d1f024c4c11c41e3812e018c36486c1067a093c0f192210c01078e002809700c60cf4124802f233e05d44ac8179003a02b40b3815b0066469438986cb095a018c03a86c90e220f942f083cc82f3025c9718005006e3a8474d81790c623aaa0bcc07f25c6018c0418705244209d42f48683049602e40178194812f001404b91b50d9a1b0419c81c723a606bc0ba8959236a1b340bc831683a700dc74f4179870e058472780371d323a8474883230481048e0bc8e4e812f00148da86cd0d820ce404b817512b2020c389870503a600148da86cd0d820ce4091870f04460e3c0f14237809a09ea0f1c17512b246d40f18f7a8447025c366815b046e088c18d427b81061c4c38292ac8447025c0b380c702ea25648da87050d921b04365804f226e180c269834705f211742c081e31ea23e5477c92491f260c8c2608cb883c7393c28c83f903c6088a11bc70f012e031c38883470fa9078e1918f490c623d62091c005236a1b343608339012e05d44ac80830e26))) (q (ReplayFast.packedGroup 6 0x35cc6a04eb180fe01f431f865513f62a245428d1f1d263a726a0cd4114c61c2436f86f909c2137c50d8a35077a3aae23f84ae9a831c244fd89e11d623ae475d8a1b0aa63aac6a088bc9d770ef42594d4183e2350275cc6df1ae53aae4f08eb113f61b5c6a081f91d5626ec3b083630c663ade3228a849a833acc6a08a889d671cac22e85c09d6327844fd87190e2e150c2b08d3f117a20cc41b876b0ebe1ddc44c8e7d09b23aac03f807d1d622a243258e9e9d631b7c22e86a50b72196c2b387229d5701ec03c81d503f206a41b189ba9d5317d43af863a9d4b1b3c2f085df00ba0e8c1e34ea388fe12b274dc30506311ede3a587b68e131c2474d8ea19436154c4fd48f78c3a23da74dc709023a1f3645e855713f51c2607c807b00f23a6c38487cd03563aaa741c6f5026e0cca3e6c78d0f963a6c384807b00fa1f34526807f105a3a0c2924e9b9d360444744ce8911793a6e3e68a4d01f21b5c03d807f00f217e4319882d0ec232e40d58ea08f9b1b5c03f80791d361f347528a890caa33dc32b8a7510be1d7c4fd89250ec63a8c2fa47cd9d361f3453185590e0a03e4754871b0e5e26ec1b18eab822222f2754c6d70c661d8403d80790356255645e895513053a9674d86d700fe01f475285f90e963a7a752c61914ea19646bf89249d47108c1b283af1d4322f408e8a1a9d3f2a1474ec65f0c713a6e31f87cd14c615643828e9515123a66395871a9d2b192c4fd495586e625541b589bb1cff0cec73dc72f03ea0e3a3e6c0f91cf6046450d84e100fe01e473f88770f9a1e8440d84990d7a3a543848e97884227ea74ac07b00fa3a0273fc1191cfe286a749c74b10093a46421859688df11bc37c4e8f877a459a73dce7b0232286a746c56b0a453a2e03d807f08e212042928a4c9d130d7c4c14e87903a126273dc0f909c21b7c73d881b237e126424e86bb13f63a1603f807d082e18ec5424e838d7a3a061ac89829cff138473ec6df0df139ee43b86f89cf31cb438d48459086211440d8e7590f2126435c86f89c9f113471ac64b0841364e2e685cb006934562a88d149b1b1d2c2fc4cb98a8e32e26bfc35d130535ce26c86f89a8b047418d4cf78c7e33da6a0c61f11ed34fe03d807f0a8615642af8a4d1972286a696c2eb0d5d34ae281918a9a4b08341404d1f80fe01e468f4cdb80fe01f466d4d218a9e27ea68fc44d0841345603d807906c6075c0d44d1383aa0e3a687c8790df1340621e8463017533de03f807d0caa29d45428cdb8b8a18ea65dc72f0e3532e623a852486eb1fe491391c306ea48ba21ac07f086a1e4265ac081017e02ea428c1d910a2023a652c0570131327692387f299370994642c39b07aa320e920806a98c713043dd915b0259311e0d0808e981b00fc132806a980f15840e24bbd807e0f545c3d24100d12dc62fd905896431a7c21f867c95cf0734076818c84f31a2c13c45bf8a1616e62df87170b712b96047885103b52b76079818c95af450c8b181fc959f121c2ac85730a2d2b2609f84cb02e52b1607381c7035e0632517c235060e0c5a4acc0450832024a469c0810385224e2b1871a911f01f416391de911b472411f481780a6205a445c3a5078d218e1c4871a855f0abc04d423d8182218a100c20124ee472411e4889860a0c52443c2f5110b1cb41c7488383360762440c42d0f2121fe01c841910f701a496d809090e7014c04d435380c20d4a438c04b013121be35186a10e3521b6164922e90c70154431486780a60262432c35702fd218e155809a90bb16542274857872e0f4a42ac0e5027d214e02e83c690a3491c3cb484d8aa61982425c59500de212692e81da905320a407f484788320242420c59503b500568ac8014907f0ac438d4835842208d2415c5910976076c9618126905347d43b64827898204b2411c79123b508962eb8224903f12540804817836e02fc04c480b8be220261cb83d4900f2034227480380aa026a3ffd1530bb11ff605f809a8feb030c04d43a5874a0e8c36a47f1832e02623f7c7250e051fa631987730b2d1f96066846686fb1d8c319433786260df2197c32f0d8e0cda3f1d22307a9037e03180de8fb701fc7c347d9857e4dfa1bcc43106f11f5e08a91308fab01f496b4239885a08e23e9c567145d1efe160931e873b0b2c1ce47bb886648623dac0d725d51ece03c92dc8f6310ac1ea47af80f24e522ecc6d90bb105fe03d817e812701e4049427780fa09da0c0c07b0301061603d8184811f01e4047440180fe10020c1c07b03050ffe03f83fe812301e4048441f889a107a24ec6db0939126e36d849a89331b6c24c440380fe100a24bc6db092d1eae8888ae68f4f0d8488540e390f6038a3d2c87b109518b6443862c8f43221c403479f90e621423cdc873104d1e4e43987a08ee321cc3b8479190fe49c229ec87f0a791e1643f87fc8f071f943f1477d8fca1f4a3bdc7e50f7d1dde3f287928ee72124423476b909220d23b3c84910451d96424881e8ec72124405476190921e423afc86d10b91d6e43688088eab21b44264541912615023a5c89310ad1cee3ed88548e6b1f6c41547318fb6205a38fc7db0fdd1c7642088668e1b210442946bf90ca20fa33cc865105119ce432879a8a7f220429f467191021fa2330c88f0e1918ce446870c8c5b221438645f991061c322fac88b0e19) (q (ReplayFast.packedGroup 6 0x3d2e04380831e8f121c28c4f4180723cf603492db0f5d3cc67978029016204fc04080831e623d0479e8f511e8e1c5c7a54f3983de3ce27abca0f09c229127aaca1f09c2299a7a3cf471ea707bc1c74f518102020c38c8f4b838205040e14f47810e00148be808501061c6c7a2855d1ea20d9c7a3899d13563d2c4e04f51810e0214041894512a225044a5895b09c23d2e1fc90f906ae42c27a4c94509c225427a3c9a109c226c27a2c081010615840f881c09e87021404190a706ae43da7a0c0810106052c0a281bc9e7b00a40588f31027e3cbc04080831e7a07bc0a0814b03861c5c79d89631e7f0d9c4e54f3d8102020c79cc11103793cbe79788a7022200a40588f2f114e3cc409f917d12ea020404181bd029607c44bf80810106070c38b855d12e625f479c83169e771bb437f4f39810e1b1c37f8993131213841fc91009e6302040418147029a06f2797cf311e563cdc797814d071d0bee17d83169e5f3cc47958f2f1e6f02cc058808701061c3c38b872d0e5e2634111867f12fe14744be89890ad6197c8834f3581520bd2743ce870be53b2676484969e5f02c4014813f1e623cac79989930102020c46a838f03f205044bf8f2f1e493cce37684fb0e521bfa798c935068e0dbc4b44f2f89c225bc4ba8eab077a18744c04f2d8ad625f2795c9691e4f0dbc49a4f25a0de429c0ce90509e47084c1254f1fa6563c6e8e581249e333c4410582490de60c1418b814106653c4e02b809a9e23082c1254f0d8b1202b42354f078b4e1622782c0cf08d53c0e2fd83d89e0303649e74eff80fe10cc3c84efda11610548444ef981820a8404d4ef781963bd60e580ba9de318646e84eef8c26183c6e545d98b8a1762776d11306c2331a775d29b0a413ba627387350ea13b9e06680bf201d3b9601c8edd88260242769c51b07fd3ade06c817e9d43469c2284e9fa5b6023a74ec7730c65207e023881e9d2f101c8064e958aba070a3b7c4950ede01a2744c0d501b23ff23b7c76f02013a06079919c9a8314fc3a44d3f80ba00d2146c203051a4b3a690c5cf19ef1bcc36a4a8d815e19fa144c43905112a2634782e8950b0734076813e94eb1dac44c88330ebe197c31a86b70e45298e27484f1078d2936060809a8e1715b4689870a946b07e41c7470b8e16136c8c24a1b88e6136c24c49fb8a1a458a4f0c773113126ee28685610b75255639483490e05249637788bd8e4a1bf23e6c4870a711c26073818c8d6b1c2454686b512aa1f3439389bb13f6298a3e6c6b5143628d454489bb0f9a1d8403c8925117a01ec0d481d50ed627844fd8a631a7e3aca50dc7cd0ec201e449288bd00f606a40ea876b137627844fd8a631a7e3acc50d4a358d6a1dac3b187610f9a249445e807b00fe01e40d481d5146a27ec5318d3f0b82112474b49fb8ec227ea51ac7cd0d6a1d8c77387090a1a2a3250dce95151127ee3e68925117a1c24546807b00f206ac07c8edd0fa31b1c8c046b58d6a3adc4fd46b58f9a255431987d10d691f3649287cc8d6b255403d807d0d6a3a024aace89124b29d4492885f12aa33dc5444955924a217c74f492594ea18fc51a8a630ac226ec4928a4d00f601fc03c87630ed632e450d8955095627ec1d68549084529d651a8a630ac21c24546872713763b4a51ac9bb124a29343848a8d00f601fc03e85451d1a20c4419881d0eb61d7c5428a1b08ea35046908a75146a1c9474e8a88946b1c2454689e104f61bec51a86c309b6177c1d684969a432494526854500fe01ec74688330eb62a1450d807913f6193c6904d418c7e33dc6a08a88950b01fc03d8925149a151474688330eb626ec2b1811d150935fe25586cf0bbd2a164f0807f00f212cc75d83ad14ea27ec327842293771c24546850f13c1249608889249307120425549258e122a34492898314c6153450d850711ed260e4928709151a3b9475049258aba1c143848a8d13062a24392871b0c7e195c32a8cf7124a29d43af8d7f0db217d24c1c55d0e0a26ec4c1871a937718fc4dd8a851dcf35045314a85937618fc3848a8d00fe01e403e8a850f421d7c7728a1b0db617d44fd8d7f084624941d7865914e93b9627f88f6937701fc03e88050e963a724c1c709151a1ca44dd836b13053b8e22286809dbf10ec061846a9dbb1c245468d1522ee26ea76dc7050e353b5e392871a9dab19543574ed38e361b0437d43cf9d26108a1e2c3c5003e0f3a768c0571d9f0e841e34ecd8da21792764c7650c653ac6393871a9d3f01fc03e8e9d8f422a12742c6ed22e923de2ad848109591c2638488f714e9336e3218cda9a83347c4fd4d21875e108a4aac07b00fe11c4240847f149a28d4293c56f0a4d1c2638489fa8f43190474e47099a8221dc8df87a11a42298c384855712a91e8603f807d0c7e195474f8a888e13350443b882f1a42298c69f87a110f21c2436b807f00f23adc2f98423075a3a1438d872f13760d6c4c14e8b845e0c6a742c07b00fe1b2c38284b1149a32e450d4d219a8221dc8df882f0f421c246908a1b1d1627ec75b83ad0a9a3ac403f80790842177c2e18e849d830d1c18e4e8b93f61c246a088770f4220bc6908a1b0a9a01fc03c8eb70845348603d807f1a423a2c7468a4d0ab612c41de89e09a8335044f046398c8e17e43a586389d7304dc37a84d69ae71bd41994d418dbe) (ReplayFast.packedGroup 6 0x19b48834f53868e1ca451a4f338e5a0e3278ec5e10da20c524a9c291208525262ef85e70b86087c31b87b7052d25161a387291ea5250637586fc802b0dcc00a49098ada15bc522428f80560922136c44d0fd103ee05980b1010e020c362858908ad005600a8347010e020c4b1890906ba3d7c07d895104da252c74289450db61534319876522f225241478a1b0ace03e422b86d3062d0a3e7af835d0a9a1b6c31987650102020c26d847307ea075424c80f9037a228c0cc8f6684db0204041826d11463e3c14743f59d3a1662147c90906ba3ccc4a889490ad2251423a86db1282449c4ad426d82f63ccc4a885450a2624247af835d016602c4041858312924b542b4876b1e3a18ca07dc01512c60d1c07d8f71114605ec7ad890881fb13cc79d40fb8e520d1c05980b1010e020c4a58559159e147428c86c50dfe3c1c1c74015868e0bec04380830dae41741ae828f12a60dcc7af88a312a23d844a28555002a252c2ac8acf0a3a14644a485670d8a1b3c37085f9222a1c8c2f6865b0c02255a00ac9450aaa3d7c1ae86d7010201dc042808302f619842fc8777105a32e44a0808d07ea408c80b81ab04da03f407d801502f13d86742894b02f63d6e040808320c6409a7a4c1f9072527b62ab89ec9e731cbc1a38a349e5f1b4411a83148b0b16143b284969e4b154c7c2493f8caa1c6a147d05d0102020c147893f1e4a158c7974f25851e3daa49fc953127e22cc2a684e10dc60d7436b8f87115d254e04080831e7124fe2c6835d0dae02040418f5f11463e4c7a489450a9a18cc3b281ef038206f42ae80f91eb50a3e82e835d0dae0d1c17d8551051e0dcc7af89450cc217e47428777105a252c0bd92d5129224fc040808309de418c817493f8aa213644a0808d035606a407c81d502d923063298f60851f154482e835d0dae0d1c7bc84e1051e230437186f910ee18b43288952918313842a886d70102020c7af862d1cea21dc07c86f91e4a1b844a484f9127d0a3e04284e10aa2065c1ae86d70102020c8309069222621dc316863f0c8e3dcc396871b1182424c1479026a0d30d7436b8f5f12b61984137877b0c3e185c4ae89570caa17242f0821f0536418e0468940a0c31544270835d0dae4184316887722262342830c64711f541761b98908a09313e42684faf922e19144944fa38aae152c4f84f9d810202147c0c6591f013e6627e84aa9f2b187c46a4f31810202141758f309f2702040418f8f8ac604740e14f718102020c7b84f8da226136426f84e10c2e25e44ba898508fe3e2637884d29eab191c4c44a018abe13a4751495386e6254a460c54306ba1b5c4ad88c10dc6156c2ac8f5514023e1e3298f859a1e17ca7c1c081010a41040ce906a9efb02cc058808701063d2c2c4851c9ef3021c00248c19ef223027b8c56103ea070273ac54d0dae138431985f30eca39d27b0c64714013d6e24c847512953a1604380830ab63a127a1c1ef03793cbe0f781c09d0b120428c42fb9e5e3d6417d8f2f005202c409f8f431d0a13ec3144f438e5218a2742cf2f016200a409f82fb1d093cc632b82b68f9f191c13783590c6e1d7c3e74e859d0a18a61b9896285f718a47978f311e863dac1af85431ec23dc417d8f5b06e63df27adc0b1005204fc043808302f63d6a7bec6d712123d7c330877d06b209bc7c34f619eb23cba35ec75f0c6d18a67a18f2f0c523df47ac462b86ce2502314c0811e861c6404282b71e5e3cc47b5835f0a861b5c0598087010619fc7c18f851ec23e1c7c48629212e18ac319876b0e42148a314c6290c6218cc330876b0efa0d6435e87210a413e260418f8920c605148554f898106020481981a120fe052c8554f8786e6256a7c2c085010e02cc33f80b1005204fc0408083090e2b3c22b8f851e0a132c858902f213642dc8598631082628027c1c0b1005204fc7978f311e863dac043808302f63e0c7b88f5b9ec23e147ad84870996115a7c2c087159e156c1b98f489f073d0c38c808501020adc05482f8990b10c46424f81845e0ae27bfc26f1b1b363431b4f7d8e32020404282eb056d3dee2fa87430d293de60bd8a5285f70d1c17d4f778da20c6a7b9cf73152619344944f738c82191c4954f718e2e4a9a7b7c61d0c3224027a1cf311e5e3d0c7b5c37311453d0e7978f43028e054c7b7814d1ed53dbe01480b1027e3d2c7b08f2e9e873cbc7a180b1005204fc7a58f6186e6252a7adc081010a0d5c824819d20d93d0e7978f431eb30dcc7ad4f43816200a409f8f591d463cc47978f430e5e07e42dd856706e61b5c451894506be152c0bd84750a421dac49f86331d66257432589409e8702c4014813f1eb23a8c7988f2f0102020c7b0814b1e860dcc7a48f249e8722e445984e11e853d860588029027e3d647518f311e5e0dcc4518f4902f602040418f6120c13dae0bd8f678102020c83d9027034241727b2c40f07253d8683e81a1205d3d7e323895a9eb33d6404380050282051438d838f0c7e04640588029027e3d2c7af814101f21b5c7988f2f06e6228c4a2893b06be152c0bd84750c661d843b581a70a42075c2b385bb12a13d7e7b0894a9eb33d647af4f6186de26aa7afcf2f06e625443978f5b86d624ea7acc029016203e409f8f4b1e623cbc08c8373114625144a5855102f611d42708499103220b47a8c56b0a41)))) (q (q (ReplayFast.packedGroup 6 0x48609084c4a55b08c42f252a9838e02ea953c1d71d394a7e1a0832ea5371924330529189c23732947c16d07c205a2945c6d925154a3627084db1b754a2e32185c51d514a1e36f8f84a4bf137c7c24f8d8aae3e3264dc43119352b260e88ac8a463110c20451df80f241ba3e7c35d0f9d3c3621e8f0c84f310e413c438781960e1a8e9c64324bd46561af9194a2cf010c8e946b98cbe1ae24ddc1f113753c0e21c8f029de3183c7784f0783963c1a623c041188d149e23c85269d1b15147464d1f8c96347a28ac72b0a291f5616387d48fa704843e947b380721eca7ccc55f1f3144ee21492309eb7073c8b34f37839e4802790c04123bd03ee37680fa8bb3190c2ec4f15869a3cda785c6411eb5286e2a68a1a855f030c1574f098e4e44ea305c07b00fe3c5403e8f0b25c63c249b78f210d921b0430552818e0a064c01891d101724f1c0024533839e14ca07ec72701f949fe0888a74a0c3012c830527d855249dc04d801d050149ee2fd87328d771aec2925277815e0a0401984088c1717ec30586b4a4e311342cb526f89fa16da936c1f51f29277628484ff13ba0ebc4e9526ba23a0a62934c4eb0955499e27c84d4870f0e1c0fe52638da60cd2930c39707ad215642a8172848b0a1c13a4205840a091292fc3af0bb1399e92f8e670c9619246fb4e67a4be399c3278e02a4bf190432286431bf1495e2af84aca4ab033c06585b8a4a71bcc2e48600a49b4934309861f173149365cf86151ba5492e06382f8a493373430f8b96a48b0ebc5c6523d8c1a18646e94eef9b9a3bbc6e44e9f80723a7a299c0f50a6548ee2ca845490e302f44385239890214e291bc1cf0e1146562a59194a46b1b541d292338ba200d2918c39908220ffa74fce9f00cd48b607a8537233948a602485d70765459e2209166a44b1c94911c34b0df948862b0921f8e56114a90cc20b049944ce16086932265485603d80d923b928269088a1109be2822908c4e109ba28b2853c5fb214d482e0d88098a413049c3bc91c50205480e40d88430b39445e39191170df13a7674e859ca40314d40c74851834221428ffc81b092d47f61c2859d0ee61f828fdc06102dd16ce2d985ad0e3547e620388f7078d47de16f8361070947ae24983c6a3cb018402f8168a3bf068404851d98dea0ce28ebc4150121474e1488092a39b05940e251c180c21b3c36184d6a37f1b4c36384d6a36f1b8437c42c5858a487a100c255040146ce191930088a7195c38d43fb816e017c01393c908a60fea8d6c7f7244e45649178009024d46ae2e485e0a34b1b3c36184d28c130b2c8e646058c121b0c302519ba3ea04928c2c6f121ed45de36f8722a2eb12d42c451678a6a161a8b0c0b7004e10228a9c39b07fd451e2ad871aa27b19542ef5137807e01a41d986710e91250e4a188e2993b327404843438dde0d0c7a151318cb21c6a897c473092d441e377833f220d44b61708384977b0e5c5de5123816e02d40308589225a161a4a1ca190476250a83bc67f0c11251e1a59123225e018426a8063220641dc87384bd0e021bac3778a33128e08ec473512f816e02d403085890b0e1bb4896c48709a53fc602f8ff0a24f017c7fa51238696143c888893d0a1e448c1b78994a2473d0c3638729071e05648c0511180c60184197510f8ac60f1a885c25904aa4332766c659045e3b3418a510780c601841828334a1f319642f350f780c642de2e48606a1671d343fb93cca15715740e250a7859a08fa844c44f26c2204283fc631131141f60578682a0f70e849e3507581ae06740c0506f858648ba299c533233941b68cc8248a0d7146c0c2506981b204b2831c3a90da9091616282448d5b016c1e483cd094e0fb2354c6a90e2a1ab2830c0bd00e9417622183a9081120ce3af8832a05f1bd436a501b89060f227cac5610b7929d619e91908d7319042b58a750d761ae442cc8590c6929d62b5864114ea3d9a7c6c3651f1921ce38c81c110e606fa7c7c5c90bbd3b3e2f085df00ba3b3a7c6c653011a17d43ad84249f0f1bd42664f6b8612043c18d4f678a8a15ac28f437d8a9e0df420f4f5b8cba171c31a49e587720f0401a49018ca20d8411082db053923c628088f691bb005479883471ece23747a1890111e2278e5478615120d24064808a8b0c2e2a6a46ecf67002a3cc41a388dd12022a2c30b8a9b1ed6279246ecf6711ba23c630f861311f123767b383470166278c48388f90e521bb4474868311ba199489d8f5b11e1278e1a38615151e278c7b5c50f22853d9e48480151e623d9c3758f6b0c52187c1b988d09ed70dcc4ae4f67802a3cc41a38f431ece2a6c480861d1f3a29fa7b3c0151ece186430f8f9d11e93d9e1a38f43002a241c7b0c61b1f3a2a0a7afc6eb1e871ca437e4909802a3cc44c688d51f3a242279bc7290a0e1bfa484c61b1301065604080831e85005600a89091326065449acf9513192236446806a832b0d1c00a890913261b5c49a8f37121a3d547bc82fb010e00ac12488d51ec225fc7c68f5f10ee18b41b288a70c3a260432a819512e6262438d83f90aba25f27b0c015126a00ac1248347121a0bec0408f71114e25cc046901b064640f27afc54d0a8a25d4742897c921300541a387291ea6242437e4f5b816602c425a856d0b12441a484c0b30dda1bac07d914f12f2261448489890d06) (q (ReplayFast.packedGroup 6 0x172c2f0510184be094c7eb50518caa414415a869d0bc21b242e5910f0e35414632a821b0505326e82890fb220243947f985f10072326aa19c187020a07840de540f8e460dcca07542da85a1c8aa18c8db13be185c4f3410d8ac6198c01a810d09593a662b08e98a3b3161c2c081d123b150be11782baa85b0dbc1b58c670ad631928cbc6f5232d50ae088831c9d733ae4288531786d64c5aa14c4e118c135366ad8d4d09c2354aa13c1f10b7142f687d83812179384e1a5831c9c17382c2b78e12a84b435c8858fe899d733ac1b98c76a8470dbc1b58c70a82b5054697542186d625aaa0fcc791dd631ea758c5611d61507607480eb0da9506e3758606a833072c2c45409a812435c12e8fe8a82f46740de54159dd6348aa09d24d173a374430b8dd8a823157428b540fa6e633c2a06c8ed0c2e2982a05c8d70c2e26e2a04c25b04ca3f5aa03c5770b7d3c9636b84dd1e4945be11785e490071cac2b081f122de044418d88030389501623a85470a413a7e1488e9ea807187430c8b9ca80318745c453ff88ea11cc6b853fd8a163aca9fdc1f10b81148629085f8a52b1b9c94a87228f6f1edc14c53f98dd64fde39385090df53bae373856f08f23bac39153f5815e162a88dd11b0a8e15246f2511b9c2e154c6f64e1188ea11e470848339066446a31bc5c70c6d383626f8e0ca4bf1b5c92f53f38e5a45b41c953f189b2444a9f7c69323614e062a49380a7db1bc436a92338b9e48ca9f5d36700694a5694a84c4a7d31bc491a53e78c362f429f2d2c1089d4f8e30e8b4ea7c3183c30e8bd49bef1b646fb5141867e45028c5c50f23154f76392886b8dde21aa957c0f9255d4f6e27b8700832315ac0c853738ad64dca87fc65f05be43fa9ecc5c50c6d1af62fa85c50d79160e2208582a7af418c9e3531f906618d26fbcdf70be5313e98f8c4ea7ab305c1108b7ea7a703e426c8498a7a302bc2c453cd82220c6a9e5c0b908cd4f162449128a78711142c153bf817211aa9dec0f906353dee16f83611ef54cf6421889526794eee16f82dd16fd4ee61a39292a76f122436a53b5a38a1fca9d8c33f232114864168520a75f046c119831aa67b1b9c2b6933ca75b143c4aa46e58ada1b9259fc2e1167d188e3868622a757113434a53a793ca177a9d0c3450e014e7e1e085e2a73b154c6f9539b8416181a98dc62d26354e5e2208408a72b172498053938b92178a968c6e125a14e462098694a69f19548d551698caa179a6edd34f1bb537868b486f8988737843298645188537866f086471861446623a91188ffb06fc3fe81c29ea304dc8ec4ddd88ea446a00ec01d00660f1a6edcddd0a9e15146ed4ddd9bba15247094cf78b9233da6f8c4751ea1313662686450c8e30da626cdf10ca63132946cdab0c2e2e3a267c141099d368e9c8928d1b4636ba9c8cda71b8e13746d9538f888244329c6c5c70cba18da9c5c6d71f09470605a8587238144262b5866d07f244229c4c0af0b05234e04188d2a70b07b40e280bd02d54e0e05782f4a38f04048e381daa70317e4416911a84db153c136510d8742102235cc3f90d713a462b48e91221930f661e86450c8e190461f537fa6fe19143238c40a6ff315c3298e04a6fb15b426f89e122ed4dee2b181130a0a12ca9b9c56d1ae14dc62879140a6df18b4701c7dd070931561d485de987b30f4701865318a94db61d0840c987b192c3268c3ca6d74dac2a485451be94dae723854f1bd94da6665836f1b054d9e37985d10da94d969b28e470a962c929b2c5450aa22c729b1d3631ac215246bc53638a8a153c6af52a1a5421be29b0c61d16994d7e07c81aaa6bb156c24084ab11ee0e8402d83c8a6b719547c74def9bde2c142a78b249bdf155c2a88df4963f2c7c2a7855115fd2aae2ab8aaa963f37bc2ab8b1ea66b195499a53598ca218b29abc47526ab11cc7175319a632493a99ec723267a165a9a9c64f075e3b229a8c4751d914d3e2a385530a9a379a9a6c4430d494d2e22e85bea693143c3815347803a09229a1c56d0e454cfe2a985f49d931b6c764533d8892196c352533980aa027a99bc1f90b75418e1d39062a65317d43af9328a66b1c943525333a356181492992d29c6313742708e30a63f190c98f5319815e4c62994c5c70cda18d2993c0cf05e14c9622e86a4a643023414d4df78f4a474a627cc4f0ca2193c61e4c4f989e194c6fb531f8c8e191461c531985e21aaa989d11d05354c3604686330ec6108a57cd30d26262be42a78b08a62715442ab8ddca61b154c2a6855515f94c2e58785571bc910862248420a61310ec2db52038c8a190c6fd449da4061272355c43b08861aaa982c43b08114c0e04482baa6031bc430052ff8ada0fd297cc3e500a20fb297bc4dd16214bd60a084d493c327842cb525f8dc2497a978c02f05054b7605c92dc9d2320bc74852ef819201d2975c48900694b9e09b9266a5cb110c96e46bb8d761ac4359863b1066149235dc5f91d5220b435d52df87520e842ef421b843608342f052dd850600cc9e352db89c2371296bc6cf0d861332968c4dd1f094b3e2e492bea58f075c0d652c58eca126a372c6e50cca1c8a961c2490c094afe3758600a57b143c1f24e098ad615b47044da389be368a95dc48b0da94ae609884d6a56f1cac2de485590aa05c231ec5c70cda18f2958c36b1a79) (ReplayFast.packedGroup 6 0x153c6f241918a9a154c6fa418ba1e2254c8654189812a111c6a992b9045608cc87594110316062436983090622234c0e191550389062608886551d4a025422391cd1aa64ae4119822b21d650440c588d30386071418b817503aa05848aa80311f0a45940768ddb26b6177c8d2818924fe1b7c90c8c190e42382c0c85155838e46748aa8567031207842be865b0fca1aa20c5c65503155046a10899483173b3c2e5818aa573195495c85e0a2ab4674894848d2821062e206840903164552949c0872889473608891cd252550b6382942ca8ab0dbc1b58bf0a85b3fb464d54179e8e14748b7c43d0b1144662a6859c9d7315342a78d5c9aa7111c87580950caa5124a0b80050e36354c34e93329aa7473c88c8e091d4a00149f494491cfa1b7c43b8875105e44546a980310b964674a08858925c231cc1b7836b1d7131ce673837318e5446608881c29aa75154119822b22520f1c7c285df0b0e354a704c0a905e1354e1158f11046644a48b7810b0a22070c0ba927f1aa60dac88c942c9aa738246a954558bc2179c36893af078d505e32a902ea7d302ac178418b8216062c0e1502f8812172c7674eb9968e185c6354c9b890e40ba3fec2230a391aae75c8f86888f1aac2b087170caa1ff422380cd0d5d1ff635590eb22e11aaea0b85610ac61c4c38b86550d56368ca2a86550b921bc475287fd0da91aae32a94170d56515c11985610ac615743898717012a3a9422386af0d4e515405480ab015a03249ad85c90ffa45941e383a527d246742ff8511037a0c4c64d5457a82e158438b8655235651529e5c0ad27955156223907d0d4d514e83e8446a8a301742ef528da51a1384a27cdc30c2e2e52a0bc55d21d602548e7944f252604441849416a89f43ac8e7944f0aba158c9938717012a195418981bd233a45949ad944d0d49513e04a90eb05e202b4088855d037a3a0418d544da0fa0bc2a25c6550bc1512605782f0908f011442350eb83de43aa87ec26f223d43ae39692889fef43ac7fb825921f951161d08034a8870d1ca154e1b976608ec70d5441824e00243c8541f81aa049a768c2eb0575025604a872d1da219542b1811d0e361b349d7831b045e026c3fa80c10d5d3b4604a8ed103de08bc02a872d013603041c84ed1812a3b440dd8ec09da31954396871b0d9217947688004a82b18c413b540f806600bc382919d01724fd69e48004a78b0e9c9e35373a5c250fc9e2536b88aa4d8e07f91c5101d4d5605693f4a2170dac68550db8662054c19c4f0189823c0204ad35500aa436c04a935b0fea442c04d5355812a19542f292b98da24f328b7c6c30d9e4ae48b7511986de1c846328c612232319a970c305205d4706137829aa1b7436c368822f279945be8aa91c100693e162ae8f84a1b7195404a916e82d704c40b55051a2061c848824f85891e062c6138e11a72e1462613c55d282214e4204818b22a92f5e70893551c2d1aae38b855d0d56493a564cc89191a138464b449f8c2e30a2223c6af20a21a9a0c8ce7d03c221f43b9859917aa19b45eb40958caa02548d581910e5608bca1292e08323025432a91ab00ae02040c88285093e309c22347fd8d8e0c1436ed06d0c0d111e02b83c71da2127c0c88285284a025432a91ab00ae4184040802700620e8c9998f130cee02b405f80c10d5e001438b86dd1b461624a08919d0ffa0c4c85e844722051b7637884d327d213341878311060a2b2224fc191050a509404a85c90caa46ac02b808109b2510c2b183bb094e127c78980ab015a02bc06086a90d5e196c387910d0ffa05d486d80352862062c36a8cf70dba1bc460c936b282a35dc7758d8298331be443a9115285a4d8ca07941e8323025432a91ab00ae02040c894451832309e1dd8f13015608ac0864c25a25250c49b94c19a88a309c6098c251856308c6178c050db613842a686450dbe0d6c7c24191812a172432a91ab00ae020426c94430ac60eec253849f288a509478980ab015a02bc06086a90d5e196c387910d0ffa436c01a943103161b5467b86dd0de20644610836f1801064637c8875222a0784a1681911831436e017820f233a4fa486d9440a88b511404a54478de63fb436a54458caa508e11791aa830f508c0c35443812a144437885c90caa46ac115927f0492181a970d2e10d5d4dce085831698bb0dac62e510b818241f435450ef86e6338a704d3731aae17c487747379c121cda880d1011f96442c861544189025042a1ecd6f06d6347204ac057012a2934a1e543f8dea4aeaa1ec095284a1aa402b907d013550e62f086d10b96173418d9435821600d2a18c307061200d2943c6d7250d3fb61858feca84b015c3fa537783a205c288bc487282144068809424a1b716042408188a0a310fc2334fed861a00d27edc43d08cd025611780949c17382c86d82651fb5382e12d825d1fd938261b7837316c1111e9b98d52831316042ae851903121624222843d0d51078636f9116812b015c04080951da20e8488680b72871061e67d8373190d044e7048e0a812b015c8288095010219549bb82b5286a158c1dd811322fa001443785e10d9e173474c9431006a061ca1e8446830f00d405d81e1030e06faa1ec581031614629bbd37700ae0204a1a943b877650e60899436a82b0daca0a54379ed60c6c1838034a86b015c32a910f878e))) (q (ReplayFast.packedGroup 6 0x12ae02d84aaa983039c0758538a97f158c258526988fe49a293dc08528b133d61658242990333d41b98c80a1db10e493d50cda19a098412b90d6a19b433412d90c29ccb16dc06685ba9cc71b6c2aa862c97cf17c42f690ec8fc710e41cb87e297c32f747328be317de18345f44bdd9cc62f9c5f0861317b92f9e307861917cd398e30b861d0c3e398a732d4bf1cd6185473254bf8c22186c738428f851e02eaa53c03d294d52f6132806ea977077433987c4a973093c1258329233152de01c808ea96b0d1c0b854b38c3a2acaa58c0d9030152be220853520f552b6220907aa957144c0c754a98a0216eaa53c25f00cd529633981dea6bb4d7428c54a18be21cca103c39b040d527e01c8068a93b02b405c8468a8bf10ec88653df8f8e1efa9edc07d00f6408a9d1d3df02491c7e38f875ca69319642ef53098e4e1702895c1d1225546f610982489c43396471084e11cc93b6e1a88c41860a0cec02c8316987f0dd41ea8c3b801a004c8de4c39a7461a0233ac64d0c8e19d261bc3a90a3214e49c785e2986b195c15a45758aea4c2428b4c3190ea46da60ac42908a12fde393945e96771bb49ed4917a862305401a4915922a245c59d8c35186e2fdc620861d0c3e30e461f8c23269e4d6c115823307722794a188c15820e0c5a5fbcc37186a30c45fb8f5f182930de618834717ee30561b78c14986b2cec61d86170c2a31046118c3f069630ce392934898635274620833f0dde528c61f8889167630c430a8c3a98631bcc59d949f1866528461f94a31882187461c8c2326b619541d683bd1862506c2a1854d0a8e30dc61a872b1db5528e19f88bca9431bcc1828915122e187c30d8c411872308c19f822b0dfa1c543878f8f19ee464407589e4a93f1bcca4e8c41067e1c0427b8c22a93b2cec30b861f1876527461f5489860a5222a4ec33d0de60c1448a89170c3a30e4611935b269e0ee4894812f0665526e08c8505095d0ea636785390a320ea49cb54998e0a157476b54978da61b1c268549582224e1241dc5710302479c41d549383ce0e2aa48c48b09a5509e2859426a91f0cec8c8548d86be18b2a45c33b11110e46175872d0721522619e8e82a90f210c44a85970d161c8a35ec6d90d79506e26e941b1cf952160329408a9070afc39954818c962eaaa3fc6410c8a2eb2a3ece690c9e381295cc03b01ae06640c092b900d148a62089228a8f710dc42b5479885612f442b53a988624ea2a3bc0d7030151d620a887aa8e716440ed547181da3cda3b7c03b0edd51be1cb8495076151b61f180c928d716947ed540d818610ec04c801f278d48e62ad923886fb192c1be49a391da271c4a386ed0ada268a498c36b12614b5606a847d09894a7e0318061253d4a862a68551116149c62a79270a4bb05ec96a52118a0a23da8c2c65b03c1441e0ec8d41a4ba01a2515c8ed0ada15ac5154a6f8ada2752530c3bd227929762a684e1254127ce03189d98982439a4d6c50528d925366a0806a91db23b44f98a6f220e27644d6836f129927664f98a6f275a27624f9c9f3281928b626092509423195c39682eb0d4d27ce53089d90c3a51ac52e8a11230a172489e9211145a0eb44f98e7d0aa6506e43b8a69903644ba530ca6914c2186c52e4a6194c2506ca378a6ea8371724031941aa8df187c5344a6194d21854530546d877a260aa35c61f0c3a29a452e94698caa519e1de8f8e944b12d45048a2509b629ba859c42b21652a261618a88a8bf1bb4a2f53d98c864f62936c72f24d926ee39389ba9a3f153c68f47cd8ab21f3287bc65921ed260e2ad8982a8cb1bbc71b49498c8e2522853c72f14691f8e2fd87e3214d49468599159024e00440019250a8c7013c8c353598db24d62a30c4f907d9517e27986faa8bb016c1e3545b827e0c2418b5459819a49e299bc501266d16660eb85510b31515e34186a4a88b5114739864b1c09511632086451c0d50fe05c867ea87704ec19a54219fda50fa6b9c1371f0e1b4c6b954118d8a1b1c07b53b7817a026a98cc5cb0776177a887d10f0bcd4c0637a84d2a5771b443618332a573479c3a44f4b8aba3d2a8e6c5ff0da9455623a849a9a4310ec233410d8de6181a04ac095021a08bc690510b8a9e497a87bc5cd04521782865c1c723393d2e7a58f8500693a6692780049a43195410dc2b904361fa21d5c4890755309637a93b68fd30a0c15c44478ada1fa20c4c23318490436223865503121364086935b23560174690822b023a12b446986c521ee198a690c10d0312136474c8d211b453a6632a85c91d323b3c0024d218de219548d5822b26b601742e483c71d4a1334980860709a619dc0e8858704921c14401c3051a4104360c484d9088e1954401811d1d4612b43658e99021a279c4ec84df13a93a464e884e113b1200e0c484d921d6195474888031a9a49fc1b78c969d23062426c86551d22200e74c86cd10053a469468188852f09bc14b4e0b8c2e355a3e6c5730f99062632a81890e5643ac74c8705263200126b1c5451d2106260c490eb1ac6043632a8447023a234c7058df5012a04340e24e0b89621b3c705410d878650ec1158c2502ca0432705cdf50962179424291289beb0eec24184b09ac726541b7927f1279354e32986471ac5306637892ba831306248758953a216356a0e1cc1106d630820c8c1911c3e) (q (ReplayFast.packedGroup 6 0x19454186d90c36190c4f48a9b299e29cc14b950313950a5e2a8835f0483075c9b741779192067c14b8241056e05dc4b183471e7d0ade04080850106420c81d90bf033a0c4c8324241810e020404190c5207e422c0ce824082ef067c040808302ee0d5c8104177873610c4318827304de09c403b8083007205dc847908521023cf4043808308263bf484694fd0bb60434590417782ee477214bc087010201dc042808321c240f484390d3007205dc218839b04e209cc8ee419f81660214015819f056e0a5c125833727ba2a5c54789931f3a24bc137868307ed0cde14b8337056e0f2c3778e3714be0d0c059867d0056092c05980a908d61eec47c8a8b137a29944fe82e1089a3faa3ddc5ed0be23f72250c97d04de294a1fbc5ed0be2435219bc297056e0fdc9ee819f01520b4415b829707ee0cdc14b8a8f033e2a5c32a802b049602cc042872d1e62264c497835d04de278ca2b866d234625221fbc0a905f20d0c1e54297856e067c05492531e5629b40cf82b724a63cac16887bb0152021432a935b269e1a741d6821f12760bc41a1833b060a2a5c4978993062e191c137829701f20fdc3dc871b19ee20742a184a108e2126c5144f2b8f763cac7ce808527ba2a5c4838993125e09bc7ef82db13960cec7f04f2b816619fa5fbcf19071d29b67ce82f4866f3e7417842b7856e24ec19b49e38be23f4a49dcf9d033d0f2e4f18a9a866f02a446e82f0856f067c5368bf7033e0adc536802b079624ec12689bd12d217c419b49578aa24a9a1e5c19f056e24ec1e5836f12ad24ee05992cf0e06195433f43cb8be20f2a381c5c90dd6181c96991aa856f3cac49d836b12763de405980b1010e0204042808313121c0c38a87170e4e1c9415b822312fe19fc4c6890d0a3a3cb487f493b94da25a4536837312751c0e05480190e053cae5368bf792b6272a536c081010a005432c82b692b7258c1b38992851b17c486e419f833e256c1469506939f264ca759504851b02a400c828d0e4a1c0e03a850f06961c0a3fed0010bae402a146cf79016602c401080a9003201d4147850f0ffa0a344e7834b14d9273e14680a9003201d49fb827b139d1ff605980b1010e020c07d93f70df61c5c3fe40fb810e020c36280fb14ef156428c4a6d810e1b1404184570dd6458c4e7c67b139d256e0cf895b14bf1bbc054801900ea143c9d049cf939e297c4fc860d1405297e0438a5f14da2a4c8848a5694bf183452f8a7b0d7229224e7ca8b14ca2a1c52786b913f9256e0cf8a83120e184454787bb8de629d419e830502860cca314c23529150cde04280831fa60d5c7dd419f866e067c3148a77151e4f74545861b11f118a619b86290c22183448383430dde528c4e2836b131918a65418981068614a61b589b6866f067c19b43cb80560934059808501063f4c7dd83cb0d0253ac1ab8f2a879700ac12680871fb202141e58fdd0bda2a1a19bc33712b60dcc4c4433785f600ac12680b3010a1a0c19b83cb0be2255c1b9898487973f4c3188fdc866f00ac12680871f6e3f645f3832312ad09ee05990768413066c0ed419f8bd2021c03b80850c523cbc17d827b033e3ecc7dc8fb7058e10dc104427b9e5e0bec059802d27ea02c4043808100320214041828d1d0a0cdc2948fa91fca1eec11185890e2e09ec1e547bb810a021c7f280811f5200b400c93f907970f2c4e78fe28a530a3474286eb010e0204016801901060d5c7d38fc10a524fe41e589cf1f7d14a60418087051a02cc05882230b1214a427d84d2866f02cc01693f50162021c04183370446162438b827b12dd0cde9fc896e851b02cc058858717ee162a0cfcf2f257e0bec2f48081010a020c0cf8fad1f863f9c1ab82c7066e1fcc91f91e7051a3adc7e7819d06263ec219bc087040e3fe20cfc5e9010e021404184370982067c7e08fe506ae0b1c1ec8083010e3f040428fe501023eac3f9923f23ce0a3475b83371f99067e2f495090f761fdc8ac84c1010a020c7de80d920d20dcc0cf55098bd21eec913843700ee4b0e163922e939f10544e7515d81b213048ae87baa57f1bac059802b0dfa1c9433f92c29e5f1bac05980a901020064042802b06860cfc37e87150e4a19fc17c92bf056e3cba314c629067a541e5418963120e186c54d94eb06de272a314c9930c52264c54186f3060a0cc4483861b1536540ca82c36b1395540e00c948b1e620d42a80c715056d067e04280831f7a3ecc7f387bb033e41aaa7fc92b152609bc4c654fd805a006450383cd07f23a1452d54cf805a006422e83ed299e0fa2a7dc48708ad53e63638314a9ef195c76b54f58c8a155c31652ad8cb20f0c95654f38572030404c54f18c824e2aa77c3650aa218b2a76c5b70e321a92a75cf310029451629a9144a9d347844125241a4824ea2a73c0c3087611a20fac1f50b7532769d4841319394a461b98cfe9413282451f4dc19b824a446d454e5888a1802a71d4d30d49538623086aea8df011ca3754df81ce3cdaa6ec2150629536e1d38531278d0a5e1ae8296813f014c04f54d9860e0c52a6bc2f328471964a1154d58cb21782a10d4210069534e2228ef6a9a3121c9e254cf879a13f41e454cd8b260772a65c2bd242d532623f91898dea46228a3c705228d531e2b59176a38f03548e353b780964edaa62c0550fe9530e9fa83a10009) (ReplayFast.packedGroup 6 0x23322cec18b07f2021c04291210d1a43ca250c0210c3e3e7433e8111032a23641ad893487e7256c01041fd80422a4c30f88fa8317062c742896303163a14475818b1d0a008430e86171492275ca348a4e8317020404283f303163e7432b87bb057223d410f851d146207f44f6835b12fa229c2ae84a08a3b150c4f184a18222234a0fec0210dae17cc3d2836b12ea26248e98980831702a43148021118207f433e82f103151086149829883fb1b5c088927f1e8a284c4a58927123e3d5c77689aa831718a4460802103fa1084250818b06d6229a250c36b1219108604189ab134226743e68a7b134d062e1f981fd13c6230401086d7010e020c31685f50c662254149875b0ec2062c2ac851d0a32159c369859d011a12848bb836b0cb641fc21086a8894302040429041070212822cec36b12e5128614d92af0359062e4f8808d03150fd619e8e9a831725f44f180210dae17d41498081010a12841b3829b1296087c0c541fd8c5202c40548081010a07f41fa87171efa27c448f88b7094229144d5808d03ae40d21fac8c107e6278c01086d70be621e41fa88b7116a22cc3829113113e228a1fac59d043e0fcc3148081010a23e41fa89b114ce25fc137836712a2062e19e818a87eb0fcc31489e3118200842ce821f11f2020404283f503ae267452b808d2082098446c43f59176112476a86af0d521c6432d83f514a6128435e8a488b3b0fcc4f186291182008436b862d108618ac494891b122a2444450892109c237dc0eb859d1246112476a462b87e6278c31488c100421b5c2fa82930c6222e431588bb08923b54357871907ea283c4f88a491bee294a1fac6d7010e020c28e8f470ace282c1fa48bb8dae18b442180870106166c74e8567141653ec7ab48b987e623044f180210dae17cc43c88b7116a444c4518021116a22ea318c9f514ce25fc45c808d238118ae0eb899d14ae4c82314c3f3068e1cb41c688dd24fe19f44f1948b043e297c07c88c100420b4431586310c52246ca4488e9123918c693f8975291223a44bc462ba4fe287ca4488e9147118a601086d721f90fce01080a90c523e7431882f711ca0bec495861f11f6235446c88cd010e01dc042808305be18ac13790f3212241cc1f980d906d20d9c902492b938a26341b3895c91cb02a47ce82f70102021419e927f11ca280c46294ff1256023482148e5867a0084042861f11b223ec53282df11aa09bc87846318c523e7461e802111ba297c93f80f9291218c433e88e91446187c47248e98dae11cc26e8e870aaa272a33ec9ed114e0d744504631804228f430f88e88c53006401586310c4f237431386288c6318c41b5867c94f71b847924a318c9e191453d4a138102020c74a4a0b941613742708a309417282c26f8a12916b3a14459808309ba138445a87cd117129b623984dd093124d649a802094cb3e7446648bf925653fc4fc8a0291773a144598705113f227c18280210c3a185c45d88bf0caa3e7467b8f8f08e20eb44608ec894bf523c46e4a5792d2295c7ce89c104de244252bc9690f76295c13789c08f77008479887ba94af0084491861d119927f61378ea893f3021c040808501060234823902307f205ec4c449ed86c60d941af89690c4e24324f4cfa3116e152445749e393c615544f649e39166272e2a988ae936f13f475949638042295c30f88ea92b7280c30f88e092930ef4934493b8abe13f475d4927924e27d42a289f0924f15242a78a4491f30084466861d0c2e248c9a7892691eb00844fc861d11c1234627e9256918323047d747bb936e187446c467d804226dc30c89c48c6300844c086191319189e0108f311f3a16ce2d988f50c3e29fa2d9cf6f0041147e1fc8645263e147a1fbc34b16750f2e28786eb06961c02139c7050ab21c6a0cfc6c70da218020bbc0390c4e01ac39d875081f70dac7934021833e05dc139802101f61bbc0548081010a528c19f82f92a021bf207dc0fb00421bbc13980b30152006401582f1060a528c19f8315290a08d4125828f8cfe494a13dc5b30d5d03ee13983ca80430d2c01080b1016602a41478273010e00a4041827b07ee1bf437680fb027e162c341863104ba439c83890e1210e43a42f6915c8c632364468836711a90fde054872505f252141e5c8d9056f0dac46a427b8dd622f413d427386862372138c25d04ca098c860417793260a5c48381771e623d8454d4177805609cc125819f120e097454b829704e205dc7b88a7304c6099400c8085125e191c137835d29160ceca4783511eba04749298a290a9a0ada139c19f120e097454b829704e202141398f31125e09bc19d90d284e7241c1e58a9b0de6186c85b8a8284e302cc05880210152021c040808501060a3c17d834721c240f484390d320e200e4218839b04e609c490a429793960a5c4ad4337886249ca189c26f13250a5e93f8177932623244838a97033e098c132825d005605dc1258249052e494c19b83130e5e522c19d8bf686273e74054808501060bc4497826f219243c484883131f050cde4648a97016202a40428a73066e272c0fe81d71f3a0bc4497826f21750cde2a8835f152e0cdc15b86410c8e2a6c798892e866f020c36d8a291d0a0cec52d817b1e1d0ade32d8a97056e2a6c2fa87432756281a15bcf3121fa24ba14bc02b0492241c54b819f04ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40543cf82632002402410592d31e220ca4192831f0bd217f436a89852026073c7fe8e8925b23c7c3c0915920164bcc3a6892100d2123c00387b107aa403c2188e968f3f1ce480a8fa501723abc3cf831f25a6400401e824f049246f403385e90bfe401492d91991252321421b900d29b6404a3cfcfa5130a01bc8098747039e47d43cf47c99f4a0e0416092d320024c1c14287c88e731ce47fe88d3839e234a4c4d1f3237a01f48024985898210dc9284739859e3e9403d85ed08721ce44c28263041640024c2c0d900f6037a4c0c31f049125f61a88fa492b70af44ad900692df084c8de88d512dd25e616082cf200e4054067843f23dd25d68de900492e71104809496f9ff61c340638019063e018c12585e90de625a403a896f02da4a3c1f1900b201e0e5c21583d50fee456496c812b024a3ff426080d3202600d40e785cf29ca252a4b7c0c7063e0d040b382f9202225bc8d1869f201640541cb88b322b60a224b7c6850e1a3ffc80788b3115e1cc43c04969a012014402793930ffa0d040388d5509230dac68240f180c60cac36a83a501e2198c248496388520e64200495d873248a24adc0cf201e10ac0638fa52436496c49448e9896a13044744957885a4bea4a8c811101a4834a20494b80be031c05d4935832e0632495c2c10f2124a603e92c2924f24a4493814b201124a60a99008924f249c215900e924f3ffc09b813300c2404449380a9019e03248038fa502e60e041938341068a400c12c8b8b16fa137c5c0845f16ed249e0998061084e10c480680870175248e8e4806e92430e9469f491fa01224761938ffa92372044488c69311452436222867e91f71a0480a48f9919a3fea47ac0af0d0123ae0a890108fab084c105900f08560a1438682b90e3207143ea48e9827e3fea3eac213200a01f40ff802f058e063497687d51ff90856105821506350ace8029001200e0acc14382611681239642b91a320152386349845491b3110c34148d5864e4022446d34700e91f0e96990008f3f4b647fe471d80fa4cea386c161201119d6808835182ce4022176c2cd04b243b2173c0010016223213ecf23200909e621587c304f22a241328fa5201205847ff827d05120e54006839b226640342c988d484fb1f0c13c8a8904b6400c34782c305ce0a142159227245e01f413e427984f209947d2900902c20e047ff42798f8617b4161868f08563ab4172836106a20f543fc92270e1a1c74408862104f219d417684550a9e17e43a58cdb245d0d4600682c3085648bc1cb900b0026001c34782c30f860b9414285ed24b649943cf806b047e18847d290030ba601441a890010f930a1c13ec27d20091f0e2f6868f08561f0c3e492270e620a241ec8455072a0e6c2b6900d11ab4e5c80948d38e42404a466c14f201109d613a83812975231615594249183230463f837319e523061b7836b18d105fe640836f02fd22fea2a8bf306e6300a45dc187117322e41b5851d06de50a245ccceb09c222de63e837319e122d61cb8288916712f409548af885648ea455c5911c65229e06a92048fab48fc3ea48a388223052450c4e117a5227e5c784e117291f3622a91a700d11eee720861d17851af696084508cfb0d8c2a891fc8c630d8c4ab462ba79e46b4314c01107a5189e313825d04ae3f2a313d0c304c63f5a2d9d0e321ce41c47eb842d145916760f485b88a5b073c29691d08a53095c12e8fd08a3b0dac138c36f18cd07f62a68551154d06560fe8271032a07f41388fc8856f0dbc62e41fd84c2098c12b8fd4832b096c7e3418b86d62d8a0bfc36b18d503ee06c87570ea61d6490680970ce64b649a2817e8057014403a40218a5652b200cc51d005626142ce8195003214a4142802b12d20d8405482f1004219540c5851326b63d5415b896f250e14541de81fd01f500ae05485290b3a0a141788021032a006428e86550316144c1ae836b138226f4323935b075a0adc4cc85b3005614541de84751d9207f619e81fc8b3b00642ce8f9d1219167600c859d0c5219147ce89148b3b006429486270b3a18a67ce89288c4f0d6c7ce89108b3b062c0ca8021056e1b5c2fc882d0a52147400c859d02f6189c23a836b133a22ac1fc8f451ece26c22cec59d0c4f0dac2d9c9bd133251a44d0459d9bba0dac4ce4529832a062c01086d71e62005452f927f023219f429489291142243448d891502f611d432293808a5306547988019002a49fc52f811913c619f428e818b00421b5c2ce86470a522614453935b12e60eb41fc930c8b3b06547988019002a49fc52f811913c619f407c851d0316008436b8a1f150e11d49ad88c10c660eb4962452984de0654798801524fe0d040c58087010a020c87a909307f205ec457451d8042185c0ca851d1e6214a446688fb031623841fc86450b8e0adc36b89fd11a914a6466835d11a9147601086170032236428e836114c91476010861711f6062c47083f90c8a0adc36b93288943075c8ca41fd89b202cc05885871ae6282a015cf5912d100660fe80210056187400c88d887e715840f893fc856f144c28e8f9313d107f601580210c3a0ada015c9810a52006600c802b0c4d065601085b303163e740fe88bf118a044493f8195125507f60c580211f3a3dcc1f985490dae12842fc874b03fa187c05488d505ea008430f859d04de) (q (ReplayFast.packedGroup 6 0x102c21590051dce09147ff420188164864802900100fa0b1c8f941e3a7be1d3a07bc0cf24f103b67d280f701da401c34f80a500c6400c05584271d5e0c8c100900105ea0ab42d4846a81ef00640b38e7701ed03b603180ec81ef3ffc7d290072366400c1c087c9063e03dc2c693a303be000c6a040f7863e3ffc1c0842702ce3abc2c4858701ee12d437a84871ffa04ac8cc877f03c64cb44de40f79eb610c480640eda366400a06fc03101ee3ff406f8427086e10c480987a32019037e1ed80df01da3fec47d80d3279d037e0768ffb096a037c801832301da3fec47d80d3240a1c7480980f71ffa008c014816700fe4034220853526aa02ea06fc0ed1ff623ec069802f104e037a4c0c4412289209e38e901301ee3ff4018807f201a1f1622087a38a6a4f1a38ec0ed1ff6130447d80d3279e0f6e017807d13790dd61ba8c3b07b5061621b8f0081ef1c7407b900301da3fec03d88fb01a6008c0148167030a02ec067900f08561e8a0c2c185202a03b47fd807b11f6109c22184450ed2403480992f307364c8a38ec0ed1ff603dc8018323200e03dc80187c501da3fec011802902ce109c21580bb201e03248d98fa4830b03b47fd80f720060c8c41340f782ea1c7407b802f030a1f1207bc0ed004600a40178167084e10dc809824d01760c3407b848f09164d52413c4390f8b03b47fd807b01a623ec902471d81da3fec011802902ce1c74213842b0176403c77389ab019e03247ff8747200e47d496c831f0f911c7607681750f8a17f47fd807b11f6034c018801b004600a401781671d5e485c8ac871d104e41a480984b5088a162c247944704911f16a08819f0c021b3c07b42e784ba0b9c903471d805e26020c2c31f0499048e12e806e81db03b47fe80d3005e26c43e287890246111422189c12025048e3e2878901da3ff40919003005200bc4e285e9139626f447d80d300620d5c38e81850862144c9e3900c9397059c12d825d200e252c7d249c58d0626c24e0d00d20d60d5c4de47c581da3ff403d88fb242e10ac4d880ed1ffa01ec47d81232006485c014802302ce109c05d843720261f143d4802f201e3b9c73b80c91ffe401c7d2838104b20ba434286810bd20b144dec283200926c680a84392012048c80185fb01da3ff403d88fb245e496c913814f274a3e92091c8d5024526ae80780cf0192401ca5e8fa4825b04b44d0d15b275126666318ffa91f700bc14188fa931b17f48e646038de6091c30148fb858e40123d8d25b125240143a391e1001200443c882cb200623ec791427d92fa01a43a3925b23c247d4092801108561ec449485e904f925f60038003007a049480087811e224bcc47dc5e90f61239621782cf245d234e12c806a90cb17b443248cd8cca08e2432c39708560f5491388110d1608e2405c2c928291eb603e828723611e7e064843d00be059c00c80ba8e7746b41e9459d82ce0b0c4a59006873b1cc422741678b3a400c1658167201e1cec7d2842b0f3e17ec1ce90148f3f0974399439d82ce403c1ce8ffb03923ffc0e68ffd00f6167480182cb03a2404c4ab8685017217a4340473b873a3fec39d815102ce403c1ce8ffb03923ffc0e890130b2640442dc84b9026a36ca39dc167201e10ac1ce8ffb039a3ff403d859d200607247ff82cb245e489c0e890130172255c342873b202212e41ec8f030bd223ea1cec167201e10ac2ce9003073a130480981cf1ffa3a2416583230f3d1cee1f0880b20150e760b3900f085649447d2867502ce403c215859d200612f439d8fff038e0e747fe473b897a059c807842b0b2a23343c092f30e621cd41ec88af0c43184c27341678b3a400c05688651f4a188412b90092002059c0be814f2022234c7fd87f722b22332310c73b202218843c087ad1ff623362ce9003064622ca3d6c865119a3e9239dc86512f918864328fa50b3a400c8d185f110ca3e943d6900725e6234c207873b0ffa1884342949c91a721947d2859d20060f8c1ef9011201617c493084b9097a239480947ad90ca3e942ce900304b60afc4c683e307be404480585f1072e30fc46984370f5a404c97981d107ae12f47fd498d8b3a400c12d88651f4a02b48d1817d0ffa52748b48b9691cb07447fd446d8d3e11b2432c8650b3a400c12e85f1059630fa432c59d200609744328437202521962ce88652005234e052859d200617c421b8243202607441918ffa90cb0744304c6091ff51ce638c86ae8b3b167410ac8d50429167639c83510e1a40447fd8215063e3ffc46984bd11661de43bf878123ce078c97988652026135421b859111ca16745df4865842a0c7c3868fff11a6073c744886504262632432c1cf1ffa40141ab932d10ca2d9c0eb857b16d5234e4698ffb119a2662469c9a111a5269e3c092f307b1234e1248999237a401403e820b2002234c1309009200e059c80884bd134e403c21582c70c55269e05c92a291a7266412785e9202a10e48048167202212f41ec87f722b2049c4698e8893430cf4804499d85ea401a4cccfa504c6400480492d3064e1ce24c6c99913191ce639c8ffa933309240998ffb06a21ce24c6c24b04920c7c2f4901102663fec25e812b0f024564979874d07ae49841ec8007201610ac036900f23463e924c2c4c107b1085610a82488f3f01ec90247399f4a02d40588eaf0e72) (ReplayFast.packedGroup 6 0x400c2f882051f4a0b2c173412d81be059c46a813e8253037c0b3812d025209e425a8927027d04b609690030be2067c15f82050e7e3e92143c43d1e0d09e60948061050e10c413c900c850f067c0969003057e08147d282590be20dd213cc279201e059c907412984f2403c0cf812d20060afc1028fa504b23fec80482870bd20acc80a8733086e404c07682c504b20c8c67a87a923d245643a381290006234a162c4bd02ca4042159c2051f4a067c09682ed20050a1e0cf812d20060afc1028fa504b20a1c80a85fb08721ad498e42879ff609e4807819f025a400c15f82051f4a09640b385f10d6a520c3ed87d9201a404c0768287200a248c1624287a4f6009c9cb4279833e04b480182bf040a3e9412c842b2941095e1378b6284270c3c490412d80c6059c096900f241e4034096900f00c6067c1028fa502ce006405d843f202a17b416187da825b018c0cf82051f4a059c00c82650176095c13c901504261114221824d2026403418f891f098204b49d480031905095e2f482051f4a067c13c9015088640349c392f30ea252f20cfc19f200d090ea45824e833f08147d280df02ce00640cf85e9050e090c80183db1e22400401e85ed202a01ac22184450e8e403480991e127524024260891d11d1090e2f8819f833e08147d28063200609740308608833f00641028fa501be059c757819f04ba098c8019001201247bc969820b0652109c1928921177a402a0cfc257056618141598257202a00641028fa502ce47bc0cf82cd201e10ec21e900d20260e6c14492f30ea2090c96991a92001090e1028fa507360a24979875100321bcc121806c859b08147d2801901be3abc166900125a6082c379892120161e8c172c03f19050ace00c82051f4a0acc80183db1e224004166c2051f4a00f421380df02ce3214035900d0e8e11048f0901307b2261448f88e88567095c80a82051f4a0b3421c873284af00641028fa502ce03dc80780bb088640349c392f30ea2095c1438c85007a4004788812320050a1e1028fa504ba098c8018f112001095e0b3801901ee403c1028fa5088640349c392f30ea211148098123200617fc0348243840a3e9406f8eaf000600fc01e900b20024b4c1058921063e0cac4cc4123840a048c7d2420582ce017c00c8205202a090c2f482b3050e401c12b867701750a1e1598205202a006402f8167050e0acc12185e9040a405400c805f02ce10ac05d84430e3a4034408839b14950ace12185e9040a405400c805f01be3abc06380c9200e403c21582b3200617fc17282612002402402792d304160c9401a898d12420e541d3900b07aa4034913891a85cb031c80380c9201e1a4c215870d1ffe0b947fd87c905d10b9606390070192403c349842b0e1a3ffc17282e9902a2382172c2430192403c06390070bd21c347ff82c108560b948f08791001a0f52172c69308561f04406884f05d20b9422886250706194c88591ad07b10ace064900f0856031c80380af048617a400c89cb057e30fa121c0190486400c2f882b3015e031c06489cb200e403c15f842b187d0ace12190030be2081480a80190e1a3ffc02f816705660d4480380f71012403c05d900d085611141cd901307aa44d411c4351a006006402f816704b6102c05d42b38486400c2f88205202a006402f81670d0a095c8038693050f49e48074257840a405400c870d1ffe017c0b380f710120be480780bb201a0dec21584450736404c1ea8593294a1fda121c205202a006402f81671e46092c78890052002090c05d843f201e1f5412b86850d26267212bc70d1ffe081480a843f201e11148098593084e01f422a895710260af4339900703be0deca24424380fa031c0649007201e0af4143826108564fba102c5ed0b3a403c21c91a320160e5c1ea87f923860d441599003059a209c064805f02ce090c102825b04ae4014803900126f20a7c22c82f485670acc35a84390b3a403c8d1900b072e0f549798f23200a0b243b442b38872167480791a320160e5c1ea92270cb6006402f80df0c0a0acc027820b006a173c30086f3237a24a480242b38cb618141a884390b3a403c8d1900b072e0f5491380c900be059c8009393056625bc9bc900708b21a3413088ff20dd0ace2ce900f23461ff480083510872402c1cb83d50fe648fc064801902ce4014159820323de10ec22c900d05ea0a1440543518b3a403c8d18351202203240be87fd0f3e404c25c9009029e13546db93931b69167633a88650d6a1a2c21c80190e1a3ffc45788110e62489c1ea83d9073612e48069013088216743b4486584f2401c063868b0872196c00c870d1ffe059c30291ef111a219480583e1202222bc408922707aa0f641cd84b912e64032432c65b0c0a00640b38279200e031c8f7868b0e1a3ffc3d18865244e404c408844111464032446c279200e031c03a89691119209e19188f8902b4f7c40a47ad885612f43d6800d0c552026221894a8f931c347ff859511d51eb625e873a8f4710ac404471d8e1a3ffc21584452026164c470440ba0060afc21385f1187d084e213820b0426400480282bd0d261eb21edc16704fa47ba193c1d9126a3ff213ec24f019e403c122d009063e0c9c13e8ffa84033c44800874f0f8e09147fd8327040109163a38f1120021d3c3e391f504020c7c45942018402))) (q (ReplayFast.packedGroup 6 0x3624a008d96829f053c8c8824889a301040ce8edc829710bc347845481fb1564393848701fa1bb42b9814b09a12fde2e081cb0b6d2e062519148968315242e3865d0a3d2aae2a78aaa85970b2c58185511be52c8e042914a95df12ec9a04ad38aae154c5764105820a06f255cc05107992ade24384d095374c2c2aa85531609221e05681c9110e473a547ca8f03792a4e0cb8870951f42ac4eb40eb8daa0c5c0758920951701f415e922e95131c6438a93fa85cb0b9442b4a8794464dd49d442318cb208c487b89e48a5b14cc91b852d095929fe0e78441233e00c49e4417d818a05f2533caf30c2e2a8a118c2310bbd29965bb861d1aa9052e0a585ba8463364c11885e694af43dc9d34a4f949e1e62529d3c509a5293e90693408597153c2ab8b22858f0b2c16390d294971b1c2694a4987ba469228bc5170a3129166a7836b19fd045e0848117006928f63788674947300fc3e44a318dce4d0a516c07d299515d62ac8574933b00bc4ce4a238862454a4b1c41112c50efe28283be88db033c23649358e5e24d20fac72f03e91d063968740892f0d1424b4a1f8856215a193c6f1064d284e15291829013021c40440df819e037a507c2eb186901ae01c806a940713bca6449fd888619fa4fac4b928f527c60cc947693db0d04a4949e98cae3b420e3c1af038d278e03c93da93af07348dc49cb818632924e2c05f28c5270636d92d08b0b1b6c2c249bd888a47624d8c64f1bed26ae3268f7a933b006c7c249998e0a326a4c4c54f1c9d26162a38df086170c2c9b349819b6215b46de497d817e32924bcc0bf24150ace29a82b292eb01648c34973851652da33ec6c524c514ee32a86772665097e08c825e89db075c33e414589da051429d48938cae224a177c72d05de1954a7043bf822e0efc257496f8b92243430049698db63a1a290c54b02f614824adc3ad1f1d07d62b081f492970d942f949358abe4cda493c44528ad09f6396827c9247248c738866d1ce5248e32f86651cdd11b621f846c923f0cf448b8115232124761b2808d0aae447414e491b8ba20a0a47fc65329dd23eea7186ae8fcb16d43f244cf899e16ea47cc35721a523ae19f888891d30c5436386fe90670fe44198634828b11fc751814509a52356182937291a704440b9488d8856114238fc04507621c7c04846378cda18da439c4df236d21961f083c48d3b10ac92846998d3a1a6438d484f909e2ae41ad8ab6909f0d841ae8ad2904f0d941af8c108a2f06340c981cf0a2d20565cb9245171d1ff605f809c8ff3197c9ec47db89c61e6c3cc81da8fb310dc2c884b907a653a427147d588764f1a3e4cd4128e51f0e06b876e8f8310cc76947b180d610ac921433780fe0cda3d4c0eb25d51e7e182880327d51d0632b91468e7f364c9a44733845e50da38ec0e7031d071e07381c7031d1c36a1893f50da919d627c84d28c4b4c5c63c46099bda194c62545ff888641ea2cec8b508721d022c1c65710e514a62948fdd04c6431a24bc50f0dde1c02205c72d0cae34b21edd43106350e9e7bb85e286a317249cf43299882522a18cc305067a045418c42f7826e13d4176824706460bdc24484d286470cf444442f7867a0c8c17b43278b9e1802191c059009e05ba17bc035020e29d2176c3051ea10ba6182948b06760e3c78c833085cf0d8c1ad8ad8859b155457742c5810e110477a42bf8e2a0e32159c1cf0b0509f6175838c84f3195c234412d80c604b212fc4ef1d450966184810b1d1509161b28653261908fe1b28653011a155c98942158c824e32102c3bd095e1b3c89e42018cb217920cfc7710201054e0a9836f06e61b1c9dc8cf082cf18745df41538de61b0c0a98167199a32341de913d19a2187c5aa41678de6059a0a9c6f30de232dc3618cab09ba39f443b881b02a6327a0b3c61d16a9054e23984dd0dae154c24b83ad075e33342ef863f0cb24b445fd835d18cd047e116811f063504a636d940481db1c5c0e240df8d3e0bda068c7f5003e4c12052ceef1de248f46ec406780ae4a4a009c013063e034480180df02524b4c800895b12e9004e06f80ed0252033c80780d12006054c0098ffb040a3e9406f80a512fa019c3a387b12335054e09480af0152054c4e5900282a7037c09480a9040a3e940b38979201e09140a940ed8582401a06fc0df00263fec0948205085610e421b900f1dce4054076901281bf004c7fd82051f4a037c667900281bf08147d280df25a640044c48153840a3e9496982632001037e06880df2005048e2d3898081bf037c0048001063e004c7fd82051f4a3c6c03440df863e1e449178795241a048c0098ffb0252037c0b3900f1dce033c7ff900725b20e04193412d84162482091c205048a3e92068c0131ff608146678fa48027004c10a9002802703448f081290026033c807812d096a10ac2f883d881a304b409482051f4a004c068900304fa1bc43a380ab0152037c757921b2656400480592d304160cac49040d18e8e048a009d00701a2400c15f82051f4a096409684b502a61d1c8f091e90be208fc00983d682a708147d2900701a2394c80140d1825a04dc80382051f4a03443a394a70f8503460968137200e12d409482051f4a4784804814b02a64b4c06893a920224004806825f294e08042f4926128be402a096c0df02ce04fc493831f025a) (q (ReplayFast.packedGroup 6 0x235c01382d100460bac32a88cb11be3c741b28653011a087c14e8d0f0f71005e46b8347132a008c44e86d7004e005c01288f30c3223f417588cb046a0d943288ec101f23a1a013c02311b6235c1a38023004e240c05b88ed089226544b581fd11c6138403084f911ce1b84237856d0b2d0186030805f07d605bc0b883ad01f2075424e40b79c4a018a013c05f00c6009c28583ec804f017c03183ed11ae0d1c03184f90046239c03180b7075a1364476802311ae265428281fd11c631ac40d8843004e237c12e88fd0ada49c212ec72d1da9009e0138017079902de031805f07d102d63698a4a80c7236c011c02313ce02d4031802311ae07e44e88e330e8902d6031802311ae018402f88ed016a12d4512851110e6274443b854d08e6206c24c80f9068e05ba05ac02313aa018c01188d7016a23b474888d7068e444c43b881b0dc627442a6889b016e1264238847704ba159c6f081e1085e239491383d284bb018426b86f10c2e277a05bc9d101f247940ea8a5d0ace26cc18b40638046235c03180b5a53e24f2031c8d706e62422011c8d7253e02d446b8347071213e42d980230e2e389447680b70b120e3c0ac83170d8e1b44031856d04b9018e03186170c0e28ca12ec8d7068e018c02f90e704ba3fd21c4c8d7068e25ac7128389141219f41fd85b392be0dcc4c743fb9c4a235c1a3896b0712282433e806124ce23b427088d7068e265445880ab00c6005c89186c70de24a744a1809913d640f404688ac8713235c1a3806300be439412e8ff2804738cc4b58022855b04746a286d3297d063608e8d450da612b20b2c72d127d008e71280b500c638dc7278a0900460634132825d055a0e1c0b290d8855b018c02f8627281243940ac82ac831b235c1a380231c9e394c05a8e25016e162412e806300c241c402f85b313e6439c1ee8a3f086e437c30b8bbc8047008c7278e2511da235c05b80b500be16241a38fc51fea164c48c40239c9e389451d8e37016e02d402f802302b2059418b818d0da6162429c8a2b1fe90ab646b83fb0156005c4318389055a0bd449f8a2e947738947278a0900be235c1a38ff29413289450449199c9e389405b80b50b12075446b806100be24641a38168923307547278e5302be449c48c8a3f12320fec031805f1fe2502430f886f1475394e46b806100be52d2727c0611c9e499a4d9c061237d19f646b806300c20d0433e89b29c9f389405b80b50b0e121c71b802322c2145a720c35f0a4138de46b8347132938967128e33868e235a712c50b1afd265646b806100be07bc4ca4dd38a1a35fe46b806100be07e40b84c6b944a44ba50cc42b07a5285628993c69263144c0c048d792620cf446b49c78cb23ac24dcd1cb268126ce03084f9260125ae282811912d524c688888d791ae0dbc4984995822205a248cc06100be13047da48ad94322464307822f14291d168f280f900c2017c0b8811109b213d445689d50aaa46dc3a28a6c926f1554a0d48d7932a24dc055806300be235c17c9408932b235c4e389b900c6265449b805f28124fa4a11861d136517ee2fd90d0938f17a4a0589949347157c9374995932a271c39289371e12268c37e4965823223c249bc33d126e0dcc4b249b78abe26da52fc35d06be2b0a252cc6b14be45ec18486d31afe04647608347094a12c402e80351bea28ba252cc6b0776141426c811922f624243638f150da20d1c8c887190a86158c25285df0dba313c71292871b9b2e7c6e986111b9938961ae835f15862a7430b8abe98d704641a38ec122f61b1c78a83bb0a0a08bc13e873a8dbb1b4436386cd0da61b7252fc11914bd0eee08c8347232225ac46e83ba92d7017c8fd43bb82323b048bd86d3095e01741a383090d8e3c546bf8c6b006a0eec4b5873a9be70174517496b80ba09f411a4909a2f61b4c08c890909621c6436885df22f61b4c484949b0d8e3c546fb8d0a92130d1c08c9191121245ec3638f151d820c2436686d31afe01744b583b71a160d1c08c8ec11afe46448bd86d30d9a1b1c184890900ba37cc4b583b7045e37de5b1861d1a0937ce08c8ec100ba0d1c8c8890922f61b1c18486cd0da635fc6f9896b076e0eec682496b806a2714030896b0a0a05ba6f9c1191d8235fc02e939898d70efc48b83b718d535fe183917a8a070ef428186fb0e2a1c5c6bf44b38ac612ca6f8c6c30d8a140c7474ddd8d4a4c9c35344a3a83a128c4ba4dcb8b9a082c2f04dbd88261eba6d8c04d00e935d60a788889ae7020c954473b8e76500c9248dca8e773764924861b173d03c6195813718c603c2315c62b001a1cea6a7c535233934fe03c807f205534b603d921299ff14c422093c4934f269c0934cf588720f62612c4dd1c7d1b2e37a84d3234a1b2c3698c2487671de433883b299e70b6c1708c58999f1b6436d8e24812710a4209844f2582024a666c07d00f201fc8234cb78d16255a64dc6570a2932361cb8c82984b3094a10418580f60612642ccb11ada0d9c68d4c83887248aa640c6f318f91f6624a87d898ff045c2574c7d860a4cc263cc495008e0ed2631c70518c531ae331949a98c71b5462ec48f091a00d2620c4e11771053e105814f049530fe26e84e1177d053e96986f3029e29d4188933098770d1c1c54c359aea0dbc65e414f8416050c0a74c1597de2d1416f8b8a97f7) (ReplayFast.packedGroup 6 0x137c5d9413d822645da086ce3109ba13840b340a7860a029c08c92c8814f04f40f48603060a1224086898d0cb649fc2668a65003239f40f0887708de0dac2468745014d043600c810d0ba20c9a301c7050b021bdc28884cd0e0a11bc7cf41e9827a07a430184890ace196c03986770abe1cac0f084d9096614b44c0858b25562fdc00286970b51180e0f48567027a13348c284898de61814244860083d30c1437981e9067a173e18b8147066512261238019064f173c48f41e980e60c1437980190e720c9c33b80bb067a04cc0f483351aea05c2193c073067a0c9c24440a793ce029c68245fd9542187456d44cd895618746da84dd1b5112ae5c884dd171d122639580190e7253b422d80bb03d205b46d88170864f0064478813308c6116c05d413d940604f217bc363109d04f609e82f70ace461419342f785ee1bdc00c84ab048e1aac244891e89571bdc49b86aa864f0c9c00c82ed048e247a195c72b0e3216b4352413d8032136417b889f065611fc18284cd027a26f42ad88f7133212ac087895e899b11fc37984cc86570bdc44f84d900e60c9c00c8305065617f4087895f0c0600d22fec47f079212ba195c47f023e12ac38c87171bb90bde379801905ed04f62fe8f89027a0cac4cc9274895712ac256489f8dee370430e889e8e731cac92a84630e72399249bc6cf021924d64ba84b091e31cac352871929da053495b425d8cee1812039d4890dee2f840398619126e187437b873b178a23c4397861d0c32006428581f91cfe31ac5598b73175a2f3c1af864f0aae11e412e8bb909ba4d4a12ecb731cfe2acc1af86d704ba24d2478c6f700e618645fd861d178a1cec49b86d7003249fc5598c8f177223c408c8bcf16e615bc4f54c8f88e6186430e927f1566155426e836326a62eb263fc0e703252b5622280ba926f1bdc39d8ad500e6187430c86d717b22f1449b8bb90a0a04645b988f713d615a45e749eb8a0a23dc5d68bcf0c9e27aa49bc93700e52c8e1b58b72926f137c37085510c3a186436b86f9126e21dc2ea948d16e52b56039861d0c3249fc55940738dee2b540398b2288bf04ec36540738e760064973857b0af202ec22f807328c1304e329891c96472c8c56a8341214d2c8e6098b2298e703e453a4c138c3e2f04609861f24fe2b5437b86d70e762b4c397801903f2142c5d3864b18d62f2c23c856f1c822db2635c5590b8216ec2bb845e98c71bcc19848f18e0a142c24088f113060c2c62ec3b7022d2bc6123810c95ab49fc56a46878ada1b5c3434aed932a1e7a343d4870d0e18b256acad51cce2b4c5768d3b06be1544578948f01f24a1c73a84d90776388a576cad30aa2187c5768b6d06be497ca448bc08d2304bc0b746878d221a1c9be4c138c3e30165c1836b16d92c8e69d8af186d636223a2c30514ea0cf43a2831495db187c3208bde95ab396c30f8bd295a72c9c30f8aac94af388c30f8bb4947712244a3447788ee295c576449d893a28ea537caf306ca30a2525c44d1f1913a62b58a4a899f159c23f855f140213a42674a5d8e0a156465d4a5788ee15446d3498189024d722b5c56b06e637da2b5cc8f0c3a2d2a237c9810ad615bc6d940a7814e11ba525cc9706e6342a51fc72f1e9128ee5698d9894670d1c73d4a2f843e03e476042cd859a2bb42aa854b1b490ade15b8c7294570d9c5bb4a25867a27ca504c6171b9127ce08c919093d711e472049e795aa154468149e593ca155c2a88d9a93cb2bc42a78aea93bf089c01a44b38ac604740c684b324ae017480d430f9b86137c6db40a7814e339c1b08c0483f70c3c6f940f183f602ea04ec0c10139005e00b80f08947005c25149d5802e2c8a4e8c0171ae51b2e00b86ca9367005c6314995802e31724c7c01718fd129600b84a492eb005c4ba40eb802e03aa08bc017022d08c600b823092d7005c52b491f802e247a47dc01711f51cce00b873285ef005c17b43db802e0f6a39fc0170e7d0b1600b82c48f53005c3d4495f802e48ca4a3c01727d91c3600b870c8f3f005c3cf4943802e483a033c01700cd248600b89208427005c10940f7802e03da49ec017288d246600b8d92922f005c93d4909802e5162481c017122d23f600b94d291e7005c7a548ed802e50e2473c0172525239600b942c8313005c0c448d5802e2352471c0172861237e00b943691b7005c7f648d7802e4fca465c017246922c600b89e4915b005c9bc489d802e3bda44dc0171aa121ce00b8cb490c7005c68047d7802e39da3dcc01722d91e9e00b914c8e8b005c3eb467d802e44a205dc0170175117e00b845e806b005c01a4663802e198a328c6e109ba343a2d9c35d271512762aa855315d511de2aa854d15e111be9ac8c0487f714340f8930887131b8c9c542cd8a8e0b3214ed18f27a64ec212ec5670a4107f610f826f0f4d02ae30e860f1731029e1ae835b1825018e053840280c307e46ab405f802e046ca1a40278e564c9200bc8d7002e0d2400b8dd3004e143c46b9179002e251c53788ec804f005c8a188d6804b0e5c1d8402388e625a200bc0231206235c1a38017077635fc476802311c6138403188d707760d1c4ca8d7f11da4a8402f83ed0892018200bc0270046235c05584d9068e26540318e2512d613e447692a111c6239c44e84730dc2005c01282f5016f08bc32c8f1c804b)))) (q (q (ReplayFast.packedGroup 6 0x25bc2dd4017867a46441918017029e050c19741218cb250ba00bc0eb002e1664039812109b2200c1de83ea9007200c410861313322f52410cc4117b1200e30f86171cbe1384713412181d6005c2cc8073003204843a2c3bd03d208ac119866329350cd64f68b8883d300642f183a70b960c92096c65912d5048600b80eb0e1a1d14191812d0c3e185c72f8e27067a1b7c30b861f00e608bc2cc940903d20bcc71f948f08e615b407c849910322084090832e83d308cc115830500321bd419a813b14121c44429412d80e60c8c07580170b32006409680170646522436f927f067a01cc117874501d6166418f8803065e177c53a863f0e2a05040a3838f05e60bdc85e81e913db184c5c249e793ce2faa0f4cbd9177207a45e249e78c262f92401c6d10d86436c1f54745802e3c44191470d8e1a187c30b8e270a9a397a386c70d0c262f542a68bb68e1b2f642a68bb88b331bdc9268b9d0c2e37422bbc35d166d11be707861f02cf30fc0b3401780e6005c23783b900321664191446f80e611bc2e485e30de60cb2237c57707d2005a147c46f0bc5005e039942300e603ac37b8019002e1c4438a83230e1a0a3c05782f5045608cc2cc880314ea198c6d18511067a1bcc64082e9028242f4399cb770c3e3562386c073002e0c8c38889ec802f01cc8d585c90bbe1bdca44927f002d15de039849d01d611ac5469252893b10fc92943fd9e0a45cc235412d87721662075c073003204b4075823100621d12075c0730caa04b41fe80eb004e145424e944c87fb01cc32a83fd0259127e27883ec893b01cc32a812d0652523ca45822b020e214a096c0eb00e6195400c812d0abe4c6424f849d21ee045c399449d81d61cac0398655093a1a9432d86af003204b498c855f16de45c42de85c10ace13640f044b18aee16f224fc01b07861c34534449d81d61bdc03980950892195409693190abe006424e849f075a177c36785cd022e12c224fc6d714ce24d47c6849f167124d65c686171b391e7e6e7864718511c3698c80190bbe1b3c36486c31269127622d865526320064379935b269e172402e8607048e198c38643f58c5a53d43238914825b04b4039822f025a01cc32a83198bce178488786d100b63a2a096c0730caa03ac3958319025a3b54353845b0d0504b6039812d0b9644f41d680330caa3b3c075872b0dee025418c824b093a3a9436b833d065e3ce4a24945708922b9c17b8a7713ce185c6148d9d1f1a2bca096c073025a1e7ca2e85db07e91e7e0398319025a1e7c00c8a0322d11e7e2e6824b0d861b4419c431980324d6c9a7805d063200c41d183a1000a1e7a18cc5c9025903ae039831901d5214e00c8ada8633195400c833d063208cc1158853227a0ee44814319867a178418c885295b722c448c85de957f0ef49bd498f877a14144c7485380324aec097891887fb3e3c1dc934f00321662196c14f216d0c3e97b8b08822739f40f0887723fe044a099cabf0ca62c02096c655227a214c2f040eb825a1bdc039809515b603ac19694c902661b7c187432d8dbe1364277830f8df221f45d88773061e185c6e18db707fa2bca187caa317220ff45ca41338266185c18741339722137c5ca40eb867a01cc00c8ba9025e03ac48c8233063103ae8c880730caa178437b812d15b62e5c5d4822f060a44f400e8133026e4a3400c8143028200dc075832d180a502485e8b76980b4a34a248589289a4142601cb39154608fc5c64bb19c162dda5d4c073025a4aec89e801d04960cba5cbc511060a3a0a5b7d48b291e043c33e4adb825a2dbc56d498fa63200642ef86cf0b9a263a5b7c3410e5a4a94a474adb8682522c788832e94db129428849e7971a2e645cd89e7172529a600c85e70bc20f0c48c4a6581ca0c6a504c67d0b962352501c12f0cf91666115891e87fb15b42cc43258b9a045a096c6f700e6025432a935b269e522400bc05d0b921bcc00c80172632181c46d8247025a00d4331811725020ff200bc05d0b921bcc00c801d078e3a942888da3216e053c01b8cf7227e005c192816e93db172400c88d493d70d841b18abc93cf19141fc9328814f141447b8c5d130501ce0538073137b26f4307861d16de0dac5c249bd980a185c6c3836b1a712636270898d1c41268e307861d27c226662708bb6909f361c30b8b8285ef213c17b835f06ca300a11ac033003e08d24c6c617176924de0fc93fc8f771eec4c6889f163e497a3ddc60f0c3a4f843dd910b1751227e44f8bd280e724dc039498d9782185c71c493786821cb413e8936930348e42208696926f0ceca45948f12130e3c76d8141065d1eee37b860f0f75227e30b8e588d5700cc14040ab815628245cb40a78d5601cc05383410032227c21f869f13da242446b48f182da05c402692ee913f01cc0538a1106631bcc19846ab8de6029c039840b06630c1419d948b1db60cc234bc4810ab6145e28b80e70a31180e2a685531749180605693d0899b19dc30044898e56268a096c6631279029e039812d014d11be0a783e8825b0cf418286f3003231f4198813308de04b40a7814307e904b619e81d3025e0c1400c83e907da04b40a383f488df116423080ba864f29a444a41e98a9a15b436b85f90c6644544108765146229b4239912f25aa1314092915b1169043608681670c3a383470c41679762) (q (ReplayFast.packedGroup 6 0xd41d689210b9203d408284610d52196c1b7811327fe04f2082c53b003202ea07ac1eb05e203040f6810501ea252c36a865b02a60dbca63931091a3005c36f89348e73150c0788061003202b4086935b269e0f041dc8f13045650cc01a46518ac60d743284543a1d603c211bc1ef251107ae0f5836106b62fc20f5cc5b06ba2fca078c0f100c207aca34851509fa08da0f5c0f10a8607ac29d935b15f21caca61893e83d703c437b85990c3a07aa28acb1f0c3a12c65558ba50aa22a920f5c1eb1bbe155c58541eb8aaa154c57f41e183d612c2078c8d105ee03c44688947002e006449086df26b60eb4030853b28d219544db865b03c202ec39585150196279426c873918d6162a4f2c017126b1b5c37c928710ee16f449a9316936f03c400b894b269d251e00b892100c219549a7822b28d2473c12485150c0a196c0f0c0171172005c94381e10b7a31342b69316926b206c316912f188523460788061269e4d6c1e083b9068e08ac00c89028d8b0d844f5861d1539122608c921087130d941b189e70c3a306a078c0f1021908de08c8236821b005c39b861d118103c61a384a50e5a0e34468879f002e03c400c848925a609743dc8887021a0e242fe891506ba187455e438981e219dc62783888cef005c54f861d159903c625280f106ca0d7c23bcb350c3a302a078cc4f08ee018436b80190c5a21dc362845d11a2145435487190cee4fc422e872d1d662fdc07848d18e5a005c00c834709124b4c12e87b903d60e3a362c6c50f3f0d1c79946c588ee1b8c00b834709124b4c00c825d0f72221c9c5810d89b2043437891a50c0d11de25284768ca3005c5a3861d18d111de12b8563099a0d9423b80170dae19444d8823f04de31a2328c21f14d1133600b93611941122600b8a76846f23dc22e89b70912234450082370d8a1b3c2664599940615544f6456b8de242da2b1c01717fa1874599449d803211fc1df8a3d0dba04c44a34477802e4f8c6564257802e335430e8b5a80c312742cc849d0dee2b1c24e806104ae185c2b18bb106ce2d8a12bc0610c2e2bd424e8b090ad61b5c12b4061893a11dc58486510ad6158c0308bb106ce341a030c6d71612299c49a8c290e5619541bd8061068e0e4c78e82d1043e247223bc49d161215ac36b856315ea11dc30b825714562d8a12bcb390caa0d1c78e821f04ae300a23bc49d289e158c3718af5126a299c4f28b09002e1b5c6148a6f08ee2e6447f87dd07ea13641dd8bb103ae4b2a23bc47719221e7c5378dc31b561b8c270938a96130064055822f21ee53548b486d10b963a2c02d810700692c0e329864518a12c06018890295eb12745cd86171b9d2b6e32d8f7e87eb1b5c37c83f510ed2b1e04a80aa954715349c54563802e2d2c30b8c90893b127400b82b6890b08ac331418d8ac604746fa818d095a121433e47338d2e23da328c6511846191461546518c8e194c6cf45b38b662c0c2a48b1a8b67155c2a58dea893b12942b594230ca212746d6861f171d1276328849d002e1ccc2d9836f192916ce30f80170e660dbc5a5449d802e16cc30f849d14662d2c3718b9b16722e545b184e10a9a0d74a78449d8b66187c53486d7043e194424e8c0294d3005c3d545b3802e194464a86e3185a29a45518a33185a29a496d8dc50a9a16cc6844aa3802e32543718af5146a0d949c58f3925b52a26544835b06c2303a544cc1f06ba33e253bc6dd062929d60f88a89284a301a534ca691baa191c6164a698c8219346154a358aaa154c5814651802e194415b4921a69e08ac9ad80190b921bc436e84cd29861b54245892093cf0d941b18b3692974b4c3024651802e252c3288c8906e633f24a5d4230ad51b061a389028ca3005c2b58655269e1cb4115824926b60eb437b8095129642dc360871b0a861944a0d92908ca3324c5fa86470ca1252e2b585c90de213349a7935b00ba005c36e94c3111524561af835d1539194636b8c8917ea322c56385550ca2252a448c553174d1eae36e929c8d231cb4348838c8ad7005c2b54691871e079c3dc415f82b2057c1c74687946a185c713405580aa01640e2467f86c20d6c59a861f181d16f66a989150c8a307219ac3350c3e185c6c740eb81d6185c309947f17d503ae0758e6d0c8a37fa255c5510d0d0d062a7889114610b3632c8cba81d719043258dfc80e701cc70e854f1bc501ce2a6939c802f289407582cd0b32005c0398323067a49fc285822f291212ac31f83410b7a187c30b8e270f5638fc53d8dfe8b7b19ec50489e7220912ae1668073064608cc11580eb0b3200644298031123d127624e861f1672095c5cd449d9baa34241378c2c859b01cc3798305002e03ac19e82cd0e2a1c6418b925312de19fc24e85bd02b216da166c073064608cc115833d0de6005c166850b10a60cb40838690859b01cc2e485df075a1bcc191822b060a006411989b324fe508ca448a690c3e0b345c78b3915462e4c255864d06ca4d42534c07301d652242e485df075a1bcc191822b060a006411989b324fe0b346d6941b1b71279e4f3865f278128d65db8613177128265048613176e13745e14a09977213745e243418e2a0d0451a457589e22b3c2ba840892d74e4c4b583dd23561c6438a896f0b79280e5d08557154d27b62a98aa493332de45bd8a7b16f925ae8d587190e2a) (ReplayFast.packedGroup 6 0x43ca33871912920ef49c980730c3e19dc02a8019117204741158663022e1364258861f10f107a6039861f00aa07a43018bb30a9e2e820f4c017021e1b74039861f0cee015437186d70c5a21dc2378111063608ac37c8167049215aa087c061021e055e4c7850502321c6475d410f80e6187c078867700aa1b8c257405580c2015400c83bd12763e640f4810f090619f202ac0f100c2005c238830900aa0eea086d0f704b222c439f40558ac207c408881bf180e015428581572846026c542949480e703c403985fd002e03c4086807300c213341658abf0f763344653854f0a290b2e08682cb08dd01ce0398485021a03c473384770dc612848be852122161662250c47710422a8c25040eb8dba4ee2039c4850dc604340788061002e0064075853b0a8601cc36e8515279a383c2b1d2d30ad5150e08680f1095d14ee282818c895f1c34401938a861304441a393b903de3b0418383090466214c38a838e890b1b8c08680f100c21b5c24284af113e12242d98e670c5a21dc00b86f90a86097c389849c895f158c242c10d059611bc36b80eb01e2194408684af0aa218b443b86e310061be2086c10d01e217f408680f100c2005c266815709090ab637086f112de509a086cf39021a03c415680171e7201840ab83ba88e33ce41f980f107770dbc19a42ad890a0ab40788470855b018428583bb0559121600b86df00c2142c00c80eb090a04440f88561031a06fc6038055150a4e1429d9423013514ee078884f0d0e29ec450448581e21b5c07582cb07e614ec32886870df2155466342ad81e21bdc1a38e7b07e62f8208ec11d055a52fc11984848d6f2a4466d8a7c8a2b03aca11938b01e2005c36b86b70dc614546708bff18de2b6c9ca411b8556293202ac3c100aa046c1d341f5a4da0f740fa48a1975a185c6ff44af97b2185c72f42cb81e201841de81e9045608cc00c86631f320b2c00b811709d6145426c80eb2715045e1de84af1d1e172c08b40eb81e203aca118c3c8b332eb430e8df88a432f1430e8e3a89bb11e42b7852087e703c4030801708de2284a118c3d1e72055c1f9861f0b32266426e8b4f06ce2d9226ec9c116a20d9c5b343f3802e0184078846f1142055c79c94230dbe0fcc61e84dd2715055e36e86f10ad6092410583150636055c4b544dd986a137464248a188de1b1679c810c8943388c30e8bb888e31bdc1b78bfa88df03c403080170dae006457c86c5284630f445c84a10c3e1b7423786f1272a15ac32d8249005e08ac6e587ab27261c441d688cb062a0c6c23880f902b6518422485f30c5a2074434849b0d2a2cf416f8b7a88df03c4362846f0942187ca118c3d15f221e636b85f3002e21e48db911316a1128603086c5284622e40788c3d15f2005c36b801911421bc42b586dd049200bc1158dcb0f564e4c38883ad11960c6c238848701f219842f98777103a126c68d8e1d161a35b42508e14917308cc1a848a1802e03c428a8e0f0d8a508c61e8af927151b1657c80f1002e227c30f861917a62f7c52b8b5709c21b1244fcaf901e217f4371882110eb21d49c5482188ee2084270861d1c4511de23b8e5a90eb03c473346518ca2184c30f8aae909f38fc30b8bc48f9f1cbc95947bb99a2138465847a5a9662c9a39cc54515f90fce51a83f28dc30c849ca46c58dc653c233bc6412901194655986171655133600b84cd16b917f600b8cd70c3a2d722eccbc109be2f4a2a1c5430c3a2f6426f8bc48b7b187c30c88a114ad158e0788bdc8a87396c26f8e3a8a77282430b8c251c4d145637086e31979133630b8cdc88ef18745ec43f582e603940b843f39bc6155c586438989d63aaa192c3bd22d10bde0a78604827b006409e40f181e2018400c813d01e2043412bc34704f904f6118822f040a041c18d40f585fa1f3a078c0f5027a018400c8205002e03c49dc817f002e185c39b42058da20c1c18481ed916244f209ec0f101ea43ac4de4133a8be0faa07ac06101e203d4395845d027a3b5432a80270266513209ec10d01e203d403081338e56117449b81f90e3216fc493802681eb04f4078806101ea136409984a5040a07b41c486c483db12941028119189e145426c80610dae00642f987bb06de1e9423f8eab077e0eb41db81ed043e237a102c84f0c1e18745c241ed989e005c36b82570ac619dc26685d9123a213c16d8b568267006432a8a6126320c9410240f5827a018407a8a61077a1b3ca4d40f581ea03c428a86df250e04cc30b81ed07ea2eac3298b4283db2a943228ab0827b1bdc09e8017117604f417b8af901e2005c94385bd06de1cdc30b8b03194504f60f680f100c2006409e8655068e0fca09ec9a30dee263409e41ed80c207b41a38476826704cc58183f51bf911de32a801907e73c74119822b1602214a0f6caf9189e03d494341eb8e120c5a09ed3e1113d03d632883730bfa0d9423b40f181e201842a19469021903c6078806107e604f49a7806126b60ee407880f50032376c4ce867c82a7054c64f85531955054e2a7854d193104f62a1810c81eb03c407a83f300c1044e18a831d0236238a02fc05f0635041602f88e3062d03d62a180171172005c078854300c2006439c810d0a764d6c9a78921075a0f041dc94c304561b7c01a899d0df221d488a88d1002e07ac9a7801926b60ee411583c111c6))) (q (ReplayFast.packedGroup 6 0x2ebc0468b44822b33cc6cb8cf30d41041e083811500690e7e1cf8c828daf4f9c72b46c5a40651f2318c4d90c611a8616e8c208d2f08ec69445498d2e2c742a48b048d2f155c2a58dec82430bac32b8037045e0bbc0908ca50bcd1a1e02a81868cff093490c94d88ca332cc3288cbe8cef08ac0f6465189b6334a0b3c16717b62f1c26d8bba83db24640f6462585ba304a30ccb25161e136c589451f87ca0fac21d851e8c272cbc2a88e608b6716cc574835f19f5180e9ab849a8bfb0b4498145f1965a155c70045d98db21ffa2decc451bca023458745b386c60d6c57044ed889a13b22ccc44d0c6114ee2a98d188a3b147445b44d389a63084269853a8afb155c046926a8a2f53049cb85168aef4ddc42a456f8ade0dcc1b78ce88adf317c1b58c748a3f032423542e985d2147c73545558c4a0dcc98b8cec8a770d8c561451f8c92193c7034519a9e60ad2266c4cd1c2e152c587450799d60dac1b78c6086270c4c49744e98a0e12b438b86fe88af14e422b8719260a4d3420444d386ca0d8457442e98c9619246fd422d8aa2379a087ca0b145229cc26d8a42806f0d1c01b810f009e01d40be8518821f147c01bc03724fe0ba201bc2e9068e043c01b822f285500de01b917909d1046e0898227045a0412087c2e903de0d1c1c5801505d20d1c269810f003e0444a15816902362a3a269c2e927721b1c1a38f4309d10ba679c834703a60ba21c9ca5f104e2b82174c2e9291200da174c03722f20ba4a0983470a760e4c174803709d217243d58059062208ac1178f350a410e4e174834707260c742698347072614ee36e831687270ba42aa83470726134e90c94090a750e4e1a38037062a1b4c363873b1e3a1c5426983928aab0d1c01b8107022a29dc1888555002a08bc27445558de2257c9cd852089a705640a084d285d300dc8bc872d006e155437a82e88aab15bc3968347071e129401b85770afa15522bbc577062e1b4c3638cae8aef05040ac84d48adf1e7c1a382eb002a1a422aac565127e13a22a1ce8b045e1b44a6a431ba8ba0c6a29dcb9f1732184c5ce4521983228ec01a451581aa482201bc03702220d1c28a8037063a103c0f7838a8a2b00dc4a28515006e28cc5364515806e0d1c0f788d2896337646d0844d1b8d00de2528036880b4db4002406380c61da20fbc5f10bda43a20f5c34929f23d0a01bc4b1068e00dc28f83470e5a145201bc4b1006e0d1c18a948b0da2512c36392250dba02aa01bc4b1006e0d1c39683170d8e489494481e703f214442904037868e12c439681070a76079c0fb81f902b2050456b8da3006e0e3478c832f03d653ac3dc85430aaa02ac32a893f0cfa3a943d38565080a115a2aac4b1068e0cbca75872d071a07ac35089430fae21bc2b284571d4a13a22a1c72d068e0e3419794eb04ba1ee229dc347110a12c2290d1910a410afe05782f5057d12c60af84b11baa2e6c30f8dd68a43516c0b744dd86be1372258c0550961147e18e804d02aa01d428cc0c7187514560be8f64802700ec01c80128a0b38f42b78e4c89e72ebc1fc8bd089633ce425844cd8aaa151c58e44b1868e057c6d185111bb236ec6e3865f0ada441488184afa87e11142c444a18be243a224ece691ce6186c5f6448599c60dcc6a3415f8e520d1c8a18f430d8e057c18b448388e61c2c4b444778a9e15242ab8b14874712041d183a10a3111c62a5854915f911be27091188573021404082b883d72b740f54231845e08c21fdc1d50b7d0fce2a78d0c877708bc7ce8ecd062a0ee41e088e2874712047089238822f08bc1de8116866b1c142ac921e84b329ac68a88c284633e7432c85e10da24ebc47642019f3a0964118411f8e722bea08bcf6b022e0804368811e83c315640f040ab8156373207ec4f301f906367c9818c814f3a14053430f8ac20fea184c3a317010b2e018899c855b01ec69f425b8dae333a0a2c6ed028909162ab824483fb0114a3a41e98c8a20ca0c4c5490a3d055e215885c823b154c4d841179f3a1cfa087c1890225043618784e109be2c1a078c697081202e4384898080ab043c086805500e70d1c05b406184b643ea02ac10d021e01540788061022e0c24039411780c2043c08680550c3e0c2448a8aa106ca2cd2086c10f00aa03c403081170cb20064a11822f066a179c1b183c1021a194208bc05501e22a2430f867f0aee2d82087c0f10dee2f8400b810f022e0474075810f022e187402a80f10dee2fec1ad8b72823b187402a80f10f4a0d7c5b94117821e03c402a80171a760d6c1af8d8901d62c9a087c61f0c3201540788017021e03ac5c1835b16d9043e30f861915a60d7c5b6407380e62b7c1ae8ac080e70d7c1b28c0e80ab005c03986130c3e01545ac801700aa0474030811701e201cc30f810f0cee0fcc1568b4f169a29ec5a8411d822e018403986130c3e043c33b8055002e1b5c5a78b5516b22d6c2a6942307e617d459986dd06120a4c5a38b4903fa4f3208bc10f02ae0182087c05500e6187c30c801716ad015602a81170dc601cc30f861901e2399c087811d2715043e087805503d2045c039861f0c3217620f4c0f100c2005c37b825f0e2612745f0411d97a6153c5d3410f80aa01cc07881170b7a043a08bc0550d89043e02a8073021e187c30c80f11122295a087c0550dc621d202ac1e900c2) (q (ReplayFast.packedGroup 6 0x234c870839b08264ea43e083ff0982421c28989d720e1234e06690e31186459c8f190c29187106446148cb82960334871842d10da2044227841308324384461d0df074248c20a5d0e90296435c0638fd7019642e406690e3118619ac11c886d1021230e7eb8079019a438c44088bb8e8e527a0a5c079019a438c161868f0296255c40890b90c93496c062864886f3439c06690e3018202fc86b90b91176438403f837921d20b0c65b4379a1ce438403f80bf2172030486b80cd21c6232c86982bd06f2230c4ab48cba1c2030405e88cb11a20a9469248d19fae44048d490c291970334871842d0e8e1d448f08731270e1154461c5e90d0a23d245dc0c121ae0334871842d11c202f47eb80cd21c622dc06090d7015e0af4869840900660a0a45bc811101a496c440800100d1228606688e121c5227e7eb803921ae0334871842d0826024c8448285051621e48804877a0ce20561fa90e08f4b054483840cf9e42057483340cd819e030c06490d7207a3f5c066813384ca01aa066c7a5019221dc09980cc87eb065c0cd908701ce4802066c0cf0192502406790d7018640f40648fd70e92491c43b87a524b6033485c83f5102a434c54589731042065c0cd8f37210d2056057924f28be49dc4c190df102a196481748919e82459c14288838516430c43ccd2521a521de8708747018640f403c80cf21ae10c449548758b22439a384c709210d1e963a686730e8e47d406690b9018640f406790d70f4a10c441090e10b4a21d425a84cb20e24d047ad908690eb169415990870702220a3d2c74700f224aa324d49f1fad14ee29a89d68493372c12443f38db219242fc4191901a1e542ca81df05c248ea0a9c1910a762be493f83f302a5064602a8191128a2be22fec3491ebd0fce1b383f28a773ae43d28d6087e70fcc29d8d1087e715341f945f18dd61bea2ccc22f29a90e1696e919e869b075c1b187830eee0e142fe92c68633192c2cc41ad9a8606b41b58d90856f08bc18c42019d321c6a090c037040204820d6cd43035a0dcc66f41ada4fe522c0d6822f17c206b40fcc33b04f906b6a45821f291e03e45f4833b0be238046a18b2d06be314c04f808d1d861894738872d011a194c3308c130eee0b448c981ac834f069c0d581d5011a0e44629417d869a4dc20b0c72b02c205f48c78187806e0ada0bec05502c200dc4a9416187da01542dc815502fa05848c8831703f21b1c8c5818682fb05f40aa8161063921b692d949e8ed312e43b447e98ada2784518476993ea1fdc33c84e68e1b067406b807b08720b0c90b8789142a060237ec07d10d9186634584508a6f1e5c8f38799241a03649a08181096a14be28985808a43146c41d44e9805a1b74290431b82320c6c274448f8696458a22bc34b13e5103627d8768878700dc6ac836b1a110ea6375922486130c1437985c927ba0cfc17988891eda1bf4115823319ee1c544d985df06124ec21d1c03714890c6e369918085e3312416d8bce825b195496f840d0caa4b7c42e812d24621aa2009c01300d104b632a92df05e21c14096852f08121c6c396822f28910bc632a80872896179c17883c30e190bc642e865528964174352872d25be10242e686d10bce04b429b886f1eb60c6c05785e70782309c65287e9289104b6178812c821b043430c42f18caa4b7c36793970752115a096c12d0caa4b7c918412d8caa4b7c89e885d010e1a9420487170e5a02bc22083a30a723b3c247812d05e121be42e86550e561a94221905d227a1ca483d485d8caa1ff6982945f18a9102e89e85cb260a0fa21e8c07f086248ba1d9c64f075e474c10f840b1422283c4f484490cb6099c04493d91d261092193cf290ffa3afa0bcc4730a9a15b426d8a31064e4a5444a881b1436011c0bc83d10765216636d933e90ab08845af42b1a98a0ac42d4418b806e062c5bb484f885220ce208844e8c5347d48f084c1086e18a47164827815a2b72410c43721cd0c4e1898a96900f464402c822b0bca2352147c321051d1ce639c8da090072e2c1b58b748e732bdc617858b85b6304a114c2290b163e62186c30d1161198e22085868bcb172c37a88db0e7200d2186c24b061908a632c85cd045217922c5c6cf255a198a186c6f50619117e8e794490b15091e2b5824707ca4be422f88b08fff171c6c647d78ace2162374c27d1db50cbe952832e88ef2ad41af8b7488e3344c97f430d861a50ea116c6d90c9208b2193c327146108b637486650ada4c6a08fc477023e11c411647bb8e0a2bb2053c705014d1ee605c86828f4b154c6b3473382f626122bfc785100d15d61b98b728ab70b443d244818e661fa2185c3af0935029e240830b014d1516110829a826b04d42bf411f88ee047a1d1c55b0745140e18286dc88e3151423841e18e5e0782259cdf10a0512ae37384aa84db192c13640eba4fe03aa23cc4870ae907ee18881fa831b0634259418988f206223d2c347147d1e7e1758c9a8aff15fc933473982760cca399c0530e7103c639988f713060e840784769826e05b215dc65905751cfe2ab842282e7075c6a5416f82e605bc0e4813e8e730a0c28c405f8da2172c2e6805e8e531cac139470d9ed62462385c5590a711be605693be822b045460a421d923208744d94217842e092a1d4c71707511b8e0aa83ec8dbf02b49c446a1956a) (ReplayFast.packedGroup 6 0x16485c8007015a02f481e80a9008503a6883903d01820e0486b40cf832e009486f80cd21c6033c7eb887f070640f2067c1970087009486f80592172033487180c7017a435c81e88470eb219cc3fd402580b242e406690e3004a3f5c06380bd21ae40f402190e507c210ac06780e902ba419c0de804103c6023c20b875281d3016485c80251fae02f481e804321ca033c1f080070da21b1c3038af320fa07da067c007015a033a021c0251fae02f481e800700b242e40568043019f065c054c19b15ba421a021c0251fae02f481e80592172033487188410f3a1cc40548043074243842098156815303348718059217216540128fd7017a40f406390d706f22b92021c0bd207a001c36386d301523d3c02180412186419c07489c4804b016403280ef004a05c2033c1a10349009602c90b900ca001c06690e30856009406090d70516496c54590d30432033c03f807b21c2421c079806685170194003806911a200ec17140cf80ca016485c80250182435c06690e30856033c1c0892b0f2a0ffc0ef40ef800e033c05680ef060a04fa02cc05921be02a4057889d21ae02b4439903d018a3f5c06690e30516104c9c790e0841f0a14148820e8517527c3a49247000e3d048b38285041f0a2c86190d3041e0a0202cc0a9015e227486b80ad10e640f40628fd7000e1b1c36980cd21c63d3c20c86df210e21fc7a0819d050a0a4483390c301d201644ba8835072a174c89b46df815a02bc439903d019a438c20c80a9113a435c0628fd71e82078e142828b03c517de7eb932b0e8e478450f457f838e144c29a913b21c1033e06690e30856033a0f1d28521a5033e05780a9019e40f40f190b9018a227486b82c10afd176e3e290e08aff3f5c03c879111750b8e188906683c712d40f18fd7018e435c16082e321ca132c315907085c7078c7eb80c721ae0e0416080cf207a0334871859500f247520f1c0cf207a01e425a80cd21c600e43d890e50b2a052c03487470e9a47d43c8867306da08240ed812b210e065c0c8cae720e1033e06690e3017a030405f8fd721ae42e41c087b121ca0b8c067814b8b2a17dc03440cf800224ac0c84007800e3f5c067903d017e42e406690e30182435ca04869303c652f2067c183015202bc0a580cf2172227486b80071fae0de47a041838306052a067c0071fae00e406790e502960334871859500d21d243a68751248e19cc3988209210e15fc86f85db08261b7a2edc0cd21c602b47908091089e419c21488148aff001c7eb80cf21ca00e403487510e621d2492380cd21c616540a580ad0832211c4278f2110ed06961fa90668267438428984290afe44ea003c0bd207a01e406290b9018e435c06790e502960334871813321be001c20990e1074252b43e28513210e066c0d289f10302419c0eec0d9098d069621585950f161e2404b8731242e1e5445782d903b9001e06690e30856031485c80bd207a033c872814b02ae204440792271db2491c7909067034a001c1e984c9897a131e0a19070834b02f481e80c521723c8483380ad012206940cb83c98336144c1d2c71d210d04ce06290b9017a40f406690e30832055c40892270fd651e4a3790710286419a067c6a9207a04cc1d290df019a438c2158419018a42e406390d700f224ac3a980ce874b04cc06390d70d5240f406690e3029602bc02883e1074a104c87083a10f8a0f1c84384a720ce1c3446190e8874b04cc06390d70d5240f406690e308560e9486191670eba1cc43498450874b04cc354903d02963d3c1d280c521720334871842b0c021634227880f248e033a1d2c3e100a2132426383a50daa176c1e441338d5240f406690e30856052c05780a91fae009485c889d21ae04cc0a586a9207a060e06690e30826438420c938f21bd009681e8fd700720334871842b09b221b43d887570f0e1e644008811293e1d1c01290df0306113c10484130f83421c36fd4af21c1060e03c80cd21c610ac2c686df0a26069420990e10a6a421c0cd81d903060da43c841a5815a3c840488a2310ed0096a4f87490ce21d1c8f080390856106443f8959143e3c8422880250346069432680228d5302f40608fd721ae52f405e80bf2172030486b874f0f8e1aa4a0487be8f6312d4265869d20e11ebe25a93a88d53030486b80cd0d26438a20bc38112560e2c4cb4383817a3f5c01f8397075a02fc85c80c121ae0334871842b015e02b40548f4d07d25024606869307861ec43a886a911ae1cc432d8b77111a23841c1841706811866217861887ff16343004133819a438c09986931d41052e0a580ad015e033487190e70b2642e4439903d07fe438445080ad015e03348718593217221cc81e80cb21ae0de405680af019a438c2c990b910e640f40628fd70196435c3d787c10ead0ffe06690e30b2642e406590d7015a02bc439903d018a3f5c216839b08260de46de87570ea6489c3c293a90ad20ffa1bcc2850522220a0a5d0e706f240f40a590b9018a032c43cc879113e438243cc0c51fae00e406590d7019a438c21688cb089e42244079101248e1ebc142828b10f1232e06690e3015e228620c910d21bd1f0692d8132857b0504838414b80f20334871842d0296255c917886d1fae031c34990d68297052c06690e3085a232c7eb80c721ae0af486988a11022203c9138ed9248e))))) (q (q (q (ReplayFast.packedGroup 6 0x19e0cb81b300ce40f20acd0e30266439c216803d21ca163c0a090710976056484381c70a2615c40aa883d04323f5a0acc13321ce00f4872814120e22bbc8ac874d2656055e0aa8fd6826704cc85c8155007a04cc85c814120e2438c7eb932b0e8e47d43c2857f210e4d0425a820e82670eb401e80cd026641c40a183e68267438c01e90e50b2a055c06e8159210e039c0e78f370266063a0acc15702b2438c01e90e50b2a08240d2d03d02e7001c4334159a1c600f48728799244e51e20abd0e3007a43940cb88410f2e491c423903d036614dc843403d82b242e40a3907102ba3f5c87180cd09f204640a98f4d08561a7426084bf21ce055c02d8173210e01ec0dd87570f0e48bc16090d7007a40f401c819b0f66024420d910729623b941b09124807b05747eb814720e2438c06684f90d3a1304873815700b605cc843807b01b20eb425f84c30a1e136408c8f4d034a01bc3a391e123ea4b6414590c3007a0b8c87083a1004252b42988c370d590b8e0a9839b040e25342f582ff0b0a15046188bba8517044495a41bb9fae496ca4f806f207a50240d2c23d0c4d05ce7eb82b3039e43840b9925b293e01bc81e94090c4e06cc95a4173803210ac003881107a202ec22290e90c321bf4161841321a6435c77c903c82af05741f480cc81d3164c31491da81bb001c20c88672079033606681a501ba05cc0ab90df000e219c81e841901d2438a0b9c0dd006e366c0b98aea81bb03340ae8fd701ba055c86f81970516438c0dd887f207906ee0cb81d5000e3d3c0d981bb210e0b8c03d83c302ba001c7eb803f2656441c3a3874d06f619cc0ed844b0f220b4e16c82f921ad0a2e0ea80dd000e3d3c169828b03761194171c5831dad0a2e0ab90df019a05747eb803f032e0a2a169c15721be03340ae8fd7007e065c0d9828ba07a03a404887570433496c99540e9800e10549e5894321c10376066815721be0464288815902ba42e47eb80dd0d0a00fc25a800700d21d1c3a891e10e6203a48718fdb1042215a074c7b10472439a06ec15721be033408c815d1fae00fc0a390710a2212d426c815301f201a43a3874923ea19c409581270022037439d85d3076a1264232876521c621f488984b0819b046406690e51b4600dc1768d4d06de2b22066c15721be001c06680e90432438c6d8820f8b02144c7eb932b0e8e1e1489d90e1088250649bb858881d303340ab90df000e12d479d87252272438c07485f6819b1bdc00390e7041e3cec3768725019a36c47eb40cda1ce4394066858f08ca438a066d0e521ce12d40ab90df007e0a2c85c84e7028220948388ab723ea0332145c5911dd201a2107c6f721ca0a2c10790b88517050483884bb0745083e0ab90df0b221da20abc157041e439414590e709720e8a145c20f0232055c8728da30432438c1d184c9097a41c40a081d1217215dc2c485950dde110422289db0dfe4384874872507360f0c332866b1905086621e916f28320744478420f82ba3f5c08c8157028e41c428883c5041e438c34e84c121ce08641e1868b121a43a210cc655266a1c94222894128ad083e0038fdb21ce078e26083a282af046400384b502ae05747eb945d078a0e8487084fb028e41c434e90e308ca025443380af207906960ac90b882af12d487281571fae0464003945d0742438405793a9207a1fdc40b8ca50ce642e40cb947321ce21040c1cfdb21c5055e02d800700e903ce8f693a881df00ac0b840e9800e36c2067c1431fad03369a081c7210d032e0a090b8818b527c3a687510ce61cc406284b9097a439c8388141217216541048157210e104c2ed40c5a16602bc8ac867921c2138c2ca858f2172439c3e2908702824d0483840c1a682421a05ec4bd015f4904a4f40a982aa42e204fc44306a5024e1428092811f1af4048406b829a41c202cc42f085a43a447e90e68087106438f40258826113a003c0070d5240f2003c02521ce001c85c80cd21c6164c2168183089e204c33981db00b2419c00390b9008602b40cb819b0749016606690e3004a439c00390b90b2610b402081a100ce437c02c93e50121016602180cd21c602bc209806a800f001c05780ad10e6032c81e90d7041e01643ab80ad015e21cc81e80c51fae010c06690e312b236f486f806ba0f6438202cc0ad015e21cc324903c8087001c289804300b2421c035903d033a419c0cd90b90196031401286d30a721c5c38592390d8e0504188815922024394a4b86ff02cd01ae01280070da6144c02c85390e32421c0218197017e42e40cc9067013e0c44183848080b3001c0218197104d010e06690e3004a439c2168043207a016485c80c501963f5c86b80a90b1e43940a6907100d652c405e908680d700e403c87870f12496c3ac921700d60b4c04740bd8196435c0628fd703c61eca054c0592172032c0628043207a009443c90e680cf10649f2884680b3009487380cd21c6164c0ed802521ce0334871879d0e6208e43908685151a43a2021c0cd21c60094873842d018202fc86b90b90b260e2c1c082c1299a1e5420b88810b7e26ba012c0cd21c6016485c802521be010c7eb932b007e1d249238067108e03a2033c067207a00941c190de80cf009486f80cd00b2010c7eb932b0e8e1e1406790b9000e438c056819b00ce421c87080f3031e144c89d4043819e) (q (ReplayFast.packedGroup 6 0x3f5a036c58d03b61e64339925b00da486c861406da84a3d3c46282a50562435c86988211459016e019903d036e42e40d9908700f6065c001858d21c6076c3cc879d24b61cc4215882300b63f5c037921b08aa0b5c861823d21ad016e871842b006640f40db90b9000616340cb815d00da4392019c0332172016c7eb8003032e163401cc849293d00ce02d803321be065c00181af210e0af401c85ab0b6a439c8728aef0ef2479ca5885130a36101c87040399fae163401c90e2815347d404b879125b20dc475b4039807221eca4f84130e8e1d4487080970e6252c4289907b0bfe109c874868b08a9016e054805b21c6000c0ae90e5032e1634215806d898e01960ed84bd004a1e5202dc03321be001c0ae83df028605540774033800600cc872815d032e16347eb887f21c616d485c804583b608643cc4033806641c402280cf009b421c001858d293e1d34339820901950116019907101ca065c0e681af2172011420a90e102863f5c51c8d4f21cd0116022887b019d00f633981da806712f401e87f7006500f60cb80030b1a4564339934103b6421c0d790b880670e5c1eb83d3275217a421c90e111b243a2001c111000e219c001805b087600f486f811902a603e47a6903d00ca3f5c0ae814321ca41c425e8155217200cc86185d7009a45a43f780551bf62f8c71e8e5d1652107486694d103ae066c0d186330d3e3e246c5876103ee069a026c43b000e11aa019c0070006016c21d846b000601947eb815d21ca04640a19071097a00f486f839700b61a143f7803302ce13547ad908726821dfc3c087c725e60a24874869f21ae1efc0544033800601947eb815d21ca050c83884bd02aa42e402690d70d461a7c01982f703ee439c26a88aa809b01947eb814320e2055485c903d000605748728079007a437c02680330d3643a4161859c809b12f487388210c521644315879505aa077a019c0651fae000c066804d00b63d3c0438251260a14ac019803108a607b411a4065a07a527c3a391e100ca000c02d843b000e01b4a04846b007a437c001869f116a43a2036c065207a000c02d843b007a437c066811901f2001c7a6806d0182174c2ea80e91e820a1411a930481d310ec22483af08d62ecc553808d167a09f45bd863107d5030603290df087611240a98007018210742358685081605dc5568bd3176a1384422846f034639d2060c397226d01b681e80072186175c23580550d0a05da02dc05b00da051c872406d80b6050c01e84d907d6033202dd07121c201b402d90e480db00f486f815d1fae10c403680af27520b9481e87f72812189c8ac80c1256901b6001843102ba3f5c03f803d21be12d426090e7087a01b40cb803f283242e201fc43d007e0064003910726561d1c04b879101760da40e78eb7210d01b6001843d086200f486f815d1fae00fc03f800700da1d1c8f0820703ee24ac86b869f08d5016e83884bd20e2438401e90df00b64ea43f987f7248e45649a0908701d2065c0d9903d008a475a074d3a90fee45649a09087007a437c0aa90b901d21054438903c81d34ea43fb8679150e144c02a871d09ce073c43a405b89b241c4870803d21be3f5c01f805b00da1d1c8fa9341210e2b140b8406d9fae01b4a4f94090c4e4ad481e405b807a437c01f819703fa40f40d99087137201a201ec003019a046402d83dd07be43947eb803d20e212f407490e1015e4ea481e87f713964564060c1b3018103a600380e8807b000c02d8119000e00f4074c3a1087611ac42e83cc807b0334001814121720f7c7eb83dd21ca438407481cd01e6065c0d9803d207a439c057810d887a45d2079c1cd139640f405784b5097245bc87340e9a1c204640668003028242e41ef8fd707ba439484380e9139640f4057819b096a12e408690e7092e15da074c007019a000c00c8141217243841ee90e5032e00f4873843d03a202ea01ec4b901e651ca001c03d21ca033487180030b2a1b8c85c4003a1c6000c0a09071085600f487284bd01d1049e209903c81d300f487290e322be00943a380e900d23f5a074c155000700f487290e32172000c0a19071097a10ac0128795101a077c45788e106f61a14033d24b21ad00968f091f507a600440934003a1c642e400190e700ce437c01e8fd7022205cc81e949f01d205c43a881d10e620fd48708429004903a6a4f87490e9a491c3398ee504121f02001c03d21ca438c0998197000641c40a18fd701d242e4a39884b0f32496ca4f921b207a430c11e940881d30af4001c133032e438c216803d21ca163c25d80e91fae052c8fa8159024e42e400187c881d304cc0cb90e301d202a2099d0e3085a00f4872858f026642e40a0907102b2055c0a5c4bb0295056625d91f510722bbc2b890870a26071a0a5c42d0b1e1d1c406882500de115430f84e68267438c01e813321ca41c425d858f0ace13543148bbf104a139c406861f047104ce871803d21ca163c03390df000e050c7eb812b04721a14652903d00f200e4a4f814b0e8e0dec16988808257204440988b724b619cca4f806f2436077c81e82d521864ad486b4067807a4394871813321ce163c21681592172019c83881431fae4cac51c812b0ea1019e216858f0976019c84380d915de20ac3c0812b832e1cc406e844e80cf019c06e844f1022254490683770255) (ReplayFast.packedGroup 6 0x4b455c40efa1c610ac872868521ce163c3e684551fae2034314814920e100f62ca88af007a204a074c68521c6000c8338041085603a486f8419011d03a6074800707c200aa074c68521c6000c83380411fae21fc86f949f10f61d1c3a884130e62438406c842b08aa163407490e7056652b48438513019d03a611c862900d642e2073cfd72186435c8808e9e81bb001c65280870742046c78940d9874212d4043800701b20f841ee8fd721c6527c215874723c20f4c1ec801103ee037422190710996439c01c83532171036606c90e30876039602987e5217103660728fd709de0362072c42b0006419c02083a1096a01a43a391e107a6004406e90710996439c01c80e5217100e600190670342164c01c40e5896a0e840019067008201a4215874723c20f4c008806b01bb42cc8ac93411c5a421c3e290e681b30e8402883c6819f000c833819d01ae1d1c04b818080b341c402c81d5019741c4001816d28da2762060c0071fb6276202cc00320ce03540d080411052507a029c43b000e3d3c02980c11fae0f8ca36846908ce439c02c903d0096026c91088708183014c001906701961d1c3a691e10ce603040cb81a1207a503429a90e7019b18a40c840c18876001c06790df019a11ac45a90e90d3e0302067c43b000e0f7423380cd8b1a076a065c0030e7a419a029c1d50006419c0298fd7007635040ea80531fae000c833803b210e066426c843b08920fc400381db0b1a119c1ee80692572437c3a3925b1ac647848fa80c52682215c83881d11041014e843843b0006001c1f1946d08ce439c2d68053207a012c0df809880cf000c833819901ae4394033881f1fae01b486f40c5800e10ec00190670f0e0d3c45688f881831fec86b406d874201441ef91f880cf000c833884121c61f0c86f84070a264ae2032c513080d016e0ea800309b205b202cc43b0b1a001c02c89d1217101660019067000e06840ed8799128648340e690710982507a029c00320ce010403c84370b1a035c0ce805321ca16d485c820915ca208c3cb828523ce06041a7851304d21f5435590d280a7000c83380d7086e12e441d8513080e437c026c9f5276a207a024c4b909821e9487240458006419c0e581cf2172421c0cc81da80674cac8d3884e8007014c872805921be00cc0038867207a000c8708415008a41c40a18fd703fa527c057874709721e140a090e7144642e40e883c8808b000c8708431000e00cc433903d00b2437c20a805321ca12f442b8a870fee144c8ac934118fe421a001c0070066219c81e804521c6014c87280030b1a013483884bd009220842d590b900b6537c843405b949e0822026c05321ca016486f803302863f5ca4f874723c227d4873947100990126019805321ca016486f80030b1a12f442b87f722b21afc9a0908701ce3cdc87385710a26064a022c05321ca016486f80330006163421580dd008a113c7eb80491021016602990e50006163402c855900b6438420380210bfe438c87385b9104243a425c81c70282421c838818501b200944d3880d0cce115202dc00300a643942c684310736016c7eb814320e2055425e90b907a61fdc8d691590ce622cc1b681de80b710c4019800700b2329481e805321ca000ca4f80af0ea212e439890e700b61684871405980a6439401980030b1a016487189cb207a019c87080651fae527c057874d097212f433990e720e216ac0e890b904121c22032c06721c210c4019805921c6272c81e805321ca000c2c683df0286055483890b9097a01941d1819b159e13542bd83a480cf0164a2f90e280b3014c8728033000e10ac02c8811101a496c433903d293e3f5c0a19071097a009202cc05900da014c224806707da5172033c05321ca10ac22480030b1a050c0aa90710f9e42e42e084bd0f5a22bc39580250f2a077c16c806680db10ac1d090e100da204402dc0030b1a016c093844e80db014c8728033244e496c9d484c91fae527c0d24059885600cc001858d000e01b401883a121c2329481e841300b2113c7eb88110182489c3d7406d892601b40608fd700a6439402d80c520790306249805321ca10ac22480030b1a13241d184e3104a1e6c8f0881111c24ea41ec90d721c207dc40485ff02aa501a036c49300a6439422480030b1a12d4271882523c24ea4870806d0ae64542036d2f50b710166a4f87510e621d343398749248e00cc001858d089e10b421490e721c23cdc0438891210e435c10480592171016e003803310cd014e0ae8fd700a6016c871842b008a437c253804521be00cc001858d000e3294a2e903d0742527c870875108260e7202dc05300061694873814709ea078c83840538a16000a022c0330006163406e932b234e113a019c0030b1a065c019903d036e42e402d90df03b61e6492d932b1fae01140ae90e4808b000c019903d00b6437c02290e3036e42e42c6819703b61e6492d932b1fae012691384c9143d011602d90df006640f40db90b90006065c2c68049008a3f5a024c05b21be0e5c0ae90e5006640f40db90b90366421c03d8053032e000c0038f4f013601b415782ab1df216a486190d321ce012410189f50fe6077429f406d850a16347a781db0f32489c3c989f521ce0ac42d490c30552012486990cd0406089202dc033207a06dc85c81970006016c036806fa346))) (q (ReplayFast.packedGroup 6 0xc833800721be013421e83e31fae006405d81cf03a2421c8388199007d014e297913a809b437c00990e121c610440269087039e014c4468811101e489c76c87a3227607dc28993c280a70064003868b15aa43a2026c01321c2438c0019067008e0e6c218807f01ae0664008903d00a6244402690d7218625743f3888f0a7a434c0ff82a10501014e0cc80d7008e4d8a026c01321c21044003888d12221a1486b82ab05e9004e009903d009a42e400190670342014c008403d82a23f5a009c04d2172004c86f805b21c600f421384410886439c03390e90b26076c0cb88711fae2ef409588cc807b016c871801321be00f4001906700d6019425a84cb20e210ac42b808fa2b6507a032c06b009a00f4001808f1fae21c4048859f00ca06fa048c08f1fae21c4035804d00060acc0df855d249d023e035804d2172000c833808f0b1a0acc3da9086811f004c86f932b0e9a19cc0358087000e011405d406b809a42e402d90e30026437c001906721ce164c03381db032e066443890871fae4cac066874680cf004c86f879924b64cac7eb922721ce012450f405b809a42e4029c0530079013601e806b007a016c00990df009a3f5c995874723ea001c716809080b7000c83380d500d501360b1803c808738b4260878125e6215a009c03d0006419c06e903d01b2010c00881a1033a42e484381631fae004c3a3814d20e218a409190e6808700f421d83dd01c900f602d903d007a012c003809900ce439c872800320ce010c84380d700b640f40cb804d01ba437a01ec067007a439a033c067003e4e5a033c06721be110400190670086421c06b805b207a43940038099032e207c3b680971262493a036c1491fad019e02d80dd2079010e02190e70a6a073c033819723a1019e03690e321ca010c87384410a6a41ec86f800320ce019c83880d5103e1db48f0947880cf010c29d90e6808701b4871805b207a43941f8858f013e023c0d890b900ce076c3ca879d0e6208e40218408811f016c81e83f110e2023a04fc05b207a0fc4549808e80db016c81e8007087601b40cb809e80db001c02d903d087601b404fc0990127007c204406d80b640f403290e7087643940d890b90812019e2c8800320ce0e8486f849509721f6a032c535039e1f14018919c80b7439400190670112010403290b90342024c00890e700b6421c29a840721be12540339071238e16347ad4067a8e2301c7ad405b80ca42e404990e70006419c0d0801121ca035c02d81d1018a1dc440f806721be1e5c20391e712610196872800320ce01b47eb949f013e421c0ce87c3019e004403290de813f01b47eb90e5293e1d3433c87490ce21d1c8f083f1011e439c00190670a6a027c203826b21be12d424a839724c213943078c78813f0fc4036808f21ce14d4872844121c600440cb947122ae039c838406d800603a486f806d013d03a6872814920e2000c8338495008212f428a409fa1ca000c83390e30022065c0ce9087029241c407380e921ce163c04f40e98a6a11048ab40e78006419c2c6809f21ce14d479b803122a1027e25e80d5085618a44d3880d104a188422a409387e2023c001906721ca06842c8801103b601b43cc90df244e27d2047c03d21c1010e8f090e1088643a425c866519e900f6872803d21c6163c7eb800320ce00ec034874d0cf2015425c84e6807b000c8338fd7007601a43a391e128be43944fa90de807347844fa4021a48201a2008c0211fae0044047805d0006419c02180d7210e020c06a907101a6438c020800710f6527c209925b21c20e8447387c5041a439c869842d007242e404f86fd21d10086008808f00ba000c833804301aa41c406b9087039a00848718041000e01d40a483e1217243942ca803d0d161a4c87490d71012438404982f4807b438c0088007011e0174021800320ce0354838807507c243940a4803d2171023e01080072186023c142829105ea435a047d0e30006419c0208011011e014402180d520e2001c03a814907c242e4872859515c9023e010808f0f663f5a021c00320ce01040218fd725d2527a047c285000e0bd40734043a1c6004402190e5011e000c833804101d204043b68775012e1cd407790e70972163c27140ef8742000c83387c5295a421c289907481d3004402190e5011e0e8407484b9272e439a074d0e30042010c04780110742014424983c701d2000c04480ef0d161a4c87490d70bfe2024925813503c2079c8558b1081df438c215800320ce01049b540e9a1ca001c2ca858f2172024616290e6811f010c871800320ce0104870841301221d5c3b881010006419c02090e321ca438420980910eba1cc4214844f09b63272021c0431fae000c833804101124ba400940438022438c001906700a20f840b190b902a241c402190e1074203a406c808e81d301048f591c6811f0084871858d0b26439c1599087011e11341e1408f8006419c02080fb0121010e020841323760242008d0e321be211c3ab877110fe3f5c00190670082004487280ff0006419c06a87a48023211c3ab8771092a207c00880428043438c0019067008203a4872802121be125442380430eae00440cf402181d2439434290e30006419c02080890856023c20990e1074200f485c80ef00421f1467f94ad210e12b428980f31fae033c00940f38742) (q (ReplayFast.packedGroup 6 0x104c84394ab1445010601590e50972439c01280112172001c00990e1086216342d590e300da00ce00890b9002643840019067007600cc03490df0ea21cc42278413007f25f481e402b802242e40a68006804b004485c8007029a009425a8003007e006c015816e807f12d400890b9000e0724015813f005e00a401881048057000c8c84025802242e40a48007802242e48388007004a12f40b190e4804b004c87090712752000c0479066800f004c870800320ce3f5c01d80211fae001c83884b5098212f487390e5002242e42d381cb0006419c01d801321c20e6c218802521c601a43a3875123c21e143988207144610040158450807b45bc8714039802242e40e5801321c210c499587470ea22ef43c2873112c644ec451802b8cba144c9e190e8804b004414390b8800f000c833907101aa004c8708431002242e400390e30056437c20a903d004a3f5c02190e7039616ac0868047170e215a012c00320ce035400990e10862004485c887102c6065c87284bd103e00943b6402ba0e2001c871802b207a004485c80391fae058c87284bd0006419c00990e11342507a01cc01321c200e405e90e48073004c870801121720f742da80c1015d00ae838800721c6004c8708431002242e400190671e9e272ca1281b923463f5c01d802b21ca0f742da87e508ca10fca7b8605012a02aa015c4bd00d200943a340078026438400890b9000e104c208903d21be015c4be8f1312f2065c843800320ce035400890b9002643840158779241a479c1e881810a36439c0e58873088a43a416182c921ae0a84869402b8006419c00990e10862004485c807f283e12f487281631fae00ec03480a90e8d0046003802b0072438c0088593207a00f486f8ca5032e076c3cc801321c20e6c92d92270072438c00190671432012439e8fd6807b004c870839b005600e4871859308661044019844f1fae20440249227143100e600990e10006419c01e90df008e010401c803f07c63f5c034925b07a100fe020803d21be004c870802b086601fc022803f1fad011601c9061207a054402c4039a1ca00e4412800320ce00ac01e90df092a164425c84e2807300f486f80390055010602080451fae0126024802a808b00f486f802b002643842198bbd0bd20b0486b8b2103ed01060019067007a437c023801321c201040108fd68083004c870803d21be0e64015800320ce01041f187d921c9010602090710056159c009800320ce011406b908713ae2b9c88b83a2808b0b1c02090710582435c0428045059e43a2022c01321c200ac219800320ce03dc23681cd0b1a421c0cc8520808300f486f802b0006419c06a801321c210cc021403d80820114872804b210e020c02681cd007a004c870802b0866000c8338007007601a43a3874d23c21e1477f867303b602ec21f90e907364ea410385690cde100a026c02b0006419c838804d1fae00ec03486290e8d013602290e507ba075402c903d1396032c1d184ef09ea13ec432809508c9012e02290e50056004c870800320ce035c28d92b913e23f5c3c3920d02a238b48384045808200ac00190670b2201bc01d884900d101060019067032e06844e5903c8057004c8708431008243a401590e521ce004c870807f0006419c003804b1fae00ec03491af0e921d3416082c7248e19cc86b89d5009a01140e7903d0b2a421c15090e303321f0ca1290de80970104874802b21ce0754001800700960b1c4ea81d102d9012e02090e90056439400990e100fe001c9768791248e1e54026903d00961fc400990e100fe4bb492387910f2a013481e922f0fd6208c3fd88410b1a435c871846d07be014c86f404d8006419c0d08011188e1fec0ec828521ae0dec06f40418026438403f800320ce0b3c02690df00b640f40208011235e01ba02dc2cf0026438403f800320ce016c92c8fd680b7013486f82cf0056439487380071e9e016c871843d284a0f7c13c85a908cd016e00990e100fe001c2ca8823032e3292026c02b009a4392029c01321c20e64001906718f2175c11e90c2809b004c870807f059e00fc7eb83990006419c24a8047245e4bb421a87710fd648fc3ca83b1082a40f40258871276e065c14287fb103e435c0078ef91016434a01fd1f1265500ae873803f000e51ac001906721ce00ac7eb803b00d21d1c04b91f524b6013400990e1086201fc008903d00ae016c83880d5024a1e4402981cf210e0dc41a7405ba1ce0134008903d00ae000c833802b1fae00ec034874724b60744029c08100264384218807f000e1e4416080bb21ae111487486fd1df2434a015c04d007e001c01540118006419c0d08010809b001c026843d007e0194233404d80264384218839b007e013486f806500a6203c02d83d500fe438c45192ed0d0a17a43338ee321d1019686f801321c210c400190670b1a169487184110066113c7eb880f1026491c3398f21207a4c3c438405b809a00fc00990e108621fcc913881100a616342d2883321c5014e00990e1000e060c76c8052809b004c870800300b6419a01fc01321c2000c833804d0a1600fc02dc4b509964ea40479070809b004c870839b0862000c833800707c23f5c01d806903761d1c3c391e123ea0f540fb892921a627540e781d1210e41c406b8199069e441c1b38124807f004c870843100fe) (ReplayFast.packedGroup 6 0x5a432a85df22ca1cac15b830504f6221c09f405d80b6014436480370a0219542e4872b056e09ec38d944d0655015ea2885e080a3123c02a865500a2177c1d6872b00ae01342dd855f00b615842dc8449056e36bc57b8da1185e1b6c7c64051809a016c027872b00ae195436185cd0df6172496b83a30b8616e43fe824b00aa06b45cf8dbf1bae36841fc8be70cb62c840c484b91fed013e02d8057009a1954395804f0bc245a436486d10d860144445855f2951013e02d86550e56103c02786af08c601d202dc057009a4d2a02ccec92879015e02c80190caa1cac02d805d0caa1cac05c805f00ae508ca2b4057a5560014026805d0722015a02fc05d0caa1cac35394230f71017602c805d08be195439586a70d5e11142d0820080bb1cac026928880b74d549d987a680b3195439592ab003201642bc94572556195400285a880b315ec43186f126b617249a7857b0caa1cac3d386af018e001424f805914024c64251405980ba17241e38ea5003a4b8427440578b421cac89891ce809b1954395804d0b5e1c6c4378004809b1954395804d0b56168c47d86af0d4a021c0028698809b01340b040538d86488a026c6550e521cac22d85b10401012e12a85fa8093215466c4047806e157c27e91a119750116014822b002622c41f540238dce15b423984db0db6008c223863326361d9c21782cf114e1312021c23b0005010637793a0807f1bbc38083050dde173a01ec67f000500ee01e8d67007e0d0c65585fd1c36093c01d403f80aa387a01ec36b1a3100ee1a48002806700a400981d30032201a014c013004e512c9a780290066085c313403380520fdc02a8027269e06b4a2586c90d9e004ca5c803301662a5c341866d0a5100ce013934f28961b3c36494b9006645a41e086c30da2246409d8338806700a4013944b0b9a1b0c36886cf22d20f0432a934f002609340ca803d05de1cb417580150066246405c84590f4e299426b4033807a004c0148027289617349a7824d032a1b44175801505021cb417791690caa0f041dc80330d8601541fb803b28ae02ec524912b0272087201ec0130052009ca2585cd269e09340ca862722d20f041dc80330da24f3427c813d1c12473c48c8107070e05aa01dc9cf289645a41e089190d861b3c0989048805313e41fb8055004e004c8b483c1077200cc0148b452896241c48c85cd07da1184524845925ae04e4895889b11e6329415d403388ba298c1f6402980aa0fdc5d78027064a2eec2a986db28962fb49a781ad0b8600a4483836500be2ad2014c66d175e19146c6826f16e9009e02a83f7288a009c0198bed17de2ebc5a2803d035a00ec2f3871912922eec01484f31e161d7c5ba835d10b100a602a83f700662ebc01d85e70e3225245dd85530db61c542f185cb17da2fbc01e81ad0cba009c5a2847917b611344d58029171500ee1fb805500662fb45f7803d035a19742e38027168a2ebc00c83ad07820ef41dc8bbb0db600ec01f8ab517de09141f88acf14962f6a01fc48700aa2fb4165855d123230dc472817516be03d45ba403b975e154c1d68bed17de19742e38b4517a200ec2798475168207a404486a11e16159c0ba885b10c2217c40e87830ec6126c20f80f917b606f40fa81d523ee2e2a01ec3f700aa00cc5f68baf17de006400986f127260d448d585c90ad60ee4388803d090e2f4437086b9093e2f6a019c03300261b84a30403d927a41b2019c03307ee0042019c013007a19ec019403d804e004c17993830d02090c2944033806609941308fd080673fbc13190ce804f0fdc02a801321ee43e4a6a8659075a0f041de85c9035a092c01380330462146201dd44517da2fbc5d784f30cba0f3c31a40338112511413382a1032a2fb45f78baf177608542a9885f0ec6108c21283f109e611345678bda804f196410d40138032004c013803307820ee40ad83da8067004c013815b074d00a62f186d12539009e1fb8055006615ac0d68003004e19ec0144033802601c427c803307be00ec1238a768077004c038803329ba0c3412640338bc64e4c2e685e50499009e009916928960f041f086d1234a006453289188027053c2b58027002602cc34140138066004c0278676804f00cc009804f0cee00cc27c8655004e00ec35291a3227a1b3c8d2918905f500ee27c80b30162021c041870f0e2e088c26a92e705f500ce0a783f7007600cc1dc80130cf900ce1fb8033029e00ee17688dd0073015414b403389f2004c02789190bbe1c5438c80330cfa0eac28f82510ae613540a485ba806713e41f2402b80aa06b2012c347004900a62f784a0802700c4014802f009e1b0400983e109160fdc8c486868027004c0278025806200a40178902802713e400940219c5618545dd4013829e15ac1fb815b026252448d286c7227a3a2c33d834705e601540d6811512460a32008c0551245001e3f680e10205000e0128007002242e400990e10006419c0a48fd700760082012c0112172001c0e484b50056439425c90e7008200f401590e5000e004485c802502923f5c00190670076072425a801321c210c4019806909b61d248e28039027e034c08140398056439400380112172009402081491fae000c833803b00d21d1c3a492470f0a12e487384b50072437c097803f002242e400381c900264384001906709a2)))) (q (q (ReplayFast.packedGroup 6 0x9d481b81f30b56275482990590d1e0252005c0911d620a9c1518561001601ec03c80bd204a070480f81e503e64b8c8108253018227549c790330fc640a2060c7270ac2030c06085b681870944982848d0e150306284818a817b02cc05dc535137502ce96e92f12339024603f807900fa182c0598ebd01223b12059c60b281e4a0c141860b236a01fc03e8ef31ec61f4c53f8f68803f1c9c03f807900fa007c30592851d7a3d8c941921d14fe3e5200fc043003e1434758863f031a02ca00fc1111d62142453a81111d62158400f81f10389007e2848197001201ec03e93b7003e06c405d927d20b6426c84a876f1f79007e2848561261201dc3fa94c5003e0d2c08940bb801201ec03f90b11f82417c3b790ac816701e403e89971226062c4e989cd06c20b6c21088588163259c023c36f1265010e0218f53008d0246978809081534a043054047808601fc03e8a95016202a4540801d1532011c51380b310be1e82023c04301522a040588046815302c454a80a9118e336c430877d017a02ec49640bd99b621843bd8643017a2412058c7190e2218fc54a80a9118e010c03f807900fa24140588a81059a00744968a9906ca1e8416e87b68163241431f8a950152231c66d88610ef602f44968657016102f603c807d06ca151205dc9910152231c021872f00f601e403e835f06b20bf44b08a5d06762224a478c7f071a4ad414f90228167010c397807b00fe1dac65c827314b102c630d8a988153010c0598e7a814f0dcc4c8404382be264403f807b014e010c0af8a59094a289c65c8831103a0dcc4b0948f291203e450d8a40808729c41a485fd068619fc47786b50086253a053c15f14e228142a780a7118e1574382807f00fa2a540578a9902ca39e45408657251602a449640af80fe01e403e89891d261e82054c35d1321029e53880a7125a02a401b8a0501622a640578a81077602ce19d899106e62582057c07f00f226243ad85510db202ba058c0a7125a02a42a8807f00f21d040908a271502096c1d7873f0eb602be2fa835f132102a650286451529029e05386531409029e1b2855100f601e403e84a5144e1b6c33087770ef606ac517829a813331f40a3919081170c14a45833b1db6465a01ac47f2936097c01a83b708fe0efc38c84a90572237a01ac08b00320edc23f83bf0132084401a81310ce902668be84eb013204c408494110a5a499a04cc019076e11fc1df89de81171c14389840524d101be26d910280b30d7402c40638bfa535a007c35f0aa215b437384b50b1a0264325844d014e01bc33286690cd602a426e85f90c6645fc3b18d1f001e0d540cd80bb131211ec031400f8aa20264325844d06be01bc33580a90c661d8c68f8665015e15b42a880990c9611342c684b50dce0d7c053806f0cd219ac054826d06e645fc2fc87cb0c661d8c68f866506d617cc045808d10a2003c05880b3096e02ee1cf8540816719ac3328301191a0cdc1be40b188fa0c0c071400fa52e481497e800f01b609dc1ac40af991a1092054c35f0132192c226806f0cd619a42c684b50dce15b42a880a70d0a02a42c08f0d0a2602bc2c481cf03a20dcc78b8d2d1df502be2208f8b00fe0e6c03140a986be0264325844d00de19ac33486650ada1a147cb858d015210ec7c8839b00fe320a054c46b1e0a03240618f751d4e3b2ca4f925b23bd01be03786850aa215b437384b50b1a28c498d889711321b643a187730d2a166c0548fa11f2e10fc340846b0bd2032475394bd04ca188c3a740a9832e3c343008f9b088a16240e78f170332066c77088671d8d029e342865f2636029c78684af1f35029e7d083211f2d027e36c84dc8133029c04c809f01520dcc0be8ca30a1e4632054c099014e125c2b740a786be01bc50280a7015e027c0d680b101523792058c35f0aa215b437384db0162210c44a85970e461a241b980228163206c731912f0c7e256a057c35f00de0dac01b8d64814f0d7c0378a050aa21a146fd82e90db208b41b984dd035a32a46f680231bca029c6d040a986be15444d680a902f63bac32f806f1c0902a663680171bd9027e1af85510cca1b941168895105e4974037809f015237b46fd89ad1bc902a6332855106be08b43728895013e20bc92e93ad01520dac6ae40a9896612246f4409f86e605e204cc36b006e352a01fc33f007d025e6b6861b16f5025604a857516b9025602a8bef06862c8c5c440918e0a0e12047c32d2355021e1a2840c810b0ef411440838aa60c2a040c5d115e101d62a3915480e300c428b406f89be12aa036c2330ced01ae1a588e880d3087c1a64067892200dc6aa406587723e3a02cc64d0c65015e02b805919e217f4699834916d60d0c633805f8cfe010a02cc05904e1017687b805b8902150a02cc059002e34da02ccd03067e01649b88d31067e1bbc45e8d350c1a34ca02ccb6b1a060cfc37788bd1a6a0b841bd897f07760fdc18486151a65015e02a8d3680a30d2c18d404f8caa1c0a026c36b1b2d01260248c00805b17142ec401d8caa1ca402885010a1a13d402d8655003a1b0c2ef802d00aa446c5eb83ad09b2025415b84d326fe0162016c05b006d0076028850100b6195402e85df22ca013402b83c7005a178400e8ecf000a084a026c65500ba0144280805b1d9e178475284f5009e013400286d50622) (q (ReplayFast.packedGroup 6 0x1bac8c54047847600f61a5803c80870d242fe803c803f045c55f87451d0a24bc4648a5b140e0c4c4fc400d8db62132005d26b10b218e43a193908013191c31b40078c8218b2000c0550086001c056800d00860004003890f06ca007c03d807928ca0d144d78551001606a40d581d501f2021c4d28967001e0022005c0070086007c22b899f0db61d840069465135e15441a28001121e259c02c8009924a270a003c001008e0024003836f119d0026006836300f601e403e82db0012002c14c870703521d843f092ca8013002410f8007001a007c0eb807700d60d9c02b406b803e002410f806a80ef253c035c7270a1a01aa005c2930fbe4b2a004c00d05b60d8c03c807d052a1ef43b08d15000e007c1a5836f13f6253a003c001003e002c021807b0dde001c34282df05e60cfc18290a115ce0cca003c007043e23ac00f4007801a0d8c00f800b00f201f4003809505b60a543de876128ca0962003d3dd003d000604880010086031a000c01f0e4e0034003807b00fe01f4004885f0ed6028c00080770a9632e4293809306c61aec945864513ed024e00f87270086267c04989a480ef001c021807f00fa26a452383632516155c4f74001800e003400f87270012217c3b580a30ec621843bb875f0086007403b89a914aa00044f74077803a001c006801f0e4e002442f876b01461d2c021807700f601fc2a58cb90a4e1494359809b0abe02140a283a28137267c51083630c8217e2004c01f0e4e001c03d807f00fa002405187a10c7a026c35a801d0be2295427f8cb91441028e03d807f14a2152c65c85270a4628742678a36813701ec03f807d19b618f452386b519721bac8b58a168013007c03f807d0ed6002404d87a10c7a1adc1d486b48137001c02189bf14a229e41b1854b0db218cc32789fe8013010c051807f00fa18f400440938abe0512048c00d008602441af836312cd02462a88007003e010c03d807f00f202444d48e8d106e1ddc0d580f9276202b2048c043000e3454061878c805f1b6494d40078086028c003800d003e010c060802f0122259c1b993dd012502462a8836b013619144b8402f805e0dac19a89ae805f0cd402b4009a8461ad2003c07f00fa001c3d0886110be1d7c3bb876300120034000802e801b002c02188a506d622a2004c0910086266a003c04301450006320800d0012000403d807f00f201f41b185570e7e216494581ab000e0ed2050c4db2679026e03f807d06c634543c787770ebe026a017c043001622a42ab8645003e02a403f807900fa1e8432f80af10be26bc3b187270ab203f471a84232262269422489dd136a1b9c2db85c50fad007e4c8804306d62722005c00b003e49fc4b0401f814e002e021800b01420cfc050801f00f601fc03c904f005e4292050c0a10159007e00f80ad003e02861b580b0808f0dac485401f808e007c7ad86ef0c1601dc03d80792762042c19f830511d6409c831867d1425011e00f8f5b00f601f402380a1015b03344b34047803e3d6c1b5804700f601f4050c3452125026e31d86b10cc100be0d993b0803f00bc00f81b301364ec4049401f803e026c05e809281370dbc94c409392720dac499401f803e09fa017c01f04fe01ec03e909d005e01f403d8721213d00be03d807d213a007c22189e300f601f40689099018e164c83c80bf0126026a00fc0a1003e02b415689d7005e01fc03c905701661bb426a84d709ee122c8ce90cb279640dc8298593018d02ce00f807900fe02b415680a113ae407401780b320ad02b601780a1003e02b403e807913c6275c80c904b1d7a0324059c4c1019502b605092e5016600bc00f807b00f240c43909032805f028400f807b00f2453c01780ad0172073c0e581d1055a06f480b8581096a294c27b815d1a423e9c34e902c805f028400f8663229e01fc03c8ec5055a46747408533005e1b542c3807900fe01f48238445123602ec35a40bd80f201f41a2904281772dc4125903e81431c142ae94f7019e031405080bb0179032e4d2836b12ed007e06586572932007c30587251126054c06380c31032034c4f789a912f628341ad86db0bf2191452840d38e4a034c4b3899f06e611d414e893881a70dac1b789330dde462c4b640cb8196007c063855d01a6030406780d5089a024206ac07b00fe01f48579099054227f4851868d2169034e76f86f9282d033e4b3927f019b0dcc49c40cb80fe01e406380c3100a03044c480a08187030c4d4836b12f5030e416807b00fe3a3200fc01f0e4a030c06340c993ae1bb48df84d727ae02e491640c7935e03161b580568187028405d80c1938602f61b5898a817702bc051c98706d626fa050c99b01230dac4b8401f836606d4048883f1c25002e03d807f00fa1c9c2b0801f01223ac4005883f0552028484b81b31c25028604887270ac253dc05192ab04a216dc28480a08147024475882a90ac253dc4dd853500fa01ec05093f90d6a19ec2f6909e8143539c187400b812215844e3800b13c6333405d8ccd0e4e01e403e92ab26da094482285b70a1227744e6400b8a1a002c03f807901223ac4153903905464134393856120aa02f482b85bb0b6e079448b84b901424b8c81f40a180fe01e405180a104a62dc41ba40bd80f201fc00582ad01223ac41539039054641342b094f7050a16340cb81cf04c2) (ReplayFast.packedGroup 6 0x1545a2406d80aa2e2a035c05516bd017602a8ad080b301545dd403580aa2c3a017c0551c55003e02a8d47001e38a403590ee801f0154017800f1cc2017c02c8b2f006e351c02e8005152e00d40428e43013e007a035c055005e003c730805f1a8e01740028059165e05ec1af8037152e1b6c09484dd0ace390c278948b0652523c11387a91f0d003e02a805900d6351c2c6800e80d701546a3802f06e607e4671405f80aa511402a81210d890176017825700aa351c02c8705005e003c397855922621272007c0551ce600dc017800f06e608bca458ce280b3015493f834727722fb46718503005100be02a848500b200bc198405980aa00bc00f8bed0c2206b2017c05500360d1c5f68037152e00bc0d680290c2a338c739806d291500be02a8347006e0064242400f80aa2cbc1af8613003e00bc3bb86d91cc2003c72180591c5200d42758c571c0a03c40468a4b000a0eb40bd935f0711016602a8613165e0d7c00f83f3105a39840078e430e66001424384f900aa462487740478456247c018c03100da08d2021d48b291e1cb4484404188920fea013c33b0031007e69e80272912007a013d2b11b16010466c948f0676009c28280051a7a49fc5948c7f02f642a479c8580804f010c013804119b1009e9588d8b291e0ceca458059004e1cbc788832e804f4ac46c5948f29160cec71e8027008e2ca202cd2b11b160ca4a45833b291e0c140138b29150601642ac8c630416265403887ba80b34ac46c5948b0676523c71e80479a7a39740078e6b0e5a1ba419740438082522466c404186e634f2014c31f00be06b2013cd3d24fe007e1b98cd8802701546bb4005803e0014009932e803f00dc00f83f7003e009c9fc80050a1225546be8727231e2dfc0238c7a804f001400f8581004e35c46bc856d004a0d2c287806f0045009e9d6801e800b001493f8092803f01540028d2f06e649fc6654013a4fe001603e805d275a01740128043000a010403c805d00fa009c9fc80130052054c03586d906de305c9ea8059003e304c6af406b96a62fe463d8cc105b64d640eb8e02805301dc661402780f2004c01480271af500a6014806b005201e41b78611198900a60148079807e0172020c05d00262aa458b8ae306de2b2c9ee861b1635001602e807d002600145e58b171bd201046618077008e392203bc5fd06de35ea020cbcb06864f746bd8e4b05c201042f4914100ee13642764041a7ba392c5e586151c910016020800500f202543088e5080f3186c3068bcc80d718446be400580ba01f4002834b1e11001602e807d000a00942b240058cae3b5c002825126da4af2020c05d00fa1bac9fc80411a56195c2b28ed7000a4b34927404180ba01f49fc811f0bfa010c0208afb1746357c6f58de703ae01fa020c05d00fa4fe436c806b00f62aa404a8bc906321364020807880f70174035861b00ba01f41b78497199101ae2fe8b7f0c36360202ec01300aa010c72686d900ba360c03d93651bda193c2fa875500d6129470b86d707663952035c0551bda004c72686d917a22c74625822100d608fa03dc05500ba360c2ad805500ba360c0098e4d00fa01ec3cf86d680f701540098e4d17a2312c11086d9163a304c6f6406b9a5e09bc72a405d80aa0dac697402786de330a00fc06b00f5004e0098659045e0172009c0550086004c03e809714b6312c58e8bd11cae007c32682dd099a385c36d85f30c2a20740d688b91bda304c10f802727260eb41dc860311c64ef204bc07d00264eb404c8497012d026603e809916fe18541e58d7c813301f41b5836f092e319204bccc906de3602049c36f262901e61b78b5280532d4c1b78b7e802701540278013002e00dc9b4401380aa013c5e8801d26ca2c746258043003e385c36d860900261cb46c182db00f1004e02a804f163a007c70b86db003a391c6258ded11fe02342b293650caa02846978e2f06d600a40098d8326720dfc73c404385ce025c1af8b6919de024c6978343008617f434b8c648127025c1af8b6901261874693409785ce024c5548ae3162e025c30e8b1c812f2aa41a180430bfa2b2c11d8b1881270b9c0498055045e025c1af8ae303d62c7204bccef03d634ba049c09315760d7c604409386ba0d9456c409186e6289464340878442162a03fd12d0f0600ba03ec017030d019e13387fe80a743dc11785430bc2172c083404f82be4f740338053009e093ca26834b03ee05fa033c7250caa1a9c435804f003a0d2c619945280a71c9402985988047008c0338d68804733ac03e80231ad5019e033809680fb019c6b6861516f5019e03e8d6f00ce35ac30b8b7a80fb019c6b58b7b27ba011c63b4067875201546b74023802e0cf400c40018002008a00cc01900ce172489e828f24a5019e37990b680330ee400c83c111b61bcc2e4808111120cb40e985dd10a6507418b4017860a0cf418a807d0082087c93f818b006e289400b8d5b1b5e1b6c39c927f002e2bdc5128daf006e356c1b1821f045e019c6eb811d1b4101f603e833d013101f603f833d060a0c5c37986ef0dea0cf40c5803702ba0464a04851100fa0bcc11780a480fb1bcc377807c80ff1bcc788407d803a02aa028c3e902c60f92012c05102321f4200dc01b004901ee1788d8080f3391c1208d8280ef39249fc8e4480d74eec59f8c1680b3))) (q (ReplayFast.packedGroup 6 0x1e16e82db0c5d001646086110e6d0006003836b0002001451280a2800f00140008091018500162528001801e001401b833b0022006401580090016003406c80070d0a014c30a8021006601c40008f3901590046002800f29160c1419d800b000e007c76d860d18c600aa007c00b001a001c007825b0022024c02e806b0092189405e401186e60022007c00f0056001400580070d0a00dc00a86dd068e006c79c8315045619f445880650e2a0afc1c783fd00a1003e003861500120dcc035400d800a0d1ca2181ef022208dc076823d07150026002800900ae1cbc11b8005000e002c04f80790142025c36d807b0c4a185410f80df00550026003800f0cbe025c36d800d0016014c2c6800910d218b406c8007002201e430d8013003d0026005809f000e01e416e805300121a52009c079000a0d1c93f94430132158c01440118b1a001c006800f0cbe025c0628009019d003605880051466054a005c00b0102002c03b8059000e004c006800500a6522ca47822f01f2007ca44807108e61834041802b0eca18cc07580e08017001c0089423001500460158011003e1834003401180e60012006c0070db6096c07b80588013015c22680a0800f0014003872d00a600340048011003a0c7407c801700b202b40b380d500e1005e002803704ae522c00a8315040a007c36e8016803b001c0068009000a00dc12b801d002a00c4011822b0466240a011c007001a0024013801102a60014396825700a6096c011806f015a01c4238835d00f1008e003800d001200740088023018e00b40524023800a00749698257002a008a016c007000a0034004802704b61cb40a9825700a611c411b80d8804f001412b801d002a4b4c00880e902ce008e014825d0d21007600282570086001401b82570022523c07c8047000a1cb402980c9019a043c06a80ca8023001401b801b09f20044022803329d50046002803709f20044760929d016a05044424011800a095c0458015006e13e400d823500221b4c36686c703f627141f78005003a00da008c00504ae022c00a80370022007622c86908023001401b831709f222140aa800507da00da003c007002202cc1af809a802349fc078400d868e0012004cf390009001e05c800f005e001c00f811d043e001406f8be1000f00bc36d80530172154c0028009001a02a4003857d223e02cc10f9442801b0014117948b01e100261688053005e1b6c05c85530bea1d7c0028037001a002404d8373004e0212003c007001d00260548009001d003600780530cb2508c117802b0022019c15a400980560024003c26f013500160028007009a026a005c61b003d001e00580070175002e02f800781a6003c07a80b100a61b6c32f800b001a037404a800710d20dbc04c801d00f20b8403e86950c2a112402a802a803b014c36d80f501ba02c400387dd0cbe21a406286e706824c6c02b856701c60b8403e912d00821a52006c0c30017003c029800501ea02c406e800d0eee0dcc1b580af00fe01b4005826704de0d5c0728c730356022430d8f81003d002e42c875f0cbe1b6c3fc8215003e00aca1180a701ae002a009c0590aa601da000c373000100160098023003e096c00e8097018603d405880dd00f600141d780a0800b014c31987650cc2025c32b836f013231cc03a800500ae01a4016401d803a034a011c65700710076079800f0026007400f8023043e047407a80dc80470c8c343401d8cae016a002c0ef0e56001422940178c2200aa009c05301c603d405880db0026007c12d8017003a02ec05383af044200b200ec0f5003a0dac03d401d80a603d406d80b10026096c071801f01f619843bd836b011a240200bc0bf0156008c0438034802703d406d80e300a6007400980ab004600d4073803b05b603f40eb8327013a473c76183871d69004e07a80e300a603fc00e80db01a202bc00b80c100020cf4019801281ff007406d86db01f603f6058862d0fba0dac965807b03ae015a068c31f0d0d014e02980d080bf0dac050405ba1ee08bc118805a80a7017c07f80fd014100e601c805281ff03cc07ec645001d03ee1b5809e81ef1854a11802a805b00b400740f5a4fe1a1a079c36b017503c604283730135023604f808d014100162ac800481df1c1400240dfa9161eaa031c04f00c503562a684828003153400040cf89b61fa2005c553001502c606f80d512ca033a051c0c306de0262040c06b06e601e202ac4f9026e4be404086ca801f028c007836b016100a602a8028803f015400f409180aa0242074c0550ca1039e02a85bc809b0154026404980aa0122010c0550041039602a81c281c7015440140e180aa11da06fc0550a91037602a85b281b7015426940d980aa0e4a06bc0550229035602a8a9a81a70154a1e40d180aa4dfa067c0551bdd033602a8a728197015452140c980aa28a2063c055197d031602a8d228187015467d40c180aa361205fc0551bc902f602a8ca8817701546b240b980aa381a059c055166102c602a8d94815f015464340ad80aa2f6a055c055188902a602a8c58814f015461040a580aa334a051c0551a8d028602a8d16813f0154608409b80aa352204cc05518e1025e02a8d1c812b01544c9409380aa3002042c05519c901fe02a8ae880f70154570407980aa2dd203bc055175d01c602a8bc680df) (q (ReplayFast.packedGroup 2 0x40018007000a013c39b817f00120bcc61c822f009600f2004c737000619fca044003800200942838005009e1cdc004851d00fa0eec59d800b0a1e0bcc2aa867f09b60184001400b80021bac4a08715011d001e00280b700020014027873705e622fc0038fe8800b01f4000800526e205fa004c9fb0001) (ReplayFast.packedGroup 1 0x20d2c000815f000200fc0008737000a000c003894100c61c541249408800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41853 : (runProg 6 (evenMask 217) (s41853,get4 s41853 0) p41853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h8 h15 h28 h31 h35 h36 h52 h63 h64 h76 h84 h87 h90 h93 h94 h99 h102 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41853 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z6887,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z4540 u102 102) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z5220,Z1894,Z1894⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z5745 u102 102),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,Z7307,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4687,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),Z5438,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2876 u87 87) u127 127),Z5906,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4180 u84 84),(R Z7755 u28 28),(R Z462 u12 12)⟩,⟨(R u57 Z1253 57),(R Z5007 u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u76 Z2281 76),(R (R Z5524 u36 36) u93 93),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6224,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4400 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u31 Z1614 31),(R Z5120 u84 84),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2448 u127 127),Z5629,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3430,(R Z6560 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3716,Z6919,(R u65 Z24 65)⟩,⟨Z877,Z4579,Z877,Z877⟩,⟨Z1948,Z5245,Z1948,Z1948⟩,⟨(R u52 (R Z2689 u36 36) 52),Z5774,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4056,(R Z7343 u28 28),(R u7 Z309 7)⟩,⟨Z1105,(R (R Z4907 u84 84) u93 93),Z1105,Z1105⟩,⟨Z2169,(R Z5458 u102 102),Z2169,Z2169⟩,⟨Z2920,Z6008,Z2920,Z2920⟩⟩,⟨⟨Z493,Z4228,Z493,Z493⟩,⟨(R u31 Z1352 31),Z5037,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R Z2318 u61 61),(R Z5552 u93 93),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6292,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z663,Z4432,Z663,Z663⟩,⟨(R u65 Z1692 65),(R (R Z5138 u84 84) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,(R (R Z5661 u36 36) u102 102),Z2482,Z2482⟩,⟨Z3491,Z6705,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,Z6971,(R u1 Z40 1)⟩,⟨(R Z941 u3 3),Z4615,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u71 Z2018 71),(R Z5266 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2774 62),Z5809,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4108 u117 117),Z7490,(R u71 Z363 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z4934,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u35 Z2207 35),Z5481,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u121 Z2954 121),Z6060,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4328 u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1426 76),(R Z5067 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2347,(R Z5578 u93 93),Z2347,Z2347⟩,⟨Z3328,Z6380,Z3328,Z3328⟩⟩,⟨⟨(R Z702 u94 94),(R Z4456 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1754,(R Z5159 u84 84),Z1754,Z1754⟩,⟨Z2506,(R Z5687 u36 36),Z2506,Z2506⟩,⟨Z3545,Z6773,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3809,Z7064,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z983 52),Z4654,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2075,(R Z5421 u93 93),Z2075,Z2075⟩,⟨Z2828,(R Z5848 u117 117),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4148 u84 84) u102 102),(R Z7591 u28 28),(R u1 Z405 1)⟩,⟨Z1200,(R Z4977 u93 93),Z1200,Z1200⟩,⟨Z2254,(R Z5503 u117 117),Z2254,Z2254⟩,⟨(R u57 Z3021 57),Z6149,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4363,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u62 Z1515 62),(R (R Z5102 u84 84) u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2390 126),(R Z5601 u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,Z6464,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z785 76),(R Z4495 u36 36),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1859,(R Z5180 u84 84),Z1859,Z1859⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z5713 u102 102) u117 117),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3618,(R Z6819 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R Z6891 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z830 1),Z4554,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5227 u93 93),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z2664 u99 99) u116 116),Z5753,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨Z247,Z3876,Z7324,Z247⟩,⟨Z1078,Z4699,Z1078,Z1078⟩,⟨(R u121 Z2123 121),(R Z5444 u36 36),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2881,Z5942,Z2881,Z2881⟩⟩,⟨⟨(R u76 Z470 76),Z4196,Z7841,(R u76 Z470 76)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5014,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2285,(R (R Z5529 u36 36) u93 93),Z2285,Z2285⟩,⟨(R u62 Z3192 62),Z6244,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z629,(R (R Z4408 u93 93) u117 117),Z629,Z629⟩,⟨Z1652,(R Z5124 u84 84),Z1652,Z1652⟩,⟨(R Z2452 u127 127),Z5640,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3446,Z6628,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,Z6924,(R u65 Z28 65)⟩,⟨Z897,Z4584,Z897,Z897⟩,⟨(R u7 Z1981 7),(R Z5253 u36 36),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2722,(R Z5784 u117 117),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z318 71),Z4071,(R Z7359 u28 28),(R u71 Z318 71)⟩,⟨Z1112,(R Z4913 u84 84),Z1112,Z1112⟩,⟨Z2180,(R Z5462 u102 102),Z2180,Z2180⟩,⟨(R Z2927 u116 116),Z6020,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z4240 u117 117),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1376,Z5045,Z1376,Z1376⟩,⟨Z2322,(R Z5561 u93 93),Z2322,Z2322⟩,⟨(R u126 Z3303 126),Z6305,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z676,Z4439,Z676,Z676⟩,⟨(R u65 Z1704 65),(R (R Z5143 u84 84) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,(R Z5666 u36 36),Z2488,Z2488⟩,⟨Z3503,Z6719,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z6978,(R u1 Z45 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z4628,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2030,Z5289,Z2030,Z2030⟩,⟨(R u62 Z2783 62),Z5823,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4116,Z7501,(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R Z4955 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2221,Z5485,Z2221,Z2221⟩,⟨(R u121 Z2958 121),Z6084,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4336,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u90 Z1433 90),(R Z5089 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2356 62),(R Z5584 u93 93),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3352,Z6404,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z736 71),Z4463,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1761 u102 102),(R Z5165 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2535 121),(R Z5693 u36 36),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,Z6795,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u3 3) u8 8) u12 12) u36 36),Z3827,Z7101,(R (R (R (R Z163 u3 3) u8 8) u12 12) u36 36)⟩,⟨Z1025,Z4662,Z1025,Z1025⟩,⟨(R Z2079 u102 102),(R Z5425 u93 93),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u63 Z2833 63),(R Z5858 u117 117),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4156 u84 84),(R Z7596 u28 28),(R u65 Z421 65)⟩,⟨(R Z1207 u8 8),Z4989,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2269,(R (R Z5510 u93 93) u102 102),Z2269,Z2269⟩,⟨(R u57 Z3032 57),Z6168,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4372 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u31 Z1555 31),(R (R Z5107 u84 84) u93 93),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2402,Z5611,Z2402,Z2402⟩,⟨Z3390,Z6484,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z791 76),(R Z4508 u36 36),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5185 u84 84),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2613,(R Z5726 u102 102),Z2613,Z2613⟩,⟨Z3633,(R Z6829 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,Z6897,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z4562,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R Z5233 u93 93),Z1925,Z1925⟩,⟨(R u52 Z2670 52),Z5759,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R Z269 u8 8),Z3880,Z7332,(R Z269 u8 8)⟩,⟨Z1088,(R Z4711 u117 117),Z1088,Z1088⟩,⟨Z2131,(R Z5449 u36 36),Z2131,Z2131⟩,⟨(R u52 Z2890 52),Z5964,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4204,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 Z1322 90),Z5022,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2289,(R (R Z5535 u93 93) u102 102),Z2289,Z2289⟩,⟨(R u126 Z3197 126),(R Z6256 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4415 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1656 u94 94) u95 95),(R (R Z5129 u36 36) u84 84),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2461,Z5645,Z2461,Z2461⟩,⟨Z3456,Z6661,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z6929,(R u65 Z32 65)⟩,⟨Z909,Z4596,Z909,Z909⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z5258 u102 102),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨Z2735,Z5796,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),Z4082,Z7384,(R u71 Z324 71)⟩,⟨Z1121,(R (R Z4917 u84 84) u117 117),Z1121,Z1121⟩,⟨(R Z2187 u122 122),Z5470,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2935 57),Z6036,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4314 u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1389 u95 95),Z5054,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2332,(R Z5566 u93 93),Z2332,Z2332⟩,⟨Z3317,Z6332,Z3317,Z3317⟩⟩,⟨⟨Z680,Z4444,Z680,Z680⟩,⟨(R Z1734 u36 36),(R Z5148 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2495,(R Z5672 u36 36),Z2495,Z2495⟩,⟨Z3521,Z6745,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R Z6997 u28 28),(R u65 Z65 65)⟩,⟨(R Z969 u87 87),(R Z4635 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z5303 u117 117),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u62 Z2790 62),Z5829,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z386,(R Z4132 u84 84),(R Z7530 u28 28),Z386⟩,⟨Z1182,Z4964,Z1182,Z1182⟩,⟨Z2238,Z5491,Z2238,Z2238⟩,⟨(R u121 Z2962 121),Z6104,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4344,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u31 Z1450 31),(R Z5093 u84 84),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u62 Z2364 62),(R Z5590 u36 36),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3359,Z6428,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),(R Z4474 u36 36),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u35 Z1779 35),(R Z5170 u84 84),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R u121 Z2548 121),(R Z5699 u36 36),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,Z6805,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3840,(R Z7217 u28 28),(R u76 Z182 76)⟩,⟨Z1038,Z4667,Z1038,Z1038⟩,⟨Z2083,(R Z5429 u93 93),Z2083,Z2083⟩,⟨(R u63 Z2839 63),Z5866,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4164 u84 84),(R Z7633 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z4995 u36 36),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2273,(R Z5514 u93 93),Z2273,Z2273⟩,⟨(R u121 Z3058 121),Z6184,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4379 u93 93) u102 102),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u31 Z1564 31),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2423 u15 15),Z5617,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3415,Z6516,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z797 76),(R Z4524 u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1871,(R Z5208 u93 93),Z1871,Z1871⟩,⟨(R u52 (R u35 Z2623 35) 52),(R (R Z5734 u102 102) u117 117),(R u52 (R u35 Z2623 35) 52),(R u52 (R u35 Z2623 35) 52)⟩,⟨Z3642,(R Z6843 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,Z6905,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4570,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,Z5240,Z1937,Z1937⟩,⟨(R u52 Z2677 52),Z5768,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3885,Z7338,(R Z295 u102 102)⟩,⟨Z1100,Z4723,Z1100,Z1100⟩,⟨Z2159,(R Z5454 u102 102),Z2159,Z2159⟩,⟨Z2908,Z5980,Z2908,Z2908⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4214,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5031,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2306,(R Z5544 u93 93),Z2306,Z2306⟩,⟨(R u126 Z3207 126),Z6276,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z653,(R Z4424 u36 36),Z653,Z653⟩,⟨(R u1 Z1666 1),(R (R Z5133 u36 36) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2477 u64 64),(R (R Z5653 u36 36) u102 102),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3471,Z6680,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,Z6953,(R u1 Z36 1)⟩,⟨Z919,(R Z4608 u117 117),Z919,Z919⟩,⟨(R u35 (R u7 Z1996 7) 35),(R Z5262 u102 102),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R Z2743 u61 61),Z5802,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4096,(R Z7413 u28 28),(R u71 Z331 71)⟩,⟨(R Z1127 u94 94),Z4924,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u35 Z2194 35),Z5476,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨(R u57 Z2940 57),Z6048,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z532,Z4319,Z532,Z532⟩,⟨(R Z1393 u95 95),(R (R Z5061 u36 36) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2342,(R Z5572 u93 93),Z2342,Z2342⟩,⟨Z3322,Z6352,Z3322,Z3322⟩⟩,⟨⟨Z693,Z4450,Z693,Z693⟩,⟨Z1741,(R Z5154 u84 84),Z1741,Z1741⟩,⟨Z2502,(R Z5677 u36 36),Z2502,Z2502⟩,⟨Z3530,Z6761,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,Z7026,(R u65 Z69 65)⟩,⟨Z976,Z4643,Z976,Z976⟩,⟨Z2062,Z5310,Z2062,Z2062⟩,⟨(R u126 Z2816 126),Z5838,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4140 u84 84),Z7584,(R u1 Z398 1)⟩,⟨Z1191,(R Z4971 u93 93),Z1191,Z1191⟩,⟨Z2242,Z5497,Z2242,Z2242⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6120,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4355 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1472 u61 61),(R Z5097 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2377 126),(R Z5595 u36 36),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,Z6448,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z4486 u36 36),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u36 36),(R Z5175 u84 84),(R (R u35 (R Z1790 u3 3) 35) u36 36),(R (R u35 (R Z1790 u3 3) 35) u36 36)⟩,⟨Z2585,(R Z5705 u36 36),Z2585,Z2585⟩,⟨Z3611,Z6812,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,Z7295,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R Z4679 u117 117),Z1047,Z1047⟩,⟨(R u57 Z2095 57),Z5434,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2872 u117 117) u127 127),Z5890,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z440,(R Z4172 u84 84),Z7674,Z440⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5002 u102 102),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u76 Z2277 76),(R Z5518 u93 93),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6212,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z606,(R Z4388 u93 93),Z606,Z606⟩,⟨(R u31 (R Z1574 u15 15) 31),(R (R Z5116 u84 84) u102 102),(R u31 (R Z1574 u15 15) 31),(R u31 (R Z1574 u15 15) 31)⟩,⟨Z2432,Z5625,Z2432,Z2432⟩,⟨Z3424,Z6532,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z803 76),(R Z4532 u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1879,Z5214,Z1879,Z1879⟩,⟨Z2631,(R Z5740 u102 102),Z2631,Z2631⟩,⟨Z3649,Z6871,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z6888,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z4544 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,(R Z5222 u93 93),Z1897,Z1897⟩,⟨(R Z2661 u116 116),(R (R Z5747 u102 102) u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3873,Z7320,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z4688,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5439 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z5910,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4182 u84 84),(R Z7763 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨(R u57 Z1254 57),(R Z5009 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2282,(R (R Z5525 u36 36) u93 93),Z2282,Z2282⟩,⟨(R (R Z3123 u116 116) u122 122),Z6232,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4403 u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1620,(R Z5121 u84 84),Z1620,Z1620⟩,⟨Z2449,Z5630,Z2449,Z2449⟩,⟨Z3441,(R Z6568 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,Z6920,(R u65 Z25 65)⟩,⟨(R Z885 u26 26),Z4580,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1949,(R (R Z5247 u36 36) u102 102),Z1949,Z1949⟩,⟨(R u52 (R Z2690 u36 36) 52),Z5776,(R u52 (R Z2690 u36 36) 52),(R u52 (R Z2690 u36 36) 52)⟩⟩,⟨⟨(R u7 Z310 7),Z4064,Z7348,(R u7 Z310 7)⟩,⟨Z1106,(R (R Z4909 u36 36) u84 84),Z1106,Z1106⟩,⟨Z2171,(R Z5459 u102 102),Z2171,Z2171⟩,⟨Z2924,Z6012,Z2924,Z2924⟩⟩,⟨⟨Z509,Z4232,Z509,Z509⟩,⟨(R u31 Z1358 31),Z5039,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2319 u61 61),(R Z5557 u93 93),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6296,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z666,Z4434,Z666,Z666⟩,⟨(R u65 Z1694 65),(R (R Z5140 u84 84) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,(R Z5663 u36 36),Z2484,Z2484⟩,⟨Z3498,Z6708,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z6972 u28 28),(R u1 Z41 1)⟩,⟨(R Z942 u3 3),Z4616,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2019 71),(R Z5273 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2777 62),(R Z5812 u117 117),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4111,(R Z7491 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),Z4935,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u35 Z2209 35),Z5482,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u121 Z2955 121),(R Z6061 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4330,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1427,(R (R Z5069 u84 84) u117 117),Z1427,Z1427⟩,⟨Z2348,(R Z5579 u93 93),Z2348,Z2348⟩,⟨Z3335,Z6384,Z3335,Z3335⟩⟩,⟨⟨(R Z703 u94 94),Z4459,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,(R Z5160 u84 84),Z1758,Z1758⟩,⟨Z2507,(R Z5688 u36 36),Z2507,Z2507⟩,⟨Z3547,Z6776,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3820,Z7067,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z986 52),Z4655,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2076,(R Z5422 u93 93),Z2076,Z2076⟩,⟨Z2829,Z5854,Z2829,Z2829⟩⟩,⟨⟨Z410,(R Z4150 u84 84),(R Z7592 u28 28),Z410⟩,⟨(R Z1203 u8 8),Z4983,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5504 u117 117),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u57 Z3022 57),Z6152,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4364,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 Z1516 62),(R (R (R Z5103 u36 36) u84 84) u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2393 126),(R (R Z5604 u102 102) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z6472,Z3385,Z3385⟩⟩,⟨⟨Z787,(R Z4496 u36 36),Z787,Z787⟩,⟨Z1862,(R Z5181 u84 84),Z1862,Z1862⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5714 u102 102),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3619,Z6821,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,Z6893,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4556,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5229 u93 93),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R Z2665 u99 99),Z5754,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z265,Z3877,Z7326,Z265⟩,⟨Z1079,Z4700,Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z5445 u36 36),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u52 Z2884 52),Z5950,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4199 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u121 Z1276 121),Z5015,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2286 76),(R (R Z5530 u36 36) u93 93),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 Z3193 62),Z6248,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z632,(R Z4411 u93 93),Z632,Z632⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5125 u84 84),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R Z2453 u127 127),Z5641,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3449,Z6653,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,Z6926,(R u65 Z29 65)⟩,⟨(R u90 Z899 90),Z4590,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R (R Z5254 u36 36) u117 117),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨Z2723,Z5786,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z319 71),Z4072,(R Z7361 u28 28),(R u71 Z319 71)⟩,⟨Z1114,(R Z4914 u84 84),Z1114,Z1114⟩,⟨(R Z2183 u122 122),Z5466,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2928,Z6028,Z2928,Z2928⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z4244,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1381,Z5048,Z1381,Z1381⟩,⟨Z2323,(R (R Z5562 u93 93) u117 117),Z2323,Z2323⟩,⟨(R u126 Z3304 126),Z6308,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z677,Z4440,Z677,Z677⟩,⟨(R Z1706 u99 99),(R (R (R Z5144 u84 84) u102 102) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2489,(R Z5667 u36 36),Z2489,Z2489⟩,⟨Z3505,Z6725,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,Z6979,(R u65 Z62 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4630,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2038,Z5290,Z2038,Z2038⟩,⟨(R u62 Z2786 62),Z5825,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4122 u84 84),(R Z7502 u28 28),(R u71 Z368 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z4958,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2222,Z5486,Z2222,Z2222⟩,⟨(R u121 Z2959 121),Z6089,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4340,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5090 u36 36) u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2358 62),(R (R Z5587 u36 36) u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3353,Z6408,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),Z4464,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,(R Z5166 u84 84),Z1762,Z1762⟩,⟨(R u121 Z2541 121),(R Z5695 u36 36),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z6796 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u36 36),Z3829,Z7107,(R (R (R Z164 u3 3) u8 8) u36 36)⟩,⟨Z1027,Z4663,Z1027,Z1027⟩,⟨(R Z2080 u102 102),(R Z5426 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 Z2834 63),Z5860,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4160 u84 84),Z7619,(R u65 Z422 65)⟩,⟨Z1223,(R (R Z4991 u36 36) u102 102),Z1223,Z1223⟩,⟨Z2270,(R Z5511 u93 93),Z2270,Z2270⟩,⟨(R u121 Z3046 121),Z6172,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4374 u36 36) u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5108 u84 84) u93 93),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u63 Z2404 63),Z5612,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3405,Z6492,Z3405,Z3405⟩⟩,⟨⟨Z794,(R Z4514 u102 102),Z794,Z794⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5187 u84 84) u117 117),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u52 (R u35 Z2616 35) 52),(R Z5729 u102 102),(R u52 (R u35 Z2616 35) 52),(R u52 (R u35 Z2616 35) 52)⟩,⟨Z3635,Z6834,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,Z6898,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4564,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R Z5235 u36 36),Z1928,Z1928⟩,⟨(R u52 Z2671 52),Z5761,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R Z270 u8 8),Z3881,(R Z7333 u28 28),(R Z270 u8 8)⟩,⟨Z1089,(R Z4712 u117 117),Z1089,Z1089⟩,⟨Z2136,(R (R Z5450 u36 36) u117 117),Z2136,Z2136⟩,⟨(R u52 Z2897 52),Z5968,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4207 u36 36),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 Z1328 90),Z5027,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2295,(R (R Z5537 u93 93) u102 102),Z2295,Z2295⟩,⟨(R u126 Z3198 126),Z6264,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4416 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1658 u94 94),(R (R Z5130 u36 36) u84 84),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2463,(R Z5647 u117 117),Z2463,Z2463⟩,⟨Z3458,Z6664,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,Z6931,(R u65 Z33 65)⟩,⟨(R u90 Z910 90),Z4602,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1992 7),(R Z5259 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2738,Z5797,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z326 71),Z4084,Z7388,(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),(R Z4918 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2188 u122 122),Z5471,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2936 57),Z6040,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4315 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1390 u95 95),(R Z5058 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2334,(R Z5567 u93 93),Z2334,Z2334⟩,⟨Z3318,Z6336,Z3318,Z3318⟩⟩,⟨⟨Z683,Z4446,Z683,Z683⟩,⟨(R Z1735 u36 36),(R Z5150 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2497,(R Z5673 u36 36),Z2497,Z2497⟩,⟨Z3522,Z6752,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,Z7022,(R u65 Z66 65)⟩,⟨Z971,(R Z4636 u117 117),Z971,Z971⟩,⟨(R Z2054 u8 8),Z5305,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u62 Z2792 62),(R Z5832 u117 117),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z387,(R (R Z4134 u84 84) u93 93),(R Z7568 u28 28),Z387⟩,⟨Z1183,(R Z4966 u93 93),Z1183,Z1183⟩,⟨(R Z2239 u99 99),Z5492,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z2963 121),Z6108,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4348,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u31 Z1458 31),(R Z5094 u84 84),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u62 Z2365 62),(R Z5591 u36 36),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,Z6432,Z3372,Z3372⟩⟩,⟨⟨(R Z754 u95 95),(R Z4475 u36 36),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u36 36),(R Z5172 u84 84),(R (R u35 (R Z1787 u3 3) 35) u36 36),(R (R u35 (R Z1787 u3 3) 35) u36 36)⟩,⟨Z2560,(R Z5700 u36 36),Z2560,Z2560⟩,⟨Z3596,Z6806,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3854,Z7227,(R u76 Z185 76)⟩,⟨Z1041,Z4668,Z1041,Z1041⟩,⟨(R u57 Z2086 57),(R Z5431 u36 36),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2842 63),(R Z5869 u117 117),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4166 u84 84),Z7637,(R u65 Z430 65)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z4997 u36 36),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2274,(R Z5515 u93 93),Z2274,Z2274⟩,⟨(R u121 Z3059 121),Z6188,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4380 u93 93) u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5112 u84 84) u93 93),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2428,Z5618,Z2428,Z2428⟩,⟨Z3417,Z6520,Z3417,Z3417⟩⟩,⟨⟨Z799,(R Z4526 u102 102),Z799,Z799⟩,⟨Z1874,Z5209,Z1874,Z1874⟩,⟨Z2626,(R Z5735 u102 102),Z2626,Z2626⟩,⟨Z3644,(R Z6844 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R Z6907 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4571,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1940,Z5241,Z1940,Z1940⟩,⟨(R u52 Z2679 52),Z5769,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R Z296 u102 102),(R Z3927 u36 36),Z7339,(R Z296 u102 102)⟩,⟨Z1101,Z4724,Z1101,Z1101⟩,⟨Z2161,(R Z5455 u102 102),Z2161,Z2161⟩,⟨Z2912,Z5984,Z2912,Z2912⟩⟩,⟨⟨(R u90 Z483 90),Z4216,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5033,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2310,(R Z5548 u93 93),Z2310,Z2310⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6280,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z654,(R Z4427 u102 102),Z654,Z654⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R (R Z5134 u36 36) u84 84) u117 117),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R Z2478 u64 64),(R (R Z5656 u36 36) u102 102),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3472,Z6685,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3752,Z6959,(R u1 Z37 1)⟩,⟨Z926,Z4610,Z926,Z926⟩,⟨(R u71 Z2007 71),(R Z5263 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2744 u61 61),Z5804,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4100,Z7423,(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1128 u94 94),Z4929,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2196,(R Z5477 u117 117),Z2196,Z2196⟩,⟨(R u57 Z2945 57),Z6052,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,Z4320,Z535,Z535⟩,⟨(R u90 Z1421 90),(R (R Z5062 u84 84) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2344,(R Z5574 u93 93),Z2344,Z2344⟩,⟨Z3323,Z6356,Z3323,Z3323⟩⟩,⟨⟨Z696,Z4451,Z696,Z696⟩,⟨Z1746,(R Z5155 u84 84),Z1746,Z1746⟩,⟨Z2503,(R Z5678 u36 36),Z2503,Z2503⟩,⟨Z3531,Z6766,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,Z7056,(R u65 Z70 65)⟩,⟨(R u52 Z977 52),Z4644,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2064,(R Z5418 u93 93),Z2064,Z2064⟩,⟨Z2825,Z5840,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4142 u36 36) u84 84),Z7585,(R u1 Z401 1)⟩,⟨Z1193,(R Z4973 u93 93),Z1193,Z1193⟩,⟨Z2243,(R Z5499 u117 117),Z2243,Z2243⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6124,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4356 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 Z1504 62),(R (R Z5098 u84 84) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2380 126),(R Z5596 u36 36),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,Z6452,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z4487 u36 36),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R Z5176 u84 84),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2596,(R Z5709 u102 102),Z2596,Z2596⟩,⟨Z3613,Z6815,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R Z7297 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z4680 u117 117),Z1049,Z1049⟩,⟨(R u57 Z2097 57),Z5435,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z5894,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z447,(R (R Z4176 u84 84) u117 117),(R Z7693 u28 28),Z447⟩,⟨Z1235,(R Z5004 u102 102),Z1235,Z1235⟩,⟨(R u76 Z2278 76),(R Z5519 u93 93),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6213,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z609,(R Z4391 u93 93),Z609,Z609⟩,⟨Z1606,(R Z5117 u84 84),Z1606,Z1606⟩,⟨Z2434,Z5626,Z2434,Z2434⟩,⟨Z3425,(R Z6548 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z804,(R Z4535 u102 102),Z804,Z804⟩,⟨Z1885,Z5215,Z1885,Z1885⟩,⟨(R u35 Z2632 35),(R Z5741 u102 102),(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3651,Z6884,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3671,Z6889,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z4547 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1908,(R (R Z5223 u36 36) u93 93),Z1908,Z1908⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z5748 u102 102) u117 117),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3874,Z7321,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z4695 u117 117),Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z5440,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,Z5930,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z467 76),(R Z4183 u84 84),(R Z7765 u28 28),(R u76 Z467 76)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5010 u102 102),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2283 76),(R (R Z5526 u36 36) u93 93),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6236,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4404 u93 93),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5122 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2450 u127 127),Z5636,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3443,Z6608,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,Z6921,(R u65 Z26 65)⟩,⟨Z887,Z4582,Z887,Z887⟩,⟨Z1950,(R Z5248 u36 36),Z1950,Z1950⟩,⟨(R u52 (R Z2691 u36 36) 52),Z5777,(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4067 u93 93),(R Z7356 u28 28),(R u7 Z316 7)⟩,⟨Z1108,(R (R Z4910 u84 84) u102 102),Z1108,Z1108⟩,⟨Z2173,(R (R Z5460 u102 102) u117 117),Z2173,Z2173⟩,⟨(R Z2925 u116 116),Z6016,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z4235,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1369,Z5040,Z1369,Z1369⟩,⟨(R Z2320 u61 61),(R Z5559 u93 93),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3301 126),Z6300,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z667,Z4435,Z667,Z667⟩,⟨(R u65 Z1695 65),(R (R Z5141 u84 84) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2485,(R Z5664 u36 36),Z2485,Z2485⟩,⟨Z3500,Z6713,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z6974,(R u1 Z42 1)⟩,⟨(R Z943 u3 3),Z4624,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2023 71),Z5275,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2780 62),Z5817,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4112,Z7495,(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z4952 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z5483,Z2212,Z2212⟩,⟨(R u121 Z2956 121),Z6080,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4332,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1430 76),(R Z5071 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2351 62),(R (R Z5581 u93 93) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,Z6392,Z3337,Z3337⟩⟩,⟨⟨(R Z704 u94 94),Z4460,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1759 u102 102),(R Z5162 u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2512 57),(R Z5690 u36 36),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,(R Z6783 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z7095,Z141⟩,⟨(R u52 Z989 52),Z4656,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R Z2077 u102 102),(R Z5423 u93 93),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u63 Z2830 63),Z5855,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4152 u84 84),(R Z7593 u28 28),(R u65 Z415 65)⟩,⟨(R Z1205 u8 8),(R Z4987 u117 117),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R (R Z2266 u12 12) u36 36),Z5506,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6156,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4370 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u62 Z1520 62),(R (R Z5105 u84 84) u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2396 u102 102),(R Z5606 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3386,Z6476,Z3386,Z3386⟩⟩,⟨⟨Z788,(R Z4504 u36 36),Z788,Z788⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z5183 u84 84) u117 117),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R Z2611 u122 122),(R Z5715 u102 102),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3620,Z6823,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,Z6895,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4559,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u52 Z2667 52),Z5755,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z267,Z3878,Z7327,Z267⟩,⟨Z1082,Z4703,Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R Z5447 u36 36),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u52 Z2885 52),Z5956,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z473,(R Z4200 u93 93),Z473,Z473⟩,⟨(R u121 Z1277 121),Z5018,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),(R (R Z5532 u93 93) u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6252,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4412 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R (R Z5127 u36 36) u84 84) u102 102),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2454,(R Z5643 u117 117),Z2454,Z2454⟩,⟨Z3451,Z6656,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,Z6927,(R u65 Z30 65)⟩,⟨(R u90 Z907 90),Z4594,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1986 7),(R Z5255 u36 36),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2729,Z5789,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z320 71),(R Z4074 u36 36),Z7371,(R u71 Z320 71)⟩,⟨Z1115,(R Z4915 u84 84),Z1115,Z1115⟩,⟨(R Z2185 u122 122),Z5467,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2929 u116 116),Z6029,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4247,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1387,Z5049,Z1387,Z1387⟩,⟨Z2325,(R Z5563 u93 93),Z2325,Z2325⟩,⟨(R u126 Z3305 126),(R Z6312 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z678,Z4442,Z678,Z678⟩,⟨Z1712,(R (R Z5145 u84 84) u102 102),Z1712,Z1712⟩,⟨Z2491,(R Z5669 u36 36),Z2491,Z2491⟩,⟨Z3506,Z6728,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,Z6986,(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z4631,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2044,(R Z5294 u117 117),Z2044,Z2044⟩,⟨(R u62 Z2787 62),Z5826,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4124 u84 84),(R Z7512 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z4960,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2236 u99 99),Z5488,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z2960 121),Z6092,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4342,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1439 76),(R (R Z5091 u84 84) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2360 62),(R Z5588 u36 36),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3355,(R Z6409 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4471 u36 36) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1763 u102 102),(R Z5167 u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2542 121),(R Z5696 u36 36),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z6800,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),Z3830,Z7114,(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨Z1028,Z4664,Z1028,Z1028⟩,⟨Z2081,(R (R Z5427 u93 93) u117 117),Z2081,Z2081⟩,⟨(R u63 Z2836 63),(R Z5863 u117 117),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4162 u84 84),Z7622,(R u65 Z424 65)⟩,⟨Z1224,(R Z4992 u36 36),Z1224,Z1224⟩,⟨Z2271,(R Z5512 u93 93),Z2271,Z2271⟩,⟨(R u121 Z3047 121),Z6176,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4375 u36 36) u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u31 Z1558 31),(R (R Z5109 u84 84) u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u63 Z2407 63),Z5614,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3412,(R Z6496 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z795 76),(R Z4516 u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R Z5188 u84 84) u117 117),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u52 (R u35 Z2619 35) 52),(R Z5730 u102 102),(R u52 (R u35 Z2619 35) 52),(R u52 (R u35 Z2619 35) 52)⟩,⟨Z3637,Z6836,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3694,Z6900,(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z851 65),Z4566,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R Z5236 u102 102),Z1931,Z1931⟩,⟨(R u52 Z2673 52),Z5765,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z287,Z3882,Z7335,Z287⟩,⟨Z1097,(R Z4715 u117 117),Z1097,Z1097⟩,⟨Z2151,(R Z5451 u36 36),Z2151,Z2151⟩,⟨(R Z2902 u64 64),Z5972,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4210 u102 102),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5029,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2297,(R (R (R Z5538 u93 93) u102 102) u117 117),Z2297,Z2297⟩,⟨(R u126 Z3201 126),Z6272,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4422 u36 36),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1659,(R (R Z5131 u36 36) u84 84),Z1659,Z1659⟩,⟨Z2472,(R Z5648 u117 117),Z2472,Z2472⟩,⟨Z3469,Z6672,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z6934,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),Z4603,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5260 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2740 u61 61),(R Z5798 u117 117),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4088,Z7391,(R u71 Z327 71)⟩,⟨(R Z1124 u94 94),(R Z4919 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,Z5473,Z2189,Z2189⟩,⟨(R u57 Z2937 57),Z6041,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4316 u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1391,(R (R Z5059 u84 84) u93 93),Z1391,Z1391⟩,⟨Z2336,(R Z5569 u93 93),Z2336,Z2336⟩,⟨Z3319,Z6340,Z3319,Z3319⟩⟩,⟨⟨Z687,Z4447,Z687,Z687⟩,⟨(R Z1736 u36 36),(R Z5151 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2498,(R Z5674 u36 36),Z2498,Z2498⟩,⟨Z3524,(R Z6754 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,Z7023,(R u65 Z67 65)⟩,⟨Z973,Z4639,Z973,Z973⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z5307 u117 117),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u126 Z2809 126),(R Z5833 u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4136 u84 84) u93 93),Z7577,(R u1 Z389 1)⟩,⟨Z1187,(R (R Z4967 u36 36) u93 93),Z1187,Z1187⟩,⟨(R Z2240 u99 99),(R Z5495 u117 117),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6112,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z583 76),Z4351,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u31 Z1459 31),(R Z5095 u84 84),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u62 Z2367 62),(R Z5592 u36 36),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,Z6436,Z3373,Z3373⟩⟩,⟨⟨Z758,(R Z4478 u36 36),Z758,Z758⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u36 36),(R Z5173 u84 84),(R (R u35 (R Z1788 u3 3) 35) u36 36),(R (R u35 (R Z1788 u3 3) 35) u36 36)⟩,⟨(R u52 Z2572 52),(R (R Z5702 u36 36) u117 117),(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3609,Z6807,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3858,(R Z7251 u28 28),(R Z190 u84 84)⟩,⟨Z1044,Z4675,Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R Z5432 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2848,Z5874,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z431 65),(R Z4168 u84 84),(R Z7646 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z4999 u36 36),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u76 Z2275 76),(R Z5516 u93 93),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3060 121),Z6192,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z599,(R Z4384 u93 93),Z599,Z599⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z5113 u84 84) u93 93),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2429,Z5622,Z2429,Z2429⟩,⟨Z3420,Z6521,Z3420,Z3420⟩⟩,⟨⟨Z800,(R Z4528 u102 102),Z800,Z800⟩,⟨Z1876,(R Z5210 u36 36),Z1876,Z1876⟩,⟨(R u35 Z2629 35),(R Z5736 u102 102),(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3645,(R Z6845 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z6911,(R u65 Z22 65)⟩,⟨Z859,(R Z4575 u117 117),Z859,Z859⟩,⟨Z1943,(R Z5243 u117 117),Z1943,Z1943⟩,⟨(R u52 Z2681 52),Z5771,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4050 u84 84),Z7340,(R Z297 u102 102)⟩,⟨Z1102,(R Z4904 u84 84),Z1102,Z1102⟩,⟨Z2162,(R Z5456 u102 102),Z2162,Z2162⟩,⟨Z2913,Z5988,Z2913,Z2913⟩⟩,⟨⟨(R u90 Z485 90),Z4220,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5034,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2313,(R Z5549 u93 93),Z2313,Z2313⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6281,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z657,(R Z4428 u102 102),Z657,Z657⟩,⟨(R u35 (R u1 Z1674 1) 35),(R (R Z5135 u36 36) u84 84),(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨(R Z2480 u64 64),(R (R Z5658 u36 36) u102 102),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3475,Z6688,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3753,(R Z6961 u28 28),(R u1 Z38 1)⟩,⟨(R Z938 u3 3),Z4612,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2012 71),(R (R Z5264 u102 102) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2745 u61 61),Z5805,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4103,(R Z7449 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z4931,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u35 Z2198 35),Z5478,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u57 Z2947 57),Z6056,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z538,(R Z4322 u36 36),Z538,Z538⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5063 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2345,(R Z5575 u93 93),Z2345,Z2345⟩,⟨Z3324,Z6360,Z3324,Z3324⟩⟩,⟨⟨(R Z699 u94 94),Z4452,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1752,(R Z5157 u84 84),Z1752,Z1752⟩,⟨Z2504,(R Z5680 u36 36),Z2504,Z2504⟩,⟨Z3533,Z6767,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R Z7058 u28 28),(R u65 Z71 65)⟩,⟨(R u52 Z980 52),Z4650,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2073,(R (R Z5419 u36 36) u93 93),Z2073,Z2073⟩,⟨Z2826,Z5841,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4144 u36 36) u84 84),Z7587,(R u1 Z402 1)⟩,⟨Z1195,(R (R Z4975 u93 93) u117 117),Z1195,Z1195⟩,⟨Z2245,Z5500,Z2245,Z2245⟩,⟨Z3018,Z6128,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z587 76),Z4360,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1509 62),(R Z5099 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2384 126),(R Z5598 u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3380,(R Z6453 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z4491 u36 36),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1855,(R Z5178 u84 84),Z1855,Z1855⟩,⟨Z2605,(R Z5710 u102 102),Z2605,Z2605⟩,⟨Z3615,Z6817,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,Z7303,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1070 u87 87) u93 93),Z4683,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u57 Z2099 57),Z5436,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2874 u87 87) u117 117),Z5898,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨Z458,(R Z4178 u84 84),Z7719,Z458⟩,⟨(R u57 Z1248 57),(R Z5005 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2279,(R (R Z5522 u36 36) u93 93),Z2279,Z2279⟩,⟨(R (R Z3119 u116 116) u122 122),Z6216,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z618,(R Z4392 u93 93),Z618,Z618⟩,⟨(R u31 Z1608 31),(R Z5118 u84 84),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2438,Z5627,Z2438,Z2438⟩,⟨Z3427,(R Z6552 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z808,(R Z4536 u102 102),Z808,Z808⟩,⟨Z1888,Z5216,Z1888,Z1888⟩,⟨Z2652,(R (R Z5743 u102 102) u117 117),Z2652,Z2652⟩,⟨Z3661,Z6885,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,Z6890,(R u1 Z7 1)⟩,⟨(R u1 Z828 1),(R Z4548 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1919 u102 102),(R (R Z5224 u93 93) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z5750 u102 102),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R Z7322 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z4696 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2121 121),Z5441,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u52 Z2879 52),Z5934,(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4184 u84 84),(R Z7767 u28 28),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5012,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2284 76),(R (R Z5527 u36 36) u93 93),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3191 62),Z6240,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z626,(R (R Z4407 u93 93) u117 117),Z626,Z626⟩,⟨Z1649,(R (R Z5123 u84 84) u117 117),Z1649,Z1649⟩,⟨(R Z2451 u127 127),Z5638,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3445,Z6620,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3727,(R Z6922 u28 28),(R u65 Z27 65)⟩,⟨(R u90 Z895 90),Z4583,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1977,(R Z5251 u36 36),Z1977,Z1977⟩,⟨(R u52 (R Z2692 u36 36) 52),Z5780,(R u52 (R Z2692 u36 36) 52),(R u52 (R Z2692 u36 36) 52)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15),(R Z4068 u93 93),(R Z7358 u28 28),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15)⟩,⟨Z1109,(R Z4911 u84 84),Z1109,Z1109⟩,⟨Z2177,(R Z5461 u102 102),Z2177,Z2177⟩,⟨(R Z2926 u116 116),Z6017,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4236,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1375,Z5044,Z1375,Z1375⟩,⟨(R Z2321 u61 61),(R Z5560 u93 93),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3302 126),Z6304,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z675,Z4436,Z675,Z675⟩,⟨(R u65 Z1703 65),(R (R Z5142 u84 84) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,(R Z5665 u36 36),Z2487,Z2487⟩,⟨Z3501,Z6715,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z6976,(R u1 Z44 1)⟩,⟨Z958,Z4627,Z958,Z958⟩,⟨(R Z2024 u99 99),Z5277,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u62 Z2781 62),Z5821,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4115,Z7500,(R u71 Z366 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z4954 u36 36),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2216,(R Z5484 u117 117),Z2216,Z2216⟩,⟨(R u121 Z2957 121),Z6081,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4334,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5088 u84 84) u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2354 62),(R (R Z5582 u93 93) u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,Z6400,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z733 71),Z4462,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1760 u102 102),(R Z5163 u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2518 57),(R Z5691 u36 36),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z6793,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z3824,(R Z7097 u28 28),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1023,(R Z4660 u117 117),Z1023,Z1023⟩,⟨(R Z2078 u102 102),(R Z5424 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2832,(R Z5857 u117 117),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z418 65),(R Z4154 u84 84),(R Z7594 u28 28),(R u65 Z418 65)⟩,⟨(R Z1206 u8 8),Z4988,(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5509 u36 36) u93 93),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6160,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4371 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u31 Z1554 31),(R (R Z5106 u84 84) u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2401,Z5610,Z2401,Z2401⟩,⟨Z3388,Z6480,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z790 76),(R Z4506 u36 36),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1866 u99 99),(R Z5184 u84 84),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5725 u102 102),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3632,Z6826,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,Z6896,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4560,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1923 u117 117),(R Z5232 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u52 Z2668 52),Z5758,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z268 u8 8),Z3879,Z7331,(R Z268 u8 8)⟩,⟨Z1086,Z4704,Z1086,Z1086⟩,⟨(R u121 Z2128 121),(R Z5448 u36 36),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2888,Z5960,Z2888,Z2888⟩⟩,⟨⟨(R u90 Z476 90),Z4203,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1316 90),Z5019,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u76 Z2288 76),(R (R Z5534 u93 93) u102 102),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3195 126),(R Z6253 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z647,(R Z4414 u93 93),Z647,Z647⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z5128 u36 36) u84 84),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2459,Z5644,Z2459,Z2459⟩,⟨Z3455,Z6660,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z6928,(R u65 Z31 65)⟩,⟨(R u90 Z908 90),Z4595,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1987 7),(R Z5256 u36 36),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2731,Z5794,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z322 71),(R Z4080 u102 102),Z7383,(R u71 Z322 71)⟩,⟨Z1118,(R Z4916 u84 84),Z1118,Z1118⟩,⟨(R Z2186 u122 122),(R Z5469 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2930 u116 116),Z6032,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u76 Z522 76),Z4248,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1388 u95 95),(R Z5052 u117 117),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2330,(R Z5564 u93 93),Z2330,Z2330⟩,⟨(R u126 Z3306 126),Z6328,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z679,Z4443,Z679,Z679⟩,⟨Z1729,(R (R Z5146 u84 84) u102 102),Z1729,Z1729⟩,⟨Z2493,(R Z5670 u36 36),Z2493,Z2493⟩,⟨Z3519,Z6742,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R Z6995 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z4632,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z5299 u117 117),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u62 Z2789 62),(R Z5828 u117 117),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4131 u84 84),Z7521,(R u71 Z370 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z4961,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2237 u99 99),(R Z5490 u117 117),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z2961 121),Z6100,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4343,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u31 Z1449 31),(R Z5092 u84 84),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u62 Z2362 62),(R Z5589 u36 36),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,(R Z6412 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4472 u36 36) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u102 102),(R Z5169 u84 84),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2547 121),(R (R Z5698 u36 36) u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z6803,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u36 36),Z3833,(R Z7133 u28 28),(R (R (R (R Z166 u3 3) u8 8) u12 12) u36 36)⟩,⟨Z1032,Z4666,Z1032,Z1032⟩,⟨(R Z2082 u102 102),(R Z5428 u93 93),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2838,(R Z5864 u117 117),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z427 65),(R Z4163 u84 84),Z7627,(R u65 Z427 65)⟩,⟨Z1228,(R Z4994 u36 36),Z1228,Z1228⟩,⟨(R u76 Z2272 76),(R Z5513 u93 93),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3048 121),Z6180,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4376 u36 36) u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z5110 u84 84) u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u63 Z2413 63),Z5615,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3413,Z6512,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z796 76),(R Z4523 u102 102),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1870 u116 116),(R Z5190 u84 84),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2620 52),(R Z5732 u102 102),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3641,Z6838,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,Z6901,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4567,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1936,Z5239,Z1936,Z1936⟩,⟨(R u52 Z2675 52),Z5766,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z294,Z3884,Z7337,Z294⟩,⟨Z1098,(R Z4716 u117 117),Z1098,Z1098⟩,⟨Z2157,(R Z5452 u36 36),Z2157,Z2157⟩,⟨Z2907,Z5976,Z2907,Z2907⟩⟩,⟨⟨(R u76 Z481 76),(R Z4212 u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5030,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2304,(R (R Z5540 u93 93) u102 102),Z2304,Z2304⟩,⟨(R u126 Z3202 126),Z6273,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z652,(R Z4423 u36 36),Z652,Z652⟩,⟨(R u35 (R u1 Z1663 1) 35),(R (R Z5132 u36 36) u84 84),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R Z2475 u64 64),Z5650,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3470,Z6677,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z6940,Z35⟩,⟨Z917,(R Z4607 u117 117),Z917,Z917⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z5261 u102 102),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R Z2741 u61 61),Z5799,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4092,Z7394,(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),(R Z4923 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u35 Z2191 35),Z5474,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R u57 Z2939 57),Z6044,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4318,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1392 u95 95),(R Z5060 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2339,(R Z5570 u93 93),Z2339,Z2339⟩,⟨Z3321,Z6348,Z3321,Z3321⟩⟩,⟨⟨Z689,Z4448,Z689,Z689⟩,⟨Z1740,(R Z5152 u84 84),Z1740,Z1740⟩,⟨Z2501,(R Z5675 u36 36),Z2501,Z2501⟩,⟨Z3527,Z6758,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,Z7024,(R u65 Z68 65)⟩,⟨(R u52 Z974 52),Z4640,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2061,(R Z5308 u117 117),Z2061,Z2061⟩,⟨(R u126 Z2813 126),Z5835,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4138 u84 84),(R Z7578 u28 28),(R u1 Z392 1)⟩,⟨Z1189,(R (R Z4968 u93 93) u102 102),Z1189,Z1189⟩,⟨(R Z2241 u99 99),Z5496,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6116,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z584 76),Z4352,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u31 Z1461 31),(R Z5096 u84 84),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u62 Z2368 62),(R Z5593 u36 36),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,Z6440,Z3375,Z3375⟩⟩,⟨⟨Z774,(R Z4484 u36 36),Z774,Z774⟩,⟨(R (R u35 (R Z1789 u3 3) 35) u36 36),(R (R Z5174 u84 84) u117 117),(R (R u35 (R Z1789 u3 3) 35) u36 36),(R (R u35 (R Z1789 u3 3) 35) u36 36)⟩,⟨(R u52 Z2576 52),(R (R Z5703 u36 36) u117 117),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3610,(R Z6808 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z194,Z3859,(R Z7254 u28 28),Z194⟩,⟨Z1046,Z4676,Z1046,Z1046⟩,⟨(R u57 Z2091 57),Z5433,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2857,Z5878,Z2857,Z2857⟩⟩,⟨⟨Z436,(R Z4171 u84 84),(R Z7648 u28 28),Z436⟩,⟨(R Z1232 u87 87),(R Z5000 u36 36),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2276,(R (R Z5517 u93 93) u117 117),Z2276,Z2276⟩,⟨Z3071,(R Z6196 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z605,(R Z4387 u93 93),Z605,Z605⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5115 u36 36) u84 84),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2431,Z5623,Z2431,Z2431⟩,⟨Z3422,Z6524,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z801 76),(R Z4531 u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1877,(R Z5211 u102 102),Z1877,Z1877⟩,⟨(R u35 Z2630 35),(R (R Z5739 u102 102) u117 117),(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3647,Z6870,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,Z6918,(R u65 Z23 65)⟩,⟨Z864,(R Z4576 u117 117),Z864,Z864⟩,⟨Z1945,Z5244,Z1945,Z1945⟩,⟨(R u52 Z2684 52),Z5772,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4052 u84 84),Z7342,(R Z298 u102 102)⟩,⟨Z1103,(R Z4906 u84 84),Z1103,Z1103⟩,⟨Z2164,(R Z5457 u102 102),Z2164,Z2164⟩,⟨Z2914,(R Z5992 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u90 Z486 90),Z4224,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1341,Z5036,Z1341,Z1341⟩,⟨(R Z2316 u61 61),(R Z5551 u93 93),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6284,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z661,Z4431,Z661,Z661⟩,⟨(R u35 (R u1 Z1675 1) 35),(R (R Z5136 u36 36) u84 84),(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,⟨Z2481,(R (R (R Z5659 u36 36) u102 102) u117 117),Z2481,Z2481⟩,⟨Z3488,Z6692,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,Z6965,(R u1 Z39 1)⟩,⟨(R Z940 u3 3),Z4614,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2013 71),(R Z5265 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2772,Z5808,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z362 71),Z4104,Z7489,(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z4932,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u35 Z2204 35),Z5479,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6057,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z545,(R Z4324 u36 36),Z545,Z545⟩,⟨(R u90 Z1424 90),(R Z5065 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2346,(R (R Z5577 u93 93) u117 117),Z2346,Z2346⟩,⟨Z3326,(R Z6364 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z701 u94 94),(R Z4455 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1753,(R Z5158 u84 84),Z1753,Z1753⟩,⟨Z2505,(R Z5685 u36 36),Z2505,Z2505⟩,⟨Z3534,Z6771,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3808,Z7062,(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,Z4652,Z982,Z982⟩,⟨Z2074,(R (R Z5420 u93 93) u102 102),Z2074,Z2074⟩,⟨(R u63 Z2827 63),Z5844,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4146 u84 84) u102 102),(R Z7589 u28 28),(R u1 Z404 1)⟩,⟨Z1197,(R Z4976 u93 93),Z1197,Z1197⟩,⟨Z2248,Z5501,Z2248,Z2248⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6148,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z588 76),Z4362,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 Z1510 62),(R Z5100 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2386 126),(R Z5600 u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,(R Z6456 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z4494 u36 36),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1857,(R (R Z5179 u84 84) u117 117),Z1857,Z1857⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5711 u102 102),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3617,Z6818,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,Z7306,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4684,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2112 121),Z5437,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z5902,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4179 u84 84),Z7731,(R (R Z461 u12 12) u26 26)⟩,⟨(R u57 Z1250 57),(R Z5006 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2280,(R (R Z5523 u36 36) u93 93),Z2280,Z2280⟩,⟨(R Z3120 u122 122),Z6220,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4396 u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u31 Z1609 31),(R Z5119 u84 84),(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨Z2440,(R Z5628 u117 117),Z2440,Z2440⟩,⟨Z3428,(R Z6556 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z811,(R (R Z4539 u102 102) u117 117),Z811,Z811⟩,⟨Z1893,Z5219,Z1893,Z1893⟩,⟨Z2657,(R Z5744 u102 102),Z2657,Z2657⟩,⟨Z3663,Z6886,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41853 ok41853)
