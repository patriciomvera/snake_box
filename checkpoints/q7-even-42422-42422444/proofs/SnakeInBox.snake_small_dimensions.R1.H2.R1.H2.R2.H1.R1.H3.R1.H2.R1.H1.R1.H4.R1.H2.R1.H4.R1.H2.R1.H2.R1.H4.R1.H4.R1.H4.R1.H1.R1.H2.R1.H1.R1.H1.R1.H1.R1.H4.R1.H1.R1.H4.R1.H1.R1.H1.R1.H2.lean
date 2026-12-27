import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s26362 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035940071326973963) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 1053942375477182518) (lf 1384489) (lf 1384489)) (node (lf 130306155323595) (lf 1103496269055787046) (lf 130306155323595) (lf 130306155323595)) (lf 3383707)) (node (node (lf 1400971) (lf 819740899860201500) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 8265096213702441074752) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 7305658325498614562824) (lf 119311307415701) (lf 119311307415701)) (lf 3490125)) (node (node (lf 12013756563) (lf 8633941009990616088616) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161174) (lf 8053882952) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15504007363) (lf 7674728322658879438870) (lf 15504007363) (lf 15504007363)) (lf 3473789)) (node (node (lf 14966579355) (lf 954857687056285740) (lf 14966579355) (lf 14966579355)) (node (lf 55530236715075) (lf 134701583917098) (lf 55530236715075) (lf 55530236715075)) (node (lf 24696987696) (lf 1044946177378304068) (lf 24696987696) (lf 24696987696)) (lf 100062269456395))) (node (node (node (lf 1204363) (lf 123154362794070) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 918836583665827898) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966989007) (lf 127555160989744) (lf 14966989007) (lf 14966989007)) (lf 3326231)) (node (node (lf 6346382602072256233604) (lf 85767678918684) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446953) (lf 1008911876358930496) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348809) (lf 7674755336560062316552) (lf 53332287348809) (lf 53332287348809)) (lf 3490139)) (node (node (lf 12282224791) (lf 1080956277062549544) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532957909034) (lf 1035940072535146572) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15638257831) (lf 1044943975536443418) (lf 15638257831) (lf 15638257831)) (lf 774711497837576203)) (node (node (lf 1581201) (lf 8264979114614571089974) (lf 1581201) (lf 1581201)) (node (lf 56630687899719) (lf 1103503963624030216) (lf 56630687899719) (lf 56630687899719)) (lf 1007699) (lf 102261292744715))) (node (node (node (lf 11074084997) (lf 123152013983755) (lf 11074084997) (lf 11074084997)) (node (lf 129205167022243) (lf 102262635151418) (lf 129205167022243) (lf 129205167022243)) (node (lf 132505178595533) (lf 972886379418288198) (lf 132505178595533) (lf 132505178595533)) (lf 3506477)) (node (node (lf 1695883) (lf 6715389554328785485864) (lf 1695883) (lf 1695883)) (node (lf 132504104607913) (lf 112156897542216) (lf 132504104607913) (lf 132504104607913)) (node (lf 122610245066907) (lf 1044925282898968588) (lf 122610245066907) (lf 122610245066907)) (lf 3359079)) (node (node (lf 120407194837147) (lf 819749695953223724) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405487) (lf 119854821228630) (lf 106115691405487) (lf 106115691405487)) (node (lf 15906726059) (lf 1044957170347261988) (lf 15906726059) (lf 15906726059)) (lf 94562832187403)) (node (node (lf 12013887651) (lf 918834384642572342) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 1103475377126588436) (lf 44535120437257) (lf 44535120437257)) (lf 1108019663920054450) (lf 981890280943468608))) (node (node (node (lf 1630343) (lf 126452897874022) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 105558888218688) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 7231754255613330292744) (lf 14698586323) (lf 14698586323)) (lf 3522875)) (node (node (lf 1187981) (lf 8855256902879259574312) (lf 1187981) (lf 1187981)) (node (lf 12282388643) (lf 126450683002952) (lf 12282388643) (lf 12282388643)) (node (lf 1843297) (lf 1044946173620207628) (lf 1843297) (lf 1843297)) (lf 3424627)) (node (node (lf 156132597465100) (lf 864785693166534700) (lf 156132597465100) (lf 156132597465100)) (node (lf 12953575601) (lf 1053962167626055770) (lf 12953575601) (lf 12953575601)) (node (lf 16175161519) (lf 7674728333653995716650) (lf 16175161519) (lf 16175161519)) (lf 94566053412875)) (node (node (lf 1368103) (lf 8265096208204882935862) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 909811795379175450) (lf 129207314768067) (lf 129207314768067)) (lf 1007675) (lf 112155286896647)))) (node (node (node (node (lf 548875) (lf 116557292945492) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 8855491097756464660534) (lf 3288670247) (lf 3288670247)) (node (lf 1062963875027697860) (lf 1103489672254357546) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3260681)) (node (node (lf 80999653353768227677749252) (lf 8855256896282189807644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450159) (lf 8855392024062220468288) (lf 1450159) (lf 1450159)) (node (lf 1098997070629994644) (lf 7453277314084833198088) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3375445)) (node (node (lf 5704491029) (lf 92365688209448) (lf 5704491029) (lf 5704491029)) (node (lf 532535) (lf 128650914381896) (lf 532535) (lf 532535)) (node (lf 1053968771877191842) (lf 1044953870872805398) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 126452897726475)) (node (node (lf 1302685) (lf 1008900881242652716) (lf 1302685) (lf 1302685)) (node (lf 55531042054213) (lf 1103463281693196296) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177961) (lf 1044957172494745668) (lf 16175177961) (lf 16175177961)) (lf 1035927979182309430))) (node (node (node (lf 1597587) (lf 126450683002891) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 1008908577555415098) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1695947) (lf 134705745215550) (lf 1695947) (lf 1695947)) (lf 3473693)) (node (node (lf 7527046286980775231620) (lf 1035913683047874588) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 1035933474257403968) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 6272559594774731063308) (lf 66526963769429) (lf 66526963769429)) (lf 3375457)) (node (node (lf 14563860629) (lf 8486511172588747358248) (lf 14563860629) (lf 14563860629)) (node (lf 105015911276699) (lf 116554944135252) (lf 105015911276699) (lf 105015911276699)) (node (lf 132506789404841) (lf 7453250307880231714852) (lf 132506789404841) (lf 132506789404841)) (lf 864783496492089384)) (node (node (lf 1008911880251736208) (lf 837769594302578742) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 113263053914246) (lf 738667312957390860) (lf 113263053914246) (lf 113263053914246)) (lf 679987) (lf 1053944576715079738))) (node (node (node (lf 13221601413) (lf 123154362990688) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 8486511182484352008250) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178579089) (lf 134705745313866) (lf 132505178579089) (lf 132505178579089)) (lf 3244337)) (node (node (lf 1433759) (lf 774711500656181288) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320616) (lf 112158239719496) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122060489179290) (lf 7453250294686092181516) (lf 122060489179290) (lf 122060489179290)) (lf 3359083)) (node (node (lf 120409073901723) (lf 819749698234925100) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575599) (lf 128649974808662) (lf 12953575599) (lf 12953575599)) (node (lf 15772246187) (lf 7305793449980110340134) (lf 15772246187) (lf 15772246187)) (lf 954857688331354156)) (node (node (lf 6778298403) (lf 1008906378532159542) (lf 6778298403) (lf 6778298403)) (node (lf 12101460473106039078920) (lf 1103500665894404116) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 8121147479) (lf 105562176782400))) (node (node (node (lf 79791760605864921497911300) (lf 128651921129578) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577765) (lf 1035933474257174592) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 7231790284410349322248) (lf 14698569875) (lf 14698569875)) (lf 3547567)) (node (node (lf 11879456905) (lf 7822257249148155150376) (lf 11879456905) (lf 11879456905)) (node (lf 417829) (lf 119853479051336) (lf 417829) (lf 417829)) (node (lf 193520556818512) (lf 7305793440084505690132) (lf 193520556818512) (lf 193520556818512)) (lf 3375481)) (node (node (lf 10537312397) (lf 954857684640268332) (lf 10537312397) (lf 10537312397)) (node (lf 5033746499) (lf 123153356193888) (lf 5033746499) (lf 5033746499)) (node (lf 1974479) (lf 1044953872214982698) (lf 1974479) (lf 1974479)) (lf 864791188308672523)) (node (node (lf 88859811120682653817520134) (lf 1008906378532274230) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058123378647646346) (lf 1103489671851704356) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023647) (lf 116557561364552)))) (node (node (node (node (lf 1106053) (lf 1008922874092453972) (lf 1106053) (lf 1106053)) (node (lf 2751766537) (lf 7527136375461634375738) (lf 2751766537) (lf 2751766537)) (node (lf 1062963875027648652) (lf 1103500667370799146) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3326221)) (node (node (lf 112709673787525) (lf 864776895194464284) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 105559827857472) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 7305793433487435923464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3490133)) (node (node (lf 14295408773) (lf 8486421100596199784488) (lf 14295408773) (lf 14295408773)) (node (lf 8120623145) (lf 112156897624140) (lf 8120623145) (lf 8120623145)) (node (lf 1603336999258325028) (lf 7453232287984164061210) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 864776899422322716)) (node (node (lf 1843359) (lf 94566053871660) (lf 1843359) (lf 1843359)) (node (lf 117111747289221) (lf 1103475376321282056) (lf 117111747289221) (lf 117111747289221)) (node (lf 16174948529) (lf 1044953874094030918) (lf 16174948529) (lf 16174948529)) (lf 100064618807350))) (node (node (node (lf 1409359877) (lf 9329115222) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1080966172667084858) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1103496271069052996) (lf 1712209) (lf 1712209)) (lf 3211559)) (node (node (lf 81605370723245044590002182) (lf 85769960734748) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 8634112159970596012096) (lf 132504104607919) (lf 132504104607919)) (node (lf 15034163412) (lf 6125012663782550487052) (lf 15034163412) (lf 15034163412)) (lf 3490145)) (node (node (lf 1220745) (lf 92367030616104) (lf 1220745) (lf 1220745)) (node (lf 104466155454618) (lf 981901275053113428) (lf 104466155454618) (lf 104466155454618)) (node (lf 131957033582760) (lf 7969786163542802956324) (lf 131957033582760) (lf 131957033582760)) (lf 92365687947275)) (node (node (lf 2886000675) (lf 864791189785149494) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 1103490769752735756) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007251) (lf 105562176553024))) (node (node (node (lf 7231862348606289805445) (lf 128649974808587) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 1053944574500438074) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966672) (lf 134705745363024) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3473717)) (node (node (lf 1187857) (lf 6863008542915004121128) (lf 1187857) (lf 1187857)) (node (lf 8855301943827363070096) (lf 116554944118856) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12913153249393488019486) (lf 1044928581433901068) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3506539)) (node (node (lf 8043618172539944263818) (lf 837764095402262572) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 128650914381910) (lf 12819325103) (lf 12819325103)) (node (lf 15906726061) (lf 7969885243834116915238) (lf 15906726061) (lf 15906726061)) (lf 1008900883859898412)) (node (node (lf 95119098552483) (lf 1080963973643829302) (lf 95119098552483) (lf 95119098552483)) (node (lf 99740291179273090748661770) (lf 1103490770423824406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986667575) (lf 1035933474257109003))) (node (node (node (lf 756683911430455428) (lf 131949449314315) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1062946280693907620) (lf 7822338327135587500096) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 7305586267904576503816) (lf 48933972254741) (lf 48933972254741)) (lf 3293511)) (node (node (lf 14027202705) (lf 837761897721184296) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 123152013983816) (lf 1499191) (lf 1499191)) (node (lf 15101321425) (lf 1044953870738587668) (lf 15101321425) (lf 15101321425)) (lf 3473785)) (node (node (lf 4228112407) (lf 1035922479140896812) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 1080990361923141732) (lf 15235326147) (lf 15235326147)) (node (lf 15772475567) (lf 7969930285327948841008) (lf 15772475567) (lf 15772475567)) (lf 954863185621057590)) (node (node (lf 100617059377319) (lf 100063611895862) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921869) (lf 936838890701586468) (lf 44535388921869) (lf 44535388921869)) (lf 16510599358) (lf 126450682888203)))) (node (node (node (node (lf 1597573) (lf 116556286296071) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 8265006138411358617658) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 1103490772168654896) (lf 6376005711) (lf 6376005711)) (lf 3326223)) (node (node (lf 95118293049477) (lf 8633941003393546321948) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446959) (lf 105561170034752) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777753) (lf 1044942874816839688) (lf 1777753) (lf 1777753)) (lf 3490135)) (node (node (lf 10256632915856606773254) (lf 954855486690852904) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1531963) (lf 8486511192379956658252) (lf 1531963) (lf 1531963)) (node (lf 1612353544697692198) (lf 7305676349792728727578) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 1053928081825431563)) (node (node (lf 1843357) (lf 1080958476622889004) (lf 1843357) (lf 1843357)) (node (lf 116561454579844) (lf 1103490769484300296) (lf 116561454579844) (lf 116561454579844)) (lf 1007735) (lf 864793387331960843))) (node (node (node (lf 4630618117) (lf 1053962166686400523) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 918836586618650682) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192777) (lf 134705745264708) (lf 62128917192777) (lf 62128917192777)) (lf 3195179)) (node (node (lf 1433745) (lf 1035913683048103964) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 954875276826345544) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765696389844703002698) (lf 7674539165976971395084) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3424613)) (node (node (lf 118757323341960) (lf 1080956277599633448) (lf 118757323341960) (lf 118757323341960)) (node (lf 1564735) (lf 116556286427220) (lf 1564735) (lf 1564735)) (node (lf 1630370142498865194) (lf 7674737337554715590692) (lf 1630370142498865194) (lf 1630370142498865194)) (lf 92368305848360)) (node (node (lf 15235063971) (lf 8486367065097252634678) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 1103500665357533196) (lf 48933703852103) (lf 48933703852103)) (lf 2023603) (lf 954868683179196480))) (node (node (node (lf 581639) (lf 8053882891) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 1053944575440011322) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839167571) (lf 134705745428568) (lf 5839167571) (lf 5839167571)) (lf 3391803)) (node (node (lf 3288473609) (lf 7822239234749645635624) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 116556286296136) (lf 3959873587) (lf 3959873587)) (node (lf 15101321375) (lf 1044931879968833548) (lf 15101321375) (lf 15101321375)) (lf 3441009)) (node (node (lf 15944730714125) (lf 7822284272944942678060) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084410014100092207262) (lf 1053962166686482522) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1080994218401956012) (lf 7969930279830390702118) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1053936877918584843)) (node (node (lf 774711505958748292) (lf 918834386253217846) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 120410282221763) (lf 134705744887830) (lf 120410282221763) (lf 120410282221763)) (lf 8121147481) (lf 1080969472745799744))) (node (node (node (lf 352267) (lf 774704905868115996) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8486421113790339317824) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 7305649318299359805448) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3375437)) (node (node (lf 10134659219) (lf 864783493203755048) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 123153356161096) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 7453250300183650320406) (lf 6913040483) (lf 6913040483)) (lf 3375485)) (node (node (lf 1564831) (lf 8486421102795223040044) (lf 1564831) (lf 1564831)) (node (lf 14161633475) (lf 1053968764695822438) (lf 14161633475) (lf 14161633475)) (node (lf 1892527) (lf 1044953873557159998) (lf 1892527) (lf 1892527)) (lf 981884783385329718)) (node (node (lf 6715398561535624495238) (lf 8486511180285328752694) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1495239061920104460) (lf 1103475378334548006) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3326211) (lf 9060679752))))) (node (node (node (node (node (lf 155653) (lf 1053954470104891403) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 1080963973644058678) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 1103500667102363686) (lf 130305886871749) (lf 130305886871749)) (lf 3178761)) (node (node (lf 1663115) (lf 8264961085922410414108) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 954868680830386240) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070630109380) (lf 7674593206973476683784) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3539277)) (node (node (lf 14161240211) (lf 864783495485456424) (lf 14161240211) (lf 14161240211)) (node (lf 1107986125593821334) (lf 1053968763756265544) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15504007331) (lf 1044942875756363798) (lf 15504007331) (lf 15504007331)) (lf 3506557)) (node (node (lf 12819095703) (lf 94564711579692) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021443) (lf 134703731400778) (lf 55531042021443) (lf 55531042021443)) (node (lf 202317723467824) (lf 7969930296323065118788) (lf 202317723467824) (lf 202317723467824)) (lf 100064887078966))) (node (node (node (lf 1335435) (lf 123154631229526) (lf 1335435) (lf 1335435)) (node (lf 128104984289417) (lf 954865381221662778) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712335) (lf 1103490773108179006) (lf 1712335) (lf 1712335)) (lf 3375389)) (node (node (lf 7526974222789667537028) (lf 981870486714122268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91880723694654925561987088) (lf 8634085138372831739968) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769431) (lf 7969930263337716285448) (lf 66526963769431) (lf 66526963769431)) (lf 3539291)) (node (node (lf 819742003734659206) (lf 92367030501416) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909018) (lf 1053954471044661324) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108608413863) (lf 1044953871141240858) (lf 128108608413863) (lf 128108608413863)) (lf 774711504212951080)) (node (node (lf 1843345) (lf 837769592960401462) (lf 1843345) (lf 1843345)) (node (lf 98530627489893313900199942) (lf 134705744773128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1007667) (lf 102263910334522))) (node (node (node (lf 13221568645) (lf 123154631262304) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 8634058113476532584506) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353743) (lf 1103503967784779846) (lf 132506252353743) (lf 132506252353743)) (lf 3522861)) (node (node (lf 1302663) (lf 6862963506918730334248) (lf 1302663) (lf 1302663)) (node (lf 132503030800529) (lf 1035940071326974024) (lf 132503030800529) (lf 132503030800529)) (node (lf 122610245001371) (lf 7453232280287582666764) (lf 122610245001371) (lf 122610245001371)) (lf 3408231)) (node (node (lf 102814874558611) (lf 8264961094718503436332) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575611) (lf 123152013983830) (lf 12953575611) (lf 12953575611)) (node (lf 130307900137643) (lf 1044928583178731558) (lf 130307900137643) (lf 130307900137643)) (lf 918828887084204043)) (node (node (lf 15235113123) (lf 954863182198407222) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 1103489670777962516) (lf 48933166948361) (lf 48933166948361)) (lf 2007253) (lf 981890277923356683))) (node (node (node (lf 1122313) (lf 126451891093515) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 981890277923422272) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 7453115184498247565320) (lf 14295916739) (lf 14295916739)) (lf 3277119)) (node (node (lf 11879456909) (lf 819747499211669544) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 128649974693960) (lf 12282388627) (lf 12282388627)) (node (lf 53332690018385) (lf 7969930265536739541004) (lf 53332690018385) (lf 53332690018385)) (lf 3473779)) (node (node (lf 10537361557) (lf 8486367059599694495788) (lf 10537361557) (lf 10537361557)) (node (lf 12953567408) (lf 1080983765390327898) (lf 12953567408) (lf 12953567408)) (node (lf 1974503) (lf 1044942877098541098) (lf 1974503) (lf 1974503)) (lf 94567329103916)) (node (node (lf 56628540153895) (lf 954863183272247350) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 134705744920602) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3113082) (lf 112155286896651)))) (node (node (node (node (lf 286739) (lf 116557561380948) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 1053942376416755766) (lf 26940786663433) (lf 26940786663433)) (node (lf 936861435992506508) (lf 1103490771766001706) (lf 936861435992506508) (lf 936861435992506508)) (lf 3293449)) (node (node (lf 81000833945388945089052676) (lf 819740902141902876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 954868682172563520) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 7674638242969750470664) (lf 52232775721031) (lf 52232775721031)) (lf 3391829)) (node (node (lf 14295408787) (lf 92367030386728) (lf 14295408787) (lf 14295408787)) (node (lf 450601) (lf 131949449314376) (lf 450601) (lf 450601)) (node (lf 55531981545509) (lf 6272631660065350516762) (lf 55531981545509) (lf 55531981545509)) (lf 774704900767711243)) (node (node (lf 12953313437) (lf 8486511174787770613804) (lf 12953313437) (lf 12953313437)) (node (lf 55530236715013) (lf 1103464381204840456) (lf 55530236715013) (lf 55530236715013)) (node (lf 16175177905) (lf 1044946177512521798) (lf 16175177905) (lf 16175177905)) (lf 1080963975187660854))) (node (node (node (lf 1597603) (lf 128649974693899) (lf 1597603) (lf 1597603)) (node (lf 1044928033423917192) (lf 102261292859450) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966972615) (lf 127556100513854) (lf 14966972615) (lf 14966972615)) (lf 3490077)) (node (node (lf 139275) (lf 85769960620060) (lf 139275) (lf 139275)) (node (lf 132503030849709) (lf 1053947873035321408) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426865737) (lf 5682272791614206427148) (lf 66526426865737) (lf 66526426865737)) (lf 3408225)) (node (node (lf 1237129) (lf 8634085125178692206632) (lf 1237129) (lf 1237129)) (node (lf 105015911211163) (lf 1053958868151484500) (lf 105015911211163) (lf 105015911211163)) (node (lf 16108036326) (lf 7969759141945038684196) (lf 16108036326) (lf 16108036326)) (lf 864783496760524840)) (node (node (lf 1335331) (lf 864791188845625398) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1103475376589717516) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13651140118577370775602) (lf 102263642062906))) (node (node (node (lf 11074183301) (lf 123153356161035) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 8855446063959214129210) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069898670284) (lf 127556905820234) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3309873)) (node (node (lf 1695903) (lf 8264916056523206393896) (lf 1695903) (lf 1695903)) (node (lf 8855234388183685070992) (lf 116554004594760) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120410617757850) (lf 7674611223571009454092) (lf 120410617757850) (lf 120410617757850)) (lf 3391851)) (node (node (lf 120409073868947) (lf 7527109346167288709164) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 131948912345174) (lf 12953575583) (lf 12953575583)) (node (lf 1062978719843958954) (lf 7674728331454972461094) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 94567328825388)) (node (node (lf 3020234789) (lf 100062269603894) (lf 3020234789) (lf 3020234789)) (node (lf 1663051) (lf 134705744871444) (lf 1663051) (lf 1663051)) (lf 8121147447) (lf 105559827677195))) (node (node (node (lf 9740205152083120300038) (lf 128650914381835) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130304007577741) (lf 1053947873035092032) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 7305577260705321746440) (lf 1744981) (lf 1744981)) (lf 3162439)) (node (node (lf 14026940553) (lf 8264979106917989695528) (lf 14026940553) (lf 14026940553)) (node (lf 417813) (lf 1035947767908483144) (lf 417813) (lf 417813)) (node (lf 193520556769360) (lf 7674728321559367811092) (lf 193520556769360) (lf 193520556769360)) (lf 3408249)) (node (node (lf 86321998758028) (lf 94563771940908) (lf 86321998758028) (lf 86321998758028)) (node (lf 13356277955) (lf 1035951067651424352) (lf 13356277955) (lf 13356277955)) (node (lf 1974447) (lf 7674728336952530599984) (lf 1974447) (lf 1974447)) (lf 100064618414134)) (node (node (lf 88859811120685952419553286) (lf 100062269718582) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478159274122) (lf 1103490771363348516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023615) (lf 123151745351691)))) (node (node (node (node (lf 1138821) (lf 116554944118795) (lf 1138821) (lf 1138821)) (node (lf 97318121824421) (lf 7822284280641524072506) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 134705745051690) (lf 1695823) (lf 1695823)) (lf 3162383)) (node (node (lf 95118293082253) (lf 7527136358968959959068) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433767) (lf 1035933474257289280) (lf 1433767) (lf 1433767)) (node (lf 103367511432038939215151126) (lf 7453367386077380771848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3539285)) (node (node (lf 117108525670533) (lf 918826691014000680) (lf 117108525670533) (lf 117108525670533)) (node (lf 532521) (lf 112158239801420) (lf 532521) (lf 532521)) (node (lf 195719848296484) (lf 1044926383350136858) (lf 195719848296484) (lf 195719848296484)) (lf 85771235688476)) (node (node (lf 15101075615) (lf 8634112148975479734316) (lf 15101075615) (lf 15101075615)) (node (lf 116561924366530) (lf 1103478674856214536) (lf 116561924366530) (lf 116561924366530)) (node (lf 132507057856689) (lf 1044953874765119568) (lf 132507057856689) (lf 132507057856689)) (lf 100063611633675))) (node (node (node (lf 2483101701) (lf 1008926172627337306) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 102262635036730) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 1103500669115629636) (lf 53331750395977) (lf 53331750395977)) (lf 3227943)) (node (node (lf 1187979) (lf 981870488727535644) (lf 1187979) (lf 1187979)) (node (lf 106114751766697) (lf 1035933475465379904) (lf 106114751766697) (lf 106114751766697)) (node (lf 1794139) (lf 6272586616372495335436) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 1777813) (lf 8855473075661373751336) (lf 1777813) (lf 1777813)) (node (lf 104466155389082) (lf 8486511196778003169364) (lf 104466155389082) (lf 104466155389082)) (node (lf 16108036264) (lf 1044931881579446308) (lf 16108036264) (lf 16108036264)) (lf 92368305684520)) (node (node (lf 11208532131) (lf 8043645207327418089526) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 909804098797781004) (lf 44535120453701) (lf 44535120453701)) (lf 2007219) (lf 105557948629003))) (node (node (node (lf 73735) (lf 131948912345099) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1080966172667314234) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670224) (lf 127557308473424) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3506485)) (node (node (lf 1140957193) (lf 7084369471799921393704) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1035944469373550664) (lf 1466419) (lf 1466419)) (node (lf 123710025195727) (lf 7453277316283856453644) (lf 123710025195727) (lf 123710025195727)) (lf 3285391)) (node (node (lf 8043618171440365453450) (lf 837764096744439852) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325087) (lf 131949449314390) (lf 12819325087) (lf 12819325087)) (node (lf 16175177933) (lf 8191246172719034187814) (lf 16175177933) (lf 16175177933)) (lf 94564711235595)) (node (node (lf 95119098552453) (lf 100063611781174) (lf 95119098552453) (lf 95119098552453)) (node (lf 113813212455107) (lf 1103496267982045206) (lf 113813212455107) (lf 113813212455107)) (lf 2023655) (lf 1053947874981527616))) (node (node (node (lf 1138699) (lf 131950724448368) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 918839882871832640) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522516036) (lf 7674521149379438624776) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3342663)) (node (node (lf 1543675923) (lf 864783492264230952) (lf 1543675923) (lf 1543675923)) (node (lf 4228309031) (lf 1035951066443415624) (lf 4228309031) (lf 4228309031)) (node (lf 15101272273) (lf 6125057705276382412822) (lf 15101272273) (lf 15101272273)) (lf 3506553)) (node (node (lf 6375596055) (lf 94566053642284) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 126451891093604) (lf 13624729795) (lf 13624729795)) (node (lf 1925327) (lf 7969876249829001691198) (lf 1925327) (lf 1925327)) (lf 954863185889493046)) (node (node (lf 127005875314855) (lf 981884781036519478) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336231399437) (lf 1103500666968145956) (lf 42336231399437) (lf 42336231399437)) (lf 3187075) (lf 128649974579211)))) (node (node (node (node (lf 1204359) (lf 116557293224020) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 864793389747929146) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302214727) (lf 1103496269726875696) (lf 5302214727) (lf 5302214727)) (lf 3162391)) (node (node (lf 112710479093893) (lf 864776898415689756) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605737) (lf 981890278594658368) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 7674737322161552801800) (lf 53332287348821) (lf 53332287348821)) (lf 3359067)) (node (node (lf 10256777031044682629126) (lf 954855488033030184) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576115739) (lf 1008918474770874444) (lf 34638576115739) (lf 34638576115739)) (node (lf 13208400238163494748198) (lf 7453250302382673575962) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 85770967646236)) (node (node (lf 12953297041) (lf 837769591081353270) (lf 12953297041) (lf 12953297041)) (node (lf 954875284410613892) (lf 1103492968507588616) (lf 954875284410613892) (lf 954875284410613892)) (lf 974947) (lf 102263910105146))) (node (node (node (lf 4630814725) (lf 119855828107354) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 8265096210403906191418) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553310987325458780586000) (lf 1103496271203270726) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3375405)) (node (node (lf 1695889) (lf 85769960849436) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 112155958018120) (lf 132504104607917) (lf 132504104607917)) (node (lf 12765696389844703002650) (lf 6272631652368769122316) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3457381)) (node (node (lf 1269787) (lf 7084369473998944649260) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1035944470581657684) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630370142498668586) (lf 1044943976207532068) (lf 1630370142498668586) (lf 1630370142498668586)) (lf 837764092583575563)) (node (node (lf 11476983971) (lf 8633941017687197483062) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 134705744805900) (lf 44535120453641) (lf 44535120453641)) (lf 1859795) (lf 954868683447631936))) (node (node (node (lf 1122439) (lf 9329115236) (lf 1122439) (lf 1122439)) (node (lf 1351104630041640972) (lf 1080966173204283450) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107603027) (lf 127557845344344) (lf 6107603027) (lf 6107603027)) (lf 3440955)) (node (node (lf 5435957257) (lf 819747496929968168) (lf 5435957257) (lf 5435957257)) (node (lf 3959840803) (lf 119852807929928) (lf 3959840803) (lf 3959840803)) (node (lf 14967070927) (lf 7674728317161321299980) (lf 14967070927) (lf 14967070927)) (lf 3457393)) (node (node (lf 156132597514260) (lf 864785692227010604) (lf 156132597514260) (lf 156132597514260)) (node (lf 1581121) (lf 1080983764853358682) (lf 1581121) (lf 1581121)) (node (lf 16175161575) (lf 1044953871946547238) (lf 16175161575) (lf 16175161575)) (lf 1053936880133685292)) (node (node (lf 92370051022980) (lf 8486421108292781178934) (lf 92370051022980) (lf 92370051022980)) (node (lf 129206375243971) (lf 127553416159254) (lf 129206375243971) (lf 129206375243971)) (lf 206716307161176) (lf 105562176946240))) (node (node (node (lf 614411) (lf 6863008536317934354460) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8633995066380284166208) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 7453223270889304653832) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3391821)) (node (node (lf 10403094675) (lf 8265006128515753967656) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 126450683117640) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 7674611229068567592982) (lf 7181475939) (lf 7181475939)) (lf 3391869)) (node (node (lf 1826975) (lf 8633995055385167888428) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 1080990362460094566) (lf 15235375299) (lf 15235375299)) (node (lf 1080992568866095278) (lf 7674737355146901635140) (lf 1080992568866095278) (lf 1080992568866095278)) (lf 981884783653765174)) (node (node (lf 8486285992611741450374) (lf 8634085132875273601078) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1495237412451287052) (lf 1103478676869480486) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3416479) (lf 9329115208))))) (node (node (node (node (node (lf 286725) (lf 112158239719435) (lf 286725) (lf 286725)) (node (lf 2751782949) (lf 100063612010550) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 972868787232243750) (lf 112713566560397) (lf 112713566560397)) (lf 3211529)) (node (node (lf 1155085) (lf 819740900799725596) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 8486457142587358347328) (lf 11879702695) (lf 11879702695)) (node (lf 1098997070630109332) (lf 7969741112153366380552) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3244369)) (node (node (lf 7748434236364146507923) (lf 918826688061177896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 1080990361923141704) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15772442819) (lf 7674737329858134196246) (lf 15772442819) (lf 15772442819)) (lf 3539325)) (node (node (lf 14966579351) (lf 94566053756972) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 134704670924888) (lf 46734412161093) (lf 46734412161093)) (node (lf 202317723467824) (lf 1044949475913236548) (lf 202317723467824) (lf 202317723467824)) (lf 1035927978913873974))) (node (node (node (lf 1597579) (lf 6711590923) (lf 1597579) (lf 1597579)) (node (lf 792726454291169416) (lf 102260353335354) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893198023) (lf 1103500668712976446) (lf 13893198023) (lf 13893198023)) (lf 3391773)) (node (node (lf 7527046280383705464964) (lf 1008892084880998428) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 8855446067257749012544) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882121) (lf 1044949471886704648) (lf 66526426882121) (lf 66526426882121)) (lf 3318163)) (node (node (lf 1237141) (lf 981877085797302312) (lf 1237141) (lf 1237141)) (node (lf 11585104751532957843482) (lf 1080976068808933452) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15503777959) (lf 7010510435711887654948) (lf 15503777959) (lf 15503777959)) (lf 819747500218302504)) (node (node (lf 1843393) (lf 8633913996089433210934) (lf 1843393) (lf 1843393)) (node (lf 98531217785703672605851654) (lf 693631316683603980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 811091) (lf 1035930175722176523))) (node (node (node (lf 10000375941) (lf 1035951066443415563) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 981886981401952314) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353741) (lf 134705745281094) (lf 132506252353741) (lf 132506252353741)) (lf 3178801)) (node (node (lf 1433735) (lf 7084324435803647606824) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 1053954470104891464) (lf 132504104607889) (lf 132504104607889)) (node (lf 122060489244874) (lf 7231889365801174908940) (lf 122060489244874) (lf 122060489244874)) (lf 3424615)) (node (node (lf 120407060603027) (lf 819749696892747820) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372703) (lf 123153356161110) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442827) (lf 1044931881713664038) (lf 15772442827) (lf 15772442827)) (lf 918828891312324652)) (node (node (lf 8338730055520019054755) (lf 100061330079798) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 1103490770289606676) (lf 48933703852041) (lf 48933703852041)) (lf 2023543) (lf 1008911878707740736))) (node (node (node (lf 9740061023700435124228) (lf 126453166309478) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125901) (lf 1008911876090298432) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 7674476113383164837896) (lf 14295916691) (lf 14295916691)) (lf 3350935)) (node (node (lf 14026940557) (lf 837761894499958824) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 131948912230472) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401457315920) (lf 1044953870201716748) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506547)) (node (node (lf 10537361549) (lf 864785694508711980) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 1035951066443448416) (lf 1597507) (lf 1597507)) (node (lf 16175128783) (lf 1044943976610185258) (lf 16175128783) (lf 16175128783)) (lf 837769595577647158)) (node (node (lf 88858040197222780681601030) (lf 8634031089679745056822) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634004080183119200394) (lf 1103473179177041956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2007277) (lf 112159514787912)))) (node (node (node (node (lf 548899) (lf 981901273039798283) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 1080963974181027894) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027697804) (lf 909820591472197674) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3195149)) (node (node (lf 81000834017446539126980612) (lf 837755297430192156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 981890277923536960) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 7969786148149640167432) (lf 52232775720983) (lf 52232775720983)) (lf 3424597)) (node (node (lf 10537312389) (lf 7822338313941447966760) (lf 10537312389) (lf 10537312389)) (node (lf 991287) (lf 8855392030659290234956) (lf 991287) (lf 991287)) (node (lf 195719848542276) (lf 6493992588950267789338) (lf 195719848542276) (lf 195719848542276)) (lf 819740903148535836)) (node (node (lf 15100797085) (lf 1008900882584829996) (lf 15100797085) (lf 15100797085)) (node (lf 55531042086981) (lf 1103472077786349576) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175145169) (lf 7969930297422576746566) (lf 16175145169) (lf 16175145169)) (lf 1080963975456096310))) (node (node (node (lf 7158066364012550996100) (lf 9060679766) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044931881915957384) (lf 1035930175722291258) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1695943) (lf 1103490773510832196) (lf 1695943) (lf 1695943)) (lf 3522845)) (node (node (lf 253969) (lf 918820093944234012) (lf 253969) (lf 253969)) (node (lf 106114751783081) (lf 1080969471202197568) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526963769417) (lf 6272568601973985820684) (lf 66526963769417) (lf 66526963769417)) (lf 3440993)) (node (node (lf 1777815) (lf 1008898683561574440) (lf 1777815) (lf 1777815)) (node (lf 102816351084699) (lf 116556286312532) (lf 102816351084699) (lf 102816351084699)) (node (lf 131957033582760) (lf 1044928583044513828) (lf 131957033582760) (lf 131957033582760)) (lf 918826692289069096)) (node (node (lf 2617548835) (lf 7527136373262611120182) (lf 2617548835) (lf 2617548835)) (node (lf 126457193447558) (lf 1103478675124649996) (lf 126457193447558) (lf 126457193447558)) (lf 2023669) (lf 102262634921995))) (node (node (node (lf 13221666949) (lf 123154631426144) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1008908579166224442) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 1103500669920936016) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3375413)) (node (node (lf 1695919) (lf 8855211866882985787432) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 981901273039798344) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1826911) (lf 7969759128750899150860) (lf 1826911) (lf 1826911)) (lf 3441003)) (node (node (lf 6862900449933387776138) (lf 8043618180232095678508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 8053882966) (lf 105015911309471) (lf 105015911309471)) (node (lf 16175177963) (lf 7969876236634862157862) (lf 16175177963) (lf 16175177963)) (lf 981879282806915083)) (node (node (lf 6778331173) (lf 1035927976699035702) (lf 6778331173) (lf 6778331173)) (node (lf 50033081294923) (lf 127553281941524) (lf 50033081294923) (lf 50033081294923)) (lf 7986798679) (lf 105562445217856))) (node (node (node (lf 11342520453) (lf 128652189565034) (lf 11342520453) (lf 11342520453)) (node (lf 130303739076749) (lf 1080969471201968192) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369477) (lf 7674512142180183867400) (lf 48933972369477) (lf 48933972369477)) (lf 3227975)) (node (node (lf 1450129) (lf 837761896379007016) (lf 1450129) (lf 1450129)) (node (lf 303125) (lf 1053962166686400584) (lf 303125) (lf 303125)) (node (lf 123710025179345) (lf 7674737328758622568468) (lf 123710025179345) (lf 123710025179345)) (lf 3424633)) (node (node (lf 1302559) (lf 1008900880974020652) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1053965466160939104) (lf 13624713411) (lf 13624713411)) (node (lf 1925351) (lf 7969876242132420296752) (lf 1925351) (lf 1925351)) (lf 100064886849590)) (node (node (lf 100616656707747) (lf 1035927976699150390) (lf 100616656707747) (lf 100616656707747)) (node (lf 1679437) (lf 891802894427799588) (lf 1679437) (lf 1679437)) (lf 16577716415) (lf 6711476235)))) (node (node (node (node (lf 1204357) (lf 1035944469373550603) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 864793388808405050) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465227) (lf 127554758336554) (lf 5436465227) (lf 5436465227)) (lf 3211535)) (node (node (lf 112710479126669) (lf 864776896133988380) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564847) (lf 1053947873035206720) (lf 1564847) (lf 1564847)) (node (lf 103367511405016791359471638) (lf 7674728314962298044424) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3359063)) (node (node (lf 954848892909928580) (lf 954855485751328808) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 991297) (lf 981896877006602316) (lf 991297) (lf 991297)) (node (lf 1892455) (lf 6494019610548032061466) (lf 1892455) (lf 1892455)) (lf 1008892087766876188)) (node (node (lf 1286289) (lf 1035922480349102124) (lf 1286289) (lf 1286289)) (node (lf 954875284410613892) (lf 1103486371437723656) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132506789224625) (lf 1044957173300052048) (lf 132506789224625) (lf 132506789224625)) (lf 100064887242806))) (node (node (node (lf 4630585349) (lf 119853479051275) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 8265060181606887161914) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 972885279906660420) (lf 62127843418185) (lf 62127843418185)) (lf 3260711)) (node (node (lf 1187975) (lf 8486511165991677591580) (lf 1187975) (lf 1187975)) (node (lf 97318390276241) (lf 1053947873974894656) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232909840411) (lf 6493947545257412608012) (lf 52232909840411) (lf 52232909840411)) (lf 3375461)) (node (node (lf 14563844233) (lf 1035920281325846568) (lf 14563844233) (lf 14563844233)) (node (lf 102816283967642) (lf 1008922872817385556) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925227) (lf 7305793448880598712356) (lf 1925227) (lf 1925227)) (lf 1080956278874701864)) (node (node (lf 11476967587) (lf 8265006136212335362102) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 1103496267310956556) (lf 48933166964805) (lf 48933166964805)) (lf 2023651) (lf 105562444988480))) (node (node (node (lf 188423) (lf 131950724382820) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 102262635266106) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898653840) (lf 1103503968992739416) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3522869)) (node (node (lf 3288473613) (lf 819747495990444072) (lf 3288473613) (lf 3288473613)) (node (lf 450611) (lf 1053958868151468104) (lf 450611) (lf 450611)) (node (lf 15101321435) (lf 7674638245168773726220) (lf 15101321435) (lf 15101321435)) (lf 3375473)) (node (node (lf 8043618172539877081226) (lf 864785691287486508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292335) (lf 8486511200076538052698) (lf 12819292335) (lf 12819292335)) (node (lf 16175177901) (lf 1044943976341749798) (lf 16175177901) (lf 16175177901)) (lf 94567328940076)) (node (node (lf 774711505958748292) (lf 918834385313693750) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 120410416455883) (lf 1103500666028621846) (lf 120410416455883) (lf 120410416455883)) (lf 2023607) (lf 1053947873035026443))) (node (node (node (lf 106507) (lf 756690505076899868) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 8043699256020504772672) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522515988) (lf 6272586614173472079880) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3490121)) (node (node (lf 1812111379) (lf 7527136365566029725736) (lf 1812111379) (lf 1812111379)) (node (lf 4228309015) (lf 1053965465221333064) (lf 4228309015) (lf 4228309015)) (node (lf 123709958062288) (lf 7010501420816051503126) (lf 123709958062288) (lf 123709958062288)) (lf 3187075)) (node (node (lf 1302683) (lf 918828887755554860) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 128650914381924) (lf 14161600707) (lf 14161600707)) (node (lf 1925295) (lf 1044942878440718398) (lf 1925295) (lf 1925295)) (lf 100064618528822)) (node (node (lf 127005875298467) (lf 981884782378696758) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 134705745002532) (lf 44535388872717) (lf 44535388872717)) (lf 3195139) (lf 131948912115723)))) (node (node (node (node (lf 1335431) (lf 116556286296075) (lf 1335431) (lf 1335431)) (node (lf 97318121808009) (lf 8633941019886220738618) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448523) (lf 1103500667773452336) (lf 14027448523) (lf 14027448523)) (lf 3277079)) (node (node (lf 112711552835717) (lf 918820090991411228) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672361) (lf 8634058116775067467840) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106603593) (lf 7969885227341442498568) (lf 48934106603593) (lf 48934106603593)) (lf 3391835)) (node (node (lf 10256777044238822162438) (lf 1008898681950879784) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576050203) (lf 1035940071327170636) (lf 34638576050203) (lf 34638576050203)) (node (lf 1612353544697462822) (lf 7674611231267590848538) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 85769960259595)) (node (node (lf 15100780689) (lf 7822257256844736544822) (lf 15100780689) (lf 15100780689)) (node (lf 116561924366468) (lf 1103496267042521096) (lf 116561924366468) (lf 116561924366468)) (lf 974931) (lf 954865381221548043))) (node (node (node (lf 9463472261) (lf 119854821228555) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 954865383637680186) (lf 129205167038635) (lf 129205167038635)) (node (lf 101553901283135817486237712) (lf 936857582399258694) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3440941)) (node (node (lf 1302667) (lf 1035913684256079900) (lf 1302667) (lf 1302667)) (node (lf 132503030833297) (lf 981896874993221704) (lf 132503030833297) (lf 132503030833297)) (node (lf 12765696389844702937114) (lf 7453223273088327909388) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3506533)) (node (node (lf 50031738724379) (lf 819749695013699628) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893667069982) (lf 1053958869091172436) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13355992207350703931434) (lf 1044949473765752868) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 864785690750451723)) (node (node (lf 12013854883) (lf 8855301946572114755638) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 127552745070604) (lf 48933166964745) (lf 48933166964745)) (lf 1859763) (lf 105562176667712))) (node (node (node (lf 1237127) (lf 1053968763756265483) (lf 1237127) (lf 1237127)) (node (lf 1351106279510409228) (lf 918839882200711232) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107619411) (lf 134705745477726) (lf 6107619411) (lf 6107619411)) (lf 3473723)) (node (node (lf 5436219409) (lf 8264961092519480180776) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 123151745466440) (lf 3959840787) (lf 3959840787)) (node (lf 14967070879) (lf 7969876222341210996748) (lf 14967070879) (lf 14967070879)) (lf 3482023)) (node (node (lf 156132597514252) (lf 8043645201829859950636) (lf 156132597514252) (lf 156132597514252)) (node (lf 4362592305) (lf 119854821310554) (lf 4362592305) (lf 4362592305)) (node (lf 1974507) (lf 7969786166841337839658) (lf 1974507) (lf 1974507)) (lf 1080958476085461003)) (node (node (lf 94569074278532) (lf 918834387595395126) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314784459) (lf 765696607303057434) (lf 129207314784459) (lf 129207314784459)) (lf 1007723) (lf 105561169854475))) (node (node (node (lf 1155211) (lf 7084369465202851627036) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 918839885153534016) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 7674584199774221926408) (lf 119311307530437) (lf 119311307530437)) (lf 3440973)) (node (node (lf 14161191059) (lf 864783494143279144) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 128649974808648) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7181492323) (lf 1044939577221431318) (lf 7181492323) (lf 7181492323)) (lf 3416479)) (node (node (lf 10671579287) (lf 918828890037256236) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 1080992561483350122) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974385) (lf 7969885260326791331908) (lf 1974385) (lf 1974385)) (lf 1008906381149601846)) (node (node (lf 8486322024707362447494) (lf 1008906380142968886) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1495239061920055308) (lf 1103489671985922086) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3482023) (lf 1008918476045942860))))) (node (node (node (node (node (lf 548869) (lf 112159515148364) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 1035927977907241014) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 134705745018918) (lf 114912724033677) (lf 114912724033677)) (lf 3227913)) (node (node (lf 42334217805837) (lf 8633895967397272535068) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 8634031095177303195712) (lf 12819243183) (lf 12819243183)) (node (lf 1098995421161226388) (lf 7231916385199915925512) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3342673)) (node (node (lf 1220629) (lf 954855485617012776) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 126451891093576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442787) (lf 8191246163922941165590) (lf 15772442787) (lf 15772442787)) (lf 3383707)) (node (node (lf 14966841503) (lf 981879284820557868) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 1103458883646619656) (lf 55530505183301) (lf 55530505183301)) (node (lf 202317723467824) (lf 1044953873959813188) (lf 202317723467824) (lf 202317723467824)) (lf 1035927976698888203))) (node (node (node (lf 1335443) (lf 9328951382) (lf 1335443) (lf 1335443)) (node (lf 1044931881915957412) (lf 981886979388538938) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14966972619) (lf 972881981371777086) (lf 14966972619) (lf 14966972619)) (lf 3440925)) (node (node (lf 7527046286980976582794) (lf 85768618442780) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318524526761) (lf 1008911877701107776) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287332425) (lf 1044953869933281288) (lf 53332287332425) (lf 53332287332425)) (lf 3342687)) (node (node (lf 10134659209) (lf 1008898682219397160) (lf 10134659209) (lf 10134659209)) (node (lf 11585104749883086422042) (lf 1008922871206690900) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076843046387410583718) (lf 1044926384021225508) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 837761898996252712)) (node (node (lf 15101075601) (lf 8855274924974350483510) (lf 15101075601) (lf 15101075601)) (node (lf 127007486173379) (lf 1103472078054785036) (lf 127007486173379) (lf 127007486173379)) (lf 811059) (lf 1053944574500093963))) (node (node (node (lf 11074117765) (lf 1053965465221333003) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695816810634) (lf 1008908577824047162) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085556881) (lf 127556637384774) (lf 123709085556881) (lf 123709085556881)) (lf 3211569)) (node (node (lf 1695879) (lf 7527046293573482151976) (lf 1695879) (lf 1695879)) (node (lf 7084346957107568115856) (lf 1080976068271767624) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122060489244826) (lf 7305676342096147333132) (lf 122060489244826) (lf 122060489244826)) (lf 3457383)) (node (node (lf 120409073885339) (lf 8855256905078282829868) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575607) (lf 126450683117654) (lf 12953575607) (lf 12953575607)) (node (lf 15772442795) (lf 1044939578295173158) (lf 15772442795) (lf 15772442795)) (lf 954857684640038923)) (node (node (lf 1351717) (lf 981884780365283382) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039095364) (lf 1103496267847827476) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 8121147495) (lf 1008911878976176192))) (node (node (node (lf 9740205138888510980100) (lf 1080992560946429963) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 105559827742784) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 7969624018563054534664) (lf 14698569923) (lf 14698569923)) (lf 3522881)) (node (node (lf 1187977) (lf 7527109343968265453608) (lf 1187977) (lf 1187977)) (node (lf 12550824083) (lf 8053768264) (lf 12550824083) (lf 12550824083)) (node (lf 193520556818520) (lf 7453250299084138692628) (lf 193520556818520) (lf 193520556818520)) (lf 3252619)) (node (node (lf 86322065875085) (lf 918828887084433452) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 1053965465221365856) (lf 4765294659) (lf 4765294659)) (node (lf 16175128751) (lf 7674755355251759988778) (lf 16175128751) (lf 16175128751)) (lf 864791193073483830)) (node (node (lf 88859811084653856798556166) (lf 954863184614424630) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478226456714) (lf 1103478676735262756) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1999084) (lf 116553870278667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008922873824018516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 864793387868880954) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062962225558880396) (lf 1103496269324222506) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3244301)) (node (node (lf 81000834017453136196747268) (lf 837755300651417628) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433771) (lf 1008911876090413120) (lf 1433771) (lf 1433771)) (node (lf 52232641372183) (lf 7969849198544423469064) (lf 52232641372183) (lf 52232641372183)) (lf 3473749)) (node (node (lf 14295474325) (lf 918826689671823400) (lf 14295474325) (lf 14295474325)) (node (lf 8120705079) (lf 954875279242330188) (lf 8120705079) (lf 8120705079)) (node (lf 195719848542244) (lf 7453223280784909303834) (lf 195719848542244) (lf 195719848542244)) (lf 819740903416971292)) (node (node (lf 1581215) (lf 1035922479141126188) (lf 1581215) (lf 1581215)) (node (lf 117111747289283) (lf 1103473177297993736) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175145137) (lf 1044949476047454278) (lf 16175145137) (lf 16175145137)) (lf 100063611633671))) (node (node (node (lf 872488965) (lf 8053768203) (lf 872488965) (lf 872488965)) (node (lf 1044931881915941000) (lf 1053944574500208698) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1827023) (lf 891820486613844036) (lf 1827023) (lf 1827023)) (lf 3162407)) (node (node (lf 647179) (lf 954848890963263516) (lf 647179) (lf 647179)) (node (lf 132503030849705) (lf 105561170149440) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101272277) (lf 6051225687487578062860) (lf 15101272277) (lf 15101272277)) (lf 3473761)) (node (node (lf 14563860617) (lf 1080956277062664232) (lf 14563860617) (lf 14563860617)) (node (lf 104466155454634) (lf 981901273710936148) (lf 104466155454634) (lf 104466155454634)) (node (lf 15638249640) (lf 7453277329477995986980) (lf 15638249640) (lf 15638249640)) (lf 1008898684836642856)) (node (node (lf 2885984291) (lf 7822284278442500816950) (lf 2885984291) (lf 2885984291)) (node (lf 126457663250566) (lf 1103489670241091596) (lf 126457663250566) (lf 126457663250566)) (lf 2007267) (lf 102263910498362))) (node (node (node (lf 13221798021) (lf 126450683117579) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1035930175722520634) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 1103503968455868496) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3424565)) (node (node (lf 7600842271574581133446) (lf 774711502937882664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8855301943827497287824) (lf 1008922871206674504) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 53332690034775) (lf 8191120057635816423436) (lf 53332690034775) (lf 53332690034775)) (lf 3457387)) (node (node (lf 8043492070650799079562) (lf 8264979109117012951084) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325111) (lf 126451891093590) (lf 12819325111) (lf 12819325111)) (node (lf 15906726093) (lf 7674737338654227218470) (lf 15906726093) (lf 15906726093)) (lf 1008900880973791243)) (node (node (lf 6778363941) (lf 1053942375476953142) (lf 6778363941) (lf 6778363941)) (node (lf 58829979623499) (lf 1103489670912180246) (lf 58829979623499) (lf 58829979623499)) (lf 7986798647) (lf 1035933476472012864))) (node (node (node (lf 11342585993) (lf 131950456012912) (lf 11342585993) (lf 11342585993)) (node (lf 792728653582860428) (lf 105561169920064) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 7231799291609604079624) (lf 46734814781461) (lf 46734814781461)) (lf 3260743)) (node (node (lf 1712273) (lf 8633913988392851816488) (lf 1712273) (lf 1712273)) (node (lf 169328146415636) (lf 119854821228616) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101321433) (lf 1044949472692011028) (lf 15101321433) (lf 15101321433)) (lf 3449251)) (node (node (lf 2080595991) (lf 94564711465004) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1080987063925211232) (lf 14161584323) (lf 14161584323)) (node (lf 15772475599) (lf 1044943977012838448) (lf 15772475599) (lf 15772475599)) (lf 918834388870463542)) (node (node (lf 127004935774371) (lf 1053942375477067830) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535388921925) (lf 1103496268921569316) (lf 44535388921925) (lf 44535388921925)) (lf 1827007) (lf 9328951368)))) (node (node (node (node (lf 1335429) (lf 1053958868151468043) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 8043645209526441345082) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465223) (lf 1103489672657010736) (lf 5436465223) (lf 5436465223)) (lf 3293455)) (node (node (lf 112711552868493) (lf 864776897073512476) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 1080969471202082880) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215052822) (lf 7969876220142187741192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3424599)) (node (node (lf 1237015) (lf 8265096200508301541416) (lf 1237015) (lf 1237015)) (node (lf 991273) (lf 1008918473428697164) (lf 991273) (lf 991273)) (node (lf 1612353544697692230) (lf 7231889373497756303386) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 1035913683047514123)) (node (node (lf 1581213) (lf 1053936878858616876) (lf 1581213) (lf 1581213)) (node (lf 112163408068740) (lf 1103489669972656136) (lf 112163408068740) (lf 112163408068740)) (node (lf 1085497268139327664) (lf 1044957173836922968) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 864793392096739386))) (node (node (node (lf 2483134469) (lf 1035947767908483083) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 918836585276473402) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192781) (lf 1103503967650562116) (lf 62128917192781) (lf 62128917192781)) (lf 3309863)) (node (node (lf 1302673) (lf 1008892086491807772) (lf 1302673) (lf 1302673)) (node (lf 132503030833321) (lf 1080969471739166784) (lf 132503030833321) (lf 132503030833321)) (node (lf 50033349713947) (lf 7453178237092054122508) (lf 50033349713947) (lf 50033349713947)) (lf 3391845)) (node (node (lf 1777801) (lf 1053934679835361320) (lf 1777801) (lf 1777801)) (node (lf 855786745484361882) (lf 1035944469373681748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1630370142498865226) (lf 7674728330355460833316) (lf 1630370142498865226) (lf 1630370142498865226)) (lf 92368037412904)) (node (node (lf 12013838499) (lf 864791190724673590) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 936825696562053132) (lf 40136939708425) (lf 40136939708425)) (lf 2023635) (lf 918839886428602432))) (node (node (node (lf 319495) (lf 9060679780) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 1035930176930496570) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 999917872787210328) (lf 1728595) (lf 1728595)) (lf 3359035)) (node (node (lf 5435957261) (lf 7527091329569755938856) (lf 5435957261) (lf 5435957261)) (node (lf 483379) (lf 1080980466318344264) (lf 483379) (lf 483379)) (node (lf 15101321423) (lf 7969786150348663422988) (lf 15101321423) (lf 15101321423)) (lf 3408241)) (node (node (lf 1286173) (lf 7527136367765052981292) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 1008926171352268890) (lf 12819292319) (lf 12819292319)) (node (lf 15906480301) (lf 1044946175365038118) (lf 15906480301) (lf 15906480301)) (lf 1035922479140667403)) (node (node (lf 94569275629730) (lf 8265060179407863906358) (lf 94569275629730) (lf 94569275629730)) (node (lf 129206509478091) (lf 972859991139221526) (lf 129206509478091) (lf 129206509478091)) (lf 16577781943) (lf 1053947875249963072))) (node (node (node (lf 221195) (lf 756690507358601244) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 918839883811356736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544182333624451366932) (lf 7231862342004387381256) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3342667)) (node (node (lf 1812127763) (lf 7822284270745919422504) (lf 1812127763) (lf 1812127763)) (node (lf 3691307031) (lf 1080987063388209224) (lf 3691307031) (lf 3691307031)) (node (lf 1859683) (lf 1044926383081701398) (lf 1859683) (lf 1859683)) (lf 3219847)) (node (node (lf 1302679) (lf 8265060173910305767468) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 131949449314404) (lf 15235342531) (lf 15235342531)) (node (lf 1892559) (lf 7969930293024530235454) (lf 1892559) (lf 1892559)) (lf 100064886964278)) (node (node (lf 127005875364007) (lf 1008906378800791606) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495239061920104516) (lf 127554355683364) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3318163) (lf 131950724382792)))) (node (node (node (node (lf 1597575) (lf 116557561659476) (lf 1597575) (lf 1597575)) (node (lf 128104984289445) (lf 864793391090106426) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027448519) (lf 134705745100848) (lf 14027448519) (lf 14027448519)) (lf 3293463)) (node (node (lf 112711552966797) (lf 954848888547246108) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 981890279936835648) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882133) (lf 1044943974328483848) (lf 66526426882133) (lf 66526426882133)) (lf 3473755)) (node (node (lf 12282159251) (lf 1035920280117755944) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 112158239916108) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257863) (lf 1044942876024799258) (lf 15638257863) (lf 15638257863)) (lf 85771236081692)) (node (node (lf 15101075613) (lf 8043618185729653817398) (lf 15101075613) (lf 15101075613)) (node (lf 1630279) (lf 1103500665089097736) (lf 1630279) (lf 1630279)) (lf 1007715) (lf 1008908580441292858))) (node (node (node (lf 10000343173) (lf 119856096542810) (lf 10000343173) (lf 10000343173)) (node (lf 129205167055019) (lf 102261292974138) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709085573325) (lf 1103500669249847366) (lf 123709085573325) (lf 123709085573325)) (lf 3457325)) (node (node (lf 1433739) (lf 1053928082765594652) (lf 1433739) (lf 1433739)) (node (lf 106114751733905) (lf 1008918473160097864) (lf 106114751733905) (lf 106114751733905)) (node (lf 12765696388194831515674) (lf 7969732107153134878732) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3539301)) (node (node (lf 102815008792731) (lf 7822239236948668891180) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405495) (lf 1080980466855444564) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906726091) (lf 1044953871812329508) (lf 15906726091) (lf 15906726091)) (lf 864785695783780396)) (node (node (lf 15235080355) (lf 864791192066850870) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 1103472078591655956) (lf 48933703852101) (lf 48933703852101)) (lf 1728691) (lf 105562445103168))) (node (node (node (lf 1368199) (lf 1080990361923141643) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 954868679756546112) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 6272523563778688778248) (lf 5839151123) (lf 5839151123)) (lf 3506491)) (node (node (lf 9731940489) (lf 819747497869492264) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 6711590984) (lf 12550856883) (lf 12550856883)) (node (lf 1008928926708908190) (lf 1044943974596919308) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359091)) (node (node (lf 1279038238836817932) (lf 8265006130714777223212) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 1035947769116541018) (lf 175926223028272) (lf 175926223028272)) (node (lf 16175161551) (lf 1044931881982099498) (lf 16175161551) (lf 16175161551)) (lf 94567060668460)) (node (node (lf 94569275629700) (lf 954863182332723254) (lf 94569275629700) (lf 94569275629700)) (node (lf 129207314800843) (lf 1103490770692259866) (lf 129207314800843) (lf 129207314800843)) (lf 1007707) (lf 105562445381696))) (node (node (node (lf 1269899) (lf 819740898920677404) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 954868679890862144) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 7231871349203642138632) (lf 117112149942421) (lf 117112149942421)) (lf 3457357)) (node (node (lf 10403111059) (lf 8486367057400671240232) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161190) (lf 131948912345160) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15772475619) (lf 7305793441184017317910) (lf 15772475619) (lf 15772475619)) (lf 3441021)) (node (node (lf 12819095707) (lf 8265096202707324796972) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 134701181263908) (lf 1613893) (lf 1613893)) (node (lf 24696987728) (lf 1044943978355015748) (lf 24696987728) (lf 24696987728)) (lf 1008906381418037302)) (node (node (lf 8486322024707295297670) (lf 1035927976699265078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 1103490771497566246) (lf 114912724082885) (lf 114912724082885)) (lf 3514795) (lf 112156897542155))))))
set_option maxRecDepth 524288 in
private def p26362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c0ef45f380b217ca21dc0db08751b3e4f48d9e8c3301d430c4069878a378a029c05300d10196029806480cf014c033453b8bba14ea29ec5dd0a7914e62ee85388a6f177429b44bd8bbe12f225cc5df0971079602b81e4811b01d4046408f80ea023a1d2c0590749022603a808887a301ec1e843a380b20e8a0f4c05703d1079e02b81e683d7015c0f5411b80aa046a08ec0550239022e03a808a8d8b10dc1fb43218bc20c8225fc5df097d12ee2ef84ba864f178419343258bc20c92191c5e106451ae637786e08d671bbc36246978dde1a5a33dc6ef0d7119a637e867a8c4b1bf431246678cd2199a330c6690cc1195633486548c8719a4321462d8cd218b2358c6b30d611a8635986a08d331acc34c46918d661a42340c6b30d0119d635986748c571acc31546c98dba1b3a363c6dd0d8d19fe36e867e8d771b7435d45f98e0e17e2360c7070d911a9e38386c08ccb199435346878cca1a1a2fac6f70be9178e38285e28dc71c0c2f146df8e02178a2d5c6e50b55191637185aa8bf31b7c2d5400f8bf2003a2fac5f5001d05be02b864481ef03dc02a816e9c53017c7144e2d8bbe38b26f9c0811be537be0408dee9b8b01846e24dc781d6371a6e9c0ef1ba50f8e04183e2815301f405440a580fa02920fcc05f03f10f9604183e487d3020c1f441ff80be07fa0fdc05f03f507f602f81fc8497020412542438102090a122c081048909260408248890b170c242412380ba048a051c07d0145028603e80a0814f01f405344898b861222241c5c30905121e2e184869b5701fc6d5414f80fe053a0a6c07f0299054e03f8152875b01841d643af80c20eba1d4c061075137761b98ddc9b47017c6d14e4d8a0a00b2725c54f0bcd18fe36e863e9c37036470d4e498aae1022723c02b03b939162798452876301841d840038416000a33bc6650ced390e014801507313906074807180b601c26e7c0411b9d38fe16b8dba92bb261c18a895c9c7b05dc0674e3b823e0412123c081048d38e625b8dba9c6f11646dd4e358cd6180a035c05300d5191613e86449c67020414180ce87cf020c1f34e17857a033a003c05300ce001c1d143eb81060faa142c05f050a033a21dc3c108751866017808c8163186405846d382420c02352c31b1b7518de30386848c3f0c7c6dd41df83be079a001c0d90005002e029820700660192001c05300061a9431b81e50016001470b400380a6182c30f80028cc71b4c33146738cca19ca0eac04704c606d40ea4e31816e0b1a717c6070c1d38b622e84cf0975196637e86589c5704245434e1f80fa038c1338e1e9c530a140fc45ff8bfe1a42713c45509cd1a7637e869c8ddb1bbc37646178c2e02c2345c6fd0d151bd60f882fe8dcf07cc17f465781c21bd231cc3230c03180432b462f8846033a30ac0df0c5d08d611a80b10c2a18e2319c6e70c65181e37386069c37015c1058e1a9c4b1c1c32b460d8dee1832309c613054936ee2d585e31b761b7a711c50f1c2716ac70986b49c4306e428746ff8dfe178a70fc0470141046602b81189c1f0e1c6ef467181aa0954152462f80fa00f405045f7807a00fc0b545f38c5e18dc2f985f70c0619c470780688cdb1b9c33641198362079a001c065000604626e6c0411b99191e30686f70c8d387620e80ce8c9717dc3254e0f800e0e9237ac07d02d2383a30dc6f50c35385670a862e82df05bc08c4e1b8062019270cc6f50c5d19ae37a866a8c2b1bdc30a415180fe054230ec61d0da618d270bc11900ca186c70ac6f50c05384e38386de9bb7020c6ed4e1180aa0462365c6fd0d95077e31b80b10bee185a0ebc1d7002e077a0aac07f02a919160d881e482ab03fc0aa46138162191437a86129c1f011405046db8b0217f62fe86da9c1b01fc0aa4e0b895a10e4356464d8c9a195a0dec1bd037e17022ffc5ff0de538262e185e69c0f171c2ed4e05827a056a701c5db1c0317ec37546018c021be637c85e29bff37ec2724df78b9a0e8424846fb8bc613a46fb86fa9bfb139c6fdc6ab0bf717ec37d85e29bf31a3423a4df78dfa1aaa326c7070c991b8637085aa9beb189c346c6ef0d191a6e383869a8d2b1c1c34a464f86620ccc1728244858b1bbc32742b1858a0ac40674df383860a3c1224df18b5e179a6f7c28b048937b62a783dd08111ab62ed84e508ab1bb437786ac8897112c05d84549bd712746f4c45908e5379e1988335010206d414682449bcb0d0c1984de38772327a6f0c6d30c39377e28981b98bc61ae437786fe836f06dc0dc85c09bbb018421283a89bb7109c1f54dd9885e033a6ebc17b09bd375605a80c30351374e278842108a5374606481a89b9f016c074821d00e1373602d822100e1372e07682cc9b93174c29543ab80c20dac1d54dc7883e114a6e2c41f0751370e2d885e69b83177c1e78dbf897236f62f1869b1b771c1c37c4247851e091a6dcc6eb0d6f1bf435b4db784ae36d62f1863f0dba1c026d9c5b11b63155c2f34daf8b7e16dc0f983029b5b177c1e784be9b57040c0a74da988c611940164da7853e161a6d2c5e105b20cec1904da383760a2c0ff4da18bbe133c22e84b89b3312842198d9893d327a425184a514c927a653084ad151d27264e489c5095a27a24e4c4a3094a27226cfca99154e12845374d9d853e095a6cdc43508722c6a6ccc3a1078d) (q (ReplayFast.packedGroup 6 0x3cb603e808105763c42795c10702d53ca62e585c70f11180611986009e4f020c03e8445081932d6041807f09aa1322657c07d010201fc09e8087195e32d41278cb29e4b0f3c25c4f2388b611d2790c08300fe3c7278fc4fb04660f3c29e4d0d8caa1a4a657c07d010201fc6578d0b04a2343278ec46109953c6e01780649e330acc1374f17899a17c278ac6df0bfa15fa65cc873109a0304059807d00fe201c2288cb88c03178430083269e2701f40098081004609cc13a82b303b537c62a88df10a953c462aa8272997310dc0438cb89e1f1b7c35d850c8db71b6c36f4f0d8d9214e2785c4fb0a1d3c263e88538864317841904f07817a00840914f05867217c2781c6eb0bb53c06229840c9dff008400985c302293bf601780671c5e186277dc6d70b053be62ff84749bf337e437f4ef79d6a11ca77ac5db0dd63bce35b85fb0b3e143a48cc765061a1eba0fdc28b037607ea486c0490149241e48c890d070e241a190c2330641070e0e081c30b813bc62e081c30669138e27184d09ddf038c13080a49ddb03b4775c179019d3ba6076817b019d3b9e21683ae9dcb05e4143836106b13b8e27d85109dc317f43784edf8a4a07fa044ce2f01113b76040828d019d3b6e027802c9db314042eb85c09daf025c1394ed5819a02ec0fd801700e13b0e0be80ff02450b462128ec284d709ac07180a485930b4405c82c89da70cfc16f832e9da313e42874ecf88b2126c23a4ecd8d4e1ad2711c4f91c453b2e07d814c8c4b189435543258bc619841924ec988c2120a763c54d0bcd3b1607284509d870dcc1d84ec18a1a19ec366439d809a0e5a1c9c39300320e7275fc4391d7b1b7c75dc5fd0b0d3ae607280a49d6f10141b683949d6b1a443714eb38cfe0fe2758c46109093abe34586b71d5b14342d284729d571184243481580ea01e440a4ea9813e051c0b54e878dbe1b2429e4e17847a0cd25c1c4cd098d217e2d985e690bb0f742624845828e131a41bc62d0bc51fc608984868fa31b0437c47a5895211cc1bf8411086213aa12cc461098901ce03986a104b221743abc5dd0dc509662ae82590bce1e944228e17106e13542d887f10989096603986a30cc21a7c364863f00ea01e4743885f170621742a8875704b20a5c14f87d11d560d8a70bc0730bbe36f238bc07b00f214ea384c2ab1c2d10062d685e6833b068c067407388021e94422870900e6067438b8ea18ad615a40c6484f8ad6033a0cec40100ee01d4427855d02ba217431486c91d0906360ce818d019d20a60878484902b0a7c12c48018a9e38223c3c63f0cb9100642f87a5108a01ec03a8079105220dc26a840110021fc426484c50b6216dc2f8878702fe0a54384807b00ea01e42b985e70a8239f466447f190be100440088150a7e15243f848638212057a3f8c8630dae1fc42bf4e998d062e06321825a90c701e42fd8b810bcd205642f807b00ea01e43c3c85d0a761b443408eac88031e9442284d50f0e13141ee83d50af60a542f885ad0b8a100443147878f4a211426a85b70be20a543c383dd07aa15ea3c3c7a5108a13542db85f1052a115c3c3881500f601e4750885d0af614ec21186cd0d9213d4346849908e60dfc74c84089d4316c472547878f0e3aa2200c7a5108a13541ee885d1d421b3437685e7080213d424c85da9d5b0fe43f8c4350fe13aa63d2884509aa118426285c30be20a54214857b0a7e179a414c07700f612fc22e88289707177437c86c11d411e963d287d1062a218a3d2cb830f4a178403b80791d271be416b8e25064d2e0e7498ea9106e1e1c03d83430bce17c42e185b3102a218c6f288290952130c2e48b831c053aae03b807906720c941a187a49d53177c749807700f636f47408e0910293a9e11e832e9d4b19fc34f4ea385ae0c9a749ce9310be3a1c2a686c110ba177437c4e9d836a0912749ce931d3a3a7c400854f10ba3a86742884e9d3f01ec03a8e909d3b213c341864300ea01e4742885d0aa21d5c74dc1cf04b53a1603d80791d093a4e03d80750da21b243408e931d33153c42e85dd0dbd3a5e37686cc9d2b0acc1b14e9390023a4621b83f89d1f17b41984e8d80ee01d40ae4e8b899e38b434e8e898d56139a3c3c8630baa0c343c34e8780f601e42a6884f10ba3a1627d853c9d0715442f34e8188b612fa73fc67f0c5139f603e80e1019d39ee1f383eb06da104266ac0db01a6036466a4e35874a38d40294e79807a028a73bc557081d39d62608daa9ce703ec0ba81630299035e06b803907ea0232081c14d02a2040c2624e4d8a0e3932738c5090b81384614382cc86ef0ddc1ba85c08c3b0be4079816f0c3a3842737c41f076139b62c882cc99cf0bb4673408b9c5e022a735c2ed04b939a62a7854a9c7b017471e4e6784d6179a732c55504e937660c38dd89cc713fc2a54e618abe033a72fc5530bcd39762a882749cb703e40914e59809e0e5272bc03100c939560208070864318041904dd9852a3762729c42b075d394621583a881ef0bdc07b4e4f85ae0c82723c36b0751378e01583969b3f06dc0ee47079c2a05ba382c42d07550d9e1b383a48e07199c2f1470182de187407b46998d3216aa37ec0df00e11bde072840701491bbe1b583988dcb154413946e186e20dbc2e0426d84da179a182c6810dc50bf617e85b906091b7600c8e4683bf) (ReplayFast.packedGroup 6 0x3ec47d9873b068617c42a087a18b720cba39dc07500f21e8474d873a9f6701dc03a88469f631c5c03b80750aa2211e0ae871890571fcc03d8075086a0e141fc867d0d1a37ac415482580f601d43f68435070a0fe433e868d1bd62092420c7530fd71544428474f8e8601ec03a8079108e15443a78841039e096c320868107f60e1c3f54faf87f210d43a04fad89aa1d327d5c1471f393ace2dc8de48fa33eac420453b8a7617743e847ff9d661b7a3a1c7430ffe153c42887178bba1f4438b4fab89aa20d27d4c2df05fd200e0e6850e8e873ea440185510a9e1d0a401cfa91006155c7d587589007200c7d5c5dd0fa23a127d4c07500f2073c12d863d0c8619ec287859f0bc5001606c80049f4f16fc1814fa581ca029a2f9c429051e15242bd4005800a17ca0f2c1ad040a07927d1c38d1dc53dfe42d871f100e04241c68bc29ed30eec7bf40699ed232940348ca69ee72b4408488a69ed33dcc7b44fa1871a0e244824089805e02227cfc1ad0502079273cc0df1cf13e7623084c69f3706047654f998b821b847cbc50300593e561b58dc49f2712a477a4f918a3e0eb26f7c1bb1bdd0226069808900c9058e0b18daa9f1f00c406c80649f1b3e34540849f154d3e3624d84a315153e2e0d981fe904308f4138480f80920282404c821101e128c40448218952127c4104f8985aa36ea7c3c45b08e53e1634586ab09d53e0e31881e49f0318c40f34403803e004420183969bf737ec2754cc380ea01ec6614f7f9afe0f046c74f7d80f206c42fa40b180ea09ec06a80b098e70ecc6394ee19dc215fa046c25501193dee1198da48bff17fc2ed4f799afe0f0c6c84f77876e0ef46c34f7598760f046164f73877a0eec6c941df8362077a08cc27d02313dc664f83b519313dbe2aa85e69edb007c0088f6b8b860e62650cca107e631927aec1471eb90c1e2ea83069ed3363c1e28d9087930f2433a86f29ecf155c04f84109ecb007c0088553072d0036063801f001938d63af81cf10ad354e0e78512801b154c2a683e4800b00340028e3499d30fb41cd4c6b89f21432634c3bb078233a2226cc6b076631a205ac0c7016a114c2a9844c9a0f018402f805d1a0e0bdc6a9430780be01741a782df060d3d8e2e68f4a8d33173434c8df68d5311646fb84e50d2a1aa27b0c05f00ba0d1c17e466f83b609d2003c6090cde0eec00345f38be6079a7afc5bb0b7e07127aec2df06613d6e070816501410dee1bd85c09eb310a42a2837b07c93d5e09d83cb09913d4e36f86c90a6d3d3e364869e9e831bac35b850c9e6713ec27e8b1c9e63118c1cb4f2987123b0627d850c9cc717541a385f09c6f0e1c2864d6188c213c427984c71ce63ac26abc1791db9350e2538d2587123aba237c5a508de1442689c3dd081d33ee27c850d07ee33e634086bc99b7021c36f867f07f932e627d8ec10a6d1b1618286c48f5313f429b478d8aae027c1394789809202a23bbc0830102398a3b2c363052e1602188c6011e5a14b43008f2d0eca1804796808300fa02043c683110eee15442a5873304e609d427b8297038e1604655850e8eef030405f857a86231ddc18887888eef3ca4393877706221ea43c14cab8cf61b623d4c5e1040a1dee0dc8ed08eef02fc01181f906221c9c2f08083010201fc6a18d131aae0c7c3c184f91c721dec79087731c6e1dda3c6c79506161ce23b2c8730f1a0c4439a47278c021d9403e80810f5209bc15987268f5318043d487a28e4f0c2c39347a9838e01f400980810046076c15982730aa21ea448cc5dd09f63882300c60112311dfe17a8d248c0332e40cf8f410efe1d8c38f8cab19b61d8c0cf871f05b204f467c860110d933e62a78e091e6132ae78380bf00fa008c03f8807010e33e4119886d196a20fc09e8cab0ada07fa67cc07d010201fc659813d19b732d441f4cb99e820b643bf8f07010602043b18cdb1e4220fc67d8807197221b41198cf899731dfc7a082d919b633ec790883f0ec601f403f8cb91e661c7a65cc13d0aba32e267dccfb100221b267dc7630466178436f83210c7e0ce41b1829710b6073c12b4cdb8efe1d8c7a082d90bc23c1c40f8cdb1e9e35847a9886d10e6213406080b308a6020467d84390ff53d562e784fd1b753d4e04180810a9e152c27b84ff1b76173c4324d618efe336c426881f0ec61fec2538553010602047a9868f0d761b246b0886d0a96216c27b83890a1935861198d610a713d4e7a784730712216a7a8c1090e3d3d3e041807f08ae116c265883e99b71dfc3b18f411e0e336a6b0c4fd0ac6219267dc2d904660c8417a8cfa99b7201c40f884d018202fc059807d004a004c04080230ff60e542268433070a3d3c6b08cdb03f209441298d6b042634da7a7c433070a352c17b8d009e9b10d42bf4f4b89f236ea7a4c08300fe13227a3c4391e293d1621b8dfe9e870e1477b4f418efe1e5279bcdbd1c591dfe79b830d034a1dfa79fc08702b93cc6041807d004a004c2a78f3099f30f3c79f8cf899630e342864cab99560bdc6584f3f85ea0c8279ec5ab1e771a442394f379e6e0c340cb870e9e6f178479b830d0ee61be4790869b0ef604f471687769e7313e428b4f3789523cd43488f370b3a172c239878307121db279bc4a90bc2380a79ac5e10dc53cce087816a9e4f154c7934f318732103a797c6bb0ca1))) (q (q (ReplayFast.packedGroup 6 0x1d0c03d807507d2000421887fe800305940ae80730b1202bc03a8079199e1d0c1f68ccb001200641f28425198e000462f8041007e32ec1768ca8801305940ae85890e860fb42148372800302ac00083bb0012014a1b9c07500f2332c1f2802b06da0dcc0ee8cc5198e32ec1d987ed039e1d02057c07500f2080433c81d71975002600480af00ea01e4301866b0746123c2458cad025a33321f4c3e902ba162438b43e98e860fb40158fba82cb05740b280e102c6195c3a183ed014e01dc03d80791f720fb405280170e2d09ae0a384c882cb057403981630e860fb413580bb07ce0f94015801906da0de42638657045202a40b384870e860fb405481dd02c909ae3a183ed0b12243405380a5002e0064023826b07d20f94066824502c90c160a384c70b7e0cd20b2c74300ee01e42c9830502ca342a182c3050fda0e144094305839e0c1233cc1cd03961d4a2c9c07700f601d403c83fb1a2e19e434181471c4a190c1d2873a8b13195c0b1c74300f601d403c8162874b01dc03c8ea284d700640228eab07d108a605c80bb048a00ac1f2407382ba1d0c03d807500f201cc0b1c16310a2073c12d86410d020fec1c387f280e7057403a80790bba09ac0398229038e178c5c0869e845301e403d8d2900ea33243a1865707da08a4054804519cd08a603d807900ee346c03a8cc902ce339a039c26b02ba1abc32b807b00ea37bc03980b9048a005c0da82290b26038c670422980f601d41d28cc3197a334c101872101ce08a21d2c74307da01dc03d80df015205946888d0f074a1c84114c589045101ce0ae865704d61abc03d807500e61cc62c48ce08e3310bc14780ce80e737bc3a183ed00ee01ec05380a5002e00f40238245050605946888d0f074a1c842ee807b00f208a4294871900e51c8639881cf0e410e961d28c7b041634ba1d2c203040e3222135c15d0e86195c2ee83ed0156002400080af00ee01ec03a8079084e0f941f3802b00320db41b984c303ba1c5c6598d0b1a2e34640528eb904d6037c68e8d1518ea0ecc10780530c0619ac1d2871989fa3a1a38bc28f04891abe3a1865707da156234fc74300f601d432b87531d0a1b4434083fb070e1d0232bc74300f601d42aa863b90a63a1436882658d020fec1c387f482c7219c2aa875882bb1e1c0b1863b0cfe1c5c03b807b099a057413284bd10721e6435784cd0e8610dc274463d886e139231dc71700ee01ec266815d04ca12f441c863d0e85099638b874300ee01d434f86a30cfe18b474f874f033e211a0b1c7870e8601ec03a80790aa209942ef863b0e9a20d40b181cf071a096c32b83fa8c771e1c132879d0aa21d0c1f6807b00ea130c31d8bb30e17038405341638aa201d403c874d106a20340e78e9902c5195e32186828c771c5c3a1814709aa1f2c74f874e860b0e343a34265860a1d0c3c3807500f60fec1fc843502c620943f3416380f601d43a183fb06fe1c5c74f874f0aa201dc03c84af0912120c0bd865708c2058c65b8543196505763a1807b00ea1cf40ae855104ca178c36f86430cfe20547d742658e2e1d0c39e826502ba154431d874f00f601d42ef879d0e160fec1bf81811cea13543e8814f071a03ec243880c8e171a0c32188151f5918ee74f86830c5a190c74688150e15057613287170e861c640ae85df1072135473f415d80ee01d42f1862d02b9099638b84cd0e8601dc03d80750c7615443f582650dbe1be433f869b1d3e0fec25e874f06fe0e3441c882b1d92205a132c55100ee01d403c85df0bc220e43d3814717ba09945d2463b8e7a1c5c3a1863b0eb22054320863f0d023b1431ece9f0f3118ee39e8717099a1d0c03b807b00ea18ec40a88410c7a1b7c37c867f0d363a7c1fd84bd0e9e0dfc1c6874d0e8e12bc764463d8bbe17843ce874d028e1cea31dc717099a1d0c03b807b0c7a18ec32086430cf61a6c34085e3097a3a7c2cf874f09aa1d3441a81cf0a1d1e7603b807b00f22f842a18bdc8e7b1c5c266874300ee01ec3ea85510e7a18ec320869b0d0212f474f87c30f3313543a747879f621ecc7db871700ee01e43ce87d50f32154416b873d0f0e0c9a3cec7170e8601ec03a87cb1d3e0fe43a7843109ea20ac2a8879c8f971a0c33f86431f651e7638b874300f601d474f83fb07f21d3c21884f5095e20943ce87471f6a18fc40a47b38e8601ec03a8d670f960fec1fc8431086a13d425787b28f973efc03d80790cfe1b7c29f854118191cf603a80790e7a3a6c3e54d679f7e1c5c2be874307da1d3c21b8d669f7f1c5c3a187191f7e39fe3a78e9f1cfe3a327dfc74300ee01ec03a882b09ea10c41fc8e7f02b920ae38b8743095e20ac40b4fb78e860fb47db8147098e13242df8467066a150c7ddc42907c93ede7dd8fb68f6720947df87b2904b0e344124fbf862a20727dbc7171f6e1d3c3a1807700f601d441c85df0dbe1b8c33f86a107f23a0421888171f7b12bc27a4fbb80ee01ec03a80790a7e15046648fb982ca346a7dbc7170afa1d0c1f684e1086e3a7c33f8ec51acf15046b34ec59072177c36f4d6780f601d403c853f0ae6359c7628cc89f631c5c2be874300f601d40d2874f1d3e1a0c33f862d0c863ec47d983430be216e42e98de5065e05942f98bb30dbd3ece7da8fb30aa21e9a7dac5e10dbd3ece36f85e10e753ec638b86df0bc2) (ReplayFast.packedGroup 6 0x3b7c49f830f12b100262c985530aaa0f2c68e8fb704520d0c00483fb110e18745918b750cfa265a1fdc5930aaa154c0048fb704520d0c4338f330aa60f2c44988bb07f622b2449c55307963efc44983fb8bba0fea004c00906093efe68e873c9e67158c2aa83cb1e6621e44ca8305046220e2799cd1d0aaa29de18a8fb08453154c006855501061e84214856b0452033a433c5931a3a158c2a9855507963efc4338f330eba08c43d083431dae29da7dfcd1d198a251418689909f770d0c3d04867810e04242ee88669ceb39d435e4fb9862a2582714c0171c513ede0a48353098e3ece2db85f09f630c3449d4faf862a222a3f5c6c70a2d164e1e585931f5e34743f54c7b9a3a31ea7d7cd1d0e813eb616a85cf0bf11d067d68cc50e813eb666283150fd93e162188dfa93c30c344f04f7d85820d8a7bcc5d7060528061868a009eef02140b04f69851e0cba19bc5bf066d0abe16182af019d3d4e6f78fa8910f221c18488988cfb0e34043867c94ef27641848a769ddb011c0544edf9dae1fd2341c315112d0fee1c686e30dfe19bc340867b07f6094c7d1437b86f20dea33ec10907f619f4341868d0c5a11e443184570276131a76bc1cf12313b161c68eb989f617747874eb585aa0bba751c429019d3a6616f833f06613a5e2eb8fa89d27011c0514bdd97ba332c5454e8d9e5e0bba2d4c6bd0d7e195434885a905dd3a1e14b82708c770c5431d4e7f861227f247dc31711f51cee18a873a8b5316a423c4e758d2211ea71dc4a7160d37d621884f49be729f418489dc8e9b0c543a64d67845e39e413b4d2f8626244a449c315112529e618a8a7891eb0c5c47a44e38866138a2c9c3430b2534a632986550d22178c2d084789a3b0d3c2ea85f09a372dcc68cc3151551345e18a8a769a2b127c2558ae29a233ad423d4d0f88b21fca685c4591bf133ee2198dfa99cf0e346f44ce185be3b62669c1470ffd333e184831513cd332e18489e68e770c4c496463b8612222a062c30913e9007e062863b003e020c3d083530ad21cea3d0c7a10be1332622e8dba998f217c19a4cc3862621da3e5c32f02fe053a39dc295198518ee1ea80c501060f2c39d859306a20d0c66187cb0c7633162ee84fb1ea5330e3848ed7019d32f66fa8ece997712942ed4cb794b222fc09e8b609967107427a48e1861a0c5c4704cad87d610742084ca9821638ea644c73d0fd91bf637e8ab488ab139c22a85da98f71cf45ba47f187221fc263ac30d140520ae4158c5f8fb60c343b34c0d956e0c4c49c4be18032076a5eec315135f0c344d7473d862a1cf24d9c30d13652e0618a8a9a818f116435c401f803e031a3d2c189019d031e06383ea89271bac379868b0d621e92062c0c509262e025d9c479174b1a4435e4b8188520a3c125802b07d503fe180817d01fe053a542c31515091c5e07784528a770d0c38b4493892614ea480c315155914ee29d89008eb31d643d449e5886215fa480c71706860d3c3f54867906e0582429c69108f1214627c8f0e908f10e46fd48418dae15fa41cc4fd0eb920d621c857e900713ec4014821869a0c02249c4290925205e25184ad159519e602783988927031404183eb003e19e424988210e11124e0628679102e098c1f5836d003e1044224849290430d4c2f885b90661205e06283eb003e09dc0418237012e033c39dc3530b25124e2f38d5709251bf61898315126d124e2d98330818b0f5437e88210926031404f80830e7620e2249c08307b20f5404f88210926051440b8841106a09da420c08307b20f5404f88210926050406280ed1c6514ee11883cb0a7520e613b82830319124e0b584c708d220e413b81b50096124a41cc0c501da06247194835836a092c24980b91069031600e80c5049520d602784531ecd20ae18a882586121e42381c70306bd205e40b808307aa208404f81410e6200740da870904ed20860a388179b66131a40ac3a10a2d204e1c48dea8dfb1bf43ff480d893604247c28ece8927092c062802c822f045c24947ff9b86131a3fac31515051fce0848df88fdb2abc1848a048fd71fac30ec3150c391fae55a87e78612282a3eac31515211f4e18a8a948fa30c545bb47cb8fa60c5443446fd8cf21bf41ea8083051e092c00e87c382ea033a3d9cb35062a2a023d3cb6d062a2a8a3cecb690f330c545504787861a27da3aec5dd1d0d1d6674b8e068ea716642fd474f894e12a4580474d862e24023a3c4a709522c223a1c4390b0d1d06557873d861a26da39dc1b50e630a3c125472185760d8a145c1bb0516092a38bc5f10ba617ca37ec0b9016e092c013814c8d5f2cf418689e48d3f129c254849b15cd19e619585928cdf177427d8e868caf1784749463b8f920c5442b461d861a26ea30cc3151555164e2f385ad0be116262f2866e800f036c00344e3870e33ea20cc41909c515360b8861c800709ec001442588623da21f4c5511041023601b808c8163015c058437380ae3df2132cf771ef109261438eec82cb0a4c76f416381a618620aec03d0df902be0c08e748157151c6f94001800215340ae88530e8601d403d80790aa21d740e7825b04ca1902039c04703b900060ae8163000201d403d863b0e8500060b2800100f601d4398403f87ce0f94230836d090d002621483e707ca00ac1bc8845049100060ae81630bba)) (q (ReplayFast.packedGroup 6 0x1a847168b28936f36f40638315061a189c4db4dbd818e2da45ba87ed8bba1fb47fb813b028e2d746de8e2d16991fb65ba85dd16d21b8c3508f8d16ba1fb47f1904b16993e360a38fe30fd93e267098ed093670c544d94f379f862592795c5fb0df2246436b86c10b02093c29c4a9f9ffa1ecc27d8f3716c11ece37f86e320ba1a8471689f4818f065c06387b3153e0c545b68b451e56189c4fe4f2b88b213ec2ee8ccb8ba23e2254fcaa712be2a8c8338a8e818f2a7c18a8a9f1996031c795849b0612189c4f84f2b8c4e03141848ffd13e21f9e2678dfc818f2a7c0a38fe30fce332c0a38fe30bba13ec37f867b1e56073c4c280c712913cae0a38fe3153e332c7d1830913ba1e543c88f2b0b7e3f642654a9f99962a7c3138f8d1f613e4e22c8fca9f1b073c7c98ed70b9626ea54fcccb15322ad47c684590bba13ec77b86e30dfe0e34350905d14fa26fc16f8fe31e5604ec7168a9ea0d315a426f4ccba0d20c546654f2b828e3caa665cb2d167a1774665813b028e3cdc5984ccb9fc6332a834ca8b14fe256454390679f1a17240e78db98bb636e47854757941627c43ab89f4a0cb174416a85aa958f0e341c48ac69d4b3a941fb5063828e3fda830c5f90d6a3c2a7ecc14707b23f6282fc2d520ba115c63d425b839e0b5412d505d85aa174435c40c785aa1744063505b8cea1af2248c4cf0921416624d8ce6a0ab10dc6fd453989f614e27ecd05520013bc67788fd8a0af190c35f5055821a026c0b550118bbe17745ac48418872350c4204f0d8dbe13ec78641e38b9e078c28c47579c5a1a843ab4f2ba0a640447ec83350662007414683531e55414e26d83d50991414621384de86f710a41bd83eaa09f3d3c29b504d839e3b42825c13b1c593c760a38f1ca0930f3c662504788b22982822c2d508ba17446dd50438d361ad2820c377076140fe5d285129f970e347e5503d886a0fda7fac13f1fe940ee14f86daa04336f481050398d3612ea81bc437086629b281ac04902d5160e21b8582a0670f3c3d45031853e1602817c57b05120d8a816c45709951b5635386d49fef0d0c7fb502b884e0f926f5c5c90bfe37aa814c3851bd5409e083901ea04b0c2454c5023862a26aa810c45b0975407e0b580e1014939fe7698def0baa39fa80ec59d1ded406e18689c2a0330b94197501793fa129c4e948d9862e0c3446c5015861a2372809ca81095a297a7fdc8d31ff60c24185890291a70c5418b830d11a5403621083d5081123de18a831711ed3c0603e8083016603047804b27964e205e34f88172019403e800832e964f2c9c809900e964f2c9c59a84a5159d404e24f84ab15b9404603f80231fb1403e57c849d1689403659684a115b124360878195121a05aa805c4fd0a714026198833301024002803c07f01020cca802c42f1bad400e05d84dea0030b94173802c9fff01fc03e816a9fef0ccc0408ff69d673acc7f84ffd8bbe17745b04a9d8bbe177454e4ffb91c60c4c4df4cad995a103a7fcc28304893fde1a1864f051e0cca7fac42f09bd3fce06684de81570cbc05585c09fe30d0c2f84fef8df21a6c6d64fed86da0f92373c5d70dcd39fe19f8fa8936b39fc186831513693fae2938fe9885a0ea27f3c13b097d3cae0ca80ce84b71bfc36f82c50c7e0bbc12d80851e553f9609d8fe385be0d3c1984fd184623eee16f834f065d3d4e0e78dde8db31a3436c4edf8bbe3b7a313c2df069e17547a943f9886e021c1fc453b810e2ea21f3c53b1f75002600483e68453177c70140098012118426381490b8608a43134aa98b460bba313c0091f562aa47e885c31a3a3dbc2b18461098e04ec30e8b75164622fc4cb8b791416073c79f84f905aa31ec3134fe1894612b45714fc5839e3f127efc1cf039a232a554caa907cf3f441f345a7858a169c1774f539ea60cba7eec5d70a06170273fce7f154d03160628a9e9faf3f5c7014fdb81360e442084fd9866a0cc414682449faf1b3c18789c891bf0c3418b88de9fab043c2434fd39b72176a7e8c0091f9f170c72f4fcd8b7a0cba7e2c6ff18f70b1433d82ef18f61442554c00908c2131c0a48aa90b8608a611485e6873b11841ce4229868608a24ebc30d13ad2aa66678aa89f870c244a44aa995520f2c2ee86f90d82158c7dec7a916e52aa60048fbd062a2aa4667c3cb19892aa62ee8a671552333c5504aa98dfe1bb42568e070ac62aa27dec0090bba118418a8fbd073b120c758836d07393ef637f86ed0932381c2b18d1d1f85333e2228fbc98f70dfc0838486935f175c7cc4867893212123a0c461003f013c02584868013007c0048d1d0e8226bc54547418012347466740098012158c68e801f0e8231ec4338b7914162d8427c85cf0bbe116c7c44867803e1d0468e861c803f0024433801f1f893f2e79d8ec09f930e247948f3b9e761af21f3c56907cd3f1e22c8b40918b073c0e688c48e8300247e3801f10ce34741e5874090cf0d0c3d084290ad6219c1f5401f8aa6007a7e3c0091f8b10a41f34fc3861a26e27e0cb8116b93efe1c68ef69e67129c1c484729dbf116c77b4e97861a250a49fc38d1d5d23f619f889383e63a5a175c2eb1b75221e54f83131249219e01582448d5f053c33ec0270489164e25489f687f70c5447e40098796164c2aa80091a3a3edc11483430d5e0fec6628b3887f7) (ReplayFast.packedGroup 6 0x172402f805b1ec2065c392876b0806382c3c582c1045a14a485887848807030c00d84cd099e3fc43bc814d1f390d7e4168403061a3d843ba40b5801a1df402f805d00b6006c0088b27096204e40838115032e20ac17e830306720b4c20180b50fb61ee42e485ff1d9d02d602f805b062a0c4c40d87371d9e1a4c333865506be02d41774403880620b2412c5cd1e7920264148dd48ee30ce478b449581b2014a201c3150f7901862dc85b7028e3a3c422400d801a01843ed85d5104901860068315061a17543b3400d80c21df424a800d08051c3609e8e2c8807174c2ea8402892b17543be84a30e19100e7138808801b1df403084cd0ba6175468384a3099e2024375868b061a1de424a8771001a16b42db80c30036131426385e7029a043c2018486801b16b42db84c50bce00341f34d078baa1c32430c2d70645202670390ae8e1b0c343ba44959d9e04240cb870c816b071c14b822480c3218405a85d50f2220b4404881b0b8a1df403084591a0e3b3c344869505ee1252030c861016a20b4404806100be12c46a84861905a174c43083a10ff1341e08481970e3530f61db8d84816b16b43be85d30baa20b43fc88610f2212841d0830b0e6e42cc68385ed0bce1fe43be8061016a0d8c160886f087230f46fe50b38b5a16dc061801b099a133c41d84c5098e179c006840307ce121c087814ca16312b47138e06a15f0c343c24849821211ea3e2c6f10bb51df642490af0f8a1df2857c30d10911f1618a8f610f8942b62f082d70bf13be677c85daa15714e40e3823104e142a614b83629013202440d849b1091001e20b800680070bdc00150a7813e39da046c0d50119344e2a78d129eab17747aa4e398bbe38e27cfc2f31f3d42961e0803500cd0aa615c82a9019d428e0268394a1430a3c30c83330202053a84fc1a7212142760d1884ea13712bc24250998bc217ea427c569109d26ee0d289bb062a282a84bc3d50989425684885f106c6424e1448ee8a1230d2c1a480cea11f01f4041840ea11b01fc04184caa11709946535089823e0c0a843c5d703e63faa06fc0df014942160f681c4a107116c23c508188c21194706507f821e3ffa07ec0fd02d5159e2ad8567049541f60168143201141ee18a831711e541c62198b069abb08cc32b4d019a02127c2558a609a6301fc0408334821b04340284d2b810641c266bc187066133366668d5d19ae094c6984ccd9a56093c12a8ccc9a5732fc1288d2a858f02cc05f82c69fdf05147f74e31819238c2838c36d005928ee8388a29095628ea838c4a920e1046e079811aa0570aec13b4fc7a056132a3d9c7b31f8e2cc20a0c141098d41e6485891b094e24b283bc5d720d6170283ac31511e541ce4918313153123e618a831711f141c62568a22a0df25b42548968a0d70b8483546f780921bda836c973131a129c4c0506b85c600b2691cd691af20c746915067886613aa831c16b03123832830c8fb1515417e04f840ca0af16fc17f5017a08a0c54184901713cd41168098a6f1516129c5535013a02612ac2548a6491f70c4c48d47a5832a1e9239dc73b11f62a9a7fac4351d793f662198fd89fdf11a42634fd9870a129c6c14d1587122c2a1e9c40d1cf60f4c6ed4b2b9a2a2b542528b2a9a03297c2528a7e99ff0e2475c4c6f9a0231bc1dd8cfe9f970c344e04fb184623ec27e1c14709953ec61e5853c9f57073c4ca4fa3839e07344674f9789f614da7c6c5c91c052cbe1c68b2e9ed3073c4cc4f4fa0721be273fd05704b936b627d81cf05aa41825acc353027e0cc2597c389159128061c6838915791fb60cc80c68f67116c22e8b2c8c330d447b44405888e10fc067425b9e9e36b2063c25b018e2da418689f71cfe1e62063c25b0fda2dd406384a31691031e12d87ed16ea031c16f8a00818f096c3f68b4904b61fb45ba80c7080a2d643d98618880b101459747ed832e1fb253bc30d13d527ce18689f28fdb189c3f6825b0e791fb63f6825b9f2e096c2dc8f8d14ee096c16f89b494ef096c2df80c714ee12644144a7784b629dc0638fa3080a0b7c2dc8f8d0c393e8e53b825b05be282c2dc8f971ffa3bc47f884cd1bf93bc61848ab4880b16fc0a384049dc7073c7468ee294ef096c2dc8a7720c63e3253bc0c71de213ec2ee825b05be0b4c2df8fc514ed3e5e12d85bf028e031c202c8450996136c0878404897b14dc7a784bc9de3065c7784f8d9fee3fd47f84ef184b60b7c79b80c709f6177412d82d30b7e3f12202c48702d6101401f425b832e096a745c5dd1fdd36f62dd84631fd5096e12d862713692a7e2808f9693df140c0f785268eaf0e3c243425b953e096c3ab84a3061a189c4f74757953e1d5c12d8dbd061a1ecc73f89ee9b7b0c3418a862713752a7e12d81971dae189c53b47b39bca04ec7454757832e189c063825b165e26ca12dc1970c4e36f406387570276096a3abc5df09662a7c3ab81cf130a11743d94a9f8b4a13ec54f8b508eaf177c25986ff0eae417c812425b9b7a177c19a823104b613ec48c81cf129241144c2425b932e096c5054dbd832e189c06380c5165f051c19885c308c23eac2f68ef0936f154c20840c7818e36f459789b7061a39fc4fb4b2f9b7a031c4db8ff70276051c5978f8d1cfe26da7c6c4a9061a27cc74589ea965f031c4db8ff7028e404409d8b2f0dc6)))) (q (q (ReplayFast.packedGroup 6 0x170c15e82ab18720e4c880840d04ea15247b6836d085238cc1cc80170496440e66b8008a203170c1c9804f081a0db41cc50ff866a05fc19750fd9286073c4fb410182020532788c3bb07663262732c01700560e623dbc3150f6d1cfe18a873e904739942ff8f108f8f0c543e3480b9016127c25488229017202c2518810a1eb01fc04184c91e4201f401280131ba643d287dc43709d51eee18a87baa1f3116424f84749ccb01f40408e648bff004c01185ff03b543de2668e62a1eb0e64205504f879e413c25c50f3818200941d450ef8aa21dda86fc08707f93c4603e80811e21429686f90a4a1db01f400980810046076c13750df86860acc3004359817e02f43008358a1b30b7c69850bfa00e2202852d0071d2a1802804ce2510c13f4e2e48de09ea300a42338809899620242624de19fa63b02416c7030472403a381c02d02964022304c38f07b239da1f4c23d07d209d407180a28abf2e8c86f8c5082c72a2c084889a823b38bc0b14007823a3d445a690bf105a0bb448c8b51000e15842af87a4800f04748768a99061227c4003870321861822003c11d21860bb462c8c5117ea04dc0968ba3000e21d418490c7032e29ba43ac3bb07824362304c5330a5621d40968c4d183a0374304411d862a047454890c317b30bb43ba48758b5a16cc181853303e614aa1afc5b30bca020403e8d3104e6180208ec70306c605e486180f3189a307408e8875034a06841af884f06860d1c440cf2d0c0121d6299852b01ba03cc86185c31102182628a82010b5a16cc17881f318060c0c13d81eb025638645cf86031cad047643a80f38b860694258400798a22fd45ec8ba301e6047406d8de10c12001c85290d9a1b2311286fc3bb18892e1618489d290eb430c62c4703852e430c176887521de42fc876819915320c244f890df067243c45c28702a1e3170c25850ef862a21d417690c30b86220486f83610eea2a4286fc5ad0b660c0417f812d04262fca43ad0df20e604248768317032e21d2876c197217d41ce47c9072a1d70eec61f4881861a0c544ef89b10212065c44050e98b1e14ca873c5b300460204009807d1a62162430050e581b6036460d50e397de16545f34fdf9fbe26240e58926a1c30ff467c8512a1bf170c48a83171659437602081db036a075c2f2815d1b9e09ca86dc5950a65384e709850ca1b330e402790b8a1af069459350d595b2434e18a8a5ea1a30f0c1e28c30835b06b40f3c27b03cd433e56781091149433628f852aa1970bb46ef50c981b64292861d0bd034a430a863c5c3218b2b6408488aaa18742f48618199217d430e2e190c1862a340285fc5c3165a042445848b7916e042459a50bd8b862c9a85dc5c320da073c59c874f16d142e62e186ee9ea3041c2e18fff1ea2207a25ec3cf09790c9e16b8233064d42de7f68e62815f05ec0ba8eb281570cb405780aaa16b0ad413b4725852e1c92859c3471d2942c61a1836291270d3c4494f9b89963e6c26250af9d5e3c0a855c2390669378e00b8de2a15301140544d6d878235b2849c3471cc6415e1b18fed885e424a7c0c3dd04d5335e0c08cd6935f41ac4d74ca988c20b7c0a58ca89ecb063c356c1a1109d037e2e484cf0d5900f601e80de92a325440e688c29ec33ca42558fd29e4b01342414f1788ba3c92747c445081138d62db90569a8b15241224d278af610bc2f8420d883e0eba104c209040a08346a242099a6608246934e27a12217c270ec0ef09e9375642d81cf0ec5354601980669a0f00941cb4cf38386090a659c17f0656040a655c0f1089d26b62e585c9138921be05b80cb089d107620e8fec90d30f2c26247f9802a1fe242bc2d9064520260c0814c86e709f41b947f980520e5a3ecc2f319e51f3e70f826103890dce1b98f808f93155413847b987ba132a3c8c4d5098d1e2e14981fc89a7134c65984c48f0b0c3418a89ac8efb133c2734779809e07723bacef50b361664710476b8afe32ac2864767871212ac3afcfd30a251cde09582fc8e530ce4854472589f61aec36490ab0a1d125e0278d2a800b09ec00243a3940e0c2455942d3847e08dc063411b82ea01fc0778e1c816b05d40a6401d82e6123408d401188360da41d1400d86be00347b0879106161cdc169855d016a170c1af800d1ec21e44185873705a6017c02d8011003a125c1128e8303b9199e2678587886e1bea24bc35f10de0d7c0068f610f220c2c39b82b3052e1df442b8e351de61b5c24b858685a721a4169875f1dae215a24bc4390ff10b4e434805f00b60acc11281c70ccd00361af80b5001a1df402f805d0fb60c243c8830706061eac2df82d30bc2202424c87f9092e21a4392884710dd1c963d585e11c12155442b875f0e0313ec7e246679232215a24bc77d092e15744374497860e1eac3fc84038872178478a435f86be02d4006877d0946172418a830d062e100c3d884970fb2176c21c8ee0892f1df4006835f016a0c3418b8403062a017c02e8767060616fc2e18497021e121c7b285e6892f1df4006835f016a0c3418b8403062a017c02e8767060616fc3d882fd06720c1c3cb87290946030c00d814d0cce125c26684cf098e1f02333c05f00b6004400e822b045a17fe15b81dc892f1ca42e485290bb61f243e786eb0de21ba41d084f90cb21b1c34a84970a3621843808e4e8807) (q (ReplayFast.packedGroup 6 0xd8c0d08d5e8a0b14142838f9e99fb0d0c197496d801209623bfc2f70efd015e25584a912d9015602a805719ed0dce17b8cfc85f70bec1b94fed9fda17c284fd09f06c520de41b815aa28f103440784089987330c44d508589f238da11dc23b0a0e42126fac5d509aa17c21fbc4cd1bea0fda34cc4a108ba133c34c514583da08aa686cd0d1e4519c62548ea32201191e04686470ce1341e0098d06a28701f413751418052006408a487b90f604244ce513f809e1bba89ec1d103a600b278dc0d31e35408e186902286770cec42b513b8bf61aac21984a709d544e64988313155d23d618a88f4a26f11142cb51338ff2121a6f9c7851be544862698f2e9eb33d6426250a19a1a0bba3e8c7d115594146533902b862a2c025c1c13b17053f7618a8a609f6f133c21b827c9f3f042c088802c935f047c4d7464fa00e193a7a8c0ef22413a3e72591329c530f647a8424b81e2092a2b2c0e90ac91f260788e288aab154c74742bb85761f22102c2051f3d05f62aa902a814705a4051415582fa05527d3c35121413cae2ee8f2a9afb13747db4d7b85c23f721bac36b06ea121a64ecddd1f2a1032062c9b30189326e26190508c2f01540b88616992b130c6ed4c918b6e3e9a1a6cc91069a0ef41dc83b51929324664e8c9107860efc64d4c919af60f146484c9d993a35f20fec29103f944be27c849f225d42be1c684a9215d44d637f8e030cf6166c71b505b8d6e38dc2cf85fa89cb139425c843107961022249c45909250a6614c85809b33416c6cc51339b62031a260c5bf0b6e3fc42608de4a263171c701512fa23637a2752ce030bb6167c7a0411788ae045c752512d83ea0712895d11b102544a60f881f30af5449e2ea8fe305be0d3c07f5125827a3d3a891c351066539266ee8e48883b3b2420e8258a243108c6af511f875a36420dcc4f9037238da88ec1912139446e5d2850c9b1b025c1e94c9d993a3632797ce1d089e13d26dac39307320124206474d8a1e3cbc88a46fd8e9a1bf24decdb5137a0c545064db586120c3455b424b8846092a12ec0871b6a097288cc147203d08d603c8234a22f09040e2511585ae0bba1b9c29103fd06c60d8837284b70f3c12d8536a0af415c2f851138686415c7f851118672215a7d0c9490616233a21ec41708793afe25383891d59324e77e85bb0f712c362518db8958f2b1c56b83871619162e2c585e6921312842678dfe920f11841ee8f9b090d1e2e2ee8ebe87e314843c54153829a054c0c084c4807332541f88c92806f3e84483890e805f00bc01b803918ed241e4838fa1070a24227d0cfa1120d443e2e985f08097012c023816aa21b08cc80551058dfe167c28651038aaa382207dc0fb029d028e070804501450dde1bb83ac85ff2e1453741bf8a0a0bfc0df802ca20312a47014e7f9cfe143a875c551047a09d2871c4370afd41d623190869043048416f88209cc3155415d85968ac31584730505f8722121a751c59d0b3237e266cc55704ed33464cc898d086e25f2128c08300be0a4c751424f84a23364660824f19a141460c090509d4b16dc2df83008a3b0e8428e4c9d869a0f0464e476b89f21daa13ec3cf1d4a3c5a0cec5690339077e13e81de82b30b5c0e7832704663a6c0ac82ee9fd3127c6734f918aa208f42a54f8b805a141c1208efd87ba39a2775c02d1b521d5a76dc54f0aae031a76ac0e5014139b604d8391081d39162ab905e85ff16f42da82fe9abf0a54775433d85e60cf2128c2511abe094c699425184aa09446964e29851239b2029c0350782014a152c279054935466d8844e99d30a2416742a5849e0a921b3c41707660d9a5d3c0ef174d328e290852a992f0dac7c84ba78b1a108c722462f81e218ba2a3c5eb0a8e1702521c42f1cc5125610584948c5f0a2431746858a3e394a125c59108a5070e0e1824a8c0f14941d641838306048a2ffc05b01d2033a2f9c6e11db5014e06d80528acf0a3c21485490be60f940158f6f0489159610c8e2900e1077e03c81de883b0ffc20e4413890a20a4765434d869a325c1dd8d82869b0ecc1db8ca282f317740bc42bd83fa3e2c11741798bbe178452140678b1e019c5d182b705763fec09582b700b616b42d982bd0aaa0c0c180804102f217fc0ae80711daa09d400b85650ace0d342ff4041808206cc0ed425fa1d63132033c60700ce0adc15d841280cf181c03386850b1e2eea033cba7056e1a14033825f220a09346748d5107ea163c61c4d5181b63bf2674c0db0b86013c6744ba78b1e4402033cd510d0a2e9c30380d3049a3bf41fa8be90862163c0334f6d808a045275bc0490b863ada6a8c29721c62fd2674cce91df92efe02681148d0b099c2c78bf48c0f163c7f445ff857a15543848e3300fa17fc13a4413842241d458081cd12150aae2d9830280cf15542e182b7057a3db41c9910b05560e64015802906da076c82f8115004a0fb47f4857d22061c242098ba318a2036c21e86850c0e35440338031177d440e01282b705763fb42d685f106ae3fea155c5c307263db42d982bd0556155400b8013009e027413a840d0852152406791030e61442e0218070a20b00ac00c85889fd33fa4880c59118a13fa615b82bd22020ecc1e08c45174601c400c8fe8a2030adc880815d220a442661c9107809242e2882c4310abd44062aa84310b66) (ReplayFast.packedGroup 6 0x2ba456685ed15d507061468243038214ac25a454789f2332225ac5ef0a8e2f8c62484b518b9150e19c8543064917b61c68850864b015455e8a21027a0c922a1c3931d0615b42b9852b189230e41f983ef17763144072844e883b0a341c9841d0bca154467982430b8a17542e98dc90bda005c2a188a3113e229c44e838d0a89150e80f81070a863f2c564454380aa150c312cae9159a2bac50088508a870e4c2a281af2036116c1c685428a8b36246c084b51a3d150e56f8b01093e3be220ec3930bce17bc2b6852b18922f8c62e8c39096a2ba45008acc865b170c7634329847a3f347c840a981521e240228486860b21747c085bb047d09fe0a3833284d71b5c818423f87ba3bf465984c880ab177402a823f14d617745d241af95b22cbc5804055835e0154593855d035e01542b684b10a56316a0d7c81b0aba078c24c8133035d078e26a8a5f0b6e217489041bf89aa16ec2a284c4835f08fc40d805509aa15b40f18d1d035e16642ae852b179a3dcc17f82ed1de906be1358cd30a860c1202ac81b08c20154243837f1d62126479085c303c606bc13f841d1d0606fc2b6882b11e60e3c1b6832d2232096426583291152133409d8ac309ce189479f48f3801a0e5c3dc814b1f150cb640d846100aa121c0d7856d04fe426c1c7855d065920ae4b7832912e106fe006881b047e29bc20e81af08c23c842e181e30612274c41585d505be32a40df85c0883b06bc40d805508c2121c0f183910e820124875841d15922c044b981cf1752021c45581471219107640d846100aa121c0f1837f1d62126411f831514ce0c5c186832911e626ac4498a68865b2b04225852b15fe10dc62943298b3e3d04703427f80aa206c230909b047e299418a8af8846b05c42e041af847e2f5a0b8c00d1c99015640d805501a3118426a84af1c3a134c241825909ea10741ff855d089d015640d8461047e2f5c60284cb001a206c790823f17ae141408881e30292051c23085c30bba301412c8f9109b6309c2e082e505be0ca41968e5b0aba3bf422585750ada02a40ee852b019e07fc5ed8c5317ee30545de8c2b1896034402a8171082a06bc13f82530469309e40d8c050bd20962602c00d10363c8408881e307c23e7c800824110560cba5ebc5dd14d62e9618a8b0894bf003426a8cb522a920ae52f81e3069e20aa52fc1e3069e08fc4d5830d14dd23966588ba519cd20ee1c68a5e905708fc3d8481b8bbe2bbc2ef823f05f30c54531423f83c617742ef82f91036135426b823f15d9206e00681e30bbe206c57791750baa0c344e3481b85f2078c26d881b047f00341a1900722ea42c42dc8ee9047e33f240dc2f9099a17742cc8af516123f8422a42f9834a078c68e8343221e1e846d18eb31d863b9c2ee85df05f2206c57685411c11206e0f183431a3a443c7738eb31d861e846d182f90292096440d83e685f32c9c2588c57184e30146208bd7091e0be44e2481b801a078c1a190070d591f6e7f885b707ce13122b3cee10bb50de67f885ad0b6e0d0c88787a1098a179c1f385530acd078e2f081e314650dbe2a78dc310b9078e2f085dd145e15742f085df144e28940f18379094628a20f1c5990bc228c451585db0de217f43638775038e0dbc50785dd145e28943ed8e631336167c2b68581145a14ac14b81e30a3223940f08226902b0c344cd47db8bbe17845138599099a135451484a308a90de626a849909ea3584512849f14450dbe2f08315146503f611c809f01fa0dbc1bc8e7681fb003483e802d065603f23ecc5df1b7d1f061c784828f7b03b414182ce8f630c5417f428581e20a1201cc03918c11eae1db8d4a8f2f13f440a477f8efe1f6467a471b895a1dd2388c5990b423be232cc5e11bf1006e1bf8dde801b006c00646238de217f4871420384062e3a183cec7018d030e1c4805f89f244aa00dc1a5003501762ef86fe80b7027c66c401b8036017402f882b05fa0ce4648865900b60c5409c8107060e00343d58e7303321e4438d883b1c0a04f48048622803720ac24c8659062a0034257881b0f2e017402f82fd060e1eac19c801b10763c8c3448e2510c204f4388401b80be01741838c910186006c3c8819902991e5e084871183321c6a32cc7b100be01743ed8c5f05fa324419c800d0f7a172425285db0dd61964183879710c204ec3c887c1027a06643884cf785ea0bcc67b437386e6351a8bdc4591e7940d624f8de8809b013481a485f8aa2217c70b51798d6a1afc71286430caa05628bbc4611b5545d61a190072225457e267915ea2e7136c7ce4c3d810e10cc1c383fc884b10946528c3d1b1d45c62a5828f19e53c461c3875e884b10947888c9ea2df071c3ba516d83f63ea28b5c55d018d19c60848670a2d30c544485167861a27423e1c07f0f8545962e18b2718b1458e02b906ca2c3361c6c883b31b25457e22e91248543212408490a0842b3f745734041842a010214dc29b054226628aecda9090d04160a88104961b1724586446988d2119c0164d2f9a5e29f248ec49f095224728adc939119e0a7c481515981da0d84166515782f613d28aac5f11ea213d28a9c5df10a1454624f9130a29f10a47c8503d870e40f28a6ca6d062a2c2a8a5cda3044945262f091308dcb08f4372471988d204120bfc0810e3104060bf8329020100161dd80048a0f))) (q (q (ReplayFast.packedGroup 6 0x1cc225dc45b00aa12fc76f86f91bf20dfc34d81070976431225fc45b00aa0c5476f86f91bf20dfc34d81070212224425dc09f214e05ac1e58fe6896b381c2b18aea87a7158c7038a6881430b7400e800f096a15740cc84450aa612ec24c84f507a603848a380a10032376a25ac00f003a0b7425a84bf097712ec17c44bf801a3c9c222849922ae427225dc4bb02123c8c349862d1c0912ee8b488aa896b11142a9809f1c8a10a42ae8e7a88db0c5453343839a1a44520aac38314d500760aa801d07ef2b6418dd01b001a0d1c2ea87e920ad0b6e1908b08803b0554007801d05b60c6c577845b05ae0fdc4b981cf097611b425a44bb80aa17142e98e23160d12d600687fb20ad11b61e689d3039e0ce40cb88ab218a04f488a864d10ad0fde57780551b6216b42f1866107ee40843b8886087ef04f40cb88aa879b00343fd9092863700340078155003a0b6c18d87f7061a424c4e8431b80aa1b7c2fe831b063f0d1c3b2431b80aa178c32a86df0d760c6c186893d039e354c3ba847122290c6e186855700aa1b7c1e685c706360c7c4e743cd80aa380c24f89c485b728cc16d85c914490b6e02a82da803b2c0400e85c915bd055686a815505f30be45774155801e055416e9051079a2c2c5378b091232071c1fb441d8aae027c13a43cd801e05548288055062a29b453586df1dae25542ab831f8bfa1c942c042dd94660c54507415582aa0b7418f8aef079a15b457543cd80aa0f342e3885108da380a1e6c0550a890c7e0078155079a0c7c18a8382879b015416e86df0d763b440e383cd161629bc1fbc0550dc618ac36f85fd207616044b9829700b633644558085027a218a1e6c4f908b601542e38e3e870715b4534431f8ada2c1a18dc56d13990b7651982dd0ada28b216ec0550b8e0b6e701849f1449055618d856d15f500ee04f816a803b01547018011893e2b7a007c01d02aa2ae455e8a210ac62b2422d8ac10fc61f8402a8ac309f2171c2ae8ac512323ae437186f91e960c7c701803b07061a8435382dd05b6127c00784bf0a2e19cc0084155803a0fdc25a856302a9063616c85cb0d71055625d8155159a2bbc50083cc82ab12ec2ae841d15b22b4c2e38ad509f60f3c7cb86cd02aa01540c6904e89772ba4568855d15fa12ec2b18afa8977116c58084fd0b8e0f3c02a904f0a6e13343668e630d720b644e544b5803a12d45748acd1402157475c8aec896b007425a84bb21aa158c20ec38d083a01544288b028977157400e44b587ee007402a8ad11602116c2ae8afd079e3a2c2b18afb0b8e13f430f883887ef00745158a23144e15741fb8a2e8833073448c4325801a066c84a418d8d72133416c8e6313850076006801d00aa063455e8ac90fca28845628ab91582116c37c8e25062a29742a28ac3064a0c7c2e5909313810c9602a9021099a398c887911113810c7e27d80551b760c7c786425b801a424a0c6c01d031a2b3456a904915a1063600e825b083206341c6832515de2bb476086bd0d223fa456d4325803a096c20c818d08b60e3475c838d00aa2c245958ef6831b2bf45808aff15d2116c02a8e8b0dc6370409e86b1099a229c0c68af1095243ea0c6c00d0fde174c2bb85f1052a063212dc419064a096a1e6c3cd15d50c961c683251d722c0a20ec3cf1971096e5748afd16022bec22d83cf0eb213f412d874f027a2bc40cc88a6883328bc5158a2707ef0f3c1c68cb883830ce4191401d8ada070409d801d157a2b2455c8ac30b8e01548108e032202150a00ec3f7003a2b4456c8ad30b8e2b3402a82d71e96055622e8aca803b07042958393083a05541c68d03071a015400e8aeb160e116c312401d871a04ec635801d15de0f368978ada803b1af434886b50d36116c7408f87097611e41e6848d02e60074310866509a21064270844b1b09107657d831b9602015418d43f79456288c513838d096907062b681c108ae01541fb8ac914422b042a28ac287ef07042f6841d15a22b6456985c708ae01541fb441d8382115c20e838d0d4918963128ef68d4b01544288ef7160e189624f8ae08bdb28ac2f68a228a8b171c1fbc2d71e9507060e083cb07ee2af45648ab90a8a171c2b68ac28a8b116c02a91010fb2380c2a1cabf099a12642b98f2e87ef15b40e080550c4a01542a483f715ae2b4456986df0d763b440e38543039e25a22a1c0550aa23a1c36d43f78a9214ac1c9805508b60fdc5188b0b160a2bfc56385c709f2347c6b1831f1c250fde22d83cb00aa10741c686c5064a2bcc3718edf0fb21a0424c83f6863b003484a82bf213d0a3602a903a838307042b68055051a37c42b6839300aa189402a852b083a150c1c68d630a8a347c2f6831d0bde35d22f6c38d146628b48978a24864b015442841c18ada01540e0828d95922ae456185c71c06127c55d41c183820a342b6839300aa14ac20e83250a872b4c4b484b78dbe1aec8264325871a150419244b5a2a628b220ec05515a22c0457d831ba2a22b7a146c5510ada14ac02a828d157a2b245108ab915822b0c22d85c709f2179c5f186a518510a362b680550c4a15442b6852b07260a342a8856d00aa10745118ad915a6171c2f38be3189230a425b831b1e9510762a8838d064b30e42f3428d8a56015457f85e7189230e41f78f148383107419c823100aa0c942a1856d0382) (ReplayFast.packedGroup 6 0x346954405801a10122aac00d20d5151600690008a6f00347cc44e5801a355a269c00d1c6513460068edc8493003412444b9801a1c2225ac00d1cf90b760068dd88563003415840cf801a033a016c00d00590b6e0068da8842b007407f800f05ba085459384b5062a2be48628ecf05b61a2c2668e88896b3a3c2d98b5905f21ec216ec01d164e414416e8abb071a139216ec45905ba0c5456442dd964e0b7217cc34f1a3a3d74834428d8d961b0a00ec0ff001e015400e8a6f051a2244680830d1356347426a82f914c50a363da8536803b03fc007905103320c5445590c515ce116414682db099a1354577801d12e612d41bf84790d1e1aec6a944b5888a15544db83cb010a12e4351862d02c10b6e68e8b84851b003c56481af08b211e4344869b0612274c68e855d099a13545848f1715dd03fe07f90d483c70c344d540ff81fe2c9c828828d01fe078c593805508b20b6c187d0c51bf10b6e269905083c703fc593905103c60a361c18ae683c7116407f81e3001e41445938383161629bc57c80550bc63bdc321837f09a225cc12bc1cf053e0c2412b8fd113a5078e82884b1164e078c18784b483c7112c1c98b0b159206bc16d8af881ff003c8288199051a085422c81e300aa134c58484fb0dfe431482e8df913a612642ea82df069e3f8c52f80fe83c7153c2f381e30429150e26a885c83c7116402a84d314de431c6fc84990612078c89389d289a7127c1c1428da0a20a342698abb1d8a2b8a269c61f093e0c3a25ac18d15750c8e6d88e4b0fd90c3e25a845905bb01547df428d8ada0e4c82880550a560c3c61c85e70aa21b8c6ef8691039e150a008c1c71231003e1fb8011051a157400781a505ba015419184d315ce2be458488ab08b213ec16b81091d9e1a3c34486930c7e38942fc865502b217444b989d3068e1c82269c4d30c42015433888a089a7015456e8af508b2172427d82d7219e16ac34890f88647003c0d28b270bda0a360cb800f801e0044191854509a6154c02a8b27051a2b9c22c8df9218e179a146c6250519151600782dd0646004425f84d30aba41442a28a6f12e62c2411982d71f6a073c190863f06ba095a2a2c5450c4b3f74310c0550b9244022a2c31514c9134e0068cb522390c8e19183f787ee4352191c32309a6004459385448bdb015456f84591ee637e22a2c5ed0a8a2b245738f931611151602a86ff0dda158c2a245ed80aa2c047c68ade86470694008832320a2134c2b180550dfe1bb42f6861f835e3ae458445ed964e15167038ac307a62bca272c0550dfe3bdc34684591fba2b24573905915f10c8e007801120a2157416e80550dfe1be416b868d1c4a1b0427284fb064617142ea8dbb0f62411a191c4d50be20ce47cb8f570645150e4b989671fd225aa25ac4b5159114de0068ea089cb2b145848fe915c5134e2ae8010861f06bc1c684b4851b015456e8d0f1149055627c85cd1f11040e08184c880230b74007805500220554187828d09a6133426a8af9164e37f2269cb0b1cc6274c16c8ad900aa134c6d8897315ce11642e88f4b160e3cac2b68b0889a716c442e84c50637333c584428d961629bc18d8af9164e134c146897289a72b9c02a8ad90dfe1a347678de906fe4314268cf851ecd0c6e56c819911560c6c2e28a5f02121264751431b89aa29bc02a86ff0df2389418d89d30baa17c400683390ff6218409d81a320a6357a18dc05505b20cec6d2813b04621e446498457161213ec35c430f80220c3c2688b2707060c6a268c30f00222c9c1c190d4861f0694869800f09a2126424f8a5f0baa340418789c489a300441c1c0550eea380c2ce82ed1bf105561c18ad715720554567843700aa3c520aac38315b20554007805509aa134473184991386172c701438387260e0c22584d315922c2c0d78af9086e12c45938d8289a70e0c0088b2700aa380c37f859b0b9219ec6588aba8707003c0aa84d109321354731801107062b240d780551dee1bfc2d2867b19610e0e02a86ff1c0619ec1c144d189aa13421c1c59b0b9632c44e0418d871a0e0c0c6415582aa4352268ca5f1e5e16dc269447187a629920aac01102aa11c225ac31514b9055602a831514ba0e3475c885102a911c602a81af10a21bfc583867b0ada3b045844011a056299c5688b0100221fbc12d89cb0b96134222dc6d721c50f4e1c690af0707166c2ce8f3b0a190b76519800f05ba0c344cd8e63099a13545148a3b144a172422a42db886e360a0c6c93f1e0500760068f27088a154c26c855d1b1a213a007c01d001e063400687e91ec9063600790d7003a01540c68aef0dfe1bb425a418d88e2003c16d83d30706007400783d308e2116c272818d001a1c4c7b244e58fde12ea268c0551c0506362ae818c87072c044b990c5039e0e0a25dc00d1ec911c60cb800e87a701545138197111a0be622d87f285b70074050800e831b01540c690f72249063602a86ff0dda381c2b189cd160613ec0c640a1801a3cb4390834b0d59003e86a82f9001e007416e84bb0142015416d916305ae0f4c0e785e30caa0bbc2388dde87a71d3c57842db80aa0b6c53786ff0dda0f4a16dc45b0aa6015418a897315f20b5c76f86f90dc61ec41bf869b0d62175427284cd0be2157419c82da8977028400782f9164e12ea25fcdb100ce016c3c681b50aba)) (q (ReplayFast.packedGroup 6 0x170c3a08d9e8adf1774528453d88b20424850847488ab006c24143cd886e336a19dc553226d03fe22a809f0ccd03ee2b78571019d007602381da801f007400785c3063e03fc1e683430d9e03ec19d855d1fee14f44e98f7d0b170c2c485453d868617542c58e62879b03fc1e643f389f6196c32e867b0c7e1b242888e9b07e614f22c5c0ab1da503fe18f858b06f2007207dcfcf0b8603fc7638ff7015e067c6d5814f01f644ca2c5c31f0b161e6c3f4801d001e1b3c40a830d00aa271c49e855d08c20b5c38089ce8f371e6c18f858b803a0d1c00785c30b160d8a3cdc79b0d9e1fa400e800f061a170c02a893d1d8e3f3c37c89cf13821b0478f47f78ac614ba3cdc31f0f36096c40a47e994561b3c4b782d7003a003c2e180550bce3b1c2a98afd158208cc32b813b0ac62bec2e3883909fa0f2c1e78dbb205a2ba2367c01d2206003a18fc6cf063e2c04537801d00aa0c244e9855d16123f4478646cf863e0f36580801d001e440c4b98a3305ae01545738563160e13e47b184571f890c7e18a83cd063d14e6881833a879b1ed4381801c8677170c183431f8d9e206a18dc2330a71095e15f82ad019d00fe2e98256803b00745859167063600743fb825a803b003c18d833b00aa1b7c35d86f91c4a00fc18f88ab079a274c3fd801d1da22c1c3b6c5d3034215dc3f0401d8ff600740e6890b1d2a068419c83430c4a28cc42b813b027a45cc577431f861a0c7a389c5750ae60684067431f801e0c6c01f871300aa1b7c2fe831f00aa1be4712876d00aa06940d087e90e4a17144e48e028fd31db419c83430c4a266c430813b027a45cc4e347138e260c3412d887e8fcf12d413747e38d6a1b0429c433b96020c6c02a86e30d620c344e58e63099a069457884e709462b7a18dc31b14de0cec02a830d0bf626ac37585d5104220b43f186ce8637414401f833b0636003c17f831500aa0c4c4858893160e21441bf8ec9224d1f8e1a782df0baa17c419781a302fd0cee19d8a0f14de1f8c84c86eb0d9e20b23f1c33b141e00fc448831b001e01543b88a6114c6117409e91250df2133471282ff10c21754782433b807e0c6c007805520a20c5451988ab06762be437186a105fe1f8c577870d15cd1f8e2e1805508c23ac4764810b02220dfc40488510b5635ec583433b8ff628cc02a877115ce2bbc22e813d224a1be42668e250676274c2ea87a48ee311847588e730f210c6e24c805506361fa4537431b801e1dc424c805520a20c545858af915ce41546fe8ac9099a133c577846110ba0c6c12c4771895e003a37dd05f00591a7615382b5019d02e605c8dd085ff408c17f427f8336062c6eb817f04fd199e758848508ca418a321c3610ee100e601c8ca107de0fd46314359868e0d64312447189b217c222aceb1090a122423284630fc50c7680285f0807f065c01f42578aee0c7201fc055033200fc5858ae515ee03f62518f8c807f003c23880fd007e066406387e504ae29bc53086cf14ca298c2e484cf08a9095e01f847100aa414418a89730bc6190c12b40fda29a066402a80fd14de29843678f8c81fb003c0cc810f00aa03f424c8eb1062a2b2457c8ae70cce2bba0a1c4cf0df503f60cc882a807f453400784710332043c07e8a650d9e29bc53085c90bb61bac34e803f013e3aa40b5904b14c500fe52e803f206e037c53140fd801e11c40cc810f1ffe213c76d809f1d5205ac0ca81430fce1264414848908c60e4435380fd2032107413983510eca0b3a3f3c055062a2be457787e715cd213e00784710332043c7ff85c3007e213c24c8829091216dc2df846508c60dfc6f183970be60124875831515922be45778ae71f6e2c22427c19900aa0c545648af915de2b9c2678f44807f051c78e917310be00fa3f2c3dd1e3911c623887b5062a1fea338c7f10d4d11c6828800f021e19c42ea819900aa213c2308465111a12643678489062a0dfc3f28471003a377a446d14d00aa20ac238881b14de40ec4b9484f821e121c1bf88290932170c02a882b0fe21d5c2aa85c109ee3c3a416c3150bb61724530482b80aa206c5858ac920aa2be240dc055062a1fa67c68a608fcb003c2318465021e1f8e1cb804920c519c60cc805505fe26b47eb4471813e418a1fbc28905990e0e2dd907483c7089c2ff822a803b073c4b9400f87ee003c00e81e306f3063c1a19007061f068431041e383c62c9c00e819700aa0de45738459061d0de60f184b1001e00741a1900721621c9433885b91b9237946bc8ec31a120bd41c189ca842b17543d841e3834a007207fc4d506f1029e07180a6803b435400e821500aa411407f88910212342c53040ff81fe0854007801d14ce29bc822847114ba3a3c2d98b5905f2078a006c00d22b905fe006817e8f8700343e147e1801a4252234c00d08d11ec600691748f4b00348aa4507801a141a282c00d0a091dc60068fec8ecb003489e4759801a3e7a3a7c00d135d1cc60068f508e4b003482b4709801a444a381c00d22390abe00682ae8d73003454f419d801a06722b0c00d0ac117ce00685f2892f003424b462f801a18ba356c00d1abd1a9e0068eea8d4b00344164689801a41da339c00d0e0519c600690b68ccb0034713464d801a403a154c00d0551189600690908237003408d4621801a213a30fc00d20f917b600687a48b57) (ReplayFast.packedGroup 6 0x167637f8e030d1a16742e485cb08ea277a642c9851ef62a62641d029001d32068988b648b9f173c4f885cd140d173e2e785d1169d1f862b481a10fc125362ef85e1129931fe16d909a8af7133c3ec40cb8192032c2bd4c7d996a2a7a63cc439121131c62e68c7098ef101420646d38baa1b4a639c389001d1d5e21a875698e30e8428b41af959206ba637cb4d16723b3c5b44a178bbe178450b4c6d969e2cec24d8b6a95cf0e4c0078b270962112c5734c69886a4382631c29303fd31862f085dd14b1317e4cb8eb91321050626e8140808b0fa402290ea98bb004c5a34c578586451a625c265001d30ae181812704552d1e0128399211d1bd62ea83550de9150e6e5822489ef17242e38b46848713dc121423f9daa10220dfc4d5037e150c11f8fb2873b0e744d54c29906e22fa613c2d11ca609625d9c38d176632c20f7c50303dd305620f8caa805f00bc65f803318cd301624285b71b792b9e5738ac91b052f6e2cc8ea497af01b41124ba9a0c6029405b8e0c8a2f13e428b8ecd0a1d2b362df8acc88df1b7c6888ef70d7611ba5d2c00f170b0d341108ace9707127459c4acfa2c22b3c6c283b91afd2b3e1df83b51b1d1eae56787aa965f3abc36b4ac995922cbc59c4b599cf2452a121c2431cd12cbe1c28389163d2b261c38389161d28ce6cd8ac88e231c445194afb95f6323a1f0c02907c22022595ced116f12c5e2ef85e114892c265be891916ed202e405881f109a126c4184b059f2e3ef2581c70500d12bfe117852304492bf66cd8b2508662dba574c3b71a712b465748ad095cb2b9457e83c3078a35aa57ecc8b077e321a572cae519192bee6bb83c11ae50996132908a95ef31a467583b719d911362268c6c95e72bcc57b83c3077e329257bcc99078a361257ac40905a2109204ac09508a52bce6c38d930782329a564cb0b159210dc57c4af18e620d8a577cfcf072d2b766c3908b15ba329a576c54f081d2bae29788a4959f0bdc6378acf18e631c2574cae919060f0c6a54ae9878a0efc63f4ae79b362c9459f8fd916dd090e147824295cb35b46b848a59e5a2292568cc851a9a0f046ac437d9dce0df23d5c7ab15a12b8e4d88e0295c3361c653908b078208346c94add878237146c94adb874e033a56bc425001d2b566538f1b19c92b4e63c8c7d076631da568cc8318fe0ecc64047ab8f560f041dd8d488f571eac6a74acf87820edc682426584ca3dc2566c5bd06f92b2e48983cf12492b1e1198a20958b0e2473a8f28958710cc5924ac1851215ea55fc435070a437a55ec389207e204a55dc6df0d760e2455cc50d0b4a3bda558c5d514bd2a8e1a78df4953f11c454ac577150f15e4537c1a3019d28a62308a2906da132a536c2df1c521552344ced90d721a220e1c05b083a0a0c0e14a3b8b8e17245494a339d46380a30ec5e11d790bfe17f861c8e073c9c38142ff861a17742fd86eb12d617242ed84a505fd164e2c989e290771bac37686b72209139e28685a508f109d6040807d04e906c61c3883a81eb03d40d8415b89ce2e0c0ad496988ba3eb240ac969102928c6252800e945f0dfc7554a2d816602fc166410182021702515cf31091128a62308fc71f39289e1bf8eb88f7b016c3de841c944b3d9c2d58e448eaf10e458b437586ea0eb21acc34306b10f4e25483d281bf128c06f41018b720402143c28722b10cae231875681570cac0554a238bc24492510c5dd1e1124262ef8908943b03247d34a0f8bba36b2500ceff1efd0cf62ee8f0c85030a0419e4413a102104a339d0070ce50fa62a883e893ff12947e943a393720e8a02bc05720d91a9680386a48c9b401c32647978b9a1e5a4bfc41d1f62429a02bd06f00ae12b44bf489d95462a1c7678a94884f155c04b90b487cb22741f280cb1d96109a4f6c2a7044d04062df81010f211dc62e086e108fe428a04dc09b00a105e63b8817883df07bc4f649a58bc217744d249ed847207124f5c343221d274618689ba8e13174c38449cf821243e24e6c5c90b9627aa4e5d1770669271e2e585c713fd27160a489c3099216fc66b49c38292132a15ec2bd0459270626e825891df17842ee88ee9363171c4d849b9861a0c544dc45118b4a14424d8c5c90b9627b2454c8a904e126be0708272935b04ec0af49ab913a3ac24cdc5571c11040626a81010be125c618688d492df1684239496b862a26c24b4c4a509562ca24b3c363031e0ac24aac0c91fe524fe2b5819d88e2067249ec5bb09aa3d6248ec2b5122f01bc11746d386ae1b4a48ac5e10bba2872234c4690989243616d88aa90d3133443448f3824e3242427c0c9016e0b2a228c91d109d03be077845091571d6484d4345868a0482454ce9304e5229e18a8954914b398439887208883112422080ce88e317541ab847091470c5453448a1862a2ac244fcf5f001915be2f0856e884f3e74213889d88c23e6a448c2db0b8122362e184610b81217e2e182db0d11215e0968302909f245425189168243048417e48398bca165a416c82d090a120c1c78758905b118c16d875907221222415c5030b7614043ac848490371034262809108d10076138801d04e5205656f849f15a11fa60338e308f373c942424671821e19c22b8c4610ae1061e0c380ce8e83068c356471985c64222380c34f1eb91b3e0a287188cb715e42bb80ce8ae3))))) (q (q (q (ReplayFast.packedGroup 6 0x38dc2d28a2285770c7c1e98a8d05762a4a2ccc0a3218232a229dc47111cd11e61c68478897723e41e9907a88b729a482688a68203170c230893d02010fa60518df3068a003c1e9c4a517b50d16186896a8577177c0dc40a3862e0aec0518345034a249c48783d3125e10dc78a85e1042a23b21e9c0a305761ccc25d43458146237c15dc31705750bee2568bda8577028c1a282bb0e5a096a15dc2bb01460bec1a283e908b6028c0d2821507a5116e2fd86d704b6438c39a43e9834a028c1a2872f04b50aee05181a505760fa422d88c7039e1c6c482445b834a028c15d834505f60fa422d85d70bc214ec25680548a771dd40e787b112a1116e2fd86d701fa438c49043e99fbe24642b6892a868b028c0d282bb05f60afc18b85d30f620d142f0830d11a10d1647088dd0bf6116a17dc5630577028c15d82fb15d60d1c2ea8a4306c61c94560808100fa397217dc2bb0146069446e82bf15d614b447084371e2a112c62942bf862e0c3446b42bb8146069417d85d50f620c5c15d82bf0a5a0d142f08bf7039e230a1a2c6ff0bf619ec36b88cb209a1f2a15fc5d50f62157447786ff01fa19ec15f42bb862e17543d882bb0a7623aa17dc0a3034a0c5c18688c1039e23543ba42bf9192413448f42bb9fbe3b4418b892881470aec2bc85d30146158c3d882fb03e60d1c5218345191a15b414b82bf0ade1b6c42a80ce85f71b0c15d80a3034a158c17d87530dae0bec2e589d88577069405182bb0baa42cc3d883e90b32171c25186230bc228fa311c3470bf61b5c1b182970b022d2a2e3c5d50f62210c4c48b65148e3ed4364910d031e1c4c5b345998976003c256884287d317543d887150e420fa42f0859914a628dc31185da87d3380c2fd85c70dae0fa2390cc810bc2291a38ace63099a17543d8855d097615bc6fe88428577028c0d285d905751b0e05181a50bb3003c1cec4ad0f0d0aee05189c705760bee2ed8e030de217842fe813921620a5c2c08c748577028c160826fa162271c70185e102730c344d140a3834a09bc24c80a3027223f40f983471cc6290c17e8185164e0e7426f413984de069464540a3857609bc0518138857709bc14581a505f617543d882bb12ee2c6419f8a348577069415d82fb0bb21d4412d45d99cc613342ea87b1068e09bc24c81a5039e176477986c30bc238846ef85a509f20dfc1c688b516663b245118b548d871b5c3618a4b1492160427c8519052e078464642fb834a275c0d282fb068642c43d88297014e16e46f28cfd1d8608c46d18e97039e1dfc6db81bb11050bee74b81cf061a27e417d89a0867f13e40e7833e8a771aec7da433f8bc2388217dc5e10ef50aee13781a5058242c400784ad095612ec3a887150ffa1e7c65788331e422042145c4ad001d09be13782b3051615e40d08e95069615dc3f3428b84de04e413790b305660aec5ac817c84df09bc14585d30f621dd40e78ca91296178407e897485171dd40e78ca912f21d142e38e030bba25ec0d0818f11cd09be0d2828b0af209bc0f9834714860d1464682bf019e32a43fe428b834a09bc2ea87b11966262c8a4894e84df1dd418690fc8377073c29d41398a560acc655822f044e0d8c73c826f1b460cfc14540a3893205f473c82bb05821c844528225014614a40dd82fb027132ce0e7877497b744d41c38bda99570acc2a88d668e2304243884ca9994220ec00785db0b3244d2653c38914d5323e22e8a22955334a45548dde8fcf13943f34c77839e021c6604bb3871a13e408488510b422eca075c0eb089d07be0e881ee87c311841f04005841600125b8c503191d1f0623187c084ff10bc13f4b1d8bbe3d3a40dc0b310351a662ef869887e7073c1f949338bc22142182c5ef0609001620b800491eb23d4697489f890e014444f491182ea3e723e5c9291266438c48843e996ca2dc48718b1c87a717844778ca507a50f8e299824e808b08f41f48c77008a005400c8eab07c616f43e58e1687c73e448a783e2994b170c7414ca1870e003a64dc027029d29ae2558dea94c712ac1c2896e88d327a42a18a3b1c0504362d58468813302640864a618a86380a48ac315122905e61f281791476326c36f86c90bfa0c5453084a514d62974534903314c5298654b8a731e9a298264dc1791c0523fe18b88fe93d30c544f4472b862a0c5c39546a5869e1a948934c998eb23aaa649c1ed222d2a762ea834f22da3eea4b7c96f0dd6176c2cc901c92df1a2c4b7489d88b242b244cce030bb61774375868b062a2264715889c94770c5451d4543862a2a7205cc0b90a852b1e27e8ac687cb26ac7588ec906da0f92089c0150226418a647c2e12259323639b8224933f177c2f0899e91bb0c5c80a48d5862e0c3446e84ad11a9322e18689c8823b047478d4c7787d201248754ba9827205dc091496f92de17ea058c16d016123a64749063008e2ea214dc29b22b52cae48c8b2a84cb09942c6834c838b07142e044b5896a31da0e2c1c505b5321e276840506aa17c250cc0b72005284e4288b78919b003c1328e6f15e6003a1f3cc9b07cd0a6e14d8ab70536284a465c8c7119a438c46547e38fc63c2a0dbc1b71ce1280e5268a3d09362902474c04b203d239e2ba8573019d0f4e47488ed11d60f4c47349d9940627dc87189d894270a744b249df9422284c50c90af1435) (q (ReplayFast.packedGroup 6 0x27a43b785571e01027651d809d0e7623e425185db0dd61a2c17188f717b23b3a082c02d05b60412171c09d14761cec47c84a313360aee47a85db0dd6416c83d40898baa022204ec09d147600bc39085db0dd617ec2588c5a813b02740878ca5147627a42ed86eb0d6e11a4755837f1bc231ac45042218bb61bac35b8ed11e2229e204ed10313d200bc2ea809d05c207b40e883030456049c0978cf105da34fa04ec02f013a2474022805104420a063348a6d0dea1b4c0674221813a011402882db001e17544f49127020a0d5c39a405180da0142082c2e3023e042c369810483d73d840f4c55d0df9070e83d88f902d7329c47b402f82d6158c017852e82d700bc29940fb84b600e6011801303b500be859802f0e0600e48608199011d02b63e5852a811f00e4047809f07da080412684b11b622ee408e8b9e811f088c110805a811312fc41082f8807341fc0878189013e05ac19581950b861754881852b03e603ec449871921021d940e1402f8e06065c3818199015a1f142588393057614a422589e90bae07cc38c870302ae003c09081eb04460d346ee809921e607cc1c98ad1069a0804126869d074e0e4c28a82f1005a06ac5b881e91dde18c4017860d0072023c6338ce30782337201ccca10072022466e41eb844a1c6c3cf40ad8f8a12c41c982bb0a52112c4f48703043e088405641b189760c540d840ad8bae07cc38c851504020934178800f02422b945c28ad104f607ac31a86330cc619240ca80ad15f60d548798adb0ec902b613d835d050202b415147c585761c0c3bfd07f0e5f07cc0ca872e8ea307cc397c1210cb50aee38181990e5e0aec25d40fba1de03ea381d0b30ea21c0c3e2877f0aae1f4e62e87cb83e6048454a47c58e0614a41ed85571e021c0c0f981210ea243048b7879f044a0ad40d4479f80de196a381c7510a561e7c2ae87031476430444c479f8ea21dfe860876fa2de01123a9d0c10ee91d4639785290e8b1ccc2ab83ea896b07cc3738e3505c222aa1f5c1f3001e04842b68745095e31f42bb85790f820fac25a908f06fe0c543eb89ff0f7d1d162b68f010e891bee2e184611c5235ec3ac86fa8e8b27a44498915001e170c36f8e030d761cd42cd84611c5214346bd837f19311cd618a891514c217245478847152d1cce02281c7001e24643ba84a50ada1f4a1edc045013b071c4f4877480a30274088839100a10df61c783db06f90d5e16d85c3005a08d41c783db1dce2b32090c35702411cbe881852a89270c545528a8909262a5a2a1ca3b0e42176c3759099062a277c51d85db0dda1c047dd823d0a861bfa396c34f1f511c8618a90128e3702048a147158a9e3f6c121854f071e0f6c20446db87b600b20a2c5c30a9e11843f283dd0fe21ee442e814502e217a48b846c380d22b7437b8ad48b3b153c6e1859c8b4f1bfc2d38e208cd31184311463d832e028a0c5c18b0336239a311c4db212d187e2a783d7084610222e3c52b15e9114618b84508b3b0f747e1432980562f82121c3290c3d08a61a586208147090c11489b50516028c2ce8243045226d417f83450b92176c37986b10b8e11842ae885d137a003c2668e0a8b8f0d143be89b28b3317f42cc459d84862f74269cc7312dd08a6121822914620d12114c0a304860bfc0df83450b9208a44d94243861a06944e482430146171c2e18fcf21621ec46d8880101da16e40578ff719fa134c7fc859d1935171e12181a5014642c43d8834301da16e42d685c5200e02bc67e8de50506134c21188e71cbe0f9c2ed86eb0b3a053c01382450566098446c840b06fe3aba2cec4db0fb5090e0d289c9014616742e18db10486267c3ba8e030b92073c4a04243834a16742e180a31b62003c12186230b8e269436f86ff0bc618fc16286611e8e269c4448a0902b2251a311c9fb1342220c87e83e91285171e2ce85c3014636c412189a50c46380a121c0a3048615b435d89b10f8916762e389a517b21672311c5c511021f822e3c56d13622b8c2f085a110f63be44ce43d387a63d2a2d2c1cf1b6d16664f28dec86530904326424388c20f74483880906fe009c121850c860b17ec77981cf12990bee1ee830506510afe014814e81470bec05187850146166415f830d0ede00fa2ccc0a3008a071c18689db1da21aec3788e07146227521f4d1791e15028e18a83e901460bfc2cc85510ada26e45d98e0917b916660518045061a0fa42d282ff1dda24ec2b680870b3116962ae82fe8b33071c4dc84f91c4214ac5de43e9834a0bee1868045038e27243ba41019bc61de2051c30d10fa069444182fb10fd011605180451a2e011405183e902020c5444b8a911542172425180fd0bb6177c2f085dd0dd61bcc54d8a1b155619a434586b105be0d3c2ae89cf1d4e2ab454189610c7a118443483f887d30c5408080a3008a2a442e483e91c06177c2f08a9b1546286a1f4ca91094a299a080c04501461cf2022c315014604041f484bb13d229cc2e485db0dd6380c3ba90990bba073c5088a7b008a255a1f4c0a3020216641f4800f062a12bc5588a7314ea172425282288b33028c08084bb862a29c45398ca714b90f4e1748e2085772c9c65441018202028c4f48bdb063d040618a80a30976028c1f485990baa040425782bb112615dc50b800f0ac61bfc1e98f2f0cf622545468a15099a) (ReplayFast.packedGroup 6 0x137c731416f805e03f4009802303ba070c13487bb02de12ac108416f8f761cfc15582110b920e240b7426980fa12bc39f8081033201147938a2d199a0aac2528211862a1ed20e1c0fd0f8e070c3dd84a901fa070c26987ba838703f43e38f2103861bac14585db0b920aaa0e1c02f01fa436418241b183e63de207ec25b036203f40e141b181fa00bc86081b11476176c13486ea83632a7c07e802f03620842134c00f062a1adc69282688423430451d85db0dd61a2c35b800f062a084475f8269950a41344ac42119502257c53281cf0ecd06c6860800f112615b448a83151f1a2aec53f416f8bb61bac35b8d5281fb03f47e781b081fb03f447c802f04d103f6100802f042206c407e84af105a07b415d852b01a20dec0e381b5062a05bc136835d895e20b40f682e10baa0494181426d890a115c2db8e35001e1e941a784a5099a285444a8a23151905be3e083ad0a5628ec01782f10bb6356c6b486eb02de1adc70c826d0a26180c1bf835d0d850dee113822b06e201bc2428e111c690dc6113822b024e01bc70882fc857712bc41681ed05c21f0425a8f79052a068c2bb8e3c81fb27a41b88a3b0bb61bac295802f03620c543ba81c7057603f4088810b0baa298418283570a0a0b7c64940fd805e27a451d85db0dd61adc22d8c27039e258c4ad895f0742311c07e437193d200bc10881b10bae07cc38c8327062a32cc4ad895f12ba177c07e433b83e6175c2e18487091216fc6d78e35025e0a5411282cd01c603c444f8411081615041bd43278b86118437d832719c235ec3ac43278b86118437d905f05be1a2215dc9e91476176c37586b708b6073c4b184f918d628bc15d4307821e0cac2eb81f30a520e0c84387190a0619c2108c02f042223e4134d07b094a17242ed86eb0d6e0c544628db90dfa3b442b68370842306644f48775042228ec2ed86eb0d6e00bc0cc810f062a116c134837f0a163aac15dc1cf05d2258c4ad895f0d322572108c02f036245bc1084269836200bc0e382111476176c37586b718d60c540e789628423043c2eb821103e60e4438c86a716e215b43f68246836306c48608ca9097506c60d8802f03320114257810109061224231875903663244093893f0906118c134852b119909a6704856d0ab106c60d889e922de09a215bc23307e60c9a134c563147627a40178045021e170c1838268854f043c29481f3045604dc60242698bb61bac41d8a2f060908460f985d7054d06c6017821113d20f6c134828711f241ec2e481b0850f07cc15b8225057604b414382fc857720a41438e34856f04dc414812b1b5d0a9e0878fd5091216fc42b4269805e0f6c08785d703ae15c40f98719112623a2108c02f147614ac4f4876f0422071c15d8221821e08840368137145620a2110c22b045e07c46e542118bb61bac35b822104d907d62ab8269008907ae040807d04e503ee108811c805f00bc0cb80fb005e01142ab827504b503ee0f580fb005d07ae859802e82d71cdc116409d83da074411340418d223cca017c02f0ac60102017c09d11f21cac020802f03d641ec153816b0bae12bc3e0882b1fd607d441642a7a0f612942e488f51e22071c0cc804483d7027447c907b02d6027447c85c90e76128c83d81b1054e1ef404e88f90b921cec25185db0dd61adc395804103d607d415b80150052042c006837f10be3b0427f86fc856f01040f581f5013a170c47c85c90e76128c83d81b10bb61bac35b872b0ada1bf4760837f14c2118437d8ce119310a9e04e873b11f201040e38b0d0ada1bf20f5c09d11f2172439d84a320f606c439580410bae1c642b68a610e5a1bea0d8c5db0dd6416c47a409d8082158c04e8199013a010439985570e8a1f4a04ec0410bae07cc38c802f013a06c42ab809f1e0207ac25891651b6107ae2eb83831faa19c464e89ee836302744f48041005e1dfc25883930362361a04ec0410bae07cc38c802f13d20274258916f045634fc036811505da33c204ec09d0aae0fac020409d8e660106153837111f202740208a3b005e41ec77384a50742364425781eb11ed0a9e04e8199013a00bc02082b7067601140e38753013a00bc02082b7067612bc49f800f0f6e341c15584a5070e361a020c09d033201020bcc1f1054e08b2020ca3b013a00bc02088f920f612942ed86eb0d1605e41b883a1074e23dc1c49034874f12bc3e0911e86e30c5447f4179808a071c110404194760274017824d040205e41f68557008201f40418c5d211e1034257837f08620aac00784a519ca176c08e83c885570c543df426d9da2228a020c09d02f2155c01785d508e2003c02082e314de101426b87a51dce04dc2af85e6808302740bc800f0baa0dc48608a3b005e071c1d3846900820dfc3af40418aae2bd4208812f00820aac136446988e2175464343a782f20dc48608557005e31642f3405183a601421b8c02f05f202721aec48311e6122217cc4af0f82175423887a509ae29bc37a82e303a615520bcc09d008a07440e982f9095e05e401280b30182341c1d8844f17490be602281c7147643040d8875e82f3027425782db18fe243424183710b8617543b882df1d0605e2171c1f113d9027651d809d00460204009802100fa0b8c83f88230e42150c2ed8557144a1e34378849308620a5c75d42e385c6208c04e42e3813a))) (q (q (ReplayFast.packedGroup 6 0x41458b81b88173042c08887590eca155411d4011805e003404e810b01720c9c03981110d72044c0f981071002047c3e08135024204a4008822482530ad43a84121962e32dc61440b98ac600340178073013a044408586b9022607cc2b68c610dbe1aec2fe800f024204141c38513038e04bc05c4121821604840a683e51f3a04a42f782fc8227175c2e182df03de224204ec07322060272082cb13163622b451c8b15099e323a04ec00d005e01cc0898557065601442aa8801023e14ac3528c61028a049c082837f03da02742438cad0b761f3a0a2c0510aaa17542e18461050206dc48e411f80a215542ea81f311261b9c38c8c6106721d940168b7104621be4712833d1c9e2962089c02f001e112c089811f0a56062475c837f070e3aac0a2418996461e9c5a88b7d086612846298846823f044c017800d001e17540f9889302421c64630814d0dbe047c35d85fd028a0e1c28981c7017201bc0d44113805e003c039856d0a5605bc0898eab01362c5c0dc814482df0b7c1a78ea682270dfc039856d001a00bc0898b17024d044e3fc84611d620f8440481130eca0f7c48e80cf09ba2442093c6e30c56214486588bd14ae38145af40b9844a0a5c75c8b230f4e160c5be407380e63f3c039800d005e062408381b102de14ac0938ffd0b4e02e407f4127821604442ea85c30a0a0d5c01582e103da0c0c2e08129024e11fc466416f8362042c08881070baa170c0f988930d7215b458b824702de06ec2df81c5038e169a0ddc133090505be08885c3071e11fc2aa816e8363042c088800f0baa170c334857114da0a0419390410da61bd4037852b03c608bc0f682850eb20e3c2124189805e01cc006818910023ff436f86bb036203fc59580b98a1602e20d8c02f001a01cc40081890656003c2ea85c303e6224c12387190376155435c81b1038906ee017800d00e620040c4800f07220cec0d8c1c7161224643d38b5118f22d820c4c32b0baa170c23085711d56417c5368281111a01bc400816f0a564514284416f8e9e06c2086c23f081d02e60e7898d12e626144c3899505d21a62039c00d005e003c0398189017215747fe80fc8173003c0398189017242a4085811101fa17542b884610b86177408682df046a22fc4cb81bb164504362ae8c6080e702e42b1889300e6003c0a283870ada05bc62f4073821601ca05cc0b9001e06242ea80fd021a15747fe410d81fa167c7588eab0ae212641bf87890e0a143435e86b1021a073c5f681c3037622c41d088bc83872c4c1d08b208313112c29580fd15fa314a05cc56303e6224c2ea87190242053408f800f028a224c0f985d50e3204840a6811f162e003c1c38ddf038e1e7c05c414596262c9458d8b1514662422097c06f0ea1047e755856d1451046e75c8ddf10a2073c4c940fd81fe03f436f86bb01fe3b440e7897d070e25ca04dcb0701362daa086c98d12fa419c4b940ff9ea621444ca40738bae170c2308e090ab213fc2e082df0a7e2022006c073133601cc0ca810f0b8600bc07f81c703a2074c00682db06fe1fe441485d5220617cc16f87510a56144c35d8113021a2c5c36f410d8312043426d80ce82270d540f881c302f103fe039810f0b861754881800f08961cbc29580ff05be0d3c1bb830102261224097842482271b841cb806d025a01a207fc07322061cbc29582e30226112c007810f0b8603fc08f811b026e08ba08fc5d50b863f542df81d882371fe47339062822706540c480cf0207136c214825880e7065c039409b96be2c845a78433121101ce01781030baa003c039898d0136261c2b881128137261425085df08ba133c48486ff08721a5c4cc8df7060e2652039c5d5021e040c195802f0136047c2df86f500e61fb41a78fe31db6090c38a811b1cd901ce08781030baa00bc04d811f0b7e15c41088489028a01ca108c02f0ae22c5c0e3801a823f170c82f8d9e8137043c195809b023e1fb41a78242823f043c195809b0aaa175408f8489001a05160f68856823f044c58b837f1ea5044e087832b0136155437a86d30baa170c75584610cd20514446811f0a6e033c284806f03da089411582c30a5501ce039811305b5026e087806d0722026a08fc11f0d9d070e09782fc820700bc081898d130a25f40e189870bbe133c22e86e31b821ac44cb855d131a334427441c3805e25f40878eb10e02003c24c89530866045e2f08dfa820700bc08b8103038e070c29c8b170aba24646ef8ca11645070e0e385d5021e170c0e18485091216fc232837f0be6377c0da8fbb162d070e2ea85c30202003c2258fd50b7e070c29581d986ee04dc21241c3838e24644498b171bbe15b41c38b228207070c29c8b170205070e143852b0441045e2ea810f0ae23aac1bf8117050e14ac7a98bf705da2f320b7cc611ea5045e2b585690bd9040e36f86bb1ea6073c76882a701fb2c1c1c38b20805f03f405f80b300fa004c0408023005e045c0ec81030e5608440cf80451e4e0b2c1f14103822e05bc0e18269005e03f4228810284d3065c0b74211862e1c8a08bc117034a05ba08bc1c301fa00bc0b780130046077406080b3010601f40128197008a0e64205845305820d641b1410380fe02f4041810319661d2a081ce990b92176c37586e90d2a0c142658103099a0d1c08b41c381fa05bc79080c1017a) (ReplayFast.packedGroup 6 0x7062f081c083c7158c54e415b801a096c00d855d0dfa177439d802f198641cc0f4888712323ae42fd85e303c60bb41bf86ab0c5a1184764849902b507a6267845d03d20c4c51188f083d3240c50f81cd0e1a410c78541e584661f8a0e9c01b001a096c0178fa3123207a20cac8bf02122cf202dcb3b021222f200dc1d3003607940f78195001a00bc54e816f0e0200447dd86fd03ee08c448c82cf0cde071c0e6805b159507be0f2800d005e1cec10889190dfa08641898a1f0bc2388427c81ee843323c42f08e2109f215b449a4211981a073447881f1a1321b5c41a800e83cb065c00dc1d3001a00bc12d8cc3003607940b78fe30dfa04ec2ee891905da20da0f2c00d005e07c40f1c00d0e7600bc0f186df0dfe073435d868d03c9006e006825b0e76074c00d8a9d02de3f8c89386fd0296003c75c8327070e23d200dc02f001a330c00d81f18bc223c41898a1e8037003401786df0d76006c0e6831310063b4437e81ef8ada2aca00dc5e30c5a17ec355800d005e23c40f7892503e2041c176801b1d5507c623085c3106e056c09d849909963b24758879b06da0dfc085855512661a2449a41ef8dc61a8409e8e2d20e5079648d8ebf1215078e2d3816311f60c4c084887683b32604084887883a700bc00681d71f46096c0e8c2c9053614cc69941c584660b5c19087290b4907061c681c283632bdc226419d9d1a3b4207fc37f01fd02ee2a780bb07ae10fc8a341458712071209ac3871b32421202ac13d20710036006802f00aa04d40a28f27100e21940608025076220c43fd8d0707420e1c6178850828b0154006802f026a43643d782d710ca20c42e6802501820ec427c808300fe14ac3fd83a11a42362c65a8e39107d04d641890d90f5e1fec2f082d7026a207c22c849d0fe6066438f41358bc23c840cc883f0e3e1174511813d0df2133471281c1221d0156006802f00aa219486c87af1062173427c85e105ae04d441f8f21103e202c0a641358b9a151a02ac563109a21cc3fd856d10da1e2c48c8297038e1c6c6ea400d80aa0694006405f839e0fa2006c055001a00bc0a282df11261bd40ce800f069e1754693816f026a0e2402f81b118d6030c35b8a9904d626120d8cb4f1f562af209acb3b130204d4596414580aa24fc0a2412f893a04ba0a2c1b1001a00bc178800f03a2051202fc38916a6017c5bd41d1801e0e24017805519fe068c29d8c61142505165458b3b167e206440e8a3d165a17841d0885107020e2c0a241c39bbe1bfc176867b0d1a139a0ddc393084906de22c849d1f9106c654f8054824f13e43a64055824e31cc0068055005e049c0d78b27165a2cd40db85630112157459d88af167a17342ee89190bc617ec0d882ed0c5a1aac22b815b0f65049e0068055164e00bc0dd8563001e049c5b581c51689049e09381c2838b0e842e68de90d1e1b1c79c41c3805e2d3c6f4868f0d1a1aec88241bb9d72157459e41b9813e023c0948d908083010428641b7805e2cb44c08ad9039e158c6388b3a828b173427c85e11f6a06c471086c70bfa117c0e4851b053217d431881e4826b0e8409a40eb81d620d204acd130c3e02546f641358b9a073c28b4055828a01540068134836313e41e94189943e05bc55a4047808e3b520a6c45905d6342a09ac02f026a14ac1bf8c73164e12c459a8ad9165a2cec1d0843915c236446e38d92828b0154006802f026a31cc5938b3515b2224c42385e11479047e3b2811e826b345459f412f88b22092094cddd193a103a08fc227045601b435c8feb0a4e092c1b58e48817313e428688510d7a16844294055801a00bc08f812f0a5604d402a8b6b15f212c459381291689015602a80b910a238ea09ac02f166a2b6459d84390ed504be006802f025e04d457c8cff0ada2db209ac0550dbe1aec34f8ab880ab167c2d0805522363cca097ceb90ada2cf208fc00d005e2dbc59f8b0b023e049c5bd41299b0e0e843828d90824f129c0908c6b0083168402086bc823f00bc5b78b0b001a2cfc253811f02433444176846e823f17844498a5a81d71b543cb40b98dbe1bfc35d868d18d63ab459d409d9a6a34dc1dd8ad280231754396400d801a0694006893f001a004404e80ad815a0be204ec00d0baa12bc3d284d708e202740f88a6e813b003425785d50f4a135c008809b026211c434e809d0a5608b204ec00d0022026c088802f0baa12bc52f84710f4a135c34e85791126033c58b806f044a071c0e882db08a9026e23885d5095e1e9426b869d213616fc23284630dea026c3b280cf03e614ac48e409b895e426c24484630eca2f5c1cb4011801a00441ae800d0022044425785d508e21e9426b8073001e14ac729809b013a07b40f881dd122e033a04ec371045a04040758b848137003c2958e5301360dc4142821900d1026e080821d189501ce2ea84af0f4a135c2388a86802312bc84d85b70b7e11c43d286f509ae29ba006c25b01363f3c039809d0022026c05c85570222041c006802f0baa003c29581131ffa169c0e3811f0f8204d411791271ffa049c1bf824b0b8d047e08887590aaa07b461541138502051404b86088173141405c846306f9026e0399103005e0034039809d0022026c225800f0a5604140c48c531d721b7c1c385fd0afe2c92082ca3316de2b0c585409b8172003c0b783e10136)) (q (ReplayFast.packedGroup 6 0x27c20c3c421030d05960b2802b0c0d070667b8372837f075c5fa81b99f4624c40e58990831306240c0c00d0301062618b800d12e106062c589d282f30c2c4ee4171801a234a0adc00d024505360068ffa811f1844343860f0cda0d9c04785150afa14b20a1c63d05fd039603e8083081902e600683a281573ae448c86df06fe071c364897e812b02542ae8a0c812b15f4055888b0b3a26a42f0809506fe28142b68851140d02562be80ab111602542be80ab0332222a055c14313fa2834502856d0156281c4f8846113ce042405c8ecf06fe166434740ab82ae2834072837f10ba1ee41ee854f0f2a15b450385e9015639a450288510ed6178421889a9081a052c0248170815703941bf80ab135217844288a04815703941bf885d0f7208f4120894901561de450281cf16fe2142072c7b910ba06042a78795201a37b468980e50aea033a0a1c157037d047e2608087049a055c3ed80a909b603bc5db41139c2e16f47c840df8b660cd2068cddd041a1c1420440b7861627f2056c51f1dcd026e20a83ef0875023e1d9843c8113032405b82ce8023009c00a81dc801b0224008800d0f9a0c5442d4089802201fc74c800d0f46216c3f790990dd6209c2e48cba80e710e4354405186c226bc4544011802200340a6800d0022096c89c401180a224fc047801100a2003412d80730f3a172425185db0dd61a2c0448d172206320c0684089811e0034028825b00e617243ce84a30bb61bac345801101121a0c7e781d2811f014449f8051001a2d34008825b011e2c7c04d8b750bba1b8c348831f2052440c59c409b8aba0142047c00d00a22d340088b6904b6158c5b985cd0112157482888bb16ea0e8427e8fcf01a2042476787eb0d1d0156118900a80a3014402a81a50136003403980d108b2414404780ad1a2e0e1453540ad83123d0c58f409b80aa004402884af0baa11c404d87a509ae04c4543847109ae14ac0bc8a6e80ab015402880ad002103463fa8b38815b00342258b2715ce12c405685c90bb6003c375868b21661fd48148d16815b0e4c5a18b2915be3f64588405d8bbe050a02ac00d00a2112c12d90510fa201cc3ce87570942015403990510a56346c1d08d8f05a2394c12c8d95099e3f02028c051033201440d2805d0f9600348288073011e346c2e680ad0d061fd422c81091df102b6006905100e6023c45d8b390312343a047c8151705017600880ad00a30034008805104b6155c04f812920a21e7403984a1011e017425880d10bae07cc29387190a02047a068c00d00e61e7482884a10aae06e41d08d1a80bb266c0084051801a096c828879d00e612843e8843900a212c402a84a10a5601746c983a1041a3642028c00d04b61e748288073094210e40288055912615b42b78dfa80a3003412d90510f3a10e4008805100e614ac40080550226037c5c040738faa2d3202ecb37101a22e202acb69169a2c045b980eb16e9004602a8073001a056c0e0801103320034039805512021f542e4846d094a176c37885fd0dda3ee400881d11a2e298c21a805d0fea369c0688a9a83a3003403980550d061f542e485db0dd61a2c0e881d3939e1fd20e8c073001a01543ea85c91202176c37885fd1f72004425782bb0f82346429583ad1b220e848188a66838703a4885407380e6096c00691388313177c2f0818880e700440cc8073038324fc0084073801a00440398b4d11762c0459c84590212127468586590bbe062652a8aa316b901ce00880730022003402a84af16ee2644557829f160222ec5a68b730a560e840c48b1f0e16021c5de8ff48313080417887c1105a0eb40f68d6f1aaa0dec10e8e1f036a327c66f8d650e0e3c6a02ac1a50023003c008818900a9053612d815a802300340a6805504b62404256856309ee34642ed86f10d8e0704008855d03c2147428c84fd1691070602a84ad0bb61bac006814d04b624042ae89150bf5056e18b83fa80ab00345b481c102b615a42b183af09622c9c0068b4d16e62ce41d085cd1882157402a8b7482b700345a684a1065a2dd42ee815a838305340068b7682b700347e78cfb163d05360a68317001a2da40a6800d087208042be853303ae26440e5829d17ee3af20a6c14d02b606260c4800d0f3106260068b430b92129470185e1042a291a0adc14d001a2da20a6c14d04b6056c47c816f895a10e42e4856682b705340068930829b096c0a6800d095a056c449856d122a211a0adc4ad0872346470386f30d6213aa0a6c25b087200345578991053e0534449861d14a905362be852b1d7a314c61080f107ed015627e814c805f11044db401b8b561032006c00d005e006c39c83130fbe0694017800d00361ce418987df00fe3a643d78739039a00e402a8f2d0ec615740f2886c80ab1fec42680c1016621cc2998453087234f200dc01b0332006c006802f04b6330c49f815b005e003412d800f00aa418408483891552073467f81c30dfa17840b788f080ab00bc006801b04b6175425780d10f4a41cc44384cd08ba01541898a23163a3f944784055805e003400d825b20e60344443845d0baa12bc3d284cd181a003c48181cd133623d41c384350a2609f435a80550311056e017800d0036096c49f8fa303ae074200dc1d3001a096c00d802f03c6056c88184bf11ea07a418988fb038223c20f4ca1f1516) (ReplayFast.packedGroup 6 0x239a03ac00d1b45000642c800100ea21ac74286d104fe09aa03ac00100ee1d842f3807500f2170c40e885904fe190474d407781fe1c7403a8079194a154440e827f0cbe0e943d6823d00ee179c06f8bab02963db40848bc080ef1c7403b807b00ea20f474086a30c5a218a13fc0ff0e3a01dc03a862b10c503fe0cf807700f601d407f883d04fe207474086a30c5a218c0cb871c84ff0004704416f801a1e4a07fc07700ea212c0b787ad074a197c31580ff0e3a218c000826b9c12207207fc16f0f5a0e9432e86c90cfe18fc03a807910b23a6c742876110d603fc2ae88051d3e21c20b7c343098220bc0b7871d04fe21120b7c07700ea0004704881d021232f4431414384d6003431e800f0396050c0b7811e828700342ae8142857f193415f8332805b00b42a290aa813b027456983c115d1085604186da82f705ec10a42c9930a18f44c142c38bbe25a215dc3930732012466c412f986a04ba157ca31001a050c53b42ab89f22392153c05b001a18f405c429d928a18f44a440d599aa037406a8c648537003418b89f0852b10e46a18efa851b00347d7428b801a0d12143c00d0f09062e0068c8882e3062c0b842859362173a062c00d018909fe0cf827e8503003480b427d801a31d211dc23b127109b600689b484d7003431e89b484d3331478a83ef1e1d096e006830b1419095636c858083832934006830d134103b665a80ed0aee13543a0910e83772e8c0bacc45076e30e2076c00d02ea03b465a85690e8105d607684d50be216dc2b4856b0f22068c3e140ed81da068c26a81a50be216dc3c88175196a239c17f84c504a23b0c1e5800f0a56070402d89bb13e21e5c1468b0481db03b40d28cb509aa0a5439884f5026e14ac15e814c81db069465a80ed07ee09541248cb509aa1cc42148103085a13d42628db3026e003c29581ba84ab03b426a85f10b6e0a242628429196a13543e186ad1f661e4211bc2371291055622e8154847310cc1fe8cf92109089e2258bb681cb00340728936838b0e1400741bd801a18020bcc179122503961858a0a808f0c240068a0a805f016c49183a11215002601780c90aa600240a3859d01c900262ae80c90aa600bc36e8009008e3254072c5e70b66379a023c02f0192154c36e8e090aa6011c33c84088013154c0048226808f154c33c8047081d0386445830b10ed03262a980e10aba032400483d9192a331a064c0e1038a06f407284490192052411c8187099107162a9825a81cb06f422080e10aba03942a981c5068205320dec0e10aba03942a9802f037a10348a380e30b2e09547dd83f084ab00bc2a980e1037a451c12a85ef038909562628f5f103507162f385b3065d0396070802f0aa607140de80e50ad635f412a844104b7004c7908b4684ab154c62b85968473052419b89c2837b051c66340e58aa607142c6840d0812012401780e50732119c7ad84ca81cb154c0e2858d081235f4206804901ca00bc2e1896d1e3a1184334838f0c2a132c157814b005a17a40de8224846f073c50242279b861312070c0e107ba07162a981c50ffe179c2d985ef06610716261800881c3154c2f380810aa616c42d989c301c2071420640e18b62270c2d9808101c2071630c844081c316c47e1802f0aa603848a3402f8aa6095401789c50bce019c0e2827704e2025c0bf41c5805e154c2f38823138a0954113823704c60712113c0670b66208c2a98273065e025c16e402f84aa154c26183d5005e179c2d9806719ae0cc419a84d1012e112411c402f84aa0f641ea84c30106154c013801505ce19cc66b833509a212e411b809704ee00bc00a822684ab095426285b11cbd095617d80088473154c1398277136e08e424b4243834e064c32d423f812a27d211dc00d11c1047e08f822d801a26f2113caef0cf1088659a800d13c1086614482ca816f02dc496409ba19218dc04d4215885e033a108c255023907de71780d683e72f2c2f341c5888210320c5c00d0c7a237a08fc00d0c7903fe2ab8f13031503f624e81ca80b702e407e805b001a03fc503405b80b60d0c52b40ff9d2a07ca02dc0fd01fe154402d8e091675016e07e80ff0aa2219402d84010ae60c9202dc46b00b606945a7845908d631b432c40ff96e600345bc80ff167607142e784fb215a1ad408f41c588b22d3a08fcf29160d03fe5b98b7901fe2dec08f8b5f01fa266c59083cf1f6a19fc81e8b06823f03f45b980ff13362c845bd8b7908c2047c1e581a5164213ec0068a0705b2178407e8b6b0dc61d747da86ff0d0208c435d8c7b1d22200c0e380851e3224d208fc46116f6178418c84cb098a270426684d516d63d1424c841281ff440c07ec21101fa03fc7e78b2081ff2dcc08f81a516d641c407f411f81fa17742ae8b7881ff07dc4ca81c519b622f207ec0ff16e603f44ca81c5117a2dec07f8b21034a2dac21b82110bbe17845af811f14ad03fe0d282110b862dac0068a0716e603fc2ee8e4b16f103fe16a8fab16f603fc37f82c505de041c7558b4f16be31e458342119676071445e81a5001a281c16a8b4f18da14f47d58b7283ef0e1c58341f3861624d20e2c19f038a21940c541c5932a2de40638a570bba07145b941ef96062bca0f6c00d17b907a60068df283c7222c08489e683c3042455441d3801a1cf20e8c30d1245072e0068345204a)))) (q (q (q (ReplayFast.packedGroup 6 0x29045a681510796132c09d82b71ede26120a8c15100b50626424868f0d762d340bdd085001d05260a4855d16a50546271800e82932c4c2db814908e616847a288690d8905262e9805b0d1e1aec6358b4c818704d458a40738ba6016c2ea85c500e6030c0a4822116d22db40db8af881871ecc06141498ba6016c039814f029217544f38a05141606dc4e9414f89f213f45ba414985aa01cc7fe87b30ba6016c8328691001e1a64598881316b901ce03985d300b617542ae8b6f141a2d4c5bb8b6305aa13e40a840738ba6016c2ea807304422cb44f38b3105aa2ce427c869915b101ce3d985d300b617542e28073018727c45a085df02722d32039c5d300b6030c5b485d300b6030c5ae85d300b62c9c2678073001d030e061800e82730b547a541278b6e17a442e40ff83a20532070c23f141502d64f88d0f1115009e01380af80d224c2013c5d300b62c9c2e284f9004e0b54034814d03a201c407f891b0bc2116479e83890311009e2ea806911c500863d880110686401c01381a50b7200846f28f7d04320f9c26d825915cd009e1a181a1032e02bc05f80e10b7233f46f2828f029e009c05a824481c30d0c8038ff1143a05ea05fc56d01c202fa080cb7714b63da409340e7839e2952070c55d0a5502fe05f80e121660acc2a881eb1d2a0d241a582bd01ce239a070c0e10342063c00680bf214a239a070c0bf034a157400880e10dba040422583ad0271038611781310896041467782ed1a7902fe008852f00420d0c1a381fd1dca05240eb8209017e233c498819701c21c2c63b41498a5e00841a183471dca004403481c28023065c00841419fee0d0c85887b100420ab42dc80af0d5e33f209cc00f15ae04dc56740bd8cf20aea008c1a5001a18f400889c7001e02f414b85d90272176c0b886f1058217f43a1827c827318f43c340bd801a18f4007839d0022003431e826e802300340cd81410af200442b68139068627ac32784d9017904e6008863d0ada40440cd8141034e274409c82331442166c0a441a7861a0a720cdc1410aee15e40cd84712166069c06790ed03ea3c4a0cdc63d03360c343c1419b84860502028c2a9057201420a0c00f001a18f400885630ada40441ce8e030b9609f47a389f6819315dc2bc85d3088e1014028c4d90cc900460b880c9002206f40768f21032e42cc31e823a802303b40a1801102820abc00689cd00a2176a0a0c4dd0e250146064856f1c0100460e68011033615cc7a486650b6e050447340119cc6073406480110be215cc1a5836f008a014430081d704ae141a028c1cd002217c41b785730aa2068402840118bd6004405ace95004100460e680c90b6e2174022855d01da15b436e83ad00223e740f74011802202d20f7ce59001e12c4295844b159d0736731863d01da073409d8f9d04763d240f7423b861a22142c9871113c507360648e630c7a08ec2db85c50ba60abc2ed86eb0d9613141e59099039908ee0648e630c7a17c419c856f0bc619841868861134507be26384c90b6e10a42f8819b0c4905261578e02819303b41a181f90292031c0f787a1051e3a7402280c90fb507be1a1900703a2136c10c41498686401c0e8857303de13740a48eb2843302bc0f741f986863a540e841ef84ae42c20e6ca4f0f5229420c3c5cd1139060625684a71661040e2568220817b053c33e8014816f02dc7c140018002185a05bc0010be90256000861280a313940284069840205c4100809500d2053204ac201001a053418580b7030228140e684191416025470789dc816f17840e880fe80d30c2c1008071040200340b8818100d212840d280b680d308040b8800d140a07343ca81a5017a08040b8818103de003405b84cf0206365c69f895514320ca40108e551ca2061c03441038402040a05ec201017a040e3fb8532817b08040b880bd114a06e40c0800d0616281410c80bd061600341008171016e1e5445281b903ae07bc03884cf1a822864010834b068615844d482471416040c69640bd83de003c1008171017a0c2c1008171001a28140e681f9016e086625789e7157a01c20fcc2010872242403841ef8616003418b89f480830e242cf804083a30d0c01041c3801e229411d81a5216224b420188f0836310e4007416f82e2238a06fcb4d22be2d72010c14d0362063c1b1800d004205e418e85d301be0aa40b8805b00e205bc05e80b70ae60394075800e836305bc0a68363034208620bcc1a5029905be0a6800d217e15a44b341518d32003a081c2331f4103fe00689a9061623c205fc00d02f102f612d823a80e301c418581d080e3003414d88da804305340c780210342196c07f8531029a063c1878021801a008401280bd0182048c1d4814d0166004c03880bf001a008c0fc9007018200940108103032e439c30090bf022a354400790f5072a1eac0d8870f02121dca07fc10301da00340a684b1164e03fc03f8081200e348c39340ff820603b40a684b1031e068432d80ff02de108c216815082df0ebc158871702a3003c0f781c3159d040e790814d0e4a05340c781a11e42174c08188e70c4240ba07fc3630299037e803831080f7062c1c481ec80f303b45b4401582a2053c00a82be800301e418a800080f301e400680010c7a0c343c04079800200341868768800305bc00083090fb901de11e833306a6) (ReplayFast.packedGroup 6 0x308c5e28db5030645040b38bd101ee2f7a01fc201007a086c00785c307760ef41db803f186230046268e43001a12c40c8812317a60bdc07981330332062c5e380a303c500fe00783b7077a0eec100803d0016008c14b85c30b2a18bc43783ed023a00fc159818b045a07b45978584807b018c005800f0b8605d41c983ed0abe101c08e8bba802f101c08e8bb08017003c2d785ad0b86093400586dd03ae373c33c821f04263fac1d681ba801709340058017007a010c01f80a5015a2e8a052c03f1f2a003c2e180ad028a02761e18c38806b00d40198be8807f010c011800f013a165401f852a813b2eec37b81ba8087088c021800f0b862eec62286f70291010e011820d007f00fc3e4403d802e00f4021822318a1010e01e800b002e010c126800f014a2e7461d83bd013a313201ec017049a002c021803d014a029c04ec5c30962005c126800b00860294071800f0332203c04e81a5039e062a053c0e3001e170c1a68e43101e00340b48ba8814b038c2f28ddd220e102405280a700320eb41d480cd001e170c0cc84b115e6065c29482cc807b179430a803d0166377405cd107081102ce1118c450446003c2e183b901763162022c3a10171010e00785c30bca2ed40228baf072604a42068bb106da0eec1cc8043170d011600783c11776088c5c340178016005c012d0e9001e31445dd815d0abe2e8c88380ea802f093486d80168017002c2e18025049a002c2e1817103722fcc86b814c804b05e4258401782e206fa005c025049a02cc0908085001e170c2f2800b18a23114094839318720f041df8ba3026e3162005c121010a003c2e185e50436088c0058411002e2e745cb83bf035e2e7c02280bb833212c200bc00f015a3dd2005c283010a008c00785c30bca0e4c094840d173230ec5f58bff06da034c1e2800b073230fc3018017096238641228199040a02ec1248c2282430a0c042800f0b86179409383b7077602cc0908c30824f02140598126829330e41da814598b204fe27984b0807f00fc12541278506003c2e185e50036088c5ce83b3172e04861c9840d06da0e6400b8d448037003c2e185e518a22e8c1d98c390726390c7328043003502ce011862f0f92064c12540258bca02142e180b3072604a4012800f02422c9c0d280fd03d90486090837f001e0a5c2e1813f03da072c1d0805b0ac6049c0768edf018904fe01185ad0c8502ce04285e5027e030409480b3004903062e18144816704fc00783b5076e02cc1298bf3026e2e32059cc11026e2e42012cbeb04a6302a011c5c300460204009802500fa0e6405981dd0182052409f8bae8293170c2f28c5d028b00440d7413f97d2094c60440c18166170c2f280810b5e020c2a5800f0eaa1d6c3a581b70e9102ce0608025075204fc2e185e518ba02cc007806704ea113c10f821d0abd04fe0098081004601f42c485b31a6206f4163413983722fca097c1bf00ce33a2093c5c3031608b40f6829504d902263f480888243170c008410398a22e8c081800e822705c40dc41038abe1c14075c3c1187102de27d8268816b0a6405b40938126003c1c4801116da06543a3884108f62df434786bb0ac631ac02d409380222cf2020c389094e0104090407f8102020c734407781261b9415a807f0226020c03b407f81261b9415a807f0169024e03e809300ee02d609f88e680e712ac0814011801a0044039856d001e07b40e981cb054e43040a240618022074a013c0b50b5a392c013801100c203ac01380610022074c0c6828681d7127c1454027816a157401385d300b6003c6e483a101d606bc1c98ee71afd03ae05a85ad1c95009e01380ed0f66174c02d80b500c217542e285ad13e22d045a682d50bbe13e42fc86b51962392c58940b5804e06942e985d5004e018407680730f66016c0a78ffd0b8a003c0c583891c260b544dd81b713e101ce00882fe80c3009c07685d50ba6018402d8b31165a279c59c84f905862cc42ef86f880c300440f64027804e00440a181d2804f174c2e2805b00e604bc093806105aa02d4075802716ea177427e8139168a11643228af90d8e1e5a09cc5dd1e8e003a013c0eb016a018403985b7025e42340938623004e174c02d85c502922d4422c813918c2086477841498bba174c02d85c50b5a04e479584591b622612075c0b500e604bc09385d300b608840758b2c816b04bc2d680b51cbe2cfa05ac073025e0524093815116fa177405a4151825e16b472f4149824e174c02d85ad09fa397c5be40b580c20b54039812f024e2c9c2e280b516a245ec6398b74816b0184039812f0ba6016c59385ad05aa3d542f184590cc22d4c0048a41016a36c40cb8c84816b0b546d880b508b241943488475001e04240db88ba816b2614458800f021202d47718b4c816b0e245a6406180e604bc2598b270baa279c07085d300b613f42ee85d513e211642e280b500c238fc4d4412f964e175409789e713ba28142ea89f10ba60aac02d412f8ba6016c593812f04422d1458d82ab16d104be09781490ba62c3c02d8ad9026a2ce2097c14905aa174c02d8b2702a213e42588393001e06bc097415182922b9c16a85d30aba116402d8f5516e903ae59e80eb15b105260398b27165a2c4c0e28b130ba6016c0a48b5102a22d4c21b876b169905462e9805b0b5a16dc0c488b100c2)) (q (ReplayFast.packedGroup 6 0x170c01a8ba1173e00f45cc4035801620e4056800f0a52170c01a83bb189a313c01ec4b1091e00de0d281ca806b003400585c30bca310c61f8c1902e612c4001819103462ffc14981ff04a200ac6da4033985a30c41dd8b96803b002c0028839015a003c2e1837f04ca12c40d2807a803700140388069001620e4297855b001e006c0b889308037170c0b8891b036e24da00bc00b21ca03745c94007893213d485e4005801e001400d800b044a170c0198035172e390c1c9801d002e2e7406e801b171e001410085e50cf2013c015836b06da1b745cc840d144a098c20b83b91eda2e445cf8ba3171214ac28a800d000e077c0b684b1024613bc5c5848f174100d600b8033173a0ecc5cc90cd174500ce00b8035006630c41db8c3b219a3142019c017003600d4600800b21ca001410085c30bca0e4c7218c510a5614540198679009e00ac1b686dd081a28941318bbf181e2f1c08c8e151cad00d600d83c1077600d46038bfd192e2ffa01ac3bb003a00141008017006621d42958515006a147c7ba40358b8617941c98e430cf2013c89f802b06da1b742068a2504c645046058bc50232385470d403380c6001200ec0170016306c5c9800f07820eec60b8c19192e307a002c00b00ca01a4002803d0036005c019803f003a14cc628401d801643942f281d7003a06ac1268515006a05341ad806b0c06182c70c864b03ce0a8c13c8bf8806b14cc43a4005802e002c03381b503b6013c0028c1b1726305c1e0800e800b001400d803f041600d2002c06703aa005c0da81db009e075c126803d0036002c03980d5000a2e745c38b9701ae0fd45d1808f0a3e2e62002c5e50822170c00280371861001628a805318722ff4002851f1859014e28a80530c061814335860d06ce035c5dd851f176101ce0058c1b17262eb460b81f700a5019e005803300cb14cc60f4033806600fe2998ba28067006c01980358a66301a019c03d0036011403280330a2a005c0d68e190c06125401f853318a200d4029910880cb145400d8017171a2f945f7800517d6147c5fa4045808a01945c6820b17c901961078202808b002c5c98be7040e2fea01ec0170a5a040a00dc00b0bca00f4022852d03f6006c5fa82710225006e00585e50366006a022c00b008a00f4295822e808b00340d9803d18c5010e08f8f68807f005c299855e807b149400b85210abe003a01cc5491bdd00d65fa800b0bca09dc0894017806a005c005800f00a200e429585330a2a080401f8b9f007a2e5c1da8aff173100f65c68b9f00162e4c2e185e50726101c1f68c5d04ee2e1c01e808d087e111c30781910c66033c0d68291171d00fe00b8051007214cc005852b15fe0804007800b0b8600fc0218c1d008a30fa01ccba317ea316401c804280c7002c1178ca3044901462e1813e808b0edc6198393080e0fb41088bb88087003c00585c307860ef46168c190726101c10783ed04222ec201fcb8d17d60ef45f9403d801e170c03990ba8073107c0078e47013900d62d68dd30be1006e00e81d6802f071c218801b002e2e5c01c839f083e00d400785c3031607b428986bd0cea03f41e34039801e05d461683bd174e30ca00bc5c3009e42e401c8b99007e1b74126839300d20fb400b40398086013c01e8b9b06d2106c0058b930072071c2e185e5001e0e4c33c83ed18ba101c36e8273170e08c45d18217171e008c147822d031607b442087e304da0f4420286770161010e2e18393007e1b74126806907da101c08e800f077a2eec5d38bb8807f013c7b5403d8b860db41ff839a807300e4011814c806b069438b401b86fe1794211801b004a423c01140258b86062c63981ec8047002c578401b8032069407740198b86062c0f6838d03d1002e0058019043643a200cc00b004a00d45d1400b8016003c00c801b1dce008c622800d007a0acc16483a1054e263a01ec00f008a072a011c58f0a55006e00c80250016006c10f82230a522e345c7800d00460acc14e82f306c22e52011c00f052e170c116818b03da072c22c8389093a0bb412a84768037006414480250046003c2d785ad0b86149c7f58ba3085a0dac2ff8c39003600f4159807a807b00945d180e9031e0fda00dc00d0016019c160855b05fe3cda00cc0250b5e16b400d90e91fd62e8c00c8e408037009401185ad1dce14bc6228ba302ba006c31785910846092c0448051109d00d60068564804b00942f28ddd007a04a488384091b8a00a42d88043214e008c20f803f0d3a16cc13090ff02a6099c01a85c3003204541b280d10a2a08040568525180e07cc5f180f51825010e01285e51bba00f4094910708120214052803e807b009405685c3072600946ee800f013a316425884e10086305401e4043804a158c773403f804a00fc078841f008616442274043804a00fc86d85c3001e3e5404e8c5909620834078802302e20324097403f804a37742f2803f017204a201fd0e9004a3774031800f0b860e4c57984b109c200f66248c51013630e2012c03f004a43a46224025807a00fc005800f0b860eec1db8c51186214cc1c9806707da075c01280fb17dd00f601f90db00d200f201fc023007e18bc0c8824a807f080401e821f007e2fac10d8bff001a00cc005800f0b86179461d8f7501b60e4c721806507da180c08e861b1c322ec410282ed1d6e) (ReplayFast.packedGroup 6 0xb5474a81a106720d241a1834b019e318452c863900a304ec09e9173000d013e00e80e480930e1c11c4047803a00345058309032e2ad2022c01d008d01067f78006807f1184003401d801a007201eceab000d00e62628006806f3e740034035801a3cda013c49d001d005624c9067001d00160c58005032e22ea002c041006a005452a85e1000a264401f8b77004e1b8c350800f08722d3438684a1000e37fc23084cd10ba3e745ba813b1ab900d600a8a5506b600e445d80371672042401e84e1006900f61ad8005007222ec01b8b390212264401f801514aa01e4024403786b600e445d8015008a295200ac005002a0082002c1f9008229542f0803f007a002c45d8b1f006e0012024cb1f010e2ddc003813d02be18a4007867f157d011601f8037008306945b4403f815e0b0442d8363034208a2002c005167100f60c5835b0073065c557403796ee2c7c2f0831902ae00dc01c83cb04b226ac26684991e8900e62f084370d8a0dfc76484991bf500de2f080de804f009c45d8197031500d679a869118dd009e59c810909c2009c37f868d18dd009e2f08a550316005600c80151002005a00ac015004e216c0068a05061624c410c8017005319a40a0401590b600345028343005203b45ba8ff7000e3ff45a6845d0e12016c065814f20ba067c3668055002900ce0768006800300047414031800208d2015c001064500a60008e4a804f0004747402580023dba011c0010bcd007e00085c0803b01840a181990145006e000801f1b3d001e0038197018900660008e5e800f03140068006801700046d84007801e002c5ae80070036261c00e800b130e00645ae88b310022d840a0805f148900760e788b3162a0e1c0438c688037002c5ae801913362d0458a8387034a2d5c09a8eb900b615b45b0401980162d74598800f008206945ab4017804e1ec2003c00716c6028c5ad4007800e002c45989f516ba2cc416a8109034a2d5c00b8987001e06041c4884905421a4c0e3862d1eee05f200bc109039e0bbc32886530d761a4475f800e80230e342888478800f001c005c0a313e5001e5ae81a516ae003c2b18fcf1682030c02d4005a276003a001c1910346239a000c5c30022000c0cc80030b8606940f6800500020534037806d001e00340038e430dde2efc09b812b039612745e48c3f17aa078c24782f518aa0b7461240078006170c0d281ed001e00640078001026e04c401240058b86179462e81991a0e2802001c5c30962170c5938001000601bc000800517e60bb40988bc8800b00046e68c58800701a4000800b0b8617940ae90dd02e209dc83c81388003000c00d8001001e001c1de83c3078a001401184451875000e00d8001001e001c001800509e2002c00b401ba17a000200bc839192e4342003c001000a001c00b84452179005e000800f000600142e18393172e0ed45648b991ca6156c15740078002003c002800b10722e741dc83bf1732325c5cb4001801e00140038b9f00622e640008b9707662e8c2c68b9c8003001c00185c31c8600045c5818502b500062e18393000e2e7c0188b9900b2002c5c9801d003600a4019840700923adc5ce8399002e00d4000827b04f22e3c03a8b9080032e345cd84150402002c5c98003000a15f401b802b17220a942f7864b00022e52015c02b000a0a3c2ae8244806f080400180050afa002c2f2824d084e09c404a816d02fd00d62e18049073217941c9801b0402317472180030dba085c04b809f04c62e3c16e8bbf17222e542a68b88806700a4003801d003608045c385c307260fb40058b93000a15f42f2858d081a0db433c80bd171a191c13d8279171e00e45c84029800e2e8a00dc52f1745001e001800b0b86006c2158029006230746198393220e0dac1d583ed177219e4003821117e500c60018005001643c427680ad107100a600d8029000a030422290f10b1a3162014c003000a002c34288388047003c2e1839302ea00142c680328037006c61f85c3096213bc001401b801e000c1dd801b09de170c00783bb0962006a00ec5630009006e6268c590b1a0012003c20f008a148c5fa40038006001c0068f070046170c0f6800700060074007801b072604b4092802598662f0c24e90c280370014003800b0b861114140801b0962307200dc5c3000e001422282810892006c001801d00d203641f6812d02ee04946198bc90352101c0188f8f02ae022c5dc401d804a003478380228033170c03d40038036001c00280030032315400e8c430b86003c25883b7088a0e4c61b401d801a170c20f8f95075e003c2588c370ab611140d282ff15910066001801b000e00d46218f95003a30da001c01b000e000c00c802917a200d61de800e80533e545e7801d8786003a00cc0030036001c00285c317aa006400784b1076e11141c98bce8007006c0038005001605cc00e848d091e003400c8c1d187e000c0b28c028033170c25885c3088a110c0d28393003230b42b183ae803b001c005800d03960d7c011401b8b862e8400d8b8b003a2e7c2468037164d007602880068037001c0068ba10b5a006c5c480f9030617c200dc12d173e003408390c31752122c0148dc51731001e00d8007000a002c41c80ad003a2e2c0968b9e803b003c12f812d17a60eec5e8401b8016001400d800f107202b400e8033000e))) (q (q (ReplayFast.packedGroup 6 0x541e58061007e01544d680e280c307b40588ece80bb023c01b40558dc61ac408380c6805700ac01b80550042009202ac013006d00ae006802b00c2036403b806100ba072a015c061000e0044004802b012601640428055053e030412e402b80c209b4030801103d21b7c36481910612068c052802a80c3008401bc00d00c20c2404c8037034a070201bc011000e019c00480630dc61a0400680610612026401b8065032e013c1fc83cf017e00a201bc037001a01841848197013100de0088007001200cc03180650382019c02780ed0799005614f8e6b02c1004600880cd032e0024008806300ce177c01981c1086e001c03280151f4a3bb40618bf0802b0044003804f01e2002403180670bbe00cc00a81c0802300842ef803304da004c0128007006a001c06c808f002600140e78011010e167c14f8e7e8023001404385df0066168c0048095002210dc01f80a9044d005621b8226800f00040038067005200146508eb8800f008401480cb002a003406c81cb000e177406986df0d92022c184809301b600cc13688370b0e04ec26680368117177404580dd006600fc13680df079600e426680e71e89037e2ee80ed0d8903762ee86df0d92036a00ac0cb0052041c2ee80090dc61a8435881e901ba005406f81ca802b01b400a80ef079e028a06fc5dd0dc61ac40f480dd020e09b4063c43721f6017406340dd820e001c01983cf000a19bc118909b032216fc4e540cb801a00a406e85dd000e00cc13686e30d22037c065802481bf2f7476781ca81bb00a4002904903d1036e1e78f9700090366004822c819b026400680cc818f00fc433401180e602c40f681cf071a0bbc2d486530d220042056c0dd01c5020e00280431d6a015203cc4570af600fa03bc43703d101d6027810900bd00960128052808b09b426781ca8057196c473805b206600a2009c023000e0664063802b002601d406d804500ee037c2f640778a7e039203ac1970332177c0e586e30d6209b4073877c809715b402d402b800e0664063856d000e016c01580050096073c25b85df0b46036c813819c80d701d40d880788097065c0038034808b0b4c8914041896e01d2016c0971b42072a003c00d001600b40cc800701ee0d0c03b8005008213ec03580de808341fc1a885ec805b03dc1a18199000e13341a880770bba002407c80df0bda02b44058dfc800f066407b834300ee002407c80db000e039402080d9010600b4025804481f300140f4826d079e08b42ee8ca10d8901ae0e585dd08ba03e41e786ff0fb24174267806a81f3332c04940f783f2001403b80f709f608c451040f7865e16e419980db0276001403b84fb0046155c2f884cd097a37ca03bc02900ee03fa072c0db01c903d65218347158244a40b540d782260bbc16a80d6804f009c68540f181e20192079cc73000903c60438066814701b46d080a281df00fc24240ed99420012007c381001d03ae1c5800e81d30e8400740e78942003a003c4c7000d0396264800681c7132c00340e187ba001a06fc4db000d03760a5800681b7051c00340d988ce001a06bc00d02dd033e0048dc8819704240f6408f804207a202bc2c505de01260e78004804b0c24146401981420bba004c0090032023c012916a8013036406b800d00ae032c00480cf004a0064039809700a6022c043800f0092001206cc019001a015c065800901ae033c0128005001e036484286bd0d0209b41848035187a0a3206cc3090125035e2b1805a81ab3ae401440cb800e009400685630032157402d8029000a032c48c800f000a03040e782d500ea1a6402640cf801a0de402b408f801a015e02b855d0051015e0078025019e015c00c8075000a158c02d8fcf011e04d402640cf80ae001406a856300b600640e78197001e3b4435e8681158e07040278c3d1f9e019a02bc05701aa158c02d8197001e00140e78ed10d6a1b0418d805f019e013a02bc019004a035403d8005032e003c02b80bb1589035604680250ac6016c563803481430b5c16a8060811b018418480988033006405080050aba00a406a80ed000e023c046800d08ba024c2e88a0e81430354050801903d103560768007000a158c2ae805b00520f3c7cb86cd0cf605ea069c63b00a5033e1c481e0819b0c24030401d803a22da01ac01d0069001600e8004819700740a740c9803a0402062c01d01c1030e00e80e68183007411b402f803a00ba05ec01d03c5016e00e805a817700740ec40b9803a280a059c01d020902c600e8162815f00743c740ad803a2132053c01d1061029600e87de814700745a9409d803a290204dc01d1689026600e8a1e812f00745534095803a2ada049c01d13b9023e00e897c811b0074589408b803a29f2044c01d1635021600e89be80f700744c04079803a266203ac01d131901ce00e896480df00743b1406d803a2dba035c01d13f9019e00e8a3880cb00744a94063803a296a030c01d1351017e00e8a3c80b300744a44055803a2832029c01d1135013e00e888e809b00744c24047803a22c2022c5f7009a0262014c01d008a2ad40028029039e265c0d28052805300740228ab5034a00740278005008a2ad4023886d0126014c02a8a59043200a40104055803a00140228ab510da17843bd876d00b5014e00e8047117e0014049804f008a2ad443690b31416) (ReplayFast.packedGroup 5 0x13fc02d88510bbe038405640198a9e12040858111006204341728214802f004400084af0932002400280290bba3ae42fd86ff06fe1aac1628487020e189c1368083036213aa008c005000e002c0048017008606940e780070016002400880290bba008200bc0110052246400240118ada002400b80110032000400390b106861ec400582ad0b6e16e4067832f1bde3a7411581370262121200bc019000e002c0d280290bba004402d80050a5603d400e837f002e041c064802100b6073c050819c804301ac78a401d8052177408d40178002004400c80070a5603d414280050016016c01e80a1002d0066011854f000d005e2ef80170a8e013200bc5df096d0056070803f00710046004852d000e002c034805b000a13e4089850f0d7e19540eb8001005e035c69d810706e900060088015000200dc03240118022000600b80008023007400a8011009e017c01080190b46027405c853c8033005400880750dfe0b14006801880430054061401d834a000200ac0010022178400a81a504420074013809a802b001c00585e10dc61a440108005002a00ac0284021802201ec05d8ecf009900562f086df0d761be482684f900f6061c0264011832e0006010801503da014c058800100e6003404282d50022015c37f40118bbe00cc0e580970936012429e400180020042010c1ed002a004429a8007001a0c2405e80c50bbe1bfc34680f3210500460f680150022072c01485dd004d00560068013001226f40038021002a002c0394015811a008400a80290bc21b7c35d8005209a012a00ac01500e60014015c1cf03c9008604685e10dbe18fc010801506120164119802b1b39005600a80048057093406040218bc2178c32a86df0c7e001c0148309004208c432b813b0056030401bc00b000d00ae88a8d9d020e00ec02c4021800e17842b6805b00421dec0024021838e1074060401589f6178405580068023042401240078042001c40b8010800f001c2f0802b1f6a1bfc37c86bb0c7e0b147128037008e00540268005209a0564028c05b0ada00a200ac02b00e200540158037008e001c2f086f91c4a029c0d08e950c4a0ce40288860806f065c00a402b8022039c010c01109c200240598117000d005600380110bc207a406c81cb01ce4152008c009002208b40048011034a01b2008c011005200540038005034a02242f080b6802b00441368029000a07a48248032802300440008007034a001401985e1006a15b402d82d7039e05540e54011817e09b2003c037005600cc010826d006e008406c8011005600dc010800700261b7c31f86e30d221a04315805d006a072c012808707f2)) (q (ReplayFast.packedGroup 4 0x1a411681cb050a03a400c8025001e002c01984af032204f42098d20801f0b5c0748069001a178427c86ff12660c2436f8e211b761acc00780eb015e17f40e4845f016a146a00cc24d07da027c0878cdf0cce047409b8c9e802f000c00880cc802b004400180cd0026016c0028011067e00d2009c037002200142b680291dae00d2005c011012a02640f880968007001c0058011000e000400280130b6a17142e9805b002e01fc0018019093200542ef81cb0df20104074845d0d2a124200ac5e90029006600380010ba6016c2db848306fe21442f485df0029005e0028013000216dc0148017144e120a009c00100320074257847d000a007c014800100260cf4118801a803f001c004854f003e00841e58aed081202442b984528043000401f801108ae01143ec401f800e004c0008011007e177c0e5854f021a15b41e5805b00f2010200ec001003200fc2ef85bb00120044003801d0a9e01fc001882d04821be42a5869b079600b4051903b0041007600080190026001400d8231067a00a200dc5bf21fe272a00cc0070002001400c84850f82120c3cd810b06fe0354000800700360024008854f003a020403e8a2d0eee01bc295824e803b151401840198012001c0098001000a12bc00b854f1e020064195848720be15141bf801f0062) (ReplayFast.packedGroup 0 0x280090006004c2958015002e0004003855701a2016c0088009001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26362 : (runProg 6 (evenMask 217) (s26362,get4 s26362 0) p26362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h46 h52 h54 h64 h76 h80 h90 h94 h100 h107 h110 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26362 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4535,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R Z5495 u114 114),Z970,Z970⟩,⟨Z1953,Z6430,Z1953,Z1953⟩,Z3341⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4957 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z5610,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6811,Z2177,Z2177⟩,Z3677⟩,⟨⟨(R u65 Z430 65),Z5123,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1390 u92 92),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2547 121),Z7267,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3877⟩,⟨⟨(R u71 Z746 71),(R Z5275 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1715,Z5907,Z1715,Z1715⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z7806 u52 52),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4594 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1012,(R Z5521 u100 100),Z1012,Z1012⟩,⟨(R u71 Z2012 71),(R Z6527 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3430⟩,⟨⟨Z294,(R (R Z4993 u100 100) u107 107),Z294,Z294⟩,⟨Z1200,(R Z5632 u114 114),Z1200,Z1200⟩,⟨Z2247,Z6869,Z2247,Z2247⟩,Z3739⟩,⟨⟨(R u76 Z525 76),(R Z5162 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1469 u30 30),(R Z5745 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u119 Z2646 119),(R Z7381 u52 52),(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z4123⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5424,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1773,Z6018,Z1773,Z1773⟩,(R u57 Z2943 57),(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4651 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,(R (R Z5557 u107 107) u124 124),Z1067,Z1067⟩,⟨Z2059,Z6639,Z2059,Z2059⟩,Z3533⟩,⟨⟨(R u71 Z326 71),Z5058,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1226,(R (R Z5657 u100 100) u114 114),Z1226,Z1226⟩,⟨Z2334,(R Z6957 u52 52),Z2334,Z2334⟩,Z3784⟩,⟨⟨Z629,(R Z5213 u107 107),Z629,Z629⟩,⟨Z1581,(R (R Z5794 u107 107) u124 124),Z1581,Z1581⟩,⟨(R u119 Z2749 119),(R Z7564 u52 52),(R u119 Z2749 119),(R u119 Z2749 119)⟩,(R Z4207 u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z5443 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z6122,Z1831,Z1831⟩,(R (R u121 Z2964 121) u125 125),Z4438⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4702 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R (R Z5589 u100 100) u107 107),Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6723,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3596⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5099,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1276 121),(R (R Z5675 u100 100) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2454,(R Z7025 u52 52),Z2454,Z2454⟩,Z3837⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5241 u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1640 80),(R Z5833 u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u119 Z2855 119),Z7662,(R u119 Z2855 119),(R u119 Z2855 119)⟩,(R Z4247 u124 124)⟩,⟨⟨Z917,Z5466,Z917,Z917⟩,⟨Z1914,Z6271,Z1914,Z1914⟩,(R u62 (R u57 Z3131 57) 62),(R Z4469 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4554 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z975 28),Z5503,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1971 u110 110),Z6462,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3355⟩,⟨⟨Z268,Z4963,Z268,Z268⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5614,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R Z2188 u110 110),Z6833,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3707⟩,⟨⟨(R u26 Z459 26),(R (R Z5132 u100 100) u114 114),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u28 (R u26 Z1395 26) 28),(R (R Z5703 u100 100) u124 124),(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨(R Z2556 u114 114),(R Z7288 u52 52),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3955⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5292 u114 114),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1726,Z5958,Z1726,Z1726⟩,⟨(R u119 Z2905 119),(R Z7815 u52 52),(R u119 Z2905 119),(R u119 Z2905 119)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4603 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R Z5525 u100 100),Z1019,Z1019⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z6594 u52 52),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3455⟩,⟨⟨Z298,(R Z4997 u100 100),Z298,Z298⟩,⟨Z1210,(R Z5638 u114 114),Z1210,Z1210⟩,⟨Z2254,Z6889,Z2254,Z2254⟩,Z3758⟩,⟨⟨(R u76 Z576 76),Z5173,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1485,(R (R Z5755 u107 107) u114 114),Z1485,Z1485⟩,⟨Z2699,Z7506,Z2699,Z2699⟩,Z4138⟩,⟨⟨(R u80 Z808 80),(R Z5429 u124 124),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6047,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u57 Z2947 57),Z4408⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4666 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1074,Z5567,Z1074,Z1074⟩,⟨Z2072,(R Z6666 u52 52),Z2072,Z2072⟩,Z3547⟩,⟨⟨(R u71 Z330 71),(R Z5064 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1230,(R (R Z5661 u100 100) u124 124),Z1230,Z1230⟩,⟨(R (R Z2345 u110 110) u125 125),Z6976,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3801⟩,⟨⟨Z641,(R Z5220 u124 124),Z641,Z641⟩,⟨(R u127 Z1588 127),(R (R Z5803 u107 107) u114 114),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u119 Z2761 119),Z7605,(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z4216⟩,⟨⟨(R u26 Z873 26),(R Z5447 u100 100),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1844 u52 52),Z6154,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u57 Z3021 57),(R Z4446 u114 114)⟩⟩,⟨⟨⟨Z164,(R Z4714 u124 124),Z164,Z164⟩,⟨Z1115,(R Z5593 u100 100),Z1115,Z1115⟩,⟨(R u121 Z2128 121),Z6740,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3620⟩,⟨⟨(R u71 Z366 71),Z5105,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R (R Z5681 u100 100) u114 114),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7145,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3858⟩,⟨⟨(R u80 Z689 80),(R Z5248 u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1672 1),(R (R Z5841 u114 114) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z7683 u52 52),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩,Z4319⟩,⟨⟨Z941,(R Z5474 u107 107),Z941,Z941⟩,⟨Z1922,Z6370,Z1922,Z1922⟩,(R u127 (R u119 Z3254 119) 127),(R Z4476 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z984 28),Z5510,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1976 u110 110),Z6478,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3380⟩,⟨⟨Z286,(R Z4979 u100 100),Z286,Z286⟩,⟨(R u71 Z1172 71),(R (R Z5619 u107 107) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,Z6856,Z2210,Z2210⟩,Z3713⟩,⟨⟨(R u76 Z481 76),Z5143,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1403 28),(R (R Z5719 u107 107) u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7326,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4070⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5301 u114 114) u124 124),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1756,Z5982,Z1756,Z1756⟩,⟨(R u119 Z2914 119),(R Z7828 u52 52),(R u119 Z2914 119),(R u119 Z2914 119)⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4616 u107 107) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5529 u100 100),Z1023,Z1023⟩,⟨Z2030,Z6610,Z2030,Z2030⟩,Z3500⟩,⟨⟨(R u7 Z317 7),(R (R Z5027 u107 107) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1217,Z5643,Z1217,Z1217⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6919,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3762⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5181 u114 114) u124 124),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5766 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2717 u100 100) u124 124),Z7518,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,(R Z4167 u114 114)⟩,⟨⟨(R u1 Z823 1),(R Z5434 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),Z6074,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2952 121),(R Z4422 u100 100)⟩⟩,⟨⟨⟨Z87,(R Z4679 u114 114),Z87,Z87⟩,⟨Z1079,(R Z5573 u114 114),Z1079,Z1079⟩,⟨Z2080,(R Z6682 u52 52),Z2080,Z2080⟩,Z3568⟩,⟨⟨Z334,Z5088,Z334,Z334⟩,⟨Z1234,(R (R Z5666 u100 100) u114 114),Z1234,Z1234⟩,⟨(R Z2426 u63 63),(R Z6980 u52 52),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3808⟩,⟨⟨Z649,(R Z5229 u114 114),Z649,Z649⟩,⟨(R u127 Z1594 127),(R (R Z5812 u107 107) u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2807 126),Z7614,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4228⟩,⟨⟨Z891,(R Z5451 u100 100),Z891,Z891⟩,⟨Z1894,Z6206,Z1894,Z1894⟩,(R u57 Z3034 57),Z4451⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4723 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1124 u94 94),Z5598,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,Z6757,Z2151,Z2151⟩,Z3649⟩,⟨⟨(R u71 Z370 71),(R Z5113 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R (R Z5687 u100 100) u114 114),Z1341,Z1341⟩,⟨(R u80 Z2489 80),(R Z7168 u52 52),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3862⟩,⟨⟨(R u7 Z722 7),(R Z5253 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5854 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u119 Z2864 119),Z7723,(R u119 Z2864 119),(R u119 Z2864 119)⟩,Z4330⟩,⟨⟨Z948,(R (R Z5479 u107 107) u124 124),Z948,Z948⟩,⟨Z1928,Z6383,Z1928,Z1928⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4495 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4581 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,Z5514,Z1002,Z1002⟩,⟨(R u7 Z1986 7),Z6506,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3390⟩,⟨⟨Z290,Z4987,Z290,Z290⟩,⟨Z1191,(R (R Z5623 u107 107) u124 124),Z1191,Z1191⟩,⟨Z2242,(R Z6861 u52 52),Z2242,Z2242⟩,Z3722⟩,⟨⟨(R Z514 u12 12),(R Z5151 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1447,Z5733,Z1447,Z1447⟩,⟨(R (R Z2635 u52 52) u55 55),Z7336,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z4107⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5310 u124 124),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6002,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u57 Z2938 57),Z4371⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R Z5540 u124 124),Z1054,Z1054⟩,⟨Z2047,(R Z6622 u52 52),Z2047,Z2047⟩,Z3519⟩,⟨⟨(R u71 Z321 71),(R Z5042 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z5653 u100 100),Z1222,Z1222⟩,⟨(R Z2316 u46 46),Z6927,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3778⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5190 u124 124),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1553,(R (R Z5777 u114 114) u124 124),Z1553,Z1553⟩,⟨(R (R Z2741 u54 54) u55 55),Z7547,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩,(R Z4184 u124 124)⟩,⟨⟨(R u65 Z847 65),Z5438,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z6086,Z1823,Z1823⟩,(R u121 Z2957 121),Z4430⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4687 u114 114) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5582 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z6694 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3591⟩,⟨⟨(R u7 Z340 7),Z5092,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R Z5670 u100 100) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 Z2437 127),(R Z6990 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3828⟩,⟨⟨Z657,Z5237,Z657,Z657⟩,⟨Z1600,(R Z5824 u114 114),Z1600,Z1600⟩,⟨(R Z2821 u114 114),Z7623,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4239⟩,⟨⟨(R Z913 u114 114),(R Z5458 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1902,(R Z6226 u52 52),Z1902,Z1902⟩,(R u28 Z3081 28),Z4458⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4935 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5603,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6799,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3671⟩,⟨⟨(R u65 Z415 65),(R Z5118 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R (R Z5691 u100 100) u124 124),Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z7232,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3873⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5263,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1703 65),(R Z5864 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 (R u119 Z2869 119) 127),(R Z7792 u52 52),(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩,Z4338⟩,⟨⟨Z964,Z5489,Z964,Z964⟩,⟨(R (R Z1948 u46 46) u54 54),Z6402,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3327,(R (R Z4506 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4539,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,(R Z5496 u114 114),Z971,Z971⟩,⟨Z1956,Z6434,Z1956,Z1956⟩,Z3351⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4959,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5611 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u110 110),Z6813,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3679⟩,⟨⟨(R u65 Z431 65),(R Z5125 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1391 u92 92),(R Z5698 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2548 121),(R Z7270 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3878⟩,⟨⟨(R u71 Z748 71),(R (R Z5279 u107 107) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1720,Z5931,Z1720,Z1720⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z7808,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4596 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1015,(R Z5522 u100 100),Z1015,Z1015⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6574,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,Z3451⟩,⟨⟨Z295,(R Z4994 u100 100),Z295,Z295⟩,⟨Z1203,Z5634,Z1203,Z1203⟩,⟨Z2248,Z6874,Z2248,Z2248⟩,Z3741⟩,⟨⟨(R Z545 u107 107),(R (R Z5163 u107 107) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1470 u30 30),(R Z5748 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2649,(R Z7393 u52 52),Z2649,Z2649⟩,Z4124⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5425 u114 114),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1787,(R Z6022 u52 52),Z1787,Z1787⟩,(R u57 Z2944 57),(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4652 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,Z5562,Z1070,Z1070⟩,⟨Z2064,Z6642,Z2064,Z2064⟩,Z3534⟩,⟨⟨(R u71 Z327 71),Z5059,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1227,(R Z5658 u100 100),Z1227,Z1227⟩,⟨Z2336,Z6965,Z2336,Z2336⟩,Z3786⟩,⟨⟨Z631,Z5215,Z631,Z631⟩,⟨(R u127 Z1583 127),(R (R Z5796 u107 107) u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2755,(R Z7576 u52 52),Z2755,Z2755⟩,Z4211⟩,⟨⟨(R u65 Z856 65),(R Z5444 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,Z6138,Z1833,Z1833⟩,(R u126 (R u121 Z2997 121) 126),Z4439⟩⟩,⟨⟨⟨Z141,(R Z4703 u124 124),Z141,Z141⟩,⟨Z1108,(R Z5590 u100 100),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6725,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3610⟩,⟨⟨(R u71 Z363 71),(R Z5100 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z5676 u100 100) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2459,Z7027,Z2459,Z2459⟩,Z3839⟩,⟨⟨(R u80 Z679 80),Z5242,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5835 u124 124),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u127 (R u119 Z2856 119) 127),(R Z7665 u52 52),(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩,(R Z4248 u124 124)⟩,⟨⟨Z926,(R Z5467 u114 114),Z926,Z926⟩,⟨Z1919,(R Z6286 u52 52),Z1919,Z1919⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z4471 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4556 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R Z5504 u124 124),Z976,Z976⟩,⟨(R Z1972 u110 110),Z6466,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3357⟩,⟨⟨Z269,(R Z4964 u124 124),Z269,Z269⟩,⟨(R u71 Z1167 71),(R Z5615 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,Z6834,Z2194,Z2194⟩,Z3708⟩,⟨⟨(R u76 Z470 76),(R (R Z5136 u100 100) u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R (R Z5705 u100 100) u124 124),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2570,Z7308,Z2570,Z2570⟩,Z4055⟩,⟨⟨(R u80 Z787 80),Z5293,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1728,Z5962,Z1728,Z1728⟩,⟨(R u119 Z2908 119),(R Z7821 u52 52),(R u119 Z2908 119),(R u119 Z2908 119)⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4607 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1020 u92 92),(R (R Z5526 u100 100) u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2021 71),(R Z6595 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3456⟩,⟨⟨(R u7 Z302 7),(R (R Z5000 u100 100) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1212,(R Z5639 u114 114),Z1212,Z1212⟩,⟨Z2256,Z6901,Z2256,Z2256⟩,Z3759⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5174,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1487,(R Z5757 u107 107),Z1487,Z1487⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z7508,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,Z4140⟩,⟨⟨Z811,(R Z5431 u100 100),Z811,Z811⟩,⟨(R Z1814 u100 100),Z6054,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R u57 Z2948 57) u58 58),(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4667 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,Z5569,Z1075,Z1075⟩,⟨(R Z2077 u100 100),(R Z6667 u52 52),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3550⟩,⟨⟨(R u71 Z331 71),Z5066,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1231,(R (R Z5663 u100 100) u107 107),Z1231,Z1231⟩,⟨(R (R Z2346 u110 110) u125 125),Z6977,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3803⟩,⟨⟨Z644,Z5224,Z644,Z644⟩,⟨(R u127 Z1589 127),(R (R Z5804 u107 107) u114 114),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2770 u125 125),Z7607,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4220 u107 107)⟩,⟨⟨(R u26 Z875 26),(R (R Z5448 u100 100) u114 114),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1871,(R Z6162 u52 52),Z1871,Z1871⟩,(R u57 Z3022 57),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4715 u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1118,(R Z5594 u100 100),Z1118,Z1118⟩,⟨Z2136,Z6741,Z2136,Z2136⟩,Z3642⟩,⟨⟨(R u71 Z367 71),Z5108,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5682 u100 100),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7147,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3859⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5249 u100 100) u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5845 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z7707,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩,(R Z4322 u100 100)⟩,⟨⟨Z942,(R (R Z5475 u107 107) u114 114),Z942,Z942⟩,⟨Z1923,Z6374,Z1923,Z1923⟩,(R u127 (R u119 Z3255 119) 127),(R Z4487 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4567 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,Z5511,Z997,Z997⟩,⟨Z1977,(R Z6486 u52 52),Z1977,Z1977⟩,Z3382⟩,⟨⟨Z287,Z4980,Z287,Z287⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5620 u107 107),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2212,Z6857,Z2212,Z2212⟩,Z3715⟩,⟨⟨Z484,(R Z5146 u124 124),Z484,Z484⟩,⟨(R u28 (R u26 Z1405 26) 28),(R (R Z5723 u107 107) u124 124),(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7330 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u80 Z794 80),Z5303,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5986,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2917,(R Z7844 u52 52),Z2917,Z2917⟩,(R Z4363 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4624,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5530 u100 100) u124 124),Z1032,Z1032⟩,⟨Z2041,Z6614,Z2041,Z2041⟩,Z3501⟩,⟨⟨(R u71 Z318 71),(R Z5034 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1219,(R Z5645 u124 124),Z1219,Z1219⟩,⟨Z2295,Z6920,Z2295,Z2295⟩,Z3763⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5184,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5769,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z7520 u52 52),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,(R Z4168 u114 114)⟩,⟨⟨(R u65 Z840 65),Z5435,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,Z6079,Z1819,Z1819⟩,(R u121 Z2953 121),(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4683 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5574 u114 114),Z1082,Z1082⟩,⟨(R Z2081 u100 100),(R Z6683 u52 52),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3569⟩,⟨⟨(R u7 Z335 7),Z5089,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5667 u100 100),Z1235,Z1235⟩,⟨Z2429,Z6986,Z2429,Z2429⟩,Z3823⟩,⟨⟨Z650,(R Z5233 u124 124),Z650,Z650⟩,⟨(R u127 Z1595 127),(R (R Z5814 u107 107) u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2812 126),Z7615,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4231 u114 114)⟩,⟨⟨Z902,(R (R Z5452 u100 100) u124 124),Z902,Z902⟩,⟨Z1898,Z6214,Z1898,Z1898⟩,(R u127 (R u121 Z3055 121) 127),Z4454⟩⟩,⟨⟨⟨Z194,(R Z4724 u124 124),Z194,Z194⟩,⟨(R Z1126 u94 94),(R Z5599 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6759,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3651⟩,⟨⟨(R u1 Z389 1),(R Z5115 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1346 28),(R Z5688 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u80 Z2498 80),Z7202,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3863⟩,⟨⟨(R u7 Z723 7),(R (R Z5256 u100 100) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R (R Z5855 u114 114) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u119 Z2865 119) 127),Z7772,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩,Z4332⟩,⟨⟨Z952,(R Z5482 u114 114),Z952,Z952⟩,⟨Z1931,Z6386,Z1931,Z1931⟩,Z3318,(R Z4499 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4582 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,(R Z5515 u114 114),Z1003,Z1003⟩,⟨(R u7 Z1990 7),Z6514,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3422⟩,⟨⟨Z291,(R Z4989 u124 124),Z291,Z291⟩,⟨Z1193,(R Z5626 u114 114),Z1193,Z1193⟩,⟨Z2243,Z6864,Z2243,Z2243⟩,Z3733⟩,⟨⟨(R Z515 u12 12),(R Z5155 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1459,(R Z5736 u124 124),Z1459,Z1459⟩,⟨(R Z2637 u52 52),Z7337,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4114 u124 124)⟩,⟨⟨(R u80 Z798 80),(R Z5419 u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1763 u114 114),Z6006,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u57 Z2939 57),(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4642 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,Z5544,Z1056,Z1056⟩,⟨Z2052,Z6634,Z2052,Z2052⟩,Z3527⟩,⟨⟨(R u71 Z322 71),(R (R Z5045 u114 114) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,(R (R Z5654 u100 100) u107 107),Z1223,Z1223⟩,⟨(R Z2318 u46 46),Z6947,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3780⟩,⟨⟨Z599,Z5209,Z599,Z599⟩,⟨Z1554,(R Z5781 u124 124),Z1554,Z1554⟩,⟨(R (R Z2743 u54 54) u55 55),(R Z7550 u52 52),(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩,Z4199⟩,⟨⟨(R u65 Z849 65),Z5439,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z6094 u52 52),Z1825,Z1825⟩,(R u121 Z2961 121),Z4432⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4688 u114 114) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5584 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z6695 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3593⟩,⟨⟨(R u7 Z341 7),(R Z5093 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1253 57),(R (R Z5672 u100 100) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u127 Z2441 127),Z7011,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3829⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5238 u107 107),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1606,(R Z5825 u114 114),Z1606,Z1606⟩,⟨(R u119 Z2852 119),(R Z7628 u52 52),(R u119 Z2852 119),(R u119 Z2852 119)⟩,Z4240⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z5459,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1903,(R Z6227 u52 52),Z1903,Z1903⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4952,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5604,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6800,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3672⟩,⟨⟨(R u65 Z418 65),Z5120,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R (R Z5693 u100 100) u114 114),Z1384,Z1384⟩,⟨(R u57 Z2512 57),Z7233,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3874⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5264,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1704 65),(R Z5866 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u119 Z2874 119),Z7798,(R u119 Z2874 119),(R u119 Z2874 119)⟩,Z4340⟩,⟨⟨Z966,Z5490,Z966,Z966⟩,⟨(R (R Z1949 u46 46) u54 54),Z6406,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3331,(R (R Z4508 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4547 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z972 28),(R (R Z5497 u114 114) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1957,Z6435,Z1957,Z1957⟩,Z3352⟩,⟨⟨Z247,(R Z4960 u114 114),Z247,Z247⟩,⟨(R u71 Z1161 71),Z5612,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2185 u110 110),Z6814,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3691⟩,⟨⟨Z436,(R Z5127 u100 100),Z436,Z436⟩,⟨(R Z1392 u92 92),(R Z5699 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2550 121),Z7273,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3879⟩,⟨⟨(R u71 Z749 71),(R (R Z5283 u107 107) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z5939,Z1723,Z1723⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),(R Z7810 u52 52),(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4599 u107 107) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1017 u92 92),(R (R Z5523 u100 100) u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2016 71),Z6586,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3452⟩,⟨⟨Z296,(R Z4995 u100 100),Z296,Z296⟩,⟨Z1205,Z5635,Z1205,Z1205⟩,⟨Z2250,(R Z6876 u52 52),Z2250,Z2250⟩,Z3756⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5170 u124 124),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1471 u30 30),(R Z5750 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u119 Z2658 119),Z7492,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z4130⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5427,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1788,Z6039,Z1788,Z1788⟩,(R u57 Z2945 57),Z4403⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4655,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R Z5564 u124 124),Z1072,Z1072⟩,⟨Z2070,(R Z6646 u52 52),Z2070,Z2070⟩,Z3545⟩,⟨⟨(R u71 Z328 71),Z5060,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,(R Z5659 u100 100),Z1228,Z1228⟩,⟨(R (R Z2342 u110 110) u125 125),Z6974,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3787⟩,⟨⟨Z632,(R Z5216 u114 114),Z632,Z632⟩,⟨Z1585,(R (R Z5800 u107 107) u124 124),Z1585,Z1585⟩,⟨(R u119 Z2757 119),(R Z7586 u52 52),(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z4212⟩,⟨⟨Z859,(R (R Z5445 u100 100) u107 107),Z859,Z859⟩,⟨Z1836,Z6142,Z1836,Z1836⟩,Z3018,Z4442⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4704 u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1112,(R Z5591 u100 100),Z1112,Z1112⟩,⟨(R u121 Z2119 121),Z6726,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3613⟩,⟨⟨(R u71 Z364 71),(R Z5103 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R (R Z5677 u100 100) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7032 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3840⟩,⟨⟨(R u80 Z680 80),(R Z5245 u124 124),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1659,(R Z5838 u114 114),Z1659,Z1659⟩,⟨(R u119 Z2857 119),(R Z7671 u52 52),(R u119 Z2857 119),(R u119 Z2857 119)⟩,Z4316⟩,⟨⟨Z938,Z5469,Z938,Z938⟩,⟨Z1920,Z6350,Z1920,Z1920⟩,(R u126 Z3204 126),(R Z4472 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4559,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z981 28),(R Z5506 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1974 u110 110),Z6471,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3373⟩,⟨⟨Z270,(R Z4967 u100 100),Z270,Z270⟩,⟨(R u71 Z1169 71),(R Z5617 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z6835,Z2196,Z2196⟩,Z3710⟩,⟨⟨(R u76 Z477 76),Z5138,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z5714,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7309,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4062⟩,⟨⟨(R u80 Z788 80),(R Z5296 u124 124),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1729,Z5974,Z1729,Z1729⟩,⟨(R u119 Z2910 119),Z7823,(R u119 Z2910 119),(R u119 Z2910 119)⟩,Z4360⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4614 u107 107) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1021 u92 92),(R Z5527 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6602,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3458⟩,⟨⟨(R u7 Z304 7),(R Z5010 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1213,(R Z5640 u114 114),Z1213,Z1213⟩,⟨Z2259,Z6905,Z2259,Z2259⟩,Z3760⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5176 u124 124),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1490,(R (R Z5759 u107 107) u124 124),Z1490,Z1490⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z7510 u52 52),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z4148⟩,⟨⟨(R u1 Z814 1),Z5432,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6058,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u121 Z2949 121),(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4668 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z5570 u124 124),Z1076,Z1076⟩,⟨(R Z2078 u100 100),Z6674,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3563⟩,⟨⟨(R u71 Z332 71),Z5070,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,(R Z5664 u100 100),Z1232,Z1232⟩,⟨Z2401,Z6978,Z2401,Z2401⟩,Z3805⟩,⟨⟨Z646,Z5227,Z646,Z646⟩,⟨Z1591,(R (R (R Z5805 u107 107) u114 114) u124 124),Z1591,Z1591⟩,⟨(R u126 Z2800 126),Z7608,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4223⟩,⟨⟨(R u26 Z879 26),(R Z5449 u100 100),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1873,(R Z6163 u52 52),Z1873,Z1873⟩,(R u57 Z3032 57),(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4716 u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1121,(R Z5595 u100 100),Z1121,Z1121⟩,⟨Z2138,Z6743,Z2138,Z2138⟩,Z3645⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5109 u114 114),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5683 u100 100),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2485,Z7153,Z2485,Z2485⟩,Z3860⟩,⟨⟨Z705,(R Z5251 u100 100),Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z5848 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7708,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,(R Z4324 u100 100)⟩,⟨⟨Z945,(R Z5476 u107 107),Z945,Z945⟩,⟨Z1924,Z6375,Z1924,Z1924⟩,(R u127 Z3256 127),(R (R Z4491 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4571,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R Z5512 u107 107),Z999,Z999⟩,⟨(R u7 Z1981 7),(R Z6487 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384⟩,⟨⟨Z288,(R Z4982 u107 107),Z288,Z288⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5621 u107 107),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2213,Z6858,Z2213,Z2213⟩,Z3716⟩,⟨⟨(R Z491 u90 90),(R Z5148 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u28 (R u26 Z1407 26) 28),(R Z5730 u124 124),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨Z2613,Z7332,Z2613,Z2613⟩,Z4096⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5305 u124 124),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1760 u100 100),Z5994,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2923,(R Z7846 u52 52),Z2923,Z2923⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4627 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z5535,Z1046,Z1046⟩,⟨Z2042,Z6615,Z2042,Z2042⟩,Z3503⟩,⟨⟨(R u71 Z319 71),Z5037,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1220,(R Z5648 u124 124),Z1220,Z1220⟩,⟨Z2310,Z6921,Z2310,Z2310⟩,Z3775⟩,⟨⟨(R u76 Z587 76),(R Z5185 u124 124),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5772 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2719,Z7539,Z2719,Z2719⟩,Z4180⟩,⟨⟨(R u65 Z843 65),Z5436,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,Z6082,Z1820,Z1820⟩,(R u121 Z2955 121),(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4684 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z5575 u114 114) u124 124),Z1088,Z1088⟩,⟨(R Z2082 u100 100),Z6690,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3570⟩,⟨⟨(R u7 Z337 7),(R Z5090 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5668 u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u127 Z2430 127),Z6987,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3826⟩,⟨⟨Z651,(R Z5235 u100 100),Z651,Z651⟩,⟨(R u127 Z1597 127),Z5818,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2813 126),(R Z7616 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4232 u114 114)⟩,⟨⟨(R Z911 u90 90),(R Z5455 u107 107),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1899,Z6218,Z1899,Z1899⟩,(R u127 (R u121 Z3057 121) 127),Z4455⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4912 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),Z5600,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6767,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3658⟩,⟨⟨(R u1 Z392 1),Z5116,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1347 28),(R Z5689 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7206,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3866⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5259 u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1700 65),(R (R Z5858 u114 114) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 (R u119 Z2866 119) 127),(R Z7774 u52 52),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩,(R Z4334 u107 107)⟩,⟨⟨Z958,(R Z5486 u124 124),Z958,Z958⟩,⟨Z1937,(R Z6394 u52 52),Z1937,Z1937⟩,Z3319,(R Z4503 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4583 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1008,Z5517,Z1008,Z1008⟩,⟨(R u71 Z2007 71),Z6518,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3427⟩,⟨⟨Z292,(R Z4991 u100 100),Z292,Z292⟩,⟨Z1195,Z5628,Z1195,Z1195⟩,⟨Z2244,Z6865,Z2244,Z2244⟩,Z3735⟩,⟨⟨(R Z517 u12 12),(R Z5158 u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1461,(R Z5738 u114 114),Z1461,Z1461⟩,⟨(R (R Z2638 u52 52) u55 55),Z7338,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,(R Z4115 u124 124)⟩,⟨⟨(R u80 Z799 80),Z5421,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6010,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u57 Z2940 57),Z4383⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4643 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,(R Z5549 u124 124),Z1058,Z1058⟩,⟨Z2053,Z6635,Z2053,Z2053⟩,Z3530⟩,⟨⟨(R u71 Z324 71),(R Z5049 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1224,(R Z5655 u100 100),Z1224,Z1224⟩,⟨(R Z2319 u46 46),Z6953,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3782⟩,⟨⟨Z609,(R Z5210 u100 100),Z609,Z609⟩,⟨(R Z1578 u63 63),(R Z5784 u124 124),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2744 u54 54),(R Z7559 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4203⟩,⟨⟨(R u65 Z851 65),Z5440,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R Z6095 u52 52),Z1827,Z1827⟩,(R u121 Z2962 121),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4695,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5587 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z6702 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3594⟩,⟨⟨(R u7 Z344 7),Z5095,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1254 57),(R (R Z5673 u100 100) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u127 Z2443 127),Z7012,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3830⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5239,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u28 Z1611 28),(R (R Z5826 u114 114) u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u127 (R u119 Z2853 119) 127),Z7639,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩,Z4243⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5462 u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1905,Z6247,Z1905,Z1905⟩,(R u62 (R u57 Z3129 57) 62),(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4953,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5606 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,Z6801,Z2164,Z2164⟩,Z3674⟩,⟨⟨(R u65 Z422 65),(R Z5121 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u92 92),(R (R Z5694 u100 100) u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2518 57),(R Z7263 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3875⟩,⟨⟨(R u71 Z742 71),(R Z5266 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R Z5869 u124 124),Z1706,Z1706⟩,⟨Z2878,Z7799,Z2878,Z2878⟩,Z4342⟩,⟨⟨Z968,(R Z5492 u124 124),Z968,Z968⟩,⟨(R (R Z1950 u46 46) u54 54),Z6418,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3335,Z4528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4548 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,(R Z5501 u124 124),Z973,Z973⟩,⟨Z1963,(R Z6442 u52 52),Z1963,Z1963⟩,Z3353⟩,⟨⟨Z267,Z4962,Z267,Z267⟩,⟨(R u71 Z1163 71),Z5613,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2187 u110 110),Z6831,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3696⟩,⟨⟨Z440,(R Z5128 u100 100),Z440,Z440⟩,⟨Z1393,(R (R Z5700 u100 100) u124 124),Z1393,Z1393⟩,⟨(R u121 Z2551 121),Z7275,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3881⟩,⟨⟨(R u71 Z751 71),(R Z5290 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z5954,Z1724,Z1724⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7813 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4351⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4600 u107 107) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1018 u92 92),(R Z5524 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2018 71),Z6587,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3454⟩,⟨⟨Z297,(R (R Z4996 u100 100) u114 114),Z297,Z297⟩,⟨Z1209,(R Z5636 u124 124),Z1209,Z1209⟩,⟨Z2253,(R Z6879 u52 52),Z2253,Z2253⟩,Z3757⟩,⟨⟨(R u76 Z574 76),(R Z5172 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1472 u30 30),(R Z5754 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2663,(R Z7499 u52 52),Z2663,Z2663⟩,Z4136⟩,⟨⟨(R u80 Z804 80),Z5428,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1803,Z6046,Z1803,Z1803⟩,(R u57 Z2946 57),Z4407⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4659,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1073,(R Z5566 u114 114),Z1073,Z1073⟩,⟨Z2071,(R Z6647 u52 52),Z2071,Z2071⟩,Z3546⟩,⟨⟨(R u71 Z329 71),Z5062,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1229,(R Z5660 u100 100),Z1229,Z1229⟩,⟨(R (R Z2344 u110 110) u125 125),Z6975,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3789⟩,⟨⟨Z635,Z5219,Z635,Z635⟩,⟨(R u127 Z1586 127),(R (R Z5802 u107 107) u114 114),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u119 Z2758 119),(R Z7603 u52 52),(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z4215⟩,⟨⟨Z864,(R Z5446 u100 100),Z864,Z864⟩,⟨(R Z1839 u52 52),Z6150,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u57 Z3020 57),Z4444⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4711,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1114,(R (R Z5592 u100 100) u114 114),Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6727,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3619⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5104,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1280 121),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7112,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3854⟩,⟨⟨Z683,(R Z5247 u100 100),Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z5839 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u119 Z2858 119),Z7673,(R u119 Z2858 119),(R u119 Z2858 119)⟩,Z4318⟩,⟨⟨Z940,(R Z5471 u124 124),Z940,Z940⟩,⟨Z1921,Z6358,Z1921,Z1921⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z4475 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4562,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R Z5509 u100 100),Z982,Z982⟩,⟨(R Z1975 u110 110),Z6474,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3375⟩,⟨⟨Z272,(R Z4977 u124 124),Z272,Z272⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5618 u107 107),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2207,Z6852,Z2207,Z2207⟩,Z3712⟩,⟨⟨(R u76 Z479 76),(R Z5142 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1401 28),(R Z5715 u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7314,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4064⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5298 u114 114),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1743,Z5978,Z1743,Z1743⟩,⟨(R u119 Z2911 119),(R Z7825 u52 52),(R u119 Z2911 119),(R u119 Z2911 119)⟩,(R Z4361 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4615 u107 107) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1022 u92 92),(R Z5528 u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6603,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3498⟩,⟨⟨(R u7 Z310 7),(R Z5019 u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1215,(R (R Z5641 u114 114) u124 124),Z1215,Z1215⟩,⟨(R u76 Z2281 76),Z6918,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3761⟩,⟨⟨(R u76 Z581 76),(R Z5180 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5762 u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z7516,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,Z4164⟩,⟨⟨(R u1 Z817 1),Z5433,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6070,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u121 Z2951 121),(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4675 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5572 u114 114),Z1077,Z1077⟩,⟨(R Z2079 u100 100),Z6678,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3566⟩,⟨⟨(R u71 Z333 71),(R Z5071 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1233,(R Z5665 u100 100),Z1233,Z1233⟩,⟨Z2402,Z6979,Z2402,Z2402⟩,Z3806⟩,⟨⟨Z647,Z5228,Z647,Z647⟩,⟨(R u127 Z1592 127),(R (R Z5809 u107 107) u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2806 126),Z7613,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4227⟩,⟨⟨(R u26 Z882 26),(R Z5450 u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1879,Z6202,Z1879,Z1879⟩,(R u57 Z3033 57),Z4450⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4722 u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1123 u94 94),(R (R Z5596 u100 100) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,Z6756,Z2145,Z2145⟩,Z3647⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5111,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R Z5685 u100 100) u124 124),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R u80 Z2487 80),(R Z7165 u52 52),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3861⟩,⟨⟨(R u7 Z716 7),(R (R Z5252 u100 100) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5850 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u119 Z2863 119),(R Z7716 u52 52),(R u119 Z2863 119),(R u119 Z2863 119)⟩,Z4328⟩,⟨⟨Z947,(R Z5477 u107 107),Z947,Z947⟩,⟨Z1925,Z6382,Z1925,Z1925⟩,(R u127 (R u119 Z3257 119) 127),(R (R Z4492 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,Z5513,Z1000,Z1000⟩,⟨(R u7 Z1984 7),Z6502,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3388⟩,⟨⟨Z289,(R Z4985 u114 114),Z289,Z289⟩,⟨Z1182,(R Z5622 u107 107),Z1182,Z1182⟩,⟨Z2214,Z6859,Z2214,Z2214⟩,Z3719⟩,⟨⟨Z493,Z5150,Z493,Z493⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5732 u114 114),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R (R Z2634 u52 52) u55 55),Z7335,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z4103⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5308 u124 124),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5998,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2930 u128 128),(R Z7849 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4631,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,(R Z5536 u114 114),Z1051,Z1051⟩,⟨Z2044,Z6618,Z2044,Z2044⟩,Z3505⟩,⟨⟨(R u71 Z320 71),(R Z5040 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1221,(R Z5650 u124 124),Z1221,Z1221⟩,⟨Z2313,Z6926,Z2313,Z2313⟩,Z3776⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5188 u124 124),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R Z1499 u125 125),(R Z5774 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2740 u54 54) u55 55),Z7541,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩,(R Z4182 u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5437 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z6083,Z1822,Z1822⟩,(R u121 Z2956 121),Z4428⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4686 u114 114) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5579 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,Z6691,Z2083,Z2083⟩,Z3589⟩,⟨⟨(R u7 Z338 7),Z5091,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5669 u100 100),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u127 Z2435 127),Z6988,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3827⟩,⟨⟨Z652,Z5236,Z652,Z652⟩,⟨(R u127 Z1598 127),(R Z5821 u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2818 126),(R Z7621 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4235⟩,⟨⟨(R (R Z912 u90 90) u114 114),Z5457,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1900,Z6219,Z1900,Z1900⟩,(R u121 Z3059 121),Z4456⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4919 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5602 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2160 u58 58),Z6798,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3670⟩,⟨⟨(R u1 Z398 1),Z5117,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1349 28),(R Z5690 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2507,(R Z7225 u52 52),Z2507,Z2507⟩,Z3868⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5261,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1701 65),(R (R Z5860 u114 114) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7787,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩,(R Z4336 u107 107)⟩,⟨⟨Z961,(R Z5488 u114 114),Z961,Z961⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6395 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3326,(R Z4504 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4584 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,(R Z5519 u124 124),Z1009,Z1009⟩,⟨(R u71 Z2010 71),(R Z6526 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3428⟩,⟨⟨Z293,(R Z4992 u100 100),Z293,Z293⟩,⟨Z1197,(R Z5630 u124 124),Z1197,Z1197⟩,⟨Z2245,(R Z6867 u52 52),Z2245,Z2245⟩,Z3738⟩,⟨⟨(R u76 Z522 76),(R Z5160 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1464,(R (R Z5741 u114 114) u124 124),Z1464,Z1464⟩,⟨(R u119 Z2645 119),(R Z7375 u52 52),(R u119 Z2645 119),(R u119 Z2645 119)⟩,(R Z4116 u124 124)⟩,⟨⟨(R u80 Z800 80),Z5423,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1765,Z6014,Z1765,Z1765⟩,(R u57 Z2942 57),Z4396⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4644 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,(R (R Z5553 u107 107) u114 114),Z1064,Z1064⟩,⟨Z2058,Z6638,Z2058,Z2058⟩,Z3531⟩,⟨⟨(R u71 Z325 71),(R Z5052 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1225,(R Z5656 u100 100),Z1225,Z1225⟩,⟨(R Z2320 u46 46),Z6955,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3783⟩,⟨⟨Z628,Z5212,Z628,Z628⟩,⟨Z1580,(R Z5786 u124 124),Z1580,Z1580⟩,⟨(R u119 Z2748 119),(R Z7562 u52 52),(R u119 Z2748 119),(R u119 Z2748 119)⟩,Z4204⟩,⟨⟨(R u65 Z853 65),(R Z5441 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,Z6114,Z1829,Z1829⟩,(R u121 Z2963 121),(R Z4436 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4699,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5588 u100 100),Z1103,Z1103⟩,⟨(R u57 Z2099 57),Z6719,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3595⟩,⟨⟨(R u71 Z361 71),(R Z5096 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2449 u107 107),(R Z7020 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3833⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5240,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5830 u124 124),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u119 Z2854 119),(R Z7641 u52 52),(R u119 Z2854 119),(R u119 Z2854 119)⟩,(R Z4246 u124 124)⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z5464 u107 107),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1911,Z6266,Z1911,Z1911⟩,(R u62 (R u57 Z3130 57) 62),(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4954 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5608 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,Z6810,Z2171,Z2171⟩,Z3675⟩,⟨⟨(R u65 Z424 65),Z5122,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u92 92),(R (R Z5695 u100 100) u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2544 121),Z7265,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3876⟩,⟨⟨(R u71 Z745 71),Z5270,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z5899,Z1712,Z1712⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z7801 u52 52),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,Z4344⟩,⟨⟨Z969,(R Z5494 u114 114),Z969,Z969⟩,⟨Z1951,Z6422,Z1951,Z1951⟩,Z3337,(R Z4531 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26362 ok26362)
